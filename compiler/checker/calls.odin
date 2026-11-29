package checker

import "core:fmt"

import "../ast"
import "../binder"
import "../scanner"
import "../utils"
import diag "../diagnostics"

// Call resolution helpers (TS checker.ts callLikeExpressionMayHaveTypeArguments
// .. getTypeArgumentArityError).

OEK_Parentheses :: 1
OEK_Type_Assertions :: 2
OEK_Non_Null_Assertions :: 4
OEK_Expressions_With_Type_Arguments :: 8
OEK_Satisfies :: 16
OEK_Exclude_JSDoc_Type_Assertion :: 32
OEK_Assertions :: OEK_Type_Assertions | OEK_Non_Null_Assertions
OEK_All :: OEK_Parentheses | OEK_Assertions | OEK_Satisfies | OEK_Expressions_With_Type_Arguments

is_outer_expression :: proc(node: ^Node, kinds := OEK_All) -> bool {
	#partial switch node.kind {
	case .Parenthesized_Expression:
		if kinds & OEK_Exclude_JSDoc_Type_Assertion != 0 && ast.is_jsdoc_type_assertion(node) { return false }
		return kinds & OEK_Parentheses != 0
	case .Type_Assertion_Expression, .As_Expression: return kinds & OEK_Type_Assertions != 0
	case .Satisfies_Expression: return kinds & (OEK_Type_Assertions | OEK_Satisfies) != 0
	case .Expression_With_Type_Arguments: return kinds & OEK_Expressions_With_Type_Arguments != 0
	case .Non_Null_Expression: return kinds & OEK_Non_Null_Assertions != 0
	}
	return false
}

skip_outer_expressions :: proc(node_in: ^Node, kinds := OEK_All) -> ^Node {
	node := node_in
	for node != nil && is_outer_expression(node, kinds) { node = ast.expression_of(node) }
	return node
}

is_call_or_new_expression :: proc(n: ^Node) -> bool {
	return n.kind == .Call_Expression || n.kind == .New_Expression
}

call_type_arguments :: proc(node: ^Node) -> ^ast.Node_List {
	#partial switch d in node.data {
	case ast.Call: return d.type_arguments
	case ast.Tagged_Template: return d.type_arguments
	case ast.Jsx_Opening: return d.type_arguments
	}
	return nil
}

call_like_expression_may_have_type_arguments :: proc(node: ^Node) -> bool {
	return is_call_or_new_expression(node) || node.kind == .Tagged_Template_Expression || ast.is_jsx_opening_like_element(node)
}

resolve_untyped_call :: proc(c: ^Checker, node: ^Node) -> ^Signature {
	if call_like_expression_may_have_type_arguments(node) {
		for t in ast.nodes(call_type_arguments(node)) { check_source_element(c, t) }
	}
	if node.kind == .Tagged_Template_Expression {
		check_expression(c, node.data.(ast.Tagged_Template).template)
	} else if ast.is_jsx_opening_like_element(node) {
		check_expression(c, node.data.(ast.Jsx_Opening).attributes)
	} else if node.kind == .Binary_Expression {
		check_expression(c, node.data.(ast.Binary).left)
	} else if is_call_or_new_expression(node) {
		for argument in ast.nodes(node.data.(ast.Call).arguments) { check_expression(c, argument) }
	}
	return c.any_signature
}

resolve_error_call :: proc(c: ^Checker, node: ^Node) -> ^Signature {
	resolve_untyped_call(c, node)
	return c.unknown_signature
}

signature_has_literal_types :: proc(s: ^Signature) -> bool {
	return s.flags & SIGF_Has_Literal_Types != 0
}

reorder_candidates :: proc(c: ^Checker, signatures: []^Signature, result: ^[dynamic]^Signature, call_chain_flags: Signature_Flags) {
	last_parent: ^Node
	last_symbol: ^Symbol
	cutoff_index := 0
	index := 0
	specialized_index := -1
	for signature in signatures {
		symbol := signature.declaration != nil ? get_symbol_of_declaration(c, signature.declaration) : nil
		parent := signature.declaration != nil ? signature.declaration.parent : nil
		if last_symbol == nil || symbol == last_symbol {
			if last_parent != nil && parent == last_parent {
				index += 1
			} else {
				last_parent = parent
				index = cutoff_index
			}
		} else {
			index = len(result)
			cutoff_index = index
			last_parent = parent
		}
		last_symbol = symbol
		splice_index: int
		if signature_has_literal_types(signature) {
			specialized_index += 1
			splice_index = specialized_index
			cutoff_index += 1
		} else {
			splice_index = index
		}
		s := call_chain_flags != SIGF_None ? get_optional_call_signature(c, signature, call_chain_flags) : signature
		inject_at(result, splice_index, s)
	}
}

is_spread_argument :: proc(arg: ^Node) -> bool {
	if arg == nil { return false }
	if arg.kind == .Spread_Element { return true }
	if arg.kind == .Synthetic_Expression { return arg.data.(ast.Synthetic).is_spread }
	return false
}

get_spread_argument_index :: proc(args: []^Node, start := 0) -> int {
	for i in start ..< len(args) { if is_spread_argument(args[i]) { return i } }
	return -1
}

accepts_void_undefined_unknown_or_any :: proc(c: ^Checker, t: ^Type, _: rawptr) -> bool {
	return t.flags & (TF_Void | TF_Undefined | TF_Unknown | TF_Any) != 0
}

LIT_UNTERMINATED :: u32(1) << u32(scanner.Token_Flag.Unterminated)

synthetic_type :: proc(n: ^Node) -> ^Type {
	return cast(^Type)n.data.(ast.Synthetic).type
}

has_correct_arity :: proc(c: ^Checker, node: ^Node, args: []^Node, signature: ^Signature, signature_help_trailing_comma := false) -> bool {
	if node.kind == .Jsx_Opening_Fragment { return true }
	arg_count: int
	call_is_incomplete := false
	effective_parameter_count := get_parameter_count(c, signature)
	effective_minimum_arguments := get_min_argument_count(c, signature)
	#partial switch node.kind {
	case .Tagged_Template_Expression:
		arg_count = len(args)
		template := node.data.(ast.Tagged_Template).template
		if template.kind == .Template_Expression {
			spans := ast.nodes(template.data.(ast.Template).spans)
			last_span := spans[len(spans) - 1]
			literal := last_span.data.(ast.Pair).second
			call_is_incomplete = ast.node_is_missing(literal) || literal.data.(ast.Literal).token_flags & LIT_UNTERMINATED != 0
		} else {
			call_is_incomplete = template.data.(ast.Literal).token_flags & LIT_UNTERMINATED != 0
		}
	case .Decorator:
		arg_count = get_decorator_argument_count(c, node, signature)
	case .Binary_Expression:
		arg_count = 1
	case .Jsx_Opening_Element, .Jsx_Self_Closing_Element:
		attributes := node.data.(ast.Jsx_Opening).attributes
		call_is_incomplete = attributes.end == node.end
		if call_is_incomplete { return true }
		arg_count = effective_minimum_arguments == 0 ? len(args) : 1
		effective_parameter_count = len(args) == 0 ? effective_parameter_count : 1
		effective_minimum_arguments = min(effective_minimum_arguments, 1)
	case:
		call := node.data.(ast.Call)
		if call.arguments == nil {
			return get_min_argument_count(c, signature) == 0
		}
		arg_count = signature_help_trailing_comma ? len(args) + 1 : len(args)
		call_is_incomplete = call.arguments.end == node.end
		spread_arg_index := get_spread_argument_index(args)
		if spread_arg_index >= 0 {
			return spread_arg_index >= get_min_argument_count(c, signature) && (has_effective_rest_parameter(c, signature) || spread_arg_index < get_parameter_count(c, signature))
		}
	}
	if !has_effective_rest_parameter(c, signature) && arg_count > effective_parameter_count { return false }
	if call_is_incomplete || arg_count >= effective_minimum_arguments { return true }
	for i in arg_count ..< effective_minimum_arguments {
		type := get_type_at_position(c, signature, i)
		pred: Type_Predicate_Proc = ast.is_in_js_file(node) && !c.strict_null_checks ? accepts_void_undefined_unknown_or_any : accepts_void
		if filter_type(c, type, pred).flags & TF_Never != 0 { return false }
	}
	return true
}

has_correct_type_argument_arity :: proc(c: ^Checker, signature: ^Signature, type_arguments: ^ast.Node_List) -> bool {
	num_type_parameters := len(signature.type_parameters)
	min_type_argument_count := get_min_type_argument_count(c, signature.type_parameters)
	n := len(ast.nodes(type_arguments))
	return n == 0 || n >= min_type_argument_count && n <= num_type_parameters
}

is_instantiated_generic_parameter :: proc(c: ^Checker, signature: ^Signature, pos: int) -> bool {
	if signature.target == nil { return false }
	type := try_get_type_at_position(c, signature.target, pos)
	return type != nil && is_generic_type(c, type)
}

get_single_call_signature :: proc(c: ^Checker, type: ^Type) -> ^Signature {
	return get_single_signature(c, type, .Call, false)
}

get_single_call_or_construct_signature :: proc(c: ^Checker, type: ^Type) -> ^Signature {
	if s := get_single_signature(c, type, .Call, false); s != nil { return s }
	return get_single_signature(c, type, .Construct, false)
}

get_single_signature :: proc(c: ^Checker, type: ^Type, kind: Signature_Kind, allow_members: bool) -> ^Signature {
	if type.flags & TF_Object != 0 {
		resolved := resolve_structured_type_members(c, type)
		if allow_members || len(resolved.properties) == 0 && len(resolved.index_infos) == 0 {
			if kind == .Call && len(resolved.call_signatures) == 1 && len(resolved.construct_signatures) == 0 { return resolved.call_signatures[0] }
			if kind == .Construct && len(resolved.construct_signatures) == 1 && len(resolved.call_signatures) == 0 { return resolved.construct_signatures[0] }
		}
	}
	return nil
}

Infer_Pair_Ctx :: struct { inferences: []^Inference_Info, priority: Inference_Priority }

instantiate_signature_in_context_of :: proc(c: ^Checker, signature, contextual_signature: ^Signature, inference_context: ^Inference_Context = nil, compare_types: Type_Comparer = {}) -> ^Signature {
	ctx := create_inference_context(c, get_type_parameters_for_mapper(c, signature), signature, IF_None, compare_types)
	rest_type := get_effective_rest_type(c, contextual_signature)
	mapper: ^Type_Mapper
	if inference_context != nil {
		mapper = rest_type != nil && rest_type.flags & TF_Type_Parameter != 0 ? inference_context.non_fixing_mapper : inference_context.mapper
	}
	source_signature := mapper != nil ? instantiate_signature(c, contextual_signature, mapper) : contextual_signature
	pc := Infer_Pair_Ctx{ctx.inferences[:], IP_None}
	cb := Type_Pair_Callback{func = proc(c: ^Checker, data: rawptr, s, t: ^Type) {
		x := cast(^Infer_Pair_Ctx)data
		infer_types(c, x.inferences, s, t, x.priority)
	}, data = &pc}
	apply_to_parameter_types(c, source_signature, signature, cb)
	if inference_context == nil {
		rc := Infer_Pair_Ctx{ctx.inferences[:], IP_Return_Type}
		cb2 := cb
		cb2.data = &rc
		apply_to_return_types(c, contextual_signature, signature, cb2)
	}
	return get_signature_instantiation(c, signature, get_inferred_types(c, ctx), contextual_signature.declaration != nil && ast.is_in_js_file(contextual_signature.declaration))
}

get_this_argument_type :: proc(c: ^Checker, this_argument_node: ^Node) -> ^Type {
	if this_argument_node == nil { return c.void_type }
	this_argument_type := check_expression(c, this_argument_node)
	if is_right_side_of_instanceof_expression(this_argument_node) { return this_argument_type }
	if ast.is_optional_chain_root(this_argument_node.parent) { return get_non_nullable_type(c, this_argument_type) }
	if ast.is_optional_chain(this_argument_node.parent) { return remove_optional_type_marker(c, this_argument_type) }
	return this_argument_type
}

is_right_side_of_instanceof_expression :: proc(node: ^Node) -> bool {
	p := node.parent
	return p.kind == .Binary_Expression && p.data.(ast.Binary).right == node && p.data.(ast.Binary).operator_token.kind == .Instance_Of_Keyword
}

infer_type_arguments :: proc(c: ^Checker, node: ^Node, signature: ^Signature, args: []^Node, check_mode: Check_Mode, ctx: ^Inference_Context) -> []^Type {
	if ast.is_jsx_opening_like_element(node) {
		return infer_jsx_type_arguments(c, node, signature, check_mode, ctx)
	}
	if node.kind != .Decorator && node.kind != .Binary_Expression {
		skip_binding_patterns := true
		for p in signature.type_parameters { if get_default_from_type_parameter(c, p) == nil { skip_binding_patterns = false; break } }
		contextual_type := get_contextual_type(c, node, skip_binding_patterns ? CTX_Skip_Binding_Patterns : CTX_None)
		if contextual_type != nil {
			inference_target_type := get_return_type_of_signature(c, signature)
			if could_contain_type_variables(c, inference_target_type) {
				outer_context := get_inference_context(c, node)
				is_from_binding_pattern := !skip_binding_patterns && get_contextual_type(c, node, CTX_Skip_Binding_Patterns) != contextual_type
				if !is_from_binding_pattern {
					outer_mapper := get_mapper_from_context(clone_inference_context(c, outer_context, IF_No_Default))
					instantiated_type := instantiate_type(c, contextual_type, outer_mapper)
					contextual_signature := get_single_call_signature(c, instantiated_type)
					inference_source_type := instantiated_type
					if contextual_signature != nil && contextual_signature.type_parameters != nil {
						inference_source_type = get_or_create_type_from_signature(c, get_signature_instantiation_without_filling_in_type_arguments(c, contextual_signature, contextual_signature.type_parameters))
					}
					infer_types(c, ctx.inferences[:], inference_source_type, inference_target_type, IP_Return_Type)
				}
				return_context := create_inference_context(c, signature.type_parameters, signature, ctx.flags)
				return_source_type := instantiate_type(c, contextual_type, outer_context != nil ? create_outer_return_mapper(c, outer_context) : nil)
				infer_types(c, return_context.inferences[:], return_source_type, inference_target_type)
				has_candidates := false
				for inf in return_context.inferences { if has_inference_candidates(inf) { has_candidates = true; break } }
				ctx.return_mapper = has_candidates ? get_mapper_from_context(clone_inferred_part_of_context(c, return_context)) : nil
			}
		}
	}
	rest_type := get_non_array_rest_type(c, signature)
	arg_count := rest_type != nil ? min(get_parameter_count(c, signature) - 1, len(args)) : len(args)
	if rest_type != nil && rest_type.flags & TF_Type_Parameter != 0 {
		for info in ctx.inferences {
			if info.type_parameter == rest_type {
				if get_spread_argument_index(args, arg_count) < 0 {
					info.implied_arity = len(args) - arg_count
				} else {
					info.implied_arity = -1
				}
				break
			}
		}
	}
	this_type := get_this_type_of_signature(c, signature)
	if this_type != nil && could_contain_type_variables(c, this_type) {
		this_argument_node := get_this_argument_of_call(c, node)
		infer_types(c, ctx.inferences[:], get_this_argument_type(c, this_argument_node), this_type)
	}
	for i in 0 ..< arg_count {
		arg := args[i]
		if arg.kind != .Omitted_Expression {
			param_type := get_type_at_position(c, signature, i)
			if could_contain_type_variables(c, param_type) {
				arg_type := check_expression_with_contextual_type(c, arg, param_type, ctx, check_mode)
				infer_types(c, ctx.inferences[:], arg_type, param_type)
			}
		}
	}
	if rest_type != nil && could_contain_type_variables(c, rest_type) {
		spread_type := get_spread_argument_type(c, args, arg_count, len(args), rest_type, ctx, check_mode)
		infer_types(c, ctx.inferences[:], spread_type, rest_type)
	}
	return get_inferred_types(c, ctx)
}

get_mutable_array_or_tuple_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Union != 0 {
		return map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_mutable_array_or_tuple_type(c, t) })
	}
	bc := get_base_constraint_of_type(c, type)
	if type.flags & TF_Any != 0 || is_mutable_array_or_tuple(c, bc != nil ? bc : type) { return type }
	if is_tuple_type(type) {
		tuple := iface(type_target(type)).tuple
		return create_tuple_type(c, get_element_types(c, type), tuple.element_flags, false, tuple.labeled_element_declarations)
	}
	return create_tuple_type(c, {type}, {EF_Variadic})
}

get_spread_argument_type :: proc(c: ^Checker, args: []^Node, index, arg_count: int, rest_type: ^Type, ctx: ^Inference_Context, check_mode: Check_Mode) -> ^Type {
	in_const_context := is_const_type_variable(c, rest_type)
	if index >= arg_count - 1 && arg_count > 0 {
		arg := args[arg_count - 1]
		if is_spread_argument(arg) {
			spread_type := arg.kind == .Synthetic_Expression ? synthetic_type(arg) : check_expression_with_contextual_type(c, ast.expression_of(arg), rest_type, ctx, check_mode)
			if is_array_like_type(c, spread_type) { return get_mutable_array_or_tuple_type(c, spread_type) }
			return create_array_type(c, check_iterated_type_or_element_type(c, IU_Spread, spread_type, c.undefined_type, arg.kind == .Spread_Element ? ast.expression_of(arg) : arg), in_const_context)
		}
	}
	types := make([dynamic]^Type, c.allocator)
	flags := make([dynamic]Element_Flags, c.allocator)
	names := make([dynamic]^Node, c.allocator)
	for i in index ..< arg_count {
		arg := args[i]
		if is_spread_argument(arg) {
			spread_type := arg.kind == .Synthetic_Expression ? synthetic_type(arg) : check_expression(c, ast.expression_of(arg))
			if is_array_like_type(c, spread_type) {
				append(&types, spread_type)
				append(&flags, EF_Variadic)
			} else {
				append(&types, check_iterated_type_or_element_type(c, IU_Spread, spread_type, c.undefined_type, arg.kind == .Spread_Element ? ast.expression_of(arg) : arg))
				append(&flags, EF_Rest)
			}
		} else {
			contextual_type: ^Type
			if is_tuple_type(rest_type) {
				contextual_type = get_contextual_type_for_element_expression(c, rest_type, i - index, arg_count - index)
				if contextual_type == nil { contextual_type = c.unknown_type }
			} else {
				contextual_type = get_indexed_access_type(c, rest_type, get_number_literal_type(c, f64(i - index)), AF_Contextual)
			}
			arg_type := check_expression_with_contextual_type(c, arg, contextual_type, ctx, check_mode)
			has_primitive_contextual_type := in_const_context || maybe_type_of_kind(c, contextual_type, TF_Primitive | TF_Index | TF_Template_Literal | TF_String_Mapping)
			append(&types, has_primitive_contextual_type ? get_regular_type_of_literal_type(c, arg_type) : get_widened_literal_type(c, arg_type))
			append(&flags, EF_Required)
		}
		if arg.kind == .Synthetic_Expression && arg.data.(ast.Synthetic).tuple_name_source != nil {
			append(&names, arg.data.(ast.Synthetic).tuple_name_source)
		} else {
			append(&names, nil)
		}
	}
	readonly := in_const_context && !some_type(c, rest_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_mutable_array_like_type(c, t) })
	return create_tuple_type(c, types[:], flags[:], readonly, names[:])
}

check_type_arguments :: proc(c: ^Checker, signature: ^Signature, type_argument_nodes: []^Node, report_errors: bool, head_message: Maybe(Message) = nil) -> ([]^Type, bool) {
	is_javascript := signature.declaration != nil && ast.is_in_js_file(signature.declaration)
	type_parameters := signature.type_parameters
	arg_types := make([]^Type, len(type_argument_nodes), c.allocator)
	for n, i in type_argument_nodes { arg_types[i] = get_type_from_type_node(c, n) }
	type_argument_types := fill_missing_type_arguments(c, arg_types, type_parameters, get_min_type_argument_count(c, type_parameters), is_javascript)
	mapper: ^Type_Mapper
	for i in 0 ..< len(type_argument_nodes) {
		constraint := get_constraint_of_type_parameter(c, type_parameters[i])
		if constraint != nil {
			error_info: ^Message_Chain_Thunk
			if report_errors && head_message != nil {
				error_info = new(Message_Chain_Thunk, c.allocator)
				error_info.func = proc(c: ^Checker, _: rawptr) -> ^Message_Chain {
					return chain_diagnostic_messages(c, nil, diag.Type_0_does_not_satisfy_the_constraint_1)
				}
			}
			type_argument_head_message := head_message.? or_else diag.Type_0_does_not_satisfy_the_constraint_1
			if mapper == nil { mapper = create_type_mapper(c, type_parameters, type_argument_types) }
			type_argument := type_argument_types[i]
			if !check_type_assignable_to(c, type_argument, get_type_with_this_argument(c, instantiate_type(c, constraint, mapper), type_argument), report_errors ? type_argument_nodes[i] : nil, type_argument_head_message, error_info) {
				return nil, false
			}
		}
	}
	return type_argument_types, true
}

get_effective_check_node :: proc(argument: ^Node) -> ^Node {
	flags := OEK_Parentheses | OEK_Satisfies
	if ast.is_in_js_file(argument) { flags |= OEK_Exclude_JSDoc_Type_Assertion }
	return skip_outer_expressions(argument, flags)
}

Await_Info_Ctx :: struct {
	c: ^Checker,
	relation: ^Relation,
	report_errors: bool,
	eoc: ^Error_Output_Container,
}

maybe_add_missing_await_info :: proc(x: ^Await_Info_Ctx, error_node: ^Node, source, target: ^Type) {
	c := x.c
	if error_node != nil && x.report_errors && len(x.eoc.errors) > 0 {
		if get_awaited_type_of_promise(c, target) != nil { return }
		awaited_type_of_source := get_awaited_type_of_promise(c, source)
		if awaited_type_of_source != nil && is_type_related_to(c, awaited_type_of_source, target, x.relation) {
			add_related_info(x.eoc.errors[0], create_diagnostic_for_node(c, error_node, diag.Did_you_forget_to_use_await))
		}
	}
}

// get_signature_applicability_error: nil means applicable; otherwise the
// (possibly empty) errors.
get_signature_applicability_error :: proc(c: ^Checker, node: ^Node, args: []^Node, signature: ^Signature, relation: ^Relation, check_mode: Check_Mode, report_errors: bool, containing_message_chain: ^Message_Chain_Thunk) -> (errors: []^Diagnostic, failed: bool) {
	eoc := new(Error_Output_Container, c.allocator)
	eoc.skip_logging = true
	ai := Await_Info_Ctx{c, relation, report_errors, eoc}
	if ast.is_jsx_opening_like_element(node) || node.kind == .Jsx_Opening_Fragment {
		if !check_applicable_signature_for_jsx_call_like_element(c, node, signature, relation, check_mode, report_errors, containing_message_chain, eoc) {
			return eoc.errors[:], true
		}
		return nil, false
	}
	this_type := get_this_type_of_signature(c, signature)
	if this_type != nil && this_type != c.void_type && !(node.kind == .New_Expression || node.kind == .Call_Expression && is_super_property(ast.expression_of(node))) {
		this_argument_node := get_this_argument_of_call(c, node)
		this_argument_type := get_this_argument_type(c, this_argument_node)
		error_node: ^Node
		if report_errors { error_node = this_argument_node != nil ? this_argument_node : node }
		if !check_type_related_to(c, this_argument_type, this_type, relation, error_node, diag.The_this_context_of_type_0_is_not_assignable_to_method_s_this_of_type_1, containing_message_chain, eoc) {
			return eoc.errors[:], true
		}
	}
	head_message := diag.Argument_of_type_0_is_not_assignable_to_parameter_of_type_1
	rest_type := get_non_array_rest_type(c, signature)
	arg_count := rest_type != nil ? min(get_parameter_count(c, signature) - 1, len(args)) : len(args)
	for i in 0 ..< arg_count {
		arg := args[i]
		if arg.kind != .Omitted_Expression {
			param_type := get_type_at_position(c, signature, i)
			arg_type := check_expression_with_contextual_type(c, arg, param_type, nil, check_mode)
			check_arg_type := check_mode & CM_Skip_Context_Sensitive != 0 ? get_regular_type_of_object_literal(c, arg_type) : arg_type
			effective_check_argument_node := get_effective_check_node(arg)
			if !check_type_related_to_and_optionally_elaborate(c, check_arg_type, param_type, relation, report_errors ? effective_check_argument_node : nil, effective_check_argument_node, head_message, containing_message_chain, eoc) {
				maybe_add_missing_await_info(&ai, arg, check_arg_type, param_type)
				return eoc.errors[:], true
			}
		}
	}
	if rest_type != nil {
		spread_type := get_spread_argument_type(c, args, arg_count, len(args), rest_type, nil, check_mode)
		rest_arg_count := len(args) - arg_count
		error_node: ^Node
		if report_errors {
			if rest_arg_count == 0 {
				error_node = node
			} else if rest_arg_count == 1 {
				error_node = get_effective_check_node(args[arg_count])
			} else {
				error_node = create_synthetic_expression(c, node, spread_type)
				error_node.pos = args[arg_count].pos
				error_node.end = args[len(args) - 1].end
			}
		}
		if !check_type_related_to(c, spread_type, rest_type, relation, error_node, head_message, nil, eoc) {
			maybe_add_missing_await_info(&ai, error_node, spread_type, rest_type)
			return eoc.errors[:], true
		}
	}
	return nil, false
}

get_this_argument_of_call :: proc(c: ^Checker, node: ^Node) -> ^Node {
	if node.kind == .Binary_Expression { return node.data.(ast.Binary).right }
	expression: ^Node
	#partial switch node.kind {
	case .Call_Expression: expression = node.data.(ast.Call).expression
	case .Tagged_Template_Expression: expression = node.data.(ast.Tagged_Template).tag
	case .Decorator: if !c.legacy_decorators { expression = ast.expression_of(node) }
	}
	if expression != nil {
		callee := skip_outer_expressions(expression)
		if ast.is_access_expression(callee) { return ast.expression_of(callee) }
	}
	return nil
}

create_synthetic_expression :: proc(c: ^Checker, parent: ^Node, type: ^Type, is_spread := false, tuple_name_source: ^Node = nil) -> ^Node {
	result := new(Node, c.allocator)
	result.kind = .Synthetic_Expression
	result.pos = parent.pos
	result.end = parent.end
	result.parent = parent
	result.flags = parent.flags & {.JavaScript_File}
	result.data = ast.Synthetic{type = type, is_spread = is_spread, tuple_name_source = tuple_name_source}
	return result
}

get_effective_call_arguments :: proc(c: ^Checker, node: ^Node) -> []^Node {
	if node.kind == .Jsx_Opening_Fragment {
		r := make([]^Node, 1, c.allocator)
		r[0] = create_synthetic_expression(c, node, c.empty_fresh_jsx_object_type)
		return r
	}
	if node.kind == .Tagged_Template_Expression {
		template := node.data.(ast.Tagged_Template).template
		args := make([dynamic]^Node, c.allocator)
		append(&args, create_synthetic_expression(c, template, get_global_template_strings_array_type(c)))
		if template.kind == .Template_Expression {
			for span in ast.nodes(template.data.(ast.Template).spans) { append(&args, span.data.(ast.Pair).first) }
		}
		return args[:]
	}
	if node.kind == .Decorator { return get_effective_decorator_arguments(c, node) }
	if node.kind == .Binary_Expression {
		r := make([]^Node, 1, c.allocator)
		r[0] = node.data.(ast.Binary).left
		return r
	}
	if ast.is_jsx_opening_like_element(node) {
		attributes := node.data.(ast.Jsx_Opening).attributes
		if len(ast.nodes(attributes.data.(ast.List_Node).list)) > 0 || node.kind == .Jsx_Opening_Element && len(jsx_children_of(node.parent)) > 0 {
			r := make([]^Node, 1, c.allocator)
			r[0] = attributes
			return r
		}
		return nil
	}
	args := ast.nodes(node.data.(ast.Call).arguments)
	spread_index := get_spread_argument_index(args)
	if spread_index >= 0 {
		effective_args := make([dynamic]^Node, c.allocator)
		append(&effective_args, ..args[:spread_index])
		for i in spread_index ..< len(args) {
			arg := args[i]
			spread_type: ^Type
			if arg.kind == .Spread_Element {
				spread_type = c.flow_loop_count > 0 ? check_expression(c, ast.expression_of(arg)) : check_expression_cached(c, ast.expression_of(arg))
			}
			if spread_type != nil && is_tuple_type(spread_type) {
				tuple := iface(type_target(spread_type)).tuple
				for t, j in get_element_types(c, spread_type) {
					flags := tuple.element_flags[j]
					name_source: ^Node
					if j < len(tuple.labeled_element_declarations) { name_source = tuple.labeled_element_declarations[j] }
					append(&effective_args, create_synthetic_expression(c, arg, flags & EF_Rest != 0 ? create_array_type(c, t) : t, flags & EF_Variable != 0, name_source))
				}
			} else {
				append(&effective_args, arg)
			}
		}
		return effective_args[:]
	}
	return args
}

get_effective_decorator_arguments :: proc(c: ^Checker, node: ^Node) -> []^Node {
	expr := ast.expression_of(node)
	signature := get_decorator_call_signature(c, node)
	if signature == nil { return nil }
	args := make([]^Node, len(signature.parameters), c.allocator)
	for param, i in signature.parameters { args[i] = create_synthetic_expression(c, expr, get_type_of_symbol(c, param)) }
	return args
}

get_decorator_argument_count :: proc(c: ^Checker, node: ^Node, signature: ^Signature) -> int {
	if c.legacy_decorators { return get_legacy_decorator_argument_count(node, signature) }
	return min(max(get_parameter_count(c, signature), 1), 2)
}

get_legacy_decorator_argument_count :: proc(node: ^Node, signature: ^Signature) -> int {
	#partial switch node.parent.kind {
	case .Class_Declaration, .Class_Expression: return 1
	case .Property_Declaration: return ast.has_syntactic_modifier(node.parent, .Accessor) ? 3 : 2
	case .Method_Declaration, .Get_Accessor, .Set_Accessor: return len(signature.parameters) <= 2 ? 2 : 3
	case .Parameter: return 3
	}
	return 1
}

get_diagnostic_span_for_call_node :: proc(node: ^Node) -> (sf: ^ast.Source_File, start, length: int) {
	sf = ast.get_source_file_of_node(node)
	e := ast.expression_of(node)
	target := e.kind == .Property_Access_Expression ? e.data.(ast.Access).name : e
	span := utils.get_error_span_for_node(sf, target)
	return sf, span.start, span.length
}

get_diagnostic_for_call_node :: proc(c: ^Checker, node: ^Node, message: Message, args: ..string) -> ^Diagnostic {
	if node.kind == .Call_Expression {
		sf, start, length := get_diagnostic_span_for_call_node(node)
		return create_file_diagnostic(c, sf, start, length, message, ..args)
	}
	return create_diagnostic_for_node(c, node, message, ..args)
}

get_diagnostic_for_call_node_chain :: proc(c: ^Checker, node: ^Node, chain: ^Message_Chain) -> ^Diagnostic {
	if node.kind == .Call_Expression {
		sf, start, length := get_diagnostic_span_for_call_node(node)
		return create_file_diagnostic_from_message_chain(c, sf, start, length, chain)
	}
	return create_diagnostic_for_node_from_message_chain(c, ast.get_source_file_of_node(node), node, chain)
}

get_error_node_for_call_node :: proc(call_like: ^Node) -> ^Node {
	if is_call_or_new_expression(call_like) {
		e := ast.expression_of(call_like)
		return e.kind == .Property_Access_Expression ? e.data.(ast.Access).name : e
	}
	if call_like.kind == .Tagged_Template_Expression {
		tag := call_like.data.(ast.Tagged_Template).tag
		return tag.kind == .Property_Access_Expression ? tag.data.(ast.Access).name : tag
	}
	if ast.is_jsx_opening_like_element(call_like) { return call_like.data.(ast.Jsx_Opening).tag_name }
	return call_like
}

is_promise_resolve_arity_error :: proc(c: ^Checker, node: ^Node) -> bool {
	if node.kind != .Call_Expression || ast.expression_of(node).kind != .Identifier { return false }
	callee := ast.expression_of(node)
	symbol := resolve_name(c, callee, escaped_text_of(callee), ast.SYMBOL_VALUE, nil, false)
	decl := symbol != nil ? symbol.value_declaration : nil
	if decl == nil || decl.kind != .Parameter || !is_function_expression_or_arrow_function(decl.parent) || decl.parent.parent.kind != .New_Expression || ast.expression_of(decl.parent.parent).kind != .Identifier {
		return false
	}
	global_promise_symbol := get_global_promise_constructor_symbol(c, false)
	if global_promise_symbol == nil { return false }
	constructor_symbol := get_symbol_at_location(c, ast.expression_of(decl.parent.parent), true)
	return constructor_symbol == global_promise_symbol
}

node_array_span :: proc(sf: ^ast.Source_File, pos, end: int) -> (start, length: int) {
	start = scanner.skip_trivia(sf.text, pos)
	return start, end - start
}

get_argument_arity_error :: proc(c: ^Checker, node: ^Node, signatures: []^Signature, args: []^Node, head_message: Maybe(Message) = nil) -> ^Diagnostic {
	spread_index := get_spread_argument_index(args)
	if spread_index > -1 {
		return create_diagnostic_for_node(c, args[spread_index], diag.A_spread_argument_must_either_have_a_tuple_type_or_be_passed_to_a_rest_parameter)
	}
	min_c := max(int)
	max_c := min(int)
	max_below := min(int)
	min_above := max(int)
	closest_signature: ^Signature
	for sig in signatures {
		min_parameter := get_min_argument_count(c, sig)
		max_parameter := get_parameter_count(c, sig)
		if min_parameter < min_c {
			min_c = min_parameter
			closest_signature = sig
		}
		max_c = max(max_c, max_parameter)
		if min_parameter < len(args) && min_parameter > max_below { max_below = min_parameter }
		if len(args) < max_parameter && max_parameter < min_above { min_above = max_parameter }
	}
	has_rest_parameter := false
	for s in signatures { if has_effective_rest_parameter(c, s) { has_rest_parameter = true; break } }
	parameter_range := has_rest_parameter ? itoa(min_c) : min_c < max_c ? fmt.aprintf("%d-%d", min_c, max_c, allocator = c.allocator) : itoa(min_c)
	is_void_promise_error := !has_rest_parameter && parameter_range == "1" && len(args) == 0 && is_promise_resolve_arity_error(c, node)
	if is_void_promise_error && ast.is_in_js_file(node) {
		return get_diagnostic_for_call_node(c, node, diag.Expected_1_argument_but_got_0_new_Promise_needs_a_JSDoc_hint_to_produce_a_resolve_that_can_be_called_without_arguments)
	}
	message: Message
	if node.kind == .Decorator {
		message = has_rest_parameter ? diag.The_runtime_will_invoke_the_decorator_with_1_arguments_but_the_decorator_expects_at_least_0 : diag.The_runtime_will_invoke_the_decorator_with_1_arguments_but_the_decorator_expects_0
	} else if has_rest_parameter {
		message = diag.Expected_at_least_0_arguments_but_got_1
	} else if is_void_promise_error {
		message = diag.Expected_0_arguments_but_got_1_Did_you_forget_to_include_void_in_your_type_argument_to_Promise
	} else {
		message = diag.Expected_0_arguments_but_got_1
	}
	if min_c < len(args) && len(args) < max_c {
		if hm, ok := head_message.?; ok {
			chain := chain_diagnostic_messages(c, nil, diag.No_overload_expects_0_arguments_but_overloads_do_exist_that_expect_either_1_or_2_arguments, itoa(len(args)), itoa(max_below), itoa(min_above))
			chain = chain_diagnostic_messages(c, chain, hm)
			return get_diagnostic_for_call_node_chain(c, node, chain)
		}
		return get_diagnostic_for_call_node(c, node, diag.No_overload_expects_0_arguments_but_overloads_do_exist_that_expect_either_1_or_2_arguments, itoa(len(args)), itoa(max_below), itoa(min_above))
	} else if len(args) < min_c {
		d: ^Diagnostic
		if hm, ok := head_message.?; ok {
			chain := chain_diagnostic_messages(c, nil, message, parameter_range, itoa(len(args)))
			chain = chain_diagnostic_messages(c, chain, hm)
			d = get_diagnostic_for_call_node_chain(c, node, chain)
		} else {
			d = get_diagnostic_for_call_node(c, node, message, parameter_range, itoa(len(args)))
		}
		if closest_signature != nil && closest_signature.declaration != nil {
			params := ast.nodes(ast.parameters_of(closest_signature.declaration))
			pi := closest_signature.this_parameter != nil ? len(args) + 1 : len(args)
			if pi < len(params) {
				parameter := params[pi]
				pd: ast.Variable_Like
				if parameter.kind == .JSDoc_Parameter_Tag {
					pd.name = ast.jsdoc_tag(parameter).name
				} else {
					pd = parameter.data.(ast.Variable_Like)
				}
				parameter_error: ^Diagnostic
				if ast.is_binding_pattern(pd.name) {
					parameter_error = create_diagnostic_for_node(c, parameter, diag.An_argument_matching_this_binding_pattern_was_not_provided)
				} else if pd.dot_dot_dot_token != nil {
					parameter_error = create_diagnostic_for_node(c, parameter, diag.Arguments_for_the_rest_parameter_0_were_not_provided, ast.identifier_text(get_first_identifier(pd.name)))
				} else {
					parameter_error = create_diagnostic_for_node(c, parameter, diag.An_argument_for_0_was_not_provided, pd.name == nil ? itoa(len(args)) : ast.identifier_text(get_first_identifier(pd.name)))
				}
				return add_related_info(d, parameter_error)
			}
		}
		return d
	}
	sf := ast.get_source_file_of_node(node)
	error_args := args[max_c:]
	pos := error_args[0].pos
	end := error_args[len(error_args) - 1].end
	if end == pos { end += 1 }
	start, length := node_array_span(sf, pos, end)
	if hm, ok := head_message.?; ok {
		chain := chain_diagnostic_messages(c, nil, message, parameter_range, itoa(len(args)))
		chain = chain_diagnostic_messages(c, chain, hm)
		return create_file_diagnostic_from_message_chain(c, sf, start, length, chain)
	}
	return create_file_diagnostic(c, sf, start, length, message, parameter_range, itoa(len(args)))
}

get_type_argument_arity_error :: proc(c: ^Checker, node: ^Node, signatures: []^Signature, type_arguments: ^ast.Node_List, head_message: Maybe(Message) = nil) -> ^Diagnostic {
	sf := ast.get_source_file_of_node(node)
	arg_count := len(type_arguments.nodes)
	start, length := node_array_span(sf, type_arguments.pos, type_arguments.end)
	report :: proc(c: ^Checker, sf: ^ast.Source_File, start, length: int, head_message: Maybe(Message), message: Message, args: ..string) -> ^Diagnostic {
		if hm, ok := head_message.?; ok {
			chain := chain_diagnostic_messages(c, nil, message, ..args)
			chain = chain_diagnostic_messages(c, chain, hm)
			return create_file_diagnostic_from_message_chain(c, sf, start, length, chain)
		}
		return create_file_diagnostic(c, sf, start, length, message, ..args)
	}
	if len(signatures) == 1 {
		sig := signatures[0]
		min_c := get_min_type_argument_count(c, sig.type_parameters)
		max_c := len(sig.type_parameters)
		r := min_c < max_c ? fmt.aprintf("%d-%d", min_c, max_c, allocator = c.allocator) : itoa(min_c)
		return report(c, sf, start, length, head_message, diag.Expected_0_type_arguments_but_got_1, r, itoa(arg_count))
	}
	below_arg_count := min(int)
	above_arg_count := max(int)
	for sig in signatures {
		min_c := get_min_type_argument_count(c, sig.type_parameters)
		max_c := len(sig.type_parameters)
		if min_c > arg_count {
			above_arg_count = min(above_arg_count, min_c)
		} else if max_c < arg_count {
			below_arg_count = max(below_arg_count, max_c)
		}
	}
	if below_arg_count != min(int) && above_arg_count != max(int) {
		return report(c, sf, start, length, head_message, diag.No_overload_expects_0_type_arguments_but_overloads_do_exist_that_expect_either_1_or_2_type_arguments, itoa(arg_count), itoa(below_arg_count), itoa(above_arg_count))
	}
	return report(c, sf, start, length, head_message, diag.Expected_0_type_arguments_but_got_1, itoa(below_arg_count == min(int) ? above_arg_count : below_arg_count), itoa(arg_count))
}

// ---------------------------------------------------------------------------
// resolveCall and overload selection

Resolve_Call_State :: struct {
	node:                            ^Node,
	args:                            []^Node,
	type_arguments:                  ^ast.Node_List,
	arg_check_mode:                  Check_Mode,
	candidates_for_argument_error:   [dynamic]^Signature,
	candidate_for_argument_arity_error: ^Signature,
	candidate_for_type_argument_error:  ^Signature,
}

choose_overload :: proc(c: ^Checker, st: ^Resolve_Call_State, candidates: []^Signature, relation: ^Relation, is_single_non_generic_candidate: bool, signature_help_trailing_comma := false) -> ^Signature {
	node := st.node
	args := st.args
	st.candidates_for_argument_error = nil
	st.candidate_for_argument_arity_error = nil
	st.candidate_for_type_argument_error = nil
	has_type_arguments := len(ast.nodes(st.type_arguments)) > 0

	if is_single_non_generic_candidate {
		candidate := candidates[0]
		if has_type_arguments || !has_correct_arity(c, node, args, candidate, signature_help_trailing_comma) { return nil }
		if _, failed := get_signature_applicability_error(c, node, args, candidate, relation, CM_Normal, false, nil); failed {
			st.candidates_for_argument_error = make([dynamic]^Signature, c.allocator)
			append(&st.candidates_for_argument_error, candidate)
			return nil
		}
		return candidate
	}
	for candidate_index in 0 ..< len(candidates) {
		candidate := candidates[candidate_index]
		if !has_correct_type_argument_arity(c, candidate, st.type_arguments) || !has_correct_arity(c, node, args, candidate, signature_help_trailing_comma) {
			continue
		}
		check_candidate: ^Signature
		inference_context: ^Inference_Context
		if candidate.type_parameters != nil {
			type_argument_types: []^Type
			if has_type_arguments {
				ok: bool
				type_argument_types, ok = check_type_arguments(c, candidate, st.type_arguments.nodes, false)
				if !ok {
					st.candidate_for_type_argument_error = candidate
					continue
				}
			} else {
				inference_context = create_inference_context(c, candidate.type_parameters, candidate, ast.is_in_js_file(node) ? IF_Any_Default : IF_None)
				type_argument_types = infer_type_arguments(c, node, candidate, args, st.arg_check_mode | CM_Skip_Generic_Functions, inference_context)
				if inference_context.flags & IF_Skipped_Generic_Function != IF_None { st.arg_check_mode |= CM_Skip_Generic_Functions }
			}
			check_candidate = get_signature_instantiation(c, candidate, type_argument_types, candidate.declaration != nil && ast.is_in_js_file(candidate.declaration), inference_context != nil ? inference_context.inferred_type_parameters : nil)
			if get_non_array_rest_type(c, candidate) != nil && !has_correct_arity(c, node, args, check_candidate, signature_help_trailing_comma) {
				st.candidate_for_argument_arity_error = check_candidate
				continue
			}
		} else {
			check_candidate = candidate
		}
		if _, failed := get_signature_applicability_error(c, node, args, check_candidate, relation, st.arg_check_mode, false, nil); failed {
			if st.candidates_for_argument_error == nil { st.candidates_for_argument_error = make([dynamic]^Signature, c.allocator) }
			append(&st.candidates_for_argument_error, check_candidate)
			continue
		}
		if st.arg_check_mode != CM_Normal {
			st.arg_check_mode = CM_Normal
			if inference_context != nil {
				type_argument_types := infer_type_arguments(c, node, candidate, args, st.arg_check_mode, inference_context)
				check_candidate = get_signature_instantiation(c, candidate, type_argument_types, candidate.declaration != nil && ast.is_in_js_file(candidate.declaration), inference_context.inferred_type_parameters)
				if get_non_array_rest_type(c, candidate) != nil && !has_correct_arity(c, node, args, check_candidate, signature_help_trailing_comma) {
					st.candidate_for_argument_arity_error = check_candidate
					continue
				}
			}
			if _, failed := get_signature_applicability_error(c, node, args, check_candidate, relation, st.arg_check_mode, false, nil); failed {
				if st.candidates_for_argument_error == nil { st.candidates_for_argument_error = make([dynamic]^Signature, c.allocator) }
				append(&st.candidates_for_argument_error, check_candidate)
				continue
			}
		}
		candidates[candidate_index] = check_candidate
		return check_candidate
	}
	return nil
}

add_implementation_success_elaboration :: proc(c: ^Checker, st: ^Resolve_Call_State, failed: ^Signature, diagnostic: ^Diagnostic) {
	saved := st^
	if failed.declaration != nil && failed.declaration.symbol != nil {
		decls := failed.declaration.symbol.declarations[:]
		if len(decls) > 1 {
			for d in decls {
				if ast.is_function_like_declaration(d) && ast.body_of(d) != nil && !ast.node_is_missing(ast.body_of(d)) {
					candidate := get_signature_from_declaration(c, d)
					cands := make([]^Signature, 1, c.allocator)
					cands[0] = candidate
					if choose_overload(c, st, cands, &c.assignable_relation, candidate.type_parameters == nil) != nil {
						add_related_info(diagnostic, create_diagnostic_for_node(c, d, diag.The_call_would_have_succeeded_against_this_implementation_but_implementation_signatures_of_overloads_are_not_externally_visible))
					}
					break
				}
			}
		}
	}
	st.candidates_for_argument_error = saved.candidates_for_argument_error
	st.candidate_for_argument_arity_error = saved.candidate_for_argument_arity_error
	st.candidate_for_type_argument_error = saved.candidate_for_type_argument_error
}

Chain_Head_Ctx :: struct { chain: ^Message_Chain }

Overload_Chain_Ctx :: struct { index, count: int, sig: ^Signature }

create_diagnostic_message_chain_from_diagnostic :: proc(c: ^Checker, d: ^Diagnostic) -> ^Message_Chain {
	if d.chain != nil { return d.chain }
	ch := new(Message_Chain, c.allocator)
	ch.text = diag.format_message(d.message.text, d.args[:], c.allocator)
	ch.code = d.message.code
	ch.category = d.message.category
	return ch
}

resolve_call :: proc(c: ^Checker, node: ^Node, signatures: []^Signature, candidates_out_array: ^[dynamic]^Signature, check_mode: Check_Mode, call_chain_flags: Signature_Flags, head_message_in: Maybe(Message) = nil) -> ^Signature {
	head_message := head_message_in
	is_tagged_template := node.kind == .Tagged_Template_Expression
	is_decorator := node.kind == .Decorator
	is_jsx_opening_or_self_closing_element := ast.is_jsx_opening_like_element(node)
	is_jsx_open_fragment := node.kind == .Jsx_Opening_Fragment
	is_instanceof := node.kind == .Binary_Expression
	report_errors := !c.is_inference_partially_blocked && candidates_out_array == nil

	st := Resolve_Call_State{node = node}
	if !is_decorator && !is_instanceof && !is_super_call(node) && !is_jsx_open_fragment {
		st.type_arguments = call_type_arguments(node)
		if is_tagged_template || is_jsx_opening_or_self_closing_element || ast.expression_of(node).kind != .Super_Keyword {
			for t in ast.nodes(st.type_arguments) { check_source_element(c, t) }
		}
	}
	local_candidates: [dynamic]^Signature
	candidates_ptr := candidates_out_array
	if candidates_ptr == nil {
		local_candidates = make([dynamic]^Signature, c.allocator)
		candidates_ptr = &local_candidates
	}
	reorder_candidates(c, signatures, candidates_ptr, call_chain_flags)
	candidates := candidates_ptr[:]
	if !is_jsx_open_fragment && len(candidates) == 0 {
		if report_errors {
			diagnostic_collection_add(&c.diagnostics, get_diagnostic_for_call_node(c, node, diag.Call_target_does_not_contain_any_signatures))
		}
		return resolve_error_call(c, node)
	}
	args := get_effective_call_arguments(c, node)
	st.args = args
	is_single_non_generic_candidate := len(candidates) == 1 && candidates[0].type_parameters == nil
	if !is_decorator && !is_single_non_generic_candidate {
		for a in args { if is_context_sensitive(c, a) { st.arg_check_mode = CM_Skip_Context_Sensitive; break } }
	}
	signature_help_trailing_comma := check_mode & CM_Is_For_Signature_Help != 0 && node.kind == .Call_Expression && node.data.(ast.Call).arguments != nil && node.data.(ast.Call).arguments.has_trailing_comma

	result: ^Signature
	if len(candidates) > 1 {
		result = choose_overload(c, &st, candidates, &c.subtype_relation, is_single_non_generic_candidate, signature_help_trailing_comma)
	}
	if result == nil {
		result = choose_overload(c, &st, candidates, &c.assignable_relation, is_single_non_generic_candidate, signature_help_trailing_comma)
	}
	links := get_node_links(c, node)
	if links.resolved_signature != c.resolving_signature && candidates_out_array == nil {
		if links.resolved_signature != nil { return links.resolved_signature }
	}
	if result != nil { return result }
	result = get_candidate_for_overload_failure(c, node, candidates, args, candidates_out_array != nil, check_mode)
	links.resolved_signature = result

	if report_errors {
		if head_message == nil && is_instanceof {
			head_message = diag.The_left_hand_side_of_an_instanceof_expression_must_be_assignable_to_the_first_argument_of_the_right_hand_side_s_Symbol_hasInstance_method
		}
		cfae := st.candidates_for_argument_error
		if cfae != nil {
			if len(cfae) == 1 || len(cfae) > 3 {
				last := cfae[len(cfae) - 1]
				chain: ^Message_Chain
				if len(cfae) > 3 {
					chain = chain_diagnostic_messages(c, chain, diag.The_last_overload_gave_the_following_error)
					chain = chain_diagnostic_messages(c, chain, diag.No_overload_matches_this_call)
				}
				if hm, ok := head_message.?; ok { chain = chain_diagnostic_messages(c, chain, hm) }
				thunk: ^Message_Chain_Thunk
				if chain != nil {
					hc := new(Chain_Head_Ctx, c.allocator)
					hc.chain = chain
					thunk = new(Message_Chain_Thunk, c.allocator)
					thunk.data = hc
					thunk.func = proc(c: ^Checker, data: rawptr) -> ^Message_Chain { return (cast(^Chain_Head_Ctx)data).chain }
				}
				diags, _ := get_signature_applicability_error(c, node, args, last, &c.assignable_relation, CM_Normal, true, thunk)
				for d in diags {
					if last.declaration != nil && len(cfae) > 3 {
						add_related_info(d, create_diagnostic_for_node(c, last.declaration, diag.The_last_overload_is_declared_here))
					}
					add_implementation_success_elaboration(c, &st, last, d)
					diagnostic_collection_add(&c.diagnostics, d)
				}
			} else {
				all_diagnostics := make([dynamic][]^Diagnostic, c.allocator)
				max_n := 0
				min_n := max(int)
				min_index := 0
				for cand, i in cfae {
					oc := new(Overload_Chain_Ctx, c.allocator)
					oc^ = {i, len(candidates), cand}
					thunk := new(Message_Chain_Thunk, c.allocator)
					thunk.data = oc
					thunk.func = proc(c: ^Checker, data: rawptr) -> ^Message_Chain {
						x := cast(^Overload_Chain_Ctx)data
						return chain_diagnostic_messages(c, nil, diag.Overload_0_of_1_2_gave_the_following_error, itoa(x.index + 1), itoa(x.count), signature_to_string(c, x.sig))
					}
					diags, _ := get_signature_applicability_error(c, node, args, cand, &c.assignable_relation, CM_Normal, true, thunk)
					if len(diags) <= min_n {
						min_n = len(diags)
						min_index = i
					}
					max_n = max(max_n, len(diags))
					append(&all_diagnostics, diags)
				}
				diags: []^Diagnostic
				if max_n > 1 {
					diags = all_diagnostics[min_index]
				} else {
					flat := make([dynamic]^Diagnostic, c.allocator)
					for ds in all_diagnostics { append(&flat, ..ds) }
					diags = flat[:]
				}
				if len(diags) > 0 {
					details := make([]^Message_Chain, len(diags), c.allocator)
					for d, i in diags { details[i] = create_diagnostic_message_chain_from_diagnostic(c, d) }
					chain := chain_diagnostic_messages_multiple(c, details, diag.No_overload_matches_this_call)
					if hm, ok := head_message.?; ok { chain = chain_diagnostic_messages(c, chain, hm) }
					d0 := diags[0]
					same := true
					for d in diags { if d.start != d0.start || d.length != d0.length || d.file != d0.file { same = false; break } }
					dg: ^Diagnostic
					if same {
						dg = new(Diagnostic, c.allocator)
						dg.file = d0.file
						dg.has_file = d0.has_file
						dg.start = d0.start
						dg.length = d0.length
						dg.chain = chain
						dg.message = diag.No_overload_matches_this_call
					} else {
						dg = create_diagnostic_for_node_from_message_chain(c, ast.get_source_file_of_node(node), get_error_node_for_call_node(node), chain)
					}
					for d in diags {
						for r in d.related {
							if dg.related == nil { dg.related = make([dynamic]Diagnostic) }
							append(&dg.related, r)
						}
					}
					add_implementation_success_elaboration(c, &st, cfae[0], dg)
					diagnostic_collection_add(&c.diagnostics, dg)
				}
			}
		} else if st.candidate_for_argument_arity_error != nil {
			sigs := make([]^Signature, 1, c.allocator)
			sigs[0] = st.candidate_for_argument_arity_error
			diagnostic_collection_add(&c.diagnostics, get_argument_arity_error(c, node, sigs, args, head_message))
		} else if st.candidate_for_type_argument_error != nil {
			check_type_arguments(c, st.candidate_for_type_argument_error, st.type_arguments.nodes, true, head_message)
		} else if !is_jsx_open_fragment {
			with_arity := make([dynamic]^Signature, c.allocator)
			for s in signatures { if has_correct_type_argument_arity(c, s, st.type_arguments) { append(&with_arity, s) } }
			if len(with_arity) == 0 {
				diagnostic_collection_add(&c.diagnostics, get_type_argument_arity_error(c, node, signatures, st.type_arguments, head_message))
			} else {
				diagnostic_collection_add(&c.diagnostics, get_argument_arity_error(c, node, with_arity[:], args, head_message))
			}
		}
	}
	return result
}

get_candidate_for_overload_failure :: proc(c: ^Checker, node: ^Node, candidates: []^Signature, args: []^Node, has_candidates_out_array: bool, check_mode: Check_Mode) -> ^Signature {
	check_node_deferred(c, node)
	any_type_params := false
	for s in candidates { if s.type_parameters != nil { any_type_params = true; break } }
	if has_candidates_out_array || len(candidates) == 1 || any_type_params {
		return pick_longest_candidate_signature(c, node, candidates, args, check_mode)
	}
	return create_union_of_signatures_for_overload_failure(c, candidates)
}

create_union_of_signatures_for_overload_failure :: proc(c: ^Checker, candidates: []^Signature) -> ^Signature {
	this_parameters := make([dynamic]^Symbol, c.allocator)
	for s in candidates { if s.this_parameter != nil { append(&this_parameters, s.this_parameter) } }
	this_parameter: ^Symbol
	if len(this_parameters) > 0 {
		types := make([]^Type, len(this_parameters), c.allocator)
		for p, i in this_parameters { types[i] = get_type_of_parameter(c, p) }
		this_parameter = create_combined_symbol_from_types(c, this_parameters[:], types)
	}
	min_argument_count := max(int)
	max_non_rest_param := 0
	for s in candidates {
		n := get_num_non_rest_parameters(s)
		min_argument_count = min(min_argument_count, n)
		max_non_rest_param = max(max_non_rest_param, n)
	}
	parameters := make([dynamic]^Symbol, c.allocator)
	for i in 0 ..< max_non_rest_param {
		symbols := make([dynamic]^Symbol, c.allocator)
		types := make([dynamic]^Type, c.allocator)
		for s in candidates {
			if signature_has_rest_parameter(s) {
				append(&symbols, i < len(s.parameters) - 1 ? s.parameters[i] : s.parameters[len(s.parameters) - 1])
			} else if i < len(s.parameters) {
				append(&symbols, s.parameters[i])
			}
			if t := try_get_type_at_position(c, s, i); t != nil { append(&types, t) }
		}
		append(&parameters, create_combined_symbol_from_types(c, symbols[:], types[:]))
	}
	rest_parameter_symbols := make([dynamic]^Symbol, c.allocator)
	for s in candidates { if signature_has_rest_parameter(s) { append(&rest_parameter_symbols, s.parameters[len(s.parameters) - 1]) } }
	flags := SIGF_Is_Signature_Candidate_For_Overload_Failure
	if len(rest_parameter_symbols) != 0 {
		rest_types := make([dynamic]^Type, c.allocator)
		for s in candidates { if t := try_get_rest_type_of_signature(c, s); t != nil { append(&rest_types, t) } }
		type := create_array_type(c, get_union_type(c, rest_types[:], .Subtype))
		append(&parameters, create_combined_symbol_for_overload_failure(c, rest_parameter_symbols[:], type))
		flags |= SIGF_Has_Rest_Parameter
	}
	for s in candidates { if signature_has_literal_types(s) { flags |= SIGF_Has_Literal_Types; break } }
	return_types := make([]^Type, len(candidates), c.allocator)
	for s, i in candidates { return_types[i] = get_return_type_of_signature(c, s) }
	return create_signature(c, candidates[0].declaration, nil, this_parameter, parameters[:], get_intersection_type(c, return_types), nil, min_argument_count, flags)
}

get_num_non_rest_parameters :: proc(signature: ^Signature) -> int {
	n := len(signature.parameters)
	return signature_has_rest_parameter(signature) ? n - 1 : n
}

create_combined_symbol_from_types :: proc(c: ^Checker, sources: []^Symbol, types: []^Type) -> ^Symbol {
	return create_combined_symbol_for_overload_failure(c, sources, get_union_type(c, types, .Subtype))
}

create_combined_symbol_for_overload_failure :: proc(c: ^Checker, sources: []^Symbol, type: ^Type) -> ^Symbol {
	return create_symbol_with_type(c, sources[0], type)
}

pick_longest_candidate_signature :: proc(c: ^Checker, node: ^Node, candidates: []^Signature, args: []^Node, check_mode: Check_Mode) -> ^Signature {
	best_index := get_longest_candidate_index(c, candidates, c.apparent_argument_count.? or_else len(args))
	candidate := candidates[best_index]
	type_parameters := candidate.type_parameters
	if type_parameters == nil { return candidate }
	type_argument_nodes: []^Node
	if call_like_expression_may_have_type_arguments(node) { type_argument_nodes = ast.nodes(call_type_arguments(node)) }
	instantiated: ^Signature
	if type_argument_nodes != nil {
		instantiated = create_signature_instantiation(c, candidate, get_type_arguments_from_nodes(c, type_argument_nodes, type_parameters, ast.is_in_js_file(node)))
	} else {
		instantiated = infer_signature_instantiation_for_overload_failure(c, node, type_parameters, candidate, args, check_mode)
	}
	candidates[best_index] = instantiated
	return instantiated
}

get_type_arguments_from_nodes :: proc(c: ^Checker, type_argument_nodes: []^Node, type_parameters: []^Type, is_js: bool) -> []^Type {
	type_arguments := make([]^Type, len(type_parameters), c.allocator)
	for i in 0 ..< len(type_parameters) {
		if i < len(type_argument_nodes) {
			type_arguments[i] = get_type_of_node(c, type_argument_nodes[i])
		} else {
			t := get_default_from_type_parameter(c, type_parameters[i])
			if t == nil { t = get_constraint_of_type_parameter(c, type_parameters[i]) }
			if t == nil { t = get_default_type_argument_type(c, is_js) }
			type_arguments[i] = t
		}
	}
	return type_arguments
}

infer_signature_instantiation_for_overload_failure :: proc(c: ^Checker, node: ^Node, type_parameters: []^Type, candidate: ^Signature, args: []^Node, check_mode: Check_Mode) -> ^Signature {
	ctx := create_inference_context(c, type_parameters, candidate, ast.is_in_js_file(node) ? IF_Any_Default : IF_None)
	type_argument_types := infer_type_arguments(c, node, candidate, args, check_mode | CM_Skip_Context_Sensitive | CM_Skip_Generic_Functions, ctx)
	return create_signature_instantiation(c, candidate, type_argument_types)
}

get_longest_candidate_index :: proc(c: ^Checker, candidates: []^Signature, args_count: int) -> int {
	max_params_index := -1
	max_params := -1
	for candidate, i in candidates {
		param_count := get_parameter_count(c, candidate)
		if has_effective_rest_parameter(c, candidate) || param_count >= args_count { return i }
		if param_count > max_params {
			max_params = param_count
			max_params_index = i
		}
	}
	return max_params_index
}

// ---------------------------------------------------------------------------
// Call, new, tagged template, decorator and instanceof resolution

resolve_call_expression :: proc(c: ^Checker, node: ^Node, candidates_out_array: ^[dynamic]^Signature, check_mode: Check_Mode) -> ^Signature {
	call := node.data.(ast.Call)
	if call.expression.kind == .Super_Keyword {
		super_type := check_super_expression(c, call.expression)
		if is_type_any(super_type) {
			for arg in ast.nodes(call.arguments) { check_expression(c, arg) }
			return c.any_signature
		}
		if !is_error_type(c, super_type) {
			base_type_node := get_effective_base_type_node(ast.get_containing_class(node))
			if base_type_node != nil {
				base_constructors := get_instantiated_constructors_for_type_arguments(c, super_type, ast.nodes(base_type_node.data.(ast.Type_Reference).type_arguments), base_type_node)
				return resolve_call(c, node, base_constructors, candidates_out_array, check_mode, SIGF_None)
			}
		}
		return resolve_untyped_call(c, node)
	}
	call_chain_flags := SIGF_None
	func_type := check_expression(c, call.expression)
	if is_call_chain(node) {
		non_optional_type := get_optional_expression_type(c, func_type, call.expression)
		if non_optional_type != func_type {
			call_chain_flags = ast.is_outermost_optional_chain(node) ? SIGF_Is_Outer_Call_Chain : SIGF_Is_Inner_Call_Chain
		}
		func_type = non_optional_type
	}
	func_type = check_non_null_type_with_reporter(c, func_type, call.expression, report_cannot_invoke_possibly_null_or_undefined_error)
	if func_type == c.silent_never_type { return c.silent_never_signature }
	apparent_type := get_apparent_type(c, func_type)
	if is_error_type(c, apparent_type) { return resolve_error_call(c, node) }
	call_signatures := get_signatures_of_type(c, apparent_type, .Call)
	num_construct_signatures := len(get_signatures_of_type(c, apparent_type, .Construct))
	if is_untyped_function_call(c, func_type, apparent_type, len(call_signatures), num_construct_signatures) {
		if !is_error_type(c, func_type) && call.type_arguments != nil {
			error(c, node, diag.Untyped_function_calls_may_not_accept_type_arguments)
		}
		return resolve_untyped_call(c, node)
	}
	if len(call_signatures) == 0 {
		if num_construct_signatures > 0 {
			error(c, node, diag.Value_of_type_0_is_not_callable_Did_you_mean_to_include_new, type_to_string(c, func_type))
		} else {
			related: ^Diagnostic
			if len(ast.nodes(call.arguments)) == 1 {
				text := ast.get_source_file_of_node(node).text
				p := scanner.skip_trivia(text, call.expression.end, true)
				if p > 0 && scanner.is_line_break(rune(text[p - 1])) {
					related = create_diagnostic_for_node(c, call.expression, diag.Are_you_missing_a_semicolon)
				}
			}
			invocation_error(c, call.expression, apparent_type, .Call, related)
		}
		return resolve_error_call(c, node)
	}
	if check_mode & CM_Skip_Generic_Functions != 0 && call.type_arguments == nil {
		for s in call_signatures {
			if is_generic_function_returning_function(c, s) {
				skipped_generic_function(c, node, check_mode)
				return c.resolving_signature
			}
		}
	}
	// If the function is explicitly marked with `@class`, then it must be constructed.
	for s in call_signatures {
		if s.declaration != nil && ast.is_in_js_file(s.declaration) && ast.get_first_jsdoc_tag(s.declaration, .JSDoc_Class_Tag) != nil {
			error(c, node, diag.Value_of_type_0_is_not_callable_Did_you_mean_to_include_new, type_to_string(c, func_type))
			return resolve_error_call(c, node)
		}
	}
	return resolve_call(c, node, call_signatures, candidates_out_array, check_mode, call_chain_flags)
}

skipped_generic_function :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) {
	if check_mode & CM_Inferential != 0 {
		ctx := get_inference_context(c, node)
		if ctx != nil { ctx.flags |= IF_Skipped_Generic_Function }
	}
}

is_generic_function_returning_function :: proc(c: ^Checker, signature: ^Signature) -> bool {
	return signature.type_parameters != nil && is_function_type(c, get_return_type_of_signature(c, signature))
}

is_untyped_function_call :: proc(c: ^Checker, func_type, apparent_func_type: ^Type, num_call_signatures, num_construct_signatures: int) -> bool {
	return is_type_any(func_type) || is_type_any(apparent_func_type) && func_type.flags & TF_Type_Parameter != 0 ||
		num_call_signatures == 0 && num_construct_signatures == 0 && apparent_func_type.flags & TF_Union == 0 && get_reduced_type(c, apparent_func_type).flags & TF_Never == 0 && is_type_assignable_to(c, func_type, c.global_function_type)
}

resolve_new_expression :: proc(c: ^Checker, node: ^Node, candidates_out_array: ^[dynamic]^Signature, check_mode: Check_Mode) -> ^Signature {
	call := node.data.(ast.Call)
	expression_type := check_non_null_expression(c, call.expression)
	if expression_type == c.silent_never_type { return c.silent_never_signature }
	expression_type = get_apparent_type(c, expression_type)
	if is_error_type(c, expression_type) { return resolve_error_call(c, node) }
	if is_type_any(expression_type) {
		if call.type_arguments != nil { error(c, node, diag.Untyped_function_calls_may_not_accept_type_arguments) }
		return resolve_untyped_call(c, node)
	}
	construct_signatures := get_signatures_of_type(c, expression_type, .Construct)
	if len(construct_signatures) > 0 {
		if !is_constructor_accessible(c, node, construct_signatures[0]) { return resolve_error_call(c, node) }
		if some_signature(construct_signatures, proc(s: ^Signature) -> bool { return s.flags & SIGF_Abstract != 0 }) {
			error(c, node, diag.Cannot_create_an_instance_of_an_abstract_class)
			return resolve_error_call(c, node)
		}
		value_decl := expression_type.symbol != nil ? get_class_like_declaration_of_symbol(expression_type.symbol) : nil
		if value_decl != nil && ast.has_syntactic_modifier(value_decl, .Abstract) {
			error(c, node, diag.Cannot_create_an_instance_of_an_abstract_class)
			return resolve_error_call(c, node)
		}
		return resolve_call(c, node, construct_signatures, candidates_out_array, check_mode, SIGF_None)
	}
	call_signatures := get_signatures_of_type(c, expression_type, .Call)
	if len(call_signatures) > 0 {
		signature := resolve_call(c, node, call_signatures, candidates_out_array, check_mode, SIGF_None)
		if !c.no_implicit_any {
			if signature.declaration != nil && !is_js_constructor(c, signature.declaration) && get_return_type_of_signature(c, signature) != c.void_type {
				error(c, node, diag.Only_a_void_function_can_be_called_with_the_new_keyword)
			}
			if get_this_type_of_signature(c, signature) == c.void_type {
				error(c, node, diag.A_function_that_is_called_with_the_new_keyword_cannot_have_a_this_type_that_is_void)
			}
		}
		return signature
	}
	invocation_error(c, call.expression, expression_type, .Construct)
	return resolve_error_call(c, node)
}

some_signature :: proc(signatures: []^Signature, f: proc(s: ^Signature) -> bool) -> bool {
	for s in signatures {
		if s.composite_kind == TF_Union {
			for cs in s.composite_signatures { if f(cs) { return true } }
		} else if f(s) {
			return true
		}
	}
	return false
}

type_has_protected_accessible_base :: proc(c: ^Checker, target: ^Symbol, type: ^Type) -> bool {
	base_types := get_base_types(c, type)
	if len(base_types) == 0 { return false }
	first_base := base_types[0]
	if first_base.flags & TF_Intersection != 0 {
		types := union_types(first_base)
		mixin_flags := find_mixins(c, types)
		for member, i in types {
			if !mixin_flags[i] {
				if get_object_flags(member) & (OF_Class | OF_Interface) != 0 {
					if member.symbol == target { return true }
					if type_has_protected_accessible_base(c, target, member) { return true }
				}
			}
		}
		return false
	}
	if first_base.symbol == target { return true }
	return type_has_protected_accessible_base(c, target, first_base)
}

is_constructor_accessible :: proc(c: ^Checker, node: ^Node, signature: ^Signature) -> bool {
	if signature == nil || signature.declaration == nil { return true }
	declaration := signature.declaration
	modifiers := ast.get_effective_modifier_flags(declaration) & ast.MODIFIER_NON_PUBLIC_ACCESSIBILITY
	if modifiers == {} || declaration.kind != .Constructor { return true }
	declaring_class_declaration := get_class_like_declaration_of_symbol(declaration.parent.symbol)
	declaring_class := get_declared_type_of_symbol(c, declaration.parent.symbol)
	if !is_node_within_class(node, declaring_class_declaration) {
		containing_class := ast.get_containing_class(node)
		if containing_class != nil && .Protected in modifiers {
			containing_type := get_type_of_node(c, containing_class)
			if type_has_protected_accessible_base(c, declaration.parent.symbol, containing_type) { return true }
		}
		if .Private in modifiers {
			error(c, node, diag.Constructor_of_class_0_is_private_and_only_accessible_within_the_class_declaration, type_to_string(c, declaring_class))
		}
		if .Protected in modifiers {
			error(c, node, diag.Constructor_of_class_0_is_protected_and_only_accessible_within_the_class_declaration, type_to_string(c, declaring_class))
		}
		return false
	}
	return true
}

invocation_error_details :: proc(c: ^Checker, error_target: ^Node, apparent_type: ^Type, kind: Signature_Kind) -> (message_chain: ^Message_Chain, related_message: Maybe(Message)) {
	error_info: ^Message_Chain
	is_call := kind == .Call
	awaited_type := get_awaited_type(c, apparent_type)
	maybe_missing_await := awaited_type != nil && len(get_signatures_of_type(c, awaited_type, kind)) > 0
	if apparent_type.flags & TF_Union != 0 {
		has_signatures := false
		for constituent in union_types(apparent_type) {
			signatures := get_signatures_of_type(c, constituent, kind)
			if len(signatures) != 0 {
				has_signatures = true
				if error_info != nil { break }
			} else {
				if error_info == nil {
					error_info = chain_diagnostic_messages(c, error_info, is_call ? diag.Type_0_has_no_call_signatures : diag.Type_0_has_no_construct_signatures, type_to_string(c, constituent))
					error_info = chain_diagnostic_messages(c, error_info, is_call ? diag.Not_all_constituents_of_type_0_are_callable : diag.Not_all_constituents_of_type_0_are_constructable, type_to_string(c, apparent_type))
				}
				if has_signatures { break }
			}
		}
		if !has_signatures {
			error_info = chain_diagnostic_messages(c, nil, is_call ? diag.No_constituent_of_type_0_is_callable : diag.No_constituent_of_type_0_is_constructable, type_to_string(c, apparent_type))
		}
		if error_info == nil {
			error_info = chain_diagnostic_messages(c, error_info, is_call ? diag.Each_member_of_the_union_type_0_has_signatures_but_none_of_those_signatures_are_compatible_with_each_other : diag.Each_member_of_the_union_type_0_has_construct_signatures_but_none_of_those_signatures_are_compatible_with_each_other, type_to_string(c, apparent_type))
		}
	} else {
		error_info = chain_diagnostic_messages(c, error_info, is_call ? diag.Type_0_has_no_call_signatures : diag.Type_0_has_no_construct_signatures, type_to_string(c, apparent_type))
	}
	head_message := is_call ? diag.This_expression_is_not_callable : diag.This_expression_is_not_constructable
	if error_target.parent.kind == .Call_Expression && len(ast.nodes(error_target.parent.data.(ast.Call).arguments)) == 0 {
		resolved_symbol := get_node_links(c, error_target).resolved_symbol
		if resolved_symbol != nil && .Get_Accessor in resolved_symbol.flags {
			head_message = diag.This_expression_is_not_callable_because_it_is_a_get_accessor_Did_you_mean_to_use_it_without
		}
	}
	message_chain = chain_diagnostic_messages(c, error_info, head_message)
	if maybe_missing_await { related_message = diag.Did_you_forget_to_use_await }
	return
}

invocation_error :: proc(c: ^Checker, error_target: ^Node, apparent_type: ^Type, kind: Signature_Kind, related_information: ^Diagnostic = nil) {
	message_chain, related_info := invocation_error_details(c, error_target, apparent_type, kind)
	diagnostic := create_diagnostic_for_node_from_message_chain(c, ast.get_source_file_of_node(error_target), error_target, message_chain)
	if ri, ok := related_info.?; ok {
		add_related_info(diagnostic, create_diagnostic_for_node(c, error_target, ri))
	}
	if error_target.parent.kind == .Call_Expression {
		_, start, length := get_diagnostic_span_for_call_node(error_target.parent)
		diagnostic.start = start
		diagnostic.length = length
	}
	diagnostic_collection_add(&c.diagnostics, diagnostic)
	if related_information != nil { add_related_info(diagnostic, related_information) }
}

resolve_tagged_template_expression :: proc(c: ^Checker, node: ^Node, candidates_out_array: ^[dynamic]^Signature, check_mode: Check_Mode) -> ^Signature {
	tag := node.data.(ast.Tagged_Template).tag
	tag_type := check_expression(c, tag)
	apparent_type := get_apparent_type(c, tag_type)
	if is_error_type(c, apparent_type) { return resolve_error_call(c, node) }
	call_signatures := get_signatures_of_type(c, apparent_type, .Call)
	num_construct_signatures := len(get_signatures_of_type(c, apparent_type, .Construct))
	if is_untyped_function_call(c, tag_type, apparent_type, len(call_signatures), num_construct_signatures) {
		return resolve_untyped_call(c, node)
	}
	if len(call_signatures) == 0 {
		if node.parent.kind == .Array_Literal_Expression {
			diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node(c, tag, diag.It_is_likely_that_you_are_missing_a_comma_to_separate_these_two_template_expressions_They_form_a_tagged_template_expression_which_cannot_be_invoked))
			return resolve_error_call(c, node)
		}
		invocation_error(c, tag, apparent_type, .Call)
		return resolve_error_call(c, node)
	}
	return resolve_call(c, node, call_signatures, candidates_out_array, check_mode, SIGF_None)
}

get_diagnostic_head_message_for_decorator_resolution :: proc(node: ^Node) -> Message {
	#partial switch node.parent.kind {
	case .Class_Declaration, .Class_Expression: return diag.Unable_to_resolve_signature_of_class_decorator_when_called_as_an_expression
	case .Parameter: return diag.Unable_to_resolve_signature_of_parameter_decorator_when_called_as_an_expression
	case .Property_Declaration: return diag.Unable_to_resolve_signature_of_property_decorator_when_called_as_an_expression
	}
	return diag.Unable_to_resolve_signature_of_method_decorator_when_called_as_an_expression
}

resolve_decorator :: proc(c: ^Checker, node: ^Node, candidates_out_array: ^[dynamic]^Signature, check_mode: Check_Mode) -> ^Signature {
	expr := ast.expression_of(node)
	func_type := check_expression(c, expr)
	apparent_type := get_apparent_type(c, func_type)
	if is_error_type(c, apparent_type) { return resolve_error_call(c, node) }
	call_signatures := get_signatures_of_type(c, apparent_type, .Call)
	num_construct_signatures := len(get_signatures_of_type(c, apparent_type, .Construct))
	if is_untyped_function_call(c, func_type, apparent_type, len(call_signatures), num_construct_signatures) {
		return resolve_untyped_call(c, node)
	}
	if is_potentially_uncalled_decorator(c, node, call_signatures) && expr.kind != .Parenthesized_Expression {
		node_str := text_of_node(expr)
		error(c, node, diag._0_accepts_too_few_arguments_to_be_used_as_a_decorator_here_Did_you_mean_to_call_it_first_and_write_0, node_str)
		return resolve_error_call(c, node)
	}
	head_message := get_diagnostic_head_message_for_decorator_resolution(node)
	if len(call_signatures) == 0 {
		message_chain, related := invocation_error_details(c, expr, apparent_type, .Call)
		message_chain = chain_diagnostic_messages(c, message_chain, head_message)
		d := create_diagnostic_for_node_from_message_chain(c, ast.get_source_file_of_node(expr), expr, message_chain)
		if rm, ok := related.?; ok { add_related_info(d, create_diagnostic_for_node(c, expr, rm)) }
		diagnostic_collection_add(&c.diagnostics, d)
		return resolve_error_call(c, node)
	}
	return resolve_call(c, node, call_signatures, candidates_out_array, check_mode, SIGF_None, head_message)
}

is_potentially_uncalled_decorator :: proc(c: ^Checker, decorator: ^Node, signatures: []^Signature) -> bool {
	if len(signatures) == 0 { return false }
	for s in signatures {
		if !(s.min_argument_count == 0 && !signature_has_rest_parameter(s) && len(s.parameters) < get_decorator_argument_count(c, decorator, s)) { return false }
	}
	return true
}

get_symbol_has_instance_method_of_object_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	has_instance_property_name := get_property_name_for_known_symbol_name(c, "hasInstance")
	if all_types_assignable_to_kind(c, type, TF_Non_Primitive) {
		has_instance_property := get_property_of_type(c, type, has_instance_property_name)
		if has_instance_property != nil {
			t := get_type_of_symbol(c, has_instance_property)
			if t != nil && len(get_signatures_of_type(c, t, .Call)) != 0 { return t }
		}
	}
	return nil
}

type_has_call_or_construct_signatures :: proc(c: ^Checker, type: ^Type) -> bool {
	return len(get_signatures_of_type(c, type, .Call)) != 0 || len(get_signatures_of_type(c, type, .Construct)) != 0
}

resolve_instanceof_expression :: proc(c: ^Checker, node: ^Node, candidates_out_array: ^[dynamic]^Signature, check_mode: Check_Mode) -> ^Signature {
	right := node.data.(ast.Binary).right
	right_type := check_expression(c, right)
	if !is_type_any(right_type) {
		has_instance_method_type := get_symbol_has_instance_method_of_object_type(c, right_type)
		if has_instance_method_type != nil {
			apparent_type := get_apparent_type(c, has_instance_method_type)
			if is_error_type(c, apparent_type) { return resolve_error_call(c, node) }
			call_signatures := get_signatures_of_type(c, apparent_type, .Call)
			construct_signatures := get_signatures_of_type(c, apparent_type, .Construct)
			if is_untyped_function_call(c, has_instance_method_type, apparent_type, len(call_signatures), len(construct_signatures)) {
				return resolve_untyped_call(c, node)
			}
			if len(call_signatures) > 0 {
				return resolve_call(c, node, call_signatures, candidates_out_array, check_mode, SIGF_None)
			}
		} else if !(type_has_call_or_construct_signatures(c, right_type) || is_type_subtype_of(c, right_type, c.global_function_type)) {
			error(c, right, diag.The_right_hand_side_of_an_instanceof_expression_must_be_either_of_type_any_a_class_function_or_other_type_assignable_to_the_Function_interface_type_or_an_object_type_with_a_Symbol_hasInstance_method)
			return resolve_error_call(c, node)
		}
	}
	return c.any_signature
}

resolve_signature :: proc(c: ^Checker, node: ^Node, candidates_out_array: ^[dynamic]^Signature, check_mode: Check_Mode) -> ^Signature {
	#partial switch node.kind {
	case .Call_Expression: return resolve_call_expression(c, node, candidates_out_array, check_mode)
	case .New_Expression: return resolve_new_expression(c, node, candidates_out_array, check_mode)
	case .Tagged_Template_Expression: return resolve_tagged_template_expression(c, node, candidates_out_array, check_mode)
	case .Decorator: return resolve_decorator(c, node, candidates_out_array, check_mode)
	case .Jsx_Opening_Fragment, .Jsx_Opening_Element, .Jsx_Self_Closing_Element:
		return resolve_jsx_opening_like_element(c, node, candidates_out_array, check_mode)
	case .Binary_Expression: return resolve_instanceof_expression(c, node, candidates_out_array, check_mode)
	}
	panic("unreachable: resolve_signature")
}

get_resolved_signature :: proc(c: ^Checker, node: ^Node, candidates_out_array: ^[dynamic]^Signature = nil, check_mode := CM_Normal) -> ^Signature {
	links := get_node_links(c, node)
	cached := links.resolved_signature
	if cached != nil && cached != c.resolving_signature && candidates_out_array == nil { return cached }
	save_resolution_start := c.resolution_start
	if cached == nil { c.resolution_start = len(c.resolution_targets) }
	links.resolved_signature = c.resolving_signature
	result := resolve_signature(c, node, candidates_out_array, check_mode)
	c.resolution_start = save_resolution_start
	if result != c.resolving_signature {
		links.resolved_signature = c.flow_loop_start == c.flow_loop_count ? result : cached
	}
	return result
}

is_js_constructor :: proc(c: ^Checker, node: ^Node) -> bool {
	if node == nil || !ast.is_in_js_file(node) { return false }
	fn: ^Node
	if node.kind == .Function_Declaration || node.kind == .Function_Expression {
		fn = node
	} else if node.kind == .Variable_Declaration || node.kind == .Property_Assignment {
		init := ast.initializer(node)
		if init != nil && init.kind == .Function_Expression { fn = init }
	}
	if fn != nil {
		// If the node has a @class or @constructor tag, treat it like a constructor.
		if ast.get_first_jsdoc_tag(node, .JSDoc_Class_Tag) != nil { return true }
		if walk_up_parenthesized_expressions(fn.parent).kind == .Property_Assignment { return false }
		symbol := get_symbol_of_declaration(c, fn)
		return symbol != nil && symbol.members != nil && len(symbol.members.symbols) > 0
	}
	return false
}

get_symbol_of_expando :: proc(c: ^Checker, node: ^Node, allow_declaration: bool) -> ^Symbol {
	if node.parent == nil { return nil }
	name, decl: ^Node
	parent := node.parent
	if parent.kind == .Variable_Declaration && parent.data.(ast.Variable_Like).initializer == node {
		if !ast.is_in_js_file(node) && !(is_var_const_like(c, parent) && ast.is_function_like_declaration(node)) { return nil }
		name = parent.data.(ast.Variable_Like).name
		decl = parent
	} else if parent.kind == .Binary_Expression {
		bd := parent.data.(ast.Binary)
		if bd.operator_token.kind == .Equals_Token && (allow_declaration || bd.right == node) {
			name = bd.left
			decl = name
		} else if bd.operator_token.kind == .Bar_Bar_Token || bd.operator_token.kind == .Question_Question_Token {
			gp := parent.parent
			if gp != nil && gp.kind == .Variable_Declaration && gp.data.(ast.Variable_Like).initializer == parent {
				name = gp.data.(ast.Variable_Like).name
				decl = gp
			} else if gp != nil && gp.kind == .Binary_Expression && gp.data.(ast.Binary).operator_token.kind == .Equals_Token && (allow_declaration || gp.data.(ast.Binary).right == parent) {
				name = gp.data.(ast.Binary).left
				decl = name
			}
			if name == nil || !ast.is_bindable_static_name_expression(name) || !binder.is_same_entity_name(name, bd.left) { return nil }
		}
	} else if allow_declaration && node.kind == .Function_Declaration {
		name = node.data.(ast.Function_Like).name
		decl = node
	}
	if decl == nil || name == nil || (!allow_declaration && get_expando_initializer(node, ast.is_prototype_access(name)) == nil) { return nil }
	return get_symbol_of_node(c, decl)
}

// mergeJSSymbols
merge_js_symbols :: proc(c: ^Checker, target, source: ^Symbol) -> ^Symbol {
	if source == nil { return nil }
	links := get_symbol_links(c, source)
	id := symbol_id(target)
	if links.inferred_class_symbol != nil {
		if r, ok := links.inferred_class_symbol[id]; ok { return r }
	}
	inferred := .Transient in target.flags ? target : clone_symbol(c, target)
	if inferred.exports == nil { inferred.exports = ast.symbol_table_make(c.allocator) }
	if inferred.members == nil { inferred.members = ast.symbol_table_make(c.allocator) }
	inferred.flags += source.flags & {.Class}
	if source.exports != nil && len(source.exports.symbols) > 0 { merge_symbol_table(c, inferred.exports, source.exports) }
	if source.members != nil && len(source.members.symbols) > 0 { merge_symbol_table(c, inferred.members, source.members) }
	if links.inferred_class_symbol == nil {
		m := new(map[u32]^Symbol, c.allocator)
		m^ = make(map[u32]^Symbol, c.allocator)
		links.inferred_class_symbol = m
	}
	links.inferred_class_symbol[symbol_id(inferred)] = inferred
	return inferred
}

check_call_expression :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	call := node.data.(ast.Call)
	check_grammar_type_arguments(c, node, call.type_arguments)
	signature := get_resolved_signature(c, node, nil, check_mode)
	if signature == c.resolving_signature { return c.silent_never_type }
	check_deprecated_signature(c, signature, node)
	if call.expression.kind == .Super_Keyword { return c.void_type }
	if node.kind == .New_Expression {
		declaration := signature.declaration
		if declaration != nil && declaration.kind != .Constructor && declaration.kind != .Construct_Signature && declaration.kind != .Constructor_Type &&
		   !(declaration.kind == .JSDoc_Signature && is_jsdoc_signature_of_constructor(declaration)) &&
		   !ast.is_jsdoc_construct_signature(declaration) && !is_js_constructor(c, declaration) {
			if c.no_implicit_any {
				error(c, node, diag.new_expression_whose_target_lacks_a_construct_signature_implicitly_has_an_any_type)
			}
			return c.any_type
		}
	}
	if ast.is_in_js_file(node) && is_common_js_require(c, node) {
		return resolve_external_module_type_by_literal(c, ast.nodes(call.arguments)[0])
	}
	return_type := get_return_type_of_signature(c, signature)
	if return_type.flags & TF_ES_Symbol_Like != 0 && is_symbol_or_symbol_for_call(c, node) {
		return get_es_symbol_like_type_for_node(c, walk_up_parenthesized_expressions(node.parent))
	}
	if node.kind == .Call_Expression && call.question_dot_token == nil && node.parent.kind == .Expression_Statement && return_type.flags & TF_Void != 0 && get_type_predicate_of_signature(c, signature) != nil {
		if !ast.is_dotted_name(call.expression) {
			error(c, call.expression, diag.Assertions_require_the_call_target_to_be_an_identifier_or_qualified_name)
		} else if get_effects_signature(c, node) == nil {
			d := error(c, call.expression, diag.Assertions_require_every_name_in_the_call_target_to_be_declared_with_an_explicit_type_annotation)
			get_type_of_dotted_name(c, call.expression, d)
		}
	}
	return return_type
}

check_deprecated_signature :: proc(c: ^Checker, signature: ^Signature, node: ^Node) {
	if signature.flags & SIGF_Is_Signature_Candidate_For_Overload_Failure != 0 { return }
	if signature.declaration != nil && .Deprecated in signature.declaration.flags {
		suggestion_node := get_deprecated_suggestion_node(node)
		name, _ := try_get_property_access_or_identifier_to_string(c, get_invoked_expression(node))
		add_deprecated_suggestion_with_signature(c, suggestion_node, signature.declaration, name, signature_to_string(c, signature))
	}
}

add_deprecated_suggestion_with_signature :: proc(c: ^Checker, location: ^Node, declaration: ^Node, deprecated_entity: string, signature_string: string) {
	d: ^Diagnostic
	if deprecated_entity != "" {
		d = create_diagnostic_for_node(c, location, diag.The_signature_0_of_1_is_deprecated, signature_string, deprecated_entity)
	} else {
		d = create_diagnostic_for_node(c, location, diag._0_is_deprecated, signature_string)
	}
	d.reports_deprecated = true
	diagnostic_collection_add(&c.suggestion_diagnostics, d)
}

get_invoked_expression :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Tagged_Template_Expression: return node.data.(ast.Tagged_Template).tag
	case .Jsx_Opening_Element, .Jsx_Self_Closing_Element: return node.data.(ast.Jsx_Opening).tag_name
	case .Binary_Expression: return node.data.(ast.Binary).right
	case .Jsx_Opening_Fragment: return node
	}
	return ast.expression_of(node)
}

get_deprecated_suggestion_node :: proc(node_in: ^Node) -> ^Node {
	node := ast.skip_parentheses(node_in)
	#partial switch node.kind {
	case .Call_Expression, .Decorator, .New_Expression: return get_deprecated_suggestion_node(ast.expression_of(node))
	case .Tagged_Template_Expression: return get_deprecated_suggestion_node(node.data.(ast.Tagged_Template).tag)
	case .Jsx_Opening_Element, .Jsx_Self_Closing_Element: return get_deprecated_suggestion_node(node.data.(ast.Jsx_Opening).tag_name)
	case .Element_Access_Expression, .Property_Access_Expression: return node.data.(ast.Access).name
	case .Type_Reference:
		name := node.data.(ast.Type_Reference).name
		return name.kind == .Qualified_Name ? name.data.(ast.Pair).second : node
	}
	return node
}

is_symbol_or_symbol_for_call :: proc(c: ^Checker, node: ^Node) -> bool {
	if node.kind != .Call_Expression { return false }
	left := ast.expression_of(node)
	if left.kind == .Property_Access_Expression && ast.identifier_text(left.data.(ast.Access).name) == "for" {
		left = ast.expression_of(left)
	}
	if left.kind != .Identifier || ast.identifier_text(left) != "Symbol" { return false }
	global_es_symbol := get_global_es_symbol_constructor_symbol(c, false)
	if global_es_symbol == nil { return false }
	return global_es_symbol == resolve_name(c, left, "Symbol", ast.SYMBOL_VALUE, nil, false)
}

is_jsdoc_signature_of_constructor :: proc(declaration: ^Node) -> bool {
	root := ast.get_jsdoc_root(declaration)
	return root != nil && root.parent != nil && root.parent.kind == .Constructor
}
