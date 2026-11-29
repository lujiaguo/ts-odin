package checker

import "core:fmt"
import "core:strings"

import "../ast"
import "../scanner"
import diag "../diagnostics"

// checkExpression and the expression kinds not covered elsewhere (TS
// checker.ts checkImportCallExpression .. checkExpressionWorker).

check_import_call_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	check_grammar_import_call_expression(c, node)
	args := ast.nodes(node.data.(ast.Call).arguments)
	if len(args) == 0 { return create_promise_return_type(c, node, c.any_type) }
	specifier := args[0]
	specifier_type := check_expression_cached(c, specifier)
	options_type: ^Type
	if len(args) > 1 { options_type = check_expression_cached(c, args[1]) }
	for i in 2 ..< len(args) { check_expression_cached(c, args[i]) }
	if specifier_type.flags & TF_Undefined != 0 || specifier_type.flags & TF_Null != 0 || !is_type_assignable_to(c, specifier_type, c.string_type) {
		error(c, specifier, diag.Dynamic_import_s_specifier_must_be_of_type_string_but_here_has_type_0, type_to_string(c, specifier_type))
	}
	if options_type != nil {
		import_call_options_type := get_global_import_call_options_type(c, true)
		if import_call_options_type != c.empty_object_type {
			check_type_assignable_to(c, options_type, get_nullable_type(c, import_call_options_type, TF_Undefined), args[1])
		}
	}
	module_symbol := resolve_external_module_name(c, node, specifier)
	if module_symbol != nil {
		es_module_symbol := resolve_es_module_symbol(c, module_symbol, specifier, true, false)
		if es_module_symbol != nil {
			t := get_type_with_synthetic_default_only(c, get_type_of_symbol(c, es_module_symbol), es_module_symbol, module_symbol, specifier)
			if t == nil { t = get_type_with_synthetic_default_import_type(c, get_type_of_symbol(c, es_module_symbol), es_module_symbol, module_symbol, specifier) }
			return create_promise_return_type(c, node, t)
		}
	}
	return create_promise_return_type(c, node, c.any_type)
}

create_default_property_wrapper_for_module :: proc(c: ^Checker, symbol, original_symbol: ^Symbol, anonymous_symbol: ^Symbol = nil) -> ^Type {
	member_table := ast.symbol_table_make(c.allocator)
	new_symbol := create_symbol(c, {.Alias}, ast.NAME_DEFAULT)
	new_symbol.parent = original_symbol
	links := get_symbol_links(c, new_symbol)
	links.name_type = get_string_literal_type(c, "default")
	links.alias_target = resolve_symbol(c, symbol)
	ast.symbol_table_set(member_table, ast.NAME_DEFAULT, new_symbol)
	return create_anonymous_type(c, anonymous_symbol, member_table, nil, nil, nil)
}

get_type_with_synthetic_default_only :: proc(c: ^Checker, type: ^Type, symbol, original_symbol: ^Symbol, module_specifier: ^Node) -> ^Type {
	has_default_only := is_only_importable_as_default(c, module_specifier)
	if has_default_only && type != nil && !is_error_type(c, type) {
		caches := type_caches(c, type)
		if caches.default_only_type == nil {
			caches.default_only_type = create_default_property_wrapper_for_module(c, symbol, original_symbol)
		}
		return caches.default_only_type
	}
	return nil
}

get_type_with_synthetic_default_import_type :: proc(c: ^Checker, type: ^Type, symbol, original_symbol: ^Symbol, module_specifier: ^Node) -> ^Type {
	if c.allow_synthetic_default_imports && type != nil && !is_error_type(c, type) {
		caches := type_caches(c, type)
		if caches.synthetic_type == nil {
			file: ^ast.Source_File
			for d in original_symbol.declarations {
				if d.kind == .Source_File { file = ast.get_source_file_of_node(d); break }
			}
			has_synthetic_default := can_have_synthetic_default(c, file, original_symbol, false, module_specifier)
			if has_synthetic_default {
				anonymous_symbol := create_symbol(c, {.Type_Literal}, ast.NAME_TYPE)
				default_containing_object := create_default_property_wrapper_for_module(c, symbol, original_symbol, anonymous_symbol)
				get_symbol_links(c, anonymous_symbol).type = default_containing_object
				caches.synthetic_type = is_valid_spread_type(c, type) ? get_spread_type(c, type, default_containing_object, anonymous_symbol, Object_Flags(0), false) : default_containing_object
			} else {
				caches.synthetic_type = type
			}
		}
		return caches.synthetic_type
	}
	return type
}

check_tagged_template_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	if !check_grammar_tagged_template_chain(c, node) {
		check_grammar_type_arguments(c, node, node.data.(ast.Tagged_Template).type_arguments)
	}
	if c.language_version < .ES2015 { check_external_emit_helpers(c, node, EEH_Make_Template_Object) }
	signature := get_resolved_signature(c, node)
	check_deprecated_signature(c, signature, node)
	return get_return_type_of_signature(c, signature)
}

check_grammar_tagged_template_chain :: proc(c: ^Checker, node: ^Node) -> bool {
	d := node.data.(ast.Tagged_Template)
	if d.question_dot_token != nil || .Optional_Chain in node.flags {
		return grammar_error_on_node(c, d.template, diag.Tagged_template_expressions_are_not_permitted_in_an_optional_chain)
	}
	return false
}

assertion_type_and_expression :: proc(node: ^Node) -> (type, expression: ^Node) {
	if node.kind == .Parenthesized_Expression {
		return ast.get_jsdoc_type_assertion_type(node), ast.expression_of(node)
	}
	d := node.data.(ast.Pair)
	if node.kind == .Type_Assertion_Expression { return d.first, d.second }
	return d.second, d.first
}

check_assertion :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	if node.kind == .Type_Assertion_Expression {
		file := ast.get_source_file_of_node(node)
		if strings.has_suffix(file.file_name, ".cts") || strings.has_suffix(file.file_name, ".mts") {
			grammar_error_on_node(c, node, diag.This_syntax_is_reserved_in_files_with_the_mts_or_cts_extension_Use_an_as_expression_instead)
		}
		if c.options.erasable_syntax_only.? or_else false {
			_, expression := assertion_type_and_expression(node)
			start := scanner.skip_trivia(file.text, node.pos)
			diagnostic_collection_add(&c.diagnostics, create_file_diagnostic(c, file, start, expression.pos - start, diag.This_syntax_is_not_allowed_when_erasableSyntaxOnly_is_enabled))
		}
	}
	return check_assertion_worker(c, node, check_mode)
}

check_assertion_worker :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	type, expression := assertion_type_and_expression(node)
	expr_type := check_expression(c, expression, check_mode)
	if is_const_type_reference(type) {
		if !is_valid_const_assertion_argument(c, expression) {
			error(c, expression, diag.A_const_assertions_can_only_be_applied_to_references_to_enum_members_or_string_number_boolean_array_or_object_literals)
		}
		return get_regular_type_of_literal_type(c, expr_type)
	}
	links := get_node_links(c, node)
	links.assertion_expression_type = expr_type
	check_source_element(c, type)
	check_node_deferred(c, node)
	return get_type_from_type_node(c, type)
}

Assertion_Lazy_Ctx :: struct { expr_type, target_type: ^Type, err_node: ^Node }

check_assertion_deferred :: proc(c: ^Checker, node: ^Node) {
	type, _ := assertion_type_and_expression(node)
	err_node := node.kind == .Parenthesized_Expression ? type : node
	links := get_node_links(c, node)
	if links.assertion_expression_type == nil { return }
	expr_type := get_regular_type_of_object_literal(c, get_base_type_of_literal_type(c, links.assertion_expression_type))
	target_type := get_type_from_type_node(c, type)
	if !is_error_type(c, target_type) {
		x := new(Assertion_Lazy_Ctx, c.allocator)
		x^ = {expr_type, target_type, err_node}
		add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
			x := cast(^Assertion_Lazy_Ctx)data
			widened_type := get_widened_type(c, x.expr_type)
			if !is_type_comparable_to(c, x.target_type, widened_type) {
				check_type_comparable_to(c, x.expr_type, x.target_type, x.err_node, diag.Conversion_of_type_0_to_type_1_may_be_a_mistake_because_neither_type_sufficiently_overlaps_with_the_other_If_this_was_intentional_convert_the_expression_to_unknown_first)
			}
		}, x)
	}
}

check_non_null_chain :: proc(c: ^Checker, node: ^Node) -> ^Type {
	expr := ast.expression_of(node)
	left_type := check_expression(c, expr)
	non_optional_type := get_optional_expression_type(c, left_type, expr)
	return propagate_optional_type_marker(c, get_non_nullable_type(c, non_optional_type), node, non_optional_type != left_type)
}

check_non_null_assertion :: proc(c: ^Checker, node: ^Node) -> ^Type {
	if .Optional_Chain in node.flags { return check_non_null_chain(c, node) }
	return get_non_nullable_type(c, check_expression(c, ast.expression_of(node)))
}

is_instanceof_rhs_ancestor :: proc(n: ^Node) -> bool { return false }

check_expression_with_type_arguments :: proc(c: ^Checker, node: ^Node) -> ^Type {
	check_grammar_expression_with_type_arguments(c, node)
	type_arguments: ^ast.Node_List
	expr: ^Node
	if node.kind == .Expression_With_Type_Arguments {
		d := node.data.(ast.Type_Reference)
		type_arguments = d.type_arguments
		expr = d.name
	} else {
		d := node.data.(ast.Type_Reference)
		type_arguments = d.type_arguments
		expr = d.name
	}
	for t in ast.nodes(type_arguments) { check_source_element(c, t) }
	if node.kind == .Expression_With_Type_Arguments {
		parent := walk_up_parenthesized_expressions(node.parent)
		if parent.kind == .Binary_Expression && parent.data.(ast.Binary).operator_token.kind == .Instance_Of_Keyword && is_node_descendant_of(node, parent.data.(ast.Binary).right) {
			error(c, node, diag.The_right_hand_side_of_an_instanceof_expression_must_not_be_an_instantiation_expression)
		}
	}
	expr_type: ^Type
	if node.kind == .Expression_With_Type_Arguments {
		expr_type = check_expression(c, expr)
	} else if ast.is_this_identifier(expr) {
		expr_type = check_this_expression(c, expr)
	} else {
		expr_type = check_expression(c, expr)
	}
	return get_instantiation_expression_type(c, expr_type, node, type_arguments)
}

Instantiation_Expr_Ctx :: struct {
	node:                         ^Node,
	type_arguments:               ^ast.Node_List,
	has_some_applicable_signature: bool,
	non_applicable_type:          ^Type,
	has_signatures:               bool,
	has_applicable_signature:     bool,
}

get_instantiation_expression_type :: proc(c: ^Checker, expr_type: ^Type, node: ^Node, type_arguments: ^ast.Node_List) -> ^Type {
	if expr_type == c.silent_never_type || is_error_type(c, expr_type) || len(ast.nodes(type_arguments)) == 0 { return expr_type }
	links := get_node_links(c, node)
	if links.instantiation_expression_types == nil {
		links.instantiation_expression_types = new(map[Type_Id]^Type, c.allocator)
		links.instantiation_expression_types^ = make(map[Type_Id]^Type, c.allocator)
	}
	if t, ok := links.instantiation_expression_types[expr_type.id]; ok { return t }
	x := Instantiation_Expr_Ctx{node = node, type_arguments = type_arguments}
	result := ie_get_instantiated_type(c, &x, expr_type)
	links.instantiation_expression_types[expr_type.id] = result
	error_type := x.has_some_applicable_signature ? x.non_applicable_type : expr_type
	if error_type != nil {
		sf := ast.get_source_file_of_node(node)
		start, length := node_array_span(sf, type_arguments.pos, type_arguments.end)
		diagnostic_collection_add(&c.diagnostics, create_file_diagnostic(c, sf, start, length, diag.Type_0_has_no_signatures_for_which_the_type_argument_list_is_applicable, type_to_string(c, error_type)))
	}
	return result
}

ie_get_instantiated_type :: proc(c: ^Checker, x: ^Instantiation_Expr_Ctx, type: ^Type) -> ^Type {
	saved_has, saved_app := x.has_signatures, x.has_applicable_signature
	x.has_signatures = false
	x.has_applicable_signature = false
	result := ie_get_instantiated_type_part(c, x, type)
	x.has_some_applicable_signature ||= x.has_applicable_signature
	if x.has_signatures && !x.has_applicable_signature && x.non_applicable_type == nil {
		x.non_applicable_type = type
	}
	x.has_signatures, x.has_applicable_signature = saved_has, saved_app
	return result
}

ie_get_instantiated_type_part :: proc(c: ^Checker, x: ^Instantiation_Expr_Ctx, type: ^Type) -> ^Type {
	if type.flags & TF_Object != 0 {
		resolved := resolve_structured_type_members(c, type)
		call_signatures, cs_changed := ie_get_instantiated_signatures(c, x, resolved.call_signatures)
		construct_signatures, ks_changed := ie_get_instantiated_signatures(c, x, resolved.construct_signatures)
		x.has_signatures ||= len(resolved.call_signatures) != 0 || len(resolved.construct_signatures) != 0
		x.has_applicable_signature ||= len(call_signatures) != 0 || len(construct_signatures) != 0
		if cs_changed || ks_changed {
			result := create_anonymous_type(c, create_symbol(c, {}, ast.NAME_INSTANTIATION_EXPRESSION), resolved.members, call_signatures, construct_signatures, resolved.index_infos)
			result.object_flags |= OF_Instantiation_Expression_Type
			if d, ok := &result.data.(Anonymous_Data); ok { d.node = x.node }
			return result
		}
	} else if type.flags & TF_Instantiable_Non_Primitive != 0 {
		constraint := get_base_constraint_of_type(c, type)
		if constraint != nil {
			instantiated := ie_get_instantiated_type_part(c, x, constraint)
			if instantiated != constraint { return instantiated }
		}
	} else if type.flags & TF_Union != 0 {
		types := union_types(type)
		out := make([]^Type, len(types), c.allocator)
		changed := false
		for t, i in types {
			out[i] = ie_get_instantiated_type(c, x, t)
			if out[i] != t { changed = true }
		}
		return changed ? get_union_type(c, out) : type
	} else if type.flags & TF_Intersection != 0 {
		types := union_types(type)
		out := make([]^Type, len(types), c.allocator)
		changed := false
		for t, i in types {
			out[i] = ie_get_instantiated_type_part(c, x, t)
			if out[i] != t { changed = true }
		}
		return changed ? get_intersection_type(c, out) : type
	}
	return type
}

ie_get_instantiated_signatures :: proc(c: ^Checker, x: ^Instantiation_Expr_Ctx, signatures: []^Signature) -> ([]^Signature, bool) {
	applicable := make([dynamic]^Signature, c.allocator)
	for sig in signatures {
		if sig.type_parameters != nil && has_correct_type_argument_arity(c, sig, x.type_arguments) { append(&applicable, sig) }
	}
	changed := len(applicable) != len(signatures)
	for sig, i in applicable {
		type_argument_types, ok := check_type_arguments(c, sig, x.type_arguments.nodes, true)
		if ok {
			applicable[i] = get_signature_instantiation(c, sig, type_argument_types, sig.declaration != nil && ast.is_in_js_file(sig.declaration))
			changed = true
		}
	}
	return applicable[:], changed
}

check_satisfies_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	d := node.data.(ast.Pair)
	check_source_element(c, d.second)
	return check_satisfies_expression_worker(c, d.first, d.second)
}

check_satisfies_expression_worker :: proc(c: ^Checker, expression, target: ^Node, check_mode := CM_Normal) -> ^Type {
	expr_type := check_expression(c, expression, check_mode)
	target_type := get_type_from_type_node(c, target)
	if is_error_type(c, target_type) { return target_type }
	error_node := ast.find_ancestor(target.parent, proc(n: ^Node) -> bool { return n.kind == .Satisfies_Expression || n.kind == .JSDoc_Satisfies_Tag })
	check_type_assignable_to_and_optionally_elaborate(c, expr_type, target_type, error_node, expression, diag.Type_0_does_not_satisfy_the_expected_type_1)
	return expr_type
}

check_meta_property :: proc(c: ^Checker, node: ^Node) -> ^Type {
	check_grammar_meta_property(c, node)
	d := node.data.(ast.Single)
	if d.op == .New_Keyword { return check_new_target_meta_property(c, node) }
	if d.op == .Import_Keyword {
		if ast.identifier_text(d.child) == "defer" { return c.error_type }
		return check_import_meta_property(c, node)
	}
	return c.error_type
}

check_meta_property_keyword :: proc(c: ^Checker, node: ^Node) -> ^Type {
	#partial switch node.data.(ast.Single).op {
	case .Import_Keyword: return get_global_import_meta_expression_type(c)
	case .New_Keyword:
		type := check_new_target_meta_property(c, node)
		return is_error_type(c, type) ? c.error_type : create_new_target_expression_type(c, type)
	}
	return c.error_type
}

get_new_target_container :: proc(node: ^Node) -> ^Node {
	container := ast.get_this_container(node, false, false)
	if container != nil {
		#partial switch container.kind {
		case .Constructor, .Function_Declaration, .Function_Expression: return container
		}
	}
	return nil
}

check_new_target_meta_property :: proc(c: ^Checker, node: ^Node) -> ^Type {
	container := get_new_target_container(node)
	if container == nil {
		error(c, node, diag.Meta_property_0_is_only_allowed_in_the_body_of_a_function_declaration_function_expression_or_constructor, "new.target")
		return c.error_type
	} else if container.kind == .Constructor {
		return get_type_of_symbol(c, get_symbol_of_declaration(c, container.parent))
	}
	return get_type_of_symbol(c, get_symbol_of_declaration(c, container))
}

check_import_meta_property :: proc(c: ^Checker, node: ^Node) -> ^Type {
	#partial switch c.module_kind {
	case .Node16, .Node18, .Node20, .NodeNext:
		sf := ast.get_source_file_of_node(node)
		if implied_node_format(c, sf) != .ES_Next {
			error(c, node, diag.The_import_meta_meta_property_is_not_allowed_in_files_which_will_build_into_CommonJS_output)
		}
	case .ES2020, .ES2022, .ESNext, .System, .Preserve:
	case:
		error(c, node, diag.The_import_meta_meta_property_is_only_allowed_when_the_module_option_is_es2020_es2022_esnext_system_node16_node18_node20_or_nodenext)
	}
	return ast.identifier_text(node.data.(ast.Single).child) == "meta" ? get_global_import_meta_type(c) : c.error_type
}

// ---------------------------------------------------------------------------
// yield, conditional and template expressions

check_yield_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		node := cast(^Node)data
		if .Yield_Context not_in node.flags {
			grammar_error_on_first_token(c, node, diag.A_yield_expression_is_only_allowed_in_a_generator_body)
		}
		if is_in_parameter_initializer_before_containing_function(node) {
			error(c, node, diag.yield_expressions_cannot_be_used_in_a_parameter_initializer)
		}
	}, node)
	fn := get_containing_function(node)
	if fn == nil { return c.any_type }
	function_flags := get_function_flags(fn)
	if function_flags & FF_Generator == 0 { return c.any_type }
	is_async := function_flags & FF_Async != 0
	yd := node.data.(ast.Pair)
	asterisk, expression := yd.first, yd.second
	if asterisk != nil {
		if is_async && c.language_version < .ES2018 { check_external_emit_helpers(c, node, EEH_Async_Delegator_Includes) }
		if !is_async && c.language_version < .ES2015 && (c.options.downlevel_iteration.? or_else false) {
			check_external_emit_helpers(c, node, EEH_Values)
		}
	}
	return_type := get_return_type_from_annotation(c, fn)
	if return_type != nil && return_type.flags & TF_Union != 0 {
		gx := Generator_Filter_Ctx{function_flags}
		return_type = filter_type(c, return_type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
			return check_generator_instantiation_assignability_to_return_type(c, t, (cast(^Generator_Filter_Ctx)data).function_flags, nil)
		}, &gx)
	}
	iteration_types: ^Iteration_Types
	if return_type != nil { iteration_types = get_iteration_types_of_generator_function_return_type(c, return_type, is_async) }
	signature_yield_type := c.any_type
	signature_next_type := c.any_type
	if iteration_types != nil {
		if iteration_types.yield_type != nil { signature_yield_type = iteration_types.yield_type }
		if iteration_types.next_type != nil { signature_next_type = iteration_types.next_type }
	}
	yield_expression_type := expression != nil ? check_expression(c, expression) : c.undefined_widening_type
	yielded_type := get_yielded_type_of_yield_expression(c, node, yield_expression_type, signature_next_type, is_async)
	if return_type != nil && yielded_type != nil {
		check_type_assignable_to_and_optionally_elaborate(c, yielded_type, signature_yield_type, expression != nil ? expression : node, expression)
	}
	if asterisk != nil {
		use := is_async ? IU_Async_Yield_Star : IU_Yield_Star
		t := get_iteration_type_of_iterable(c, use, .Return, yield_expression_type, expression)
		return t != nil ? t : c.any_type
	} else if return_type != nil {
		t := get_iteration_type_of_generator_function_return_type(c, .Next, return_type, is_async)
		return t != nil ? t : c.any_type
	}
	type := get_contextual_iteration_type(c, .Next, fn)
	if type == nil {
		type = c.any_type
		add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
			node := cast(^Node)data
			if c.no_implicit_any && !expression_result_is_unused(node) {
				contextual_type := get_contextual_type(c, node, CTX_None)
				if contextual_type == nil || is_type_any(contextual_type) {
					error(c, node, diag.yield_expression_implicitly_results_in_an_any_type_because_its_containing_generator_lacks_a_return_type_annotation)
				}
			}
		}, node)
	}
	return type
}

// expression_result_is_unused: TS expressionResultIsUnused.
expression_result_is_unused :: proc(node_in: ^Node) -> bool {
	node := node_in
	for {
		parent := node.parent
		if parent.kind == .Parenthesized_Expression { node = parent; continue }
		if parent.kind == .Expression_Statement || parent.kind == .Void_Expression { return true }
		if parent.kind == .For_Statement {
			d := parent.data.(ast.For_Like)
			return d.initializer == node || d.incrementor == node
		}
		if parent.kind == .Comma_List_Expression {
			elems := ast.nodes(parent.data.(ast.List_Node).list)
			if len(elems) == 0 || node != elems[len(elems) - 1] { return true }
			node = parent
			continue
		}
		if parent.kind == .Binary_Expression && parent.data.(ast.Binary).operator_token.kind == .Comma_Token {
			if node == parent.data.(ast.Binary).left { return true }
			node = parent
			continue
		}
		return false
	}
}

check_conditional_expression :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	d := node.data.(ast.Conditional_Expression)
	type := check_truthiness_expression(c, d.condition, check_mode)
	check_testing_known_truthy_callable_or_awaitable_or_enum_member_type(c, d.condition, type, d.when_true)
	type1 := check_expression(c, d.when_true, check_mode)
	type2 := check_expression(c, d.when_false, check_mode)
	ts := [2]^Type{type1, type2}
	return get_union_type(c, ts[:], .Subtype)
}

is_template_literal_context :: proc(node: ^Node) -> bool {
	parent := node.parent
	return parent.kind == .Parenthesized_Expression && is_template_literal_context(parent) ||
		parent.kind == .Element_Access_Expression && parent.data.(ast.Access).name == node
}

check_template_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	t := node.data.(ast.Template)
	texts := make([dynamic]string, c.allocator)
	types := make([dynamic]^Type, c.allocator)
	append(&texts, t.head.data.(ast.Literal).text)
	for span in ast.nodes(t.spans) {
		sd := span.data.(ast.Pair)
		type := check_expression(c, sd.first)
		if maybe_type_of_kind_considering_base_constraint(c, type, TF_ES_Symbol_Like) {
			error(c, sd.first, diag.Implicit_conversion_of_a_symbol_to_a_string_will_fail_at_runtime_Consider_wrapping_this_expression_in_String)
		}
		append(&texts, sd.second.data.(ast.Literal).text)
		append(&types, is_type_assignable_to(c, type, c.template_constraint_type) ? type : c.string_type)
	}
	if node.parent.kind != .Tagged_Template_Expression {
		if s, ok := evaluate(c, node).value.(string); ok && s != "" {
			return get_fresh_type_of_literal_type(c, get_string_literal_type(c, s))
		}
	}
	ct := get_contextual_type(c, node, CTX_None)
	if ct == nil { ct = c.unknown_type }
	if is_const_context(c, node) || is_template_literal_context(node) || some_type(c, ct, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_template_literal_contextual_type(c, t) }) {
		return get_template_literal_type(c, texts[:], types[:])
	}
	return c.string_type
}

is_template_literal_contextual_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & (TF_String_Literal | TF_Template_Literal) != 0 { return true }
	if type.flags & TF_Instantiable_Non_Primitive != 0 {
		bc := get_base_constraint_of_type(c, type)
		return maybe_type_of_kind(c, bc != nil ? bc : c.unknown_type, TF_String_Like)
	}
	return false
}

get_context_node :: proc(node: ^Node) -> ^Node {
	if node.kind == .Jsx_Attributes && node.parent.kind != .Jsx_Self_Closing_Element { return node.parent.parent }
	return node
}

check_expression_with_contextual_type :: proc(c: ^Checker, node: ^Node, contextual_type: ^Type, inference_context: ^Inference_Context, check_mode: Check_Mode) -> ^Type {
	context_node := get_context_node(node)
	push_contextual_type(c, context_node, contextual_type, false)
	push_inference_context(c, context_node, inference_context)
	mode := check_mode | CM_Contextual
	if inference_context != nil { mode |= CM_Inferential }
	type := check_expression(c, node, mode)
	if inference_context != nil && inference_context.intra_expression_inference_sites != nil {
		inference_context.intra_expression_inference_sites = nil
	}
	result := type
	if maybe_type_of_kind(c, type, TF_Literal) && is_literal_of_contextual_type(c, type, instantiate_contextual_type(c, contextual_type, node, CTX_None)) {
		result = get_regular_type_of_literal_type(c, type)
	}
	pop_inference_context(c)
	pop_contextual_type(c)
	return result
}

check_expression_cached :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	if check_mode != CM_Normal { return check_expression(c, node, check_mode) }
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		save_flow_loop_start := c.flow_loop_start
		save_flow_type_cache := c.flow_type_cache
		c.flow_loop_start = c.flow_loop_count
		c.flow_type_cache = nil
		links.resolved_type = check_expression(c, node, check_mode)
		c.flow_type_cache = save_flow_type_cache
		c.flow_loop_start = save_flow_loop_start
	}
	return links.resolved_type
}

is_type_assertion :: proc(node_in: ^Node) -> bool {
	node := ast.skip_parentheses_excluding_jsdoc_assertions(node_in)
	return node.kind == .Type_Assertion_Expression || node.kind == .As_Expression || ast.is_jsdoc_type_assertion(node)
}

get_effective_initializer :: proc(declaration: ^Node) -> ^Node {
	return ast.initializer(declaration)
}

walk_up_binding_elements_and_patterns :: proc(binding: ^Node) -> ^Node {
	node := binding.parent
	for node.parent.kind == .Binding_Element { node = node.parent.parent }
	return node.parent
}

check_declaration_initializer :: proc(c: ^Checker, declaration: ^Node, check_mode: Check_Mode, contextual_type: ^Type = nil) -> ^Type {
	initializer := get_effective_initializer(declaration)
	if ast.is_in_js_file(declaration) {
		if type_node := get_jsdoc_satisfies_type_node(declaration); type_node != nil {
			return check_satisfies_expression_worker(c, initializer, type_node, check_mode)
		}
	}
	type := get_quick_type_of_expression(c, initializer)
	if type == nil {
		if contextual_type != nil {
			type = check_expression_with_contextual_type(c, initializer, contextual_type, nil, check_mode)
		} else {
			type = check_expression_cached(c, initializer, check_mode)
		}
	}
	decl := declaration.kind == .Binding_Element ? walk_up_binding_elements_and_patterns(declaration) : declaration
	if decl.kind == .Parameter {
		name := ast.get_name_of_declaration(declaration)
		if name != nil && name.kind == .Object_Binding_Pattern && is_object_literal_type(type) {
			return pad_object_literal_type(c, type, name)
		}
		if name != nil && name.kind == .Array_Binding_Pattern && is_tuple_type(type) {
			return pad_tuple_type(c, type, name)
		}
	}
	return type
}

pad_object_literal_type :: proc(c: ^Checker, type: ^Type, pattern: ^Node) -> ^Type {
	missing_elements := make([dynamic]^Node, c.allocator)
	for e in ast.nodes(pattern.data.(ast.List_Node).list) {
		if e.data.(ast.Variable_Like).initializer != nil {
			name, ok := get_property_name_from_binding_element(c, e)
			if ok && get_property_of_type(c, type, name) == nil { append(&missing_elements, e) }
		}
	}
	if len(missing_elements) == 0 { return type }
	members := ast.symbol_table_make(c.allocator)
	for prop in get_properties_of_object_type(c, type) { ast.symbol_table_set(members, prop.escaped_name, prop) }
	for e in missing_elements {
		name, _ := get_property_name_from_binding_element(c, e)
		symbol := create_symbol(c, {.Property, .Optional}, name)
		get_symbol_links(c, symbol).type = get_type_from_binding_element(c, e, false, false)
		ast.symbol_table_set(members, symbol.escaped_name, symbol)
	}
	result := create_anonymous_type(c, type.symbol, members, nil, nil, get_index_infos_of_type(c, type))
	result.object_flags = type.object_flags
	return result
}

get_property_name_from_binding_element :: proc(c: ^Checker, e: ^Node) -> (string, bool) {
	d := e.data.(ast.Variable_Like)
	expr_type := get_literal_type_from_property_name(c, d.property_name != nil ? d.property_name : d.name)
	if is_type_usable_as_property_name(expr_type) { return get_property_name_from_type(expr_type), true }
	return "", false
}

pad_tuple_type :: proc(c: ^Checker, type: ^Type, pattern: ^Node) -> ^Type {
	pattern_elements := ast.nodes(pattern.data.(ast.List_Node).list)
	tuple := iface(type_target(type)).tuple
	if tuple.combined_flags & EF_Variable != 0 || get_type_reference_arity(type) >= len(pattern_elements) { return type }
	element_types := make([dynamic]^Type, c.allocator)
	append(&element_types, ..get_element_types(c, type))
	element_flags := make([dynamic]Element_Flags, c.allocator)
	append(&element_flags, ..tuple.element_flags)
	for i in get_type_reference_arity(type) ..< len(pattern_elements) {
		e := pattern_elements[i]
		if i < len(pattern_elements) - 1 || !(e.kind == .Binding_Element && e.data.(ast.Variable_Like).dot_dot_dot_token != nil) {
			omitted := e.kind == .Omitted_Expression
			append(&element_types, !omitted && has_default_value(e) ? get_type_from_binding_element(c, e, false, false) : c.any_type)
			append(&element_flags, EF_Optional)
			if !omitted && !has_default_value(e) { report_implicit_any(c, e, c.any_type) }
		}
	}
	return create_tuple_type(c, element_types[:], element_flags[:], tuple.readonly)
}

widen_type_inferred_from_initializer :: proc(c: ^Checker, declaration: ^Node, type: ^Type) -> ^Type {
	widened := get_widened_literal_type_for_initializer(c, declaration, type)
	if ast.is_in_js_file(declaration) {
		if is_empty_literal_type(c, widened) {
			report_implicit_any(c, declaration, c.any_type)
			return c.any_type
		} else if is_empty_array_literal_type(c, widened) {
			report_implicit_any(c, declaration, c.any_array_type)
			return c.any_array_type
		}
	}
	return widened
}

is_declaration_readonly :: proc(c: ^Checker, declaration: ^Node) -> bool {
	return .Readonly in ast.get_effective_modifier_flags(declaration) && !ast.is_parameter_property_declaration(declaration, declaration.parent)
}

get_widened_literal_type_for_initializer :: proc(c: ^Checker, declaration: ^Node, type: ^Type) -> ^Type {
	if .Const in get_combined_node_flags_cached(c, declaration) || is_declaration_readonly(c, declaration) { return type }
	return get_widened_literal_type(c, type)
}

is_literal_of_contextual_type :: proc(c: ^Checker, candidate_type, contextual_type: ^Type) -> bool {
	if contextual_type == nil { return false }
	if contextual_type.flags & TF_Union_Or_Intersection != 0 {
		for t in union_types(contextual_type) { if is_literal_of_contextual_type(c, candidate_type, t) { return true } }
		return false
	}
	if contextual_type.flags & TF_Instantiable_Non_Primitive != 0 {
		constraint := get_base_constraint_of_type(c, contextual_type)
		if constraint == nil { constraint = c.unknown_type }
		return maybe_type_of_kind(c, constraint, TF_String) && maybe_type_of_kind(c, candidate_type, TF_String_Literal) ||
			maybe_type_of_kind(c, constraint, TF_Number) && maybe_type_of_kind(c, candidate_type, TF_Number_Literal) ||
			maybe_type_of_kind(c, constraint, TF_BigInt) && maybe_type_of_kind(c, candidate_type, TF_BigInt_Literal) ||
			maybe_type_of_kind(c, constraint, TF_ES_Symbol) && maybe_type_of_kind(c, candidate_type, TF_Unique_ES_Symbol) ||
			is_literal_of_contextual_type(c, candidate_type, constraint)
	}
	return contextual_type.flags & (TF_String_Literal | TF_Index | TF_Template_Literal | TF_String_Mapping) != 0 && maybe_type_of_kind(c, candidate_type, TF_String_Literal) ||
		contextual_type.flags & TF_Number_Literal != 0 && maybe_type_of_kind(c, candidate_type, TF_Number_Literal) ||
		contextual_type.flags & TF_BigInt_Literal != 0 && maybe_type_of_kind(c, candidate_type, TF_BigInt_Literal) ||
		contextual_type.flags & TF_Boolean_Literal != 0 && maybe_type_of_kind(c, candidate_type, TF_Boolean_Literal) ||
		contextual_type.flags & TF_Unique_ES_Symbol != 0 && maybe_type_of_kind(c, candidate_type, TF_Unique_ES_Symbol)
}

is_common_js_exported_expression :: proc(node: ^Node) -> bool {
	if !ast.is_in_js_file(node) { return false }
	p := node.parent
	return p.kind == .Binary_Expression && p.data.(ast.Binary).right == node && ast.get_assignment_declaration_kind(p) == .Module_Exports
}

check_expression_for_mutable_location :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode, force_tuple := false) -> ^Type {
	type := check_expression(c, node, check_mode, force_tuple)
	if is_const_context(c, node) || is_common_js_exported_expression(node) { return get_regular_type_of_literal_type(c, type) }
	if is_type_assertion(node) { return type }
	return get_widened_literal_like_type_for_contextual_type(c, type, instantiate_contextual_type(c, get_contextual_type(c, node, CTX_None), node, CTX_None))
}

check_property_assignment :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	d := node.data.(ast.Variable_Like)
	if d.name.kind == .Computed_Property_Name { check_computed_property_name(c, d.name) }
	return check_expression_for_mutable_location(c, d.initializer, check_mode)
}

check_object_literal_method :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	check_grammar_method(c, node)
	name := ast.get_name_of_declaration(node)
	if name != nil && name.kind == .Computed_Property_Name { check_computed_property_name(c, name) }
	uninstantiated_type := check_function_expression_or_object_literal_method(c, node, check_mode)
	return instantiate_type_with_single_generic_call_signature(c, node, uninstantiated_type, check_mode)
}

Infer_Contra_Ctx :: struct { inferences: []^Inference_Info }

instantiate_type_with_single_generic_call_signature :: proc(c: ^Checker, node: ^Node, type: ^Type, check_mode: Check_Mode) -> ^Type {
	if check_mode & (CM_Inferential | CM_Skip_Generic_Functions) == 0 { return type }
	call_signature := get_single_signature(c, type, .Call, true)
	construct_signature := get_single_signature(c, type, .Construct, true)
	signature := call_signature != nil ? call_signature : construct_signature
	if signature == nil || signature.type_parameters == nil { return type }
	contextual_type := get_apparent_type_of_contextual_type(c, node, CTX_No_Constraints)
	if contextual_type == nil { return type }
	contextual_signature := get_single_signature(c, get_non_nullable_type(c, contextual_type), call_signature != nil ? .Call : .Construct, false)
	if contextual_signature == nil || contextual_signature.type_parameters != nil { return type }
	if check_mode & CM_Skip_Generic_Functions != 0 {
		skipped_generic_function(c, node, check_mode)
		return c.any_function_type
	}
	ctx := get_inference_context(c, node)
	return_type := ctx.signature != nil ? get_return_type_of_signature(c, ctx.signature) : nil
	return_signature := return_type != nil ? get_single_call_or_construct_signature(c, return_type) : nil
	all_have_candidates := true
	for info in ctx.inferences { if !has_inference_candidates(info) { all_have_candidates = false; break } }
	if return_signature != nil && return_signature.type_parameters == nil && !all_have_candidates {
		unique_type_parameters := get_unique_type_parameters(c, ctx, signature.type_parameters)
		instantiated_signature := get_signature_instantiation_without_filling_in_type_arguments(c, signature, unique_type_parameters)
		inferences := make([]^Inference_Info, len(ctx.inferences), c.allocator)
		for info, i in ctx.inferences { inferences[i] = create_inference_info(info.type_parameter) }
		ic := Infer_Contra_Ctx{inferences}
		apply_to_parameter_types(c, instantiated_signature, contextual_signature, Type_Pair_Callback{func = proc(c: ^Checker, data: rawptr, s, t: ^Type) {
			infer_types(c, (cast(^Infer_Contra_Ctx)data).inferences, s, t, IP_None, true)
		}, data = &ic})
		any_candidates := false
		for info in inferences { if has_inference_candidates(info) { any_candidates = true; break } }
		if any_candidates {
			apply_to_return_types(c, instantiated_signature, contextual_signature, Type_Pair_Callback{func = proc(c: ^Checker, data: rawptr, s, t: ^Type) {
				infer_types(c, (cast(^Infer_Contra_Ctx)data).inferences, s, t)
			}, data = &ic})
			if !has_overlapping_inferences(ctx.inferences[:], inferences) {
				merge_inferences(ctx.inferences[:], inferences)
				combined := make([dynamic]^Type, c.allocator)
				append(&combined, ..ctx.inferred_type_parameters)
				append(&combined, ..unique_type_parameters)
				ctx.inferred_type_parameters = combined[:]
				return get_or_create_type_from_signature(c, instantiated_signature)
			}
		}
	}
	return get_or_create_type_from_signature(c, instantiate_signature_in_context_of(c, signature, contextual_signature, ctx))
}

has_overlapping_inferences :: proc(a, b: []^Inference_Info) -> bool {
	for i in 0 ..< len(a) {
		if has_inference_candidates(a[i]) && has_inference_candidates(b[i]) { return true }
	}
	return false
}

merge_inferences :: proc(target, source: []^Inference_Info) {
	for i in 0 ..< len(target) {
		if !has_inference_candidates(target[i]) && has_inference_candidates(source[i]) { target[i] = source[i] }
	}
}

has_type_parameter_by_name :: proc(type_parameters: []^Type, name: string) -> bool {
	for tp in type_parameters { if tp.symbol.escaped_name == name { return true } }
	return false
}

get_unique_type_parameters :: proc(c: ^Checker, ctx: ^Inference_Context, type_parameters: []^Type) -> []^Type {
	result := make([dynamic]^Type, c.allocator)
	old_type_parameters := make([dynamic]^Type, c.allocator)
	new_type_parameters := make([dynamic]^Type, c.allocator)
	for tp in type_parameters {
		name := tp.symbol.escaped_name
		if has_type_parameter_by_name(ctx.inferred_type_parameters, name) || has_type_parameter_by_name(result[:], name) {
			all := make([dynamic]^Type, c.allocator)
			append(&all, ..ctx.inferred_type_parameters)
			append(&all, ..result[:])
			new_name := get_unique_type_parameter_name(c, all[:], name)
			symbol := create_symbol(c, {.Type_Parameter}, new_name)
			new_type_parameter := create_type_parameter(c, symbol)
			type_param(new_type_parameter).target = tp
			append(&old_type_parameters, tp)
			append(&new_type_parameters, new_type_parameter)
			append(&result, new_type_parameter)
		} else {
			append(&result, tp)
		}
	}
	if len(new_type_parameters) > 0 {
		mapper := create_type_mapper(c, old_type_parameters[:], new_type_parameters[:])
		for tp in new_type_parameters { type_param(tp).mapper = mapper }
	}
	return result[:]
}

get_unique_type_parameter_name :: proc(c: ^Checker, type_parameters: []^Type, base_name: string) -> string {
	n := len(base_name)
	for n > 1 && base_name[n - 1] >= '0' && base_name[n - 1] <= '9' { n -= 1 }
	s := base_name[:n]
	for index := 1; true; index += 1 {
		augmented := fmt.aprintf("%s%d", s, index, allocator = c.allocator)
		if !has_type_parameter_by_name(type_parameters, augmented) { return augmented }
	}
	return ""
}

get_return_type_of_single_non_generic_call_signature :: proc(c: ^Checker, func_type: ^Type) -> ^Type {
	signature := get_single_call_signature(c, func_type)
	if signature != nil && signature.type_parameters == nil { return get_return_type_of_signature(c, signature) }
	return nil
}

get_return_type_of_single_non_generic_signature_of_call_chain :: proc(c: ^Checker, expr: ^Node) -> ^Type {
	e := ast.expression_of(expr)
	func_type := check_expression(c, e)
	non_optional_type := get_optional_expression_type(c, func_type, e)
	return_type := get_return_type_of_single_non_generic_call_signature(c, func_type)
	return return_type != nil ? propagate_optional_type_marker(c, return_type, expr, non_optional_type != func_type) : nil
}

get_type_of_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	quick_type := get_quick_type_of_expression(c, node)
	if quick_type != nil { return quick_type }
	if .Type_Cached in node.flags && c.flow_type_cache != nil {
		if cached, ok := c.flow_type_cache[node_id(node)]; ok && cached != nil { return cached }
	}
	start_invocation_count := c.flow_invocation_count
	type := check_expression(c, node, CM_Type_Only)
	if c.flow_invocation_count != start_invocation_count {
		if c.flow_type_cache == nil {
			c.flow_type_cache = new(map[u32]^Type, c.allocator)
			c.flow_type_cache^ = make(map[u32]^Type, c.allocator)
		}
		c.flow_type_cache[node_id(node)] = type
		node.flags += {.Type_Cached}
	}
	return type
}

get_quick_type_of_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	expr := ast.skip_parentheses_excluding_jsdoc_assertions(node)
	if ast.is_jsdoc_type_assertion(expr) {
		type := ast.get_jsdoc_type_assertion_type(expr)
		if !is_const_type_reference(type) { return get_type_from_type_node(c, type) }
	}
	expr = ast.skip_parentheses(node)
	if expr.kind == .Await_Expression {
		type := get_quick_type_of_expression(c, ast.expression_of(expr))
		return type != nil ? get_awaited_type(c, type) : nil
	}
	if expr.kind == .Call_Expression && ast.expression_of(expr).kind != .Super_Keyword && !ast.is_require_call(expr, true) && !is_symbol_or_symbol_for_call(c, expr) && !ast.is_import_call(expr) {
		if is_call_chain(expr) { return get_return_type_of_single_non_generic_signature_of_call_chain(c, expr) }
		return get_return_type_of_single_non_generic_call_signature(c, check_non_null_expression(c, ast.expression_of(expr)))
	} else if is_assertion_expression(expr) {
		type, _ := assertion_type_and_expression(expr)
		if !is_const_type_reference(type) { return get_type_from_type_node(c, type) }
	} else if ast.is_literal(node.kind) || node.kind == .True_Keyword || node.kind == .False_Keyword {
		return check_expression(c, node)
	}
	return nil
}

get_context_free_type_of_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.context_free_type != nil { return links.context_free_type }
	push_contextual_type(c, node, c.any_type, false)
	type := check_expression(c, node, CM_Skip_Context_Sensitive)
	links.context_free_type = type
	pop_contextual_type(c)
	return type
}

check_expression :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal, force_tuple := false) -> ^Type {
	save_current_node := c.current_node
	c.current_node = node
	c.instantiation_count = 0
	uninstantiated_type := check_expression_worker(c, node, check_mode, force_tuple)
	type := instantiate_type_with_single_generic_call_signature(c, node, uninstantiated_type, check_mode)
	if is_const_enum_object_type(type) { check_const_enum_access(c, node, type) }
	c.current_node = save_current_node
	return type
}

check_const_enum_access :: proc(c: ^Checker, node: ^Node, type: ^Type) {
	p := node.parent
	ok := p.kind == .Property_Access_Expression && ast.expression_of(p) == node ||
		p.kind == .Element_Access_Expression && ast.expression_of(p) == node ||
		(node.kind == .Identifier || node.kind == .Qualified_Name) && is_in_right_side_of_import_or_export_assignment(node) ||
		p.kind == .Type_Query && p.data.(ast.Type_Reference).name == node ||
		p.kind == .Export_Specifier
	if !ok {
		error(c, node, diag.const_enums_can_only_be_used_in_property_or_index_access_expressions_or_the_right_hand_side_of_an_import_declaration_or_export_assignment_or_type_query)
	}
	isolated := c.options.isolated_modules.? or_else false
	verbatim := c.options.verbatim_module_syntax.? or_else false
	if isolated || verbatim && ok && resolve_name(c, node, escaped_text_of(get_first_identifier(node)), {.Alias}, nil, false, true) == nil {
		const_enum_declaration := type.symbol.value_declaration
		if const_enum_declaration != nil && .Ambient in const_enum_declaration.flags && !is_valid_type_only_alias_use_site(node) {
			error(c, node, diag.Cannot_access_ambient_const_enums_when_0_is_enabled, isolated ? "isolatedModules" : "verbatimModuleSyntax")
		}
	}
}

is_in_right_side_of_import_or_export_assignment :: proc(node_in: ^Node) -> bool {
	node := node_in
	for node.parent.kind == .Qualified_Name { node = node.parent }
	return node.parent.kind == .Import_Equals_Declaration && node.parent.data.(ast.Declaration).body == node ||
		node.parent.kind == .Export_Assignment && ast.expression_of(node.parent) == node
}

check_parenthesized_expression :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	if len(node.jsdoc) > 0 {
		if is_jsdoc_satisfies_expression(node) {
			return check_satisfies_expression_worker(c, ast.expression_of(node), get_jsdoc_satisfies_type_node(node), check_mode)
		}
		if ast.is_jsdoc_type_assertion(node) {
			return check_assertion_worker(c, node, check_mode)
		}
	}
	return check_expression(c, ast.expression_of(node), check_mode)
}

is_jsdoc_satisfies_expression :: proc(node: ^Node) -> bool {
	return ast.is_in_js_file(node) && node.kind == .Parenthesized_Expression && len(node.jsdoc) > 0 &&
		ast.get_first_jsdoc_tag(node, .JSDoc_Satisfies_Tag) != nil
}

get_jsdoc_satisfies_type_node :: proc(node: ^Node) -> ^Node {
	tag := ast.get_first_jsdoc_tag(node, .JSDoc_Satisfies_Tag)
	if tag == nil { return nil }
	return ast.type_of_type_expression(tag.data.(ast.JSDoc_Tag).type_expression)
}

check_synthetic_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	if node.data.(ast.Synthetic).is_spread { return get_indexed_access_type(c, synthetic_type(node), c.number_type) }
	return synthetic_type(node)
}

check_expression_worker :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode, force_tuple: bool) -> ^Type {
	#partial switch node.kind {
	case .Identifier: return check_identifier(c, node, check_mode)
	case .Private_Identifier: return check_private_identifier_expression(c, node)
	case .This_Keyword: return check_this_expression(c, node)
	case .Super_Keyword: return check_super_expression(c, node)
	case .Null_Keyword: return c.null_widening_type
	case .No_Substitution_Template_Literal, .String_Literal:
		if has_skip_direct_inference_flag(c, node) { return c.blocked_string_type }
		return get_fresh_type_of_literal_type(c, get_string_literal_type(c, node.data.(ast.Literal).text))
	case .Numeric_Literal:
		check_grammar_numeric_literal(c, node)
		return get_fresh_type_of_literal_type(c, get_number_literal_type(c, string_to_number(node.data.(ast.Literal).text)))
	case .Big_Int_Literal:
		check_grammar_big_int_literal(c, node)
		return get_fresh_type_of_literal_type(c, get_big_int_literal_type(c, Pseudo_Big_Int{negative = false, base10_value = parse_pseudo_big_int(node.data.(ast.Literal).text)}))
	case .True_Keyword: return c.true_type
	case .False_Keyword: return c.false_type
	case .Template_Expression: return check_template_expression(c, node)
	case .Regular_Expression_Literal: return check_regular_expression_literal(c, node)
	case .Array_Literal_Expression: return check_array_literal(c, node, check_mode, force_tuple)
	case .Object_Literal_Expression: return check_object_literal(c, node, check_mode)
	case .Property_Access_Expression: return check_property_access_expression(c, node, check_mode)
	case .Qualified_Name: return check_qualified_name(c, node, check_mode)
	case .Element_Access_Expression: return check_indexed_access(c, node, check_mode)
	case .Call_Expression:
		if ast.is_import_call(node) { return check_import_call_expression(c, node) }
		return check_call_expression(c, node, check_mode)
	case .New_Expression: return check_call_expression(c, node, check_mode)
	case .Tagged_Template_Expression: return check_tagged_template_expression(c, node)
	case .Parenthesized_Expression: return check_parenthesized_expression(c, node, check_mode)
	case .Class_Expression: return check_class_expression(c, node)
	case .Function_Expression, .Arrow_Function: return check_function_expression_or_object_literal_method(c, node, check_mode)
	case .Type_Of_Expression: return check_type_of_expression(c, node)
	case .Type_Assertion_Expression, .As_Expression: return check_assertion(c, node, check_mode)
	case .Non_Null_Expression: return check_non_null_assertion(c, node)
	case .Expression_With_Type_Arguments: return check_expression_with_type_arguments(c, node)
	case .Satisfies_Expression: return check_satisfies_expression(c, node)
	case .Meta_Property: return check_meta_property(c, node)
	case .Delete_Expression: return check_delete_expression(c, node)
	case .Void_Expression: return check_void_expression(c, node)
	case .Await_Expression: return check_await_expression(c, node)
	case .Prefix_Unary_Expression: return check_prefix_unary_expression(c, node)
	case .Postfix_Unary_Expression: return check_postfix_unary_expression(c, node)
	case .Binary_Expression: return check_binary_expression(c, node, check_mode)
	case .Conditional_Expression: return check_conditional_expression(c, node, check_mode)
	case .Spread_Element: return check_spread_expression(c, node, check_mode)
	case .Omitted_Expression: return c.undefined_widening_type
	case .Yield_Expression: return check_yield_expression(c, node)
	case .Synthetic_Expression: return check_synthetic_expression(c, node)
	case .Jsx_Expression: return check_jsx_expression(c, node, check_mode)
	case .Jsx_Element: return check_jsx_element(c, node, check_mode)
	case .Jsx_Self_Closing_Element: return check_jsx_self_closing_element(c, node, check_mode)
	case .Jsx_Fragment: return check_jsx_fragment(c, node)
	case .Jsx_Attributes: return check_jsx_attributes(c, node, check_mode)
	}
	return c.error_type
}
