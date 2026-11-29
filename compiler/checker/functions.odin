package checker

import "core:fmt"

import "../ast"
import diag "../diagnostics"

// Signature positions, contextual parameter assignment, decorators, return
// types from bodies and function expressions (TS checker.ts
// getTupleElementLabelFromBindingElement .. isAssignmentToReadonlyEntity).

get_tuple_element_label_from_binding_element :: proc(c: ^Checker, node: ^Node, index: int, element_flags: Element_Flags) -> string {
	d := node.data.(ast.Variable_Like)
	#partial switch d.name.kind {
	case .Identifier:
		name := ast.identifier_text(d.name)
		if d.dot_dot_dot_token != nil {
			return element_flags & EF_Variable != 0 ? name : fmt.aprintf("%s_%d", name, index, allocator = c.allocator)
		}
		return element_flags & EF_Fixed != 0 ? name : fmt.aprintf("%s_n", name, allocator = c.allocator)
	case .Array_Binding_Pattern:
		if d.dot_dot_dot_token != nil {
			elements := ast.list_of(d.name).nodes
			last_element: ^Node
			if len(elements) > 0 && elements[len(elements) - 1].kind == .Binding_Element { last_element = elements[len(elements) - 1] }
			has_rest := last_element != nil && last_element.data.(ast.Variable_Like).dot_dot_dot_token != nil
			element_count := len(elements) - (has_rest ? 1 : 0)
			if index < element_count {
				element := elements[index]
				if element.kind == .Binding_Element {
					return get_tuple_element_label_from_binding_element(c, element, index, element_flags)
				}
			} else if has_rest {
				return get_tuple_element_label_from_binding_element(c, last_element, index - element_count, element_flags)
			}
		}
	}
	return fmt.aprintf("arg_%d", index, allocator = c.allocator)
}

get_tuple_element_label :: proc(c: ^Checker, d: ^Node, index := 0, element_flags := EF_Fixed, rest_symbol: ^Symbol = nil) -> string {
	if d == nil {
		if rest_symbol != nil && rest_symbol.value_declaration != nil && rest_symbol.value_declaration.kind == .Parameter {
			return get_tuple_element_label_from_binding_element(c, rest_symbol.value_declaration, index, element_flags)
		}
		return fmt.aprintf("%s_%d", rest_symbol != nil ? rest_symbol.escaped_name : "arg", index, allocator = c.allocator)
	}
	return ast.identifier_text(ast.node_name(d))
}

signature_param_count :: proc(signature: ^Signature) -> int {
	return len(signature.parameters) - (signature_has_rest_parameter(signature) ? 1 : 0)
}

get_parameter_name_at_position :: proc(c: ^Checker, signature: ^Signature, pos: int, override_rest_type: ^Type = nil) -> string {
	param_count := signature_param_count(signature)
	if pos < param_count { return signature.parameters[pos].escaped_name }
	rest_parameter := param_count < len(signature.parameters) ? signature.parameters[param_count] : c.unknown_symbol
	rest_type := override_rest_type != nil ? override_rest_type : get_type_of_symbol(c, rest_parameter)
	if is_tuple_type(rest_type) {
		tuple := iface(type_target(rest_type)).tuple
		index := pos - param_count
		associated_name: ^Node
		if index < len(tuple.labeled_element_declarations) { associated_name = tuple.labeled_element_declarations[index] }
		return get_tuple_element_label(c, associated_name, index, tuple.element_flags[index], rest_parameter)
	}
	return rest_parameter.escaped_name
}

is_valid_declaration_for_tuple_label :: proc(d: ^Node) -> bool {
	return d.kind == .Named_Tuple_Member || d.kind == .Parameter && d.data.(ast.Variable_Like).name != nil && d.data.(ast.Variable_Like).name.kind == .Identifier
}

get_nameable_declaration_at_position :: proc(c: ^Checker, signature: ^Signature, pos: int) -> ^Node {
	param_count := signature_param_count(signature)
	if pos < param_count {
		decl := signature.parameters[pos].value_declaration
		return decl != nil && is_valid_declaration_for_tuple_label(decl) ? decl : nil
	}
	rest_parameter := param_count < len(signature.parameters) ? signature.parameters[param_count] : c.unknown_symbol
	rest_type := get_type_of_symbol(c, rest_parameter)
	if is_tuple_type(rest_type) {
		names := iface(type_target(rest_type)).tuple.labeled_element_declarations
		index := pos - param_count
		return index < len(names) ? names[index] : nil
	}
	vd := rest_parameter.value_declaration
	return vd != nil && is_valid_declaration_for_tuple_label(vd) ? vd : nil
}

get_type_at_position :: proc(c: ^Checker, signature: ^Signature, pos: int) -> ^Type {
	t := try_get_type_at_position(c, signature, pos)
	return t != nil ? t : c.any_type
}

try_get_type_at_position :: proc(c: ^Checker, signature: ^Signature, pos: int) -> ^Type {
	param_count := signature_param_count(signature)
	if pos < param_count { return get_type_of_parameter(c, signature.parameters[pos]) }
	if signature_has_rest_parameter(signature) {
		rest_type := get_type_of_symbol(c, signature.parameters[param_count])
		index := pos - param_count
		if !is_tuple_type(rest_type) || iface(type_target(rest_type)).tuple.combined_flags & EF_Variable != 0 || index < iface(type_target(rest_type)).tuple.fixed_length {
			return get_indexed_access_type(c, rest_type, get_number_literal_type(c, f64(index)))
		}
	}
	return nil
}

get_rest_type_at_position :: proc(c: ^Checker, source: ^Signature, pos: int, readonly := false) -> ^Type {
	parameter_count := get_parameter_count(c, source)
	min_argument_count := get_min_argument_count(c, source)
	rest_type := get_effective_rest_type(c, source)
	if rest_type != nil && pos >= parameter_count - 1 {
		return pos == parameter_count - 1 ? rest_type : create_array_type(c, get_indexed_access_type(c, rest_type, c.number_type))
	}
	types := make([dynamic]^Type, c.allocator)
	flags := make([dynamic]Element_Flags, c.allocator)
	names := make([dynamic]^Node, c.allocator)
	for i := pos; i < parameter_count; i += 1 {
		if rest_type == nil || i < parameter_count - 1 {
			append(&types, get_type_at_position(c, source, i))
			append(&flags, i < min_argument_count ? EF_Required : EF_Optional)
		} else {
			append(&types, rest_type)
			append(&flags, EF_Variadic)
		}
		append(&names, get_nameable_declaration_at_position(c, source, i))
	}
	return create_tuple_type(c, types[:], flags[:], readonly, names[:])
}

get_rest_or_any_type_at_position :: proc(c: ^Checker, source: ^Signature, pos: int) -> ^Type {
	rest_type := get_rest_type_at_position(c, source, pos)
	element_type := rest_type != nil ? get_element_type_of_array_type(c, rest_type) : nil
	return element_type != nil && is_type_any(element_type) ? c.any_type : rest_type
}

get_parameter_count :: proc(c: ^Checker, signature: ^Signature) -> int {
	length := len(signature.parameters)
	if signature_has_rest_parameter(signature) {
		rest_type := get_type_of_symbol(c, signature.parameters[length - 1])
		if is_tuple_type(rest_type) {
			tuple := iface(type_target(rest_type)).tuple
			return length + tuple.fixed_length - (tuple.combined_flags & EF_Variable != 0 ? 0 : 1)
		}
	}
	return length
}

accepts_void :: proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return t.flags & TF_Void != 0 }

get_min_argument_count :: proc(c: ^Checker, signature: ^Signature, flags := MACF_None) -> int {
	strong_arity_for_untyped_js := flags & MACF_Strong_Arity_For_Untyped_JS != 0
	void_is_non_optional := flags & MACF_Void_Is_Non_Optional != 0
	if void_is_non_optional || signature.resolved_min_argument_count < 0 {
		min_argument_count := -1
		if signature_has_rest_parameter(signature) {
			rest_type := get_type_of_symbol(c, signature.parameters[len(signature.parameters) - 1])
			if is_tuple_type(rest_type) {
				tuple := iface(type_target(rest_type)).tuple
				first_optional_index := -1
				for f, i in tuple.element_flags { if f & EF_Required == 0 { first_optional_index = i; break } }
				required_count := first_optional_index < 0 ? tuple.fixed_length : first_optional_index
				if required_count > 0 {
					min_argument_count = len(signature.parameters) - 1 + required_count
				}
			}
		}
		if min_argument_count < 0 {
			if !strong_arity_for_untyped_js && signature.flags & SIGF_Is_Untyped_Signature_In_JS_File != 0 { return 0 }
			min_argument_count = signature.min_argument_count
		}
		if void_is_non_optional { return min_argument_count }
		for i := min_argument_count - 1; i >= 0; i -= 1 {
			type := get_type_at_position(c, signature, i)
			if filter_type(c, type, accepts_void).flags & TF_Never != 0 { break }
			min_argument_count = i
		}
		signature.resolved_min_argument_count = min_argument_count
	}
	return signature.resolved_min_argument_count
}

has_effective_rest_parameter :: proc(c: ^Checker, signature: ^Signature) -> bool {
	if signature_has_rest_parameter(signature) {
		rest_type := get_type_of_symbol(c, signature.parameters[len(signature.parameters) - 1])
		return !is_tuple_type(rest_type) || iface(type_target(rest_type)).tuple.combined_flags & EF_Variable != 0
	}
	return false
}

get_effective_rest_type :: proc(c: ^Checker, signature: ^Signature) -> ^Type {
	if signature_has_rest_parameter(signature) {
		rest_type := get_type_of_symbol(c, signature.parameters[len(signature.parameters) - 1])
		if !is_tuple_type(rest_type) { return is_type_any(rest_type) ? c.any_array_type : rest_type }
		tuple := iface(type_target(rest_type)).tuple
		if tuple.combined_flags & EF_Variable != 0 { return slice_tuple_type(c, rest_type, tuple.fixed_length) }
	}
	return nil
}

get_non_array_rest_type :: proc(c: ^Checker, signature: ^Signature) -> ^Type {
	rest_type := get_effective_rest_type(c, signature)
	return rest_type != nil && !is_array_type(c, rest_type) && !is_type_any(rest_type) ? rest_type : nil
}

// isOptionalDeclaration (utilities.ts): only an explicit `?` makes a declaration optional
is_optional_declaration :: proc(c: ^Checker, declaration: ^Node) -> bool {
	#partial switch declaration.kind {
	case .Property_Declaration, .Property_Signature:
		return ast.question_token(declaration) != nil
	case .Parameter:
		return ast.question_token(declaration) != nil || is_jsdoc_optional_parameter(declaration)
	case .JSDoc_Property_Tag, .JSDoc_Parameter_Tag:
		return is_optional_jsdoc_property_like_tag(declaration)
	}
	return false
}

is_optional_jsdoc_property_like_tag :: proc(node: ^Node) -> bool {
	if node.kind != .JSDoc_Property_Tag && node.kind != .JSDoc_Parameter_Tag { return false }
	d := node.data.(ast.JSDoc_Tag)
	if d.is_bracketed { return true }
	t := ast.type_of_type_expression(d.type_expression)
	return t != nil && t.kind == .JSDoc_Optional_Type
}

// is_jsdoc_optional_parameter: TS isJSDocOptionalParameter.
is_jsdoc_optional_parameter :: proc(node: ^Node) -> bool {
	if !ast.is_in_js_file(node) { return false }
	t := node.data.(ast.Variable_Like).type
	if t != nil && t.kind == .JSDoc_Optional_Type { return true }
	for tag in ast.get_jsdoc_parameter_tags(node) {
		if is_optional_jsdoc_property_like_tag(tag) { return true }
	}
	return false
}

infer_from_annotated_parameters_and_return :: proc(c: ^Checker, signature, ctx: ^Signature, inference_context: ^Inference_Context) {
	n := signature_param_count(signature)
	for i in 0 ..< n {
		declaration := signature.parameters[i].value_declaration
		type_node := ast.get_effective_type_annotation_node(declaration)
		if type_node != nil {
			source := add_optionality(c, get_type_from_type_node(c, type_node), false, is_optional_declaration(c, declaration))
			target := get_type_at_position(c, ctx, i)
			infer_types(c, inference_context.inferences[:], source, target)
		}
	}
	type_node := signature.declaration != nil ? ast.get_effective_return_type_node(signature.declaration) : nil
	if type_node != nil {
		infer_types(c, inference_context.inferences[:], get_type_from_type_node(c, type_node), get_return_type_of_signature(c, ctx))
	}
}

assign_contextual_parameter_types :: proc(c: ^Checker, signature, ctx: ^Signature) {
	if ctx.type_parameters != nil {
		if signature.type_parameters == nil {
			signature.type_parameters = ctx.type_parameters
		} else {
			return
		}
	}
	if ctx.this_parameter != nil {
		parameter := signature.this_parameter
		if parameter == nil || parameter.value_declaration != nil && parameter.value_declaration.data.(ast.Variable_Like).type == nil {
			if parameter == nil {
				signature.this_parameter = create_symbol_with_type(c, ctx.this_parameter, nil)
			}
			assign_parameter_type(c, signature.this_parameter, get_type_of_symbol(c, ctx.this_parameter))
		}
	}
	n := signature_param_count(signature)
	for i in 0 ..< n {
		parameter := signature.parameters[i]
		declaration := parameter.value_declaration
		if ast.get_effective_type_annotation_node(declaration) == nil {
			type := try_get_type_at_position(c, ctx, i)
			if type != nil && declaration.data.(ast.Variable_Like).initializer != nil {
				initializer_type := check_declaration_initializer(c, declaration, CM_Normal)
				if !is_type_assignable_to(c, initializer_type, type) {
					initializer_type = widen_type_inferred_from_initializer(c, declaration, initializer_type)
					if is_type_assignable_to(c, type, initializer_type) { type = initializer_type }
				}
			}
			assign_parameter_type(c, parameter, type)
		}
	}
	if signature_has_rest_parameter(signature) {
		parameter := signature.parameters[len(signature.parameters) - 1]
		ok := parameter.value_declaration != nil ? ast.get_effective_type_annotation_node(parameter.value_declaration) == nil : get_check_flags(parameter) & CF_Deferred_Type != 0
		if ok {
			assign_parameter_type(c, parameter, get_rest_type_at_position(c, ctx, n))
		}
	}
}

assign_non_contextual_parameter_types :: proc(c: ^Checker, signature: ^Signature) {
	if signature.this_parameter != nil { assign_parameter_type(c, signature.this_parameter) }
	for parameter in signature.parameters { assign_parameter_type(c, parameter) }
}

assign_parameter_type :: proc(c: ^Checker, parameter: ^Symbol, contextual_type: ^Type = nil) {
	links := get_symbol_links(c, parameter)
	if links.type == nil {
		declaration := parameter.value_declaration
		t := contextual_type
		if t == nil {
			t = declaration != nil ? get_widened_type_for_variable_like_declaration(c, declaration, true) : get_type_of_symbol(c, parameter)
		}
		is_optional := declaration != nil && declaration.data.(ast.Variable_Like).initializer == nil && is_optional_declaration(c, declaration)
		links.type = add_optionality(c, t, false, is_optional)
		if declaration != nil {
			name := declaration.data.(ast.Variable_Like).name
			if name.kind != .Identifier {
				if links.type == c.unknown_type { links.type = get_type_from_binding_pattern(c, name) }
				assign_binding_element_types(c, name, links.type)
			}
		}
	}
}

assign_binding_element_types :: proc(c: ^Checker, pattern: ^Node, parent_type: ^Type) {
	for element in ast.list_of(pattern).nodes {
		if element.kind == .Omitted_Expression { continue }
		type := get_binding_element_type_from_parent_type(c, element, parent_type, false)
		name := element.data.(ast.Variable_Like).name
		if name.kind == .Identifier {
			get_symbol_links(c, get_symbol_of_declaration(c, element)).type = type
		} else {
			assign_binding_element_types(c, name, type)
		}
	}
}

// ---------------------------------------------------------------------------
// Decorators

get_parent_type_of_class_element :: proc(c: ^Checker, node: ^Node) -> ^Type {
	class_symbol := get_symbol_of_node(c, node.parent)
	return ast.is_static(node) ? get_type_of_symbol(c, class_symbol) : get_declared_type_of_symbol(c, class_symbol)
}

get_class_element_property_key_type :: proc(c: ^Checker, element: ^Node) -> ^Type {
	name := ast.node_name(element)
	#partial switch name.kind {
	case .Identifier, .Private_Identifier:
		return get_string_literal_type(c, ast.identifier_text(name))
	case .Numeric_Literal, .String_Literal:
		return get_string_literal_type(c, ast.get_text_of_identifier_or_literal(name))
	case .Computed_Property_Name:
		name_type := check_computed_property_name(c, name)
		return is_type_assignable_to_kind(c, name_type, TF_ES_Symbol_Like) ? name_type : c.string_type
	}
	return c.string_type
}

create_typed_property_descriptor_type :: proc(c: ^Checker, property_type: ^Type) -> ^Type {
	return create_type_from_generic_global_type(c, get_global_typed_property_descriptor_type(c), {property_type})
}

create_call_signature :: proc(c: ^Checker, type_parameters: []^Type, this_parameter: ^Symbol, parameters: []^Symbol, return_type: ^Type, type_predicate: ^Type_Predicate = nil, min_argument_count := -1, flags := SIGF_None) -> ^Signature {
	mac := min_argument_count >= 0 ? min_argument_count : len(parameters)
	return create_signature(c, nil, type_parameters, this_parameter, parameters, return_type, type_predicate, mac, flags)
}

get_legacy_decorator_call_signature :: proc(c: ^Checker, decorator: ^Node) -> ^Signature {
	parent := decorator.parent
	links := get_node_links(c, parent)
	if links.decorator_signature == nil {
		links.decorator_signature = c.any_signature
		#partial switch parent.kind {
		case .Class_Declaration, .Class_Expression:
			target_type := get_type_of_symbol(c, get_symbol_of_declaration(c, parent))
			target_param := create_parameter(c, "target", target_type)
			links.decorator_signature = create_call_signature(c, nil, nil, {target_param}, get_union_type(c, {target_type, c.void_type}))
		case .Parameter:
			fn := parent.parent
			if !(fn.kind == .Constructor) && !((fn.kind == .Method_Declaration || fn.kind == .Set_Accessor) && ast.is_class_like(fn.parent)) { break }
			if get_this_parameter(fn) == parent { break }
			index := index_of_node(ast.parameters_of(fn), parent) - (get_this_parameter(fn) != nil ? 1 : 0)
			target_type := fn.kind == .Constructor ? get_type_of_symbol(c, get_symbol_of_declaration(c, fn.parent)) : get_parent_type_of_class_element(c, fn)
			key_type := fn.kind == .Constructor ? c.undefined_type : get_class_element_property_key_type(c, fn)
			index_type := get_number_literal_type(c, f64(index))
			links.decorator_signature = create_call_signature(c, nil, nil, {create_parameter(c, "target", target_type), create_parameter(c, "propertyKey", key_type), create_parameter(c, "parameterIndex", index_type)}, c.void_type)
		case .Method_Declaration, .Get_Accessor, .Set_Accessor, .Property_Declaration:
			if !ast.is_class_like(parent.parent) { break }
			target_param := create_parameter(c, "target", get_parent_type_of_class_element(c, parent))
			key_param := create_parameter(c, "propertyKey", get_class_element_property_key_type(c, parent))
			node_type := get_type_of_symbol(c, get_symbol_of_declaration(c, parent))
			return_type := parent.kind == .Property_Declaration ? c.void_type : create_typed_property_descriptor_type(c, node_type)
			has_prop_desc := parent.kind != .Property_Declaration || ast.has_syntactic_modifier(parent, .Accessor)
			if has_prop_desc {
				descriptor_param := create_parameter(c, "descriptor", create_typed_property_descriptor_type(c, node_type))
				links.decorator_signature = create_call_signature(c, nil, nil, {target_param, key_param, descriptor_param}, get_union_type(c, {return_type, c.void_type}))
			} else {
				links.decorator_signature = create_call_signature(c, nil, nil, {target_param, key_param}, get_union_type(c, {return_type, c.void_type}))
			}
		}
	}
	return links.decorator_signature == c.any_signature ? nil : links.decorator_signature
}

get_decorator_call_signature :: proc(c: ^Checker, decorator: ^Node) -> ^Signature {
	if c.legacy_decorators { return get_legacy_decorator_call_signature(c, decorator) }
	return get_es_decorator_call_signature(c, decorator)
}

// ---------------------------------------------------------------------------
// Return types from bodies

create_new_target_expression_type :: proc(c: ^Checker, target_type: ^Type) -> ^Type {
	symbol := create_symbol(c, {}, "NewTargetExpression")
	target_property_symbol := create_symbol(c, {.Property}, "target", CF_Readonly)
	target_property_symbol.parent = symbol
	get_symbol_links(c, target_property_symbol).type = target_type
	members := ast.symbol_table_make(c.allocator)
	ast.symbol_table_set(members, "target", target_property_symbol)
	symbol.members = members
	return create_anonymous_type(c, symbol, members, nil, nil, nil)
}

get_return_type_from_body :: proc(c: ^Checker, fn: ^Node, check_mode := CM_Normal) -> ^Type {
	body := ast.body_of(fn)
	if body == nil { return c.error_type }
	function_flags := get_function_flags(fn)
	is_async := function_flags & FF_Async != 0
	is_generator := function_flags & FF_Generator != 0
	return_type, yield_type, next_type: ^Type
	fallback_return_type := c.void_type
	if body.kind != .Block {
		return_type = check_expression_cached(c, body, check_mode & ~CM_Skip_Generic_Functions)
		if is_async {
			return_type = unwrap_awaited_type(c, check_awaited_type(c, return_type, false, fn, diag.The_return_type_of_an_async_function_must_either_be_a_valid_promise_or_must_not_contain_a_callable_then_member))
		}
	} else if is_generator {
		return_types, ok := check_and_aggregate_return_expression_types(c, fn, check_mode)
		if !ok {
			fallback_return_type = c.never_type
		} else if len(return_types) > 0 {
			return_type = get_union_type(c, return_types, .Subtype)
		}
		yield_types, next_types := check_and_aggregate_yield_operand_types(c, fn, check_mode)
		yield_type = len(yield_types) > 0 ? get_union_type(c, yield_types, .Subtype) : nil
		next_type = len(next_types) > 0 ? get_intersection_type(c, next_types) : nil
	} else {
		types, ok := check_and_aggregate_return_expression_types(c, fn, check_mode)
		if !ok {
			return function_flags & FF_Async != 0 ? create_promise_return_type(c, fn, c.never_type) : c.never_type
		}
		if len(types) == 0 {
			contextual_return_type := get_contextual_return_type(c, fn, CTX_None)
			rt := c.void_type
			if contextual_return_type != nil {
				u := unwrap_return_type(c, contextual_return_type, function_flags)
				if u == nil { u = c.void_type }
				if u.flags & TF_Undefined != 0 { rt = c.undefined_type }
			}
			return function_flags & FF_Async != 0 ? create_promise_return_type(c, fn, rt) : rt
		}
		return_type = get_union_type(c, types, .Subtype)
	}
	if return_type != nil || yield_type != nil || next_type != nil {
		if yield_type != nil { report_errors_from_widening(c, fn, yield_type, .Generator_Yield) }
		if return_type != nil { report_errors_from_widening(c, fn, return_type, .Function_Return) }
		if next_type != nil { report_errors_from_widening(c, fn, next_type, .Generator_Next) }
		if return_type != nil && is_unit_type(return_type) || yield_type != nil && is_unit_type(yield_type) || next_type != nil && is_unit_type(next_type) {
			contextual_signature := get_contextual_signature_for_function_like_declaration(c, fn)
			contextual_type: ^Type
			if contextual_signature != nil {
				if contextual_signature == get_signature_from_declaration(c, fn) {
					contextual_type = is_generator ? nil : return_type
				} else {
					contextual_type = instantiate_contextual_type(c, get_return_type_of_signature(c, contextual_signature), fn, CTX_None)
				}
			}
			if is_generator {
				yield_type = get_widened_literal_like_type_for_contextual_iteration_type_if_needed(c, yield_type, contextual_type, .Yield, is_async)
				return_type = get_widened_literal_like_type_for_contextual_iteration_type_if_needed(c, return_type, contextual_type, .Return, is_async)
				next_type = get_widened_literal_like_type_for_contextual_iteration_type_if_needed(c, next_type, contextual_type, .Next, is_async)
			} else {
				return_type = get_widened_literal_like_type_for_contextual_return_type_if_needed(c, return_type, contextual_type, is_async)
			}
		}
		if yield_type != nil { yield_type = get_widened_type(c, yield_type) }
		if return_type != nil { return_type = get_widened_type(c, return_type) }
		if next_type != nil { next_type = get_widened_type(c, next_type) }
	}
	if is_generator {
		nt := next_type
		if nt == nil { nt = get_contextual_iteration_type(c, .Next, fn) }
		if nt == nil { nt = c.unknown_type }
		return create_generator_type(c, yield_type != nil ? yield_type : c.never_type, return_type != nil ? return_type : fallback_return_type, nt, is_async)
	}
	rt := return_type != nil ? return_type : fallback_return_type
	return is_async ? create_promise_type(c, rt) : rt
}

push_if_unique :: proc(list: ^[dynamic]^Type, t: ^Type) {
	for x in list^ { if x == t { return } }
	append(list, t)
}

for_each_yield_expression :: proc(body: ^Node, visit: proc(node: ^Node, user: rawptr), user: rawptr) {
	Ctx :: struct { visit: proc(node: ^Node, user: rawptr), user: rawptr }
	ctx := Ctx{visit, user}
	traverse :: proc(node: ^Node, user: rawptr) -> bool {
		x := cast(^Ctx)user
		#partial switch node.kind {
		case .Yield_Expression:
			x.visit(node, x.user)
			operand := node.data.(ast.Pair).second
			if operand != nil { traverse(operand, user) }
			return false
		case .Enum_Declaration, .Interface_Declaration, .Module_Declaration, .Type_Alias_Declaration:
			return false
		}
		if ast.is_function_like(node) {
			name := ast.node_name(node)
			if name != nil && name.kind == .Computed_Property_Name { traverse(ast.expression_of(name), user) }
		} else if !ast.is_part_of_type_node(node) {
			ast.for_each_child(node, traverse, user)
		}
		return false
	}
	traverse(body, &ctx)
}

Yield_Aggregate_Ctx :: struct {
	c: ^Checker,
	check_mode: Check_Mode,
	is_async: bool,
	yield_types, next_types: [dynamic]^Type,
}

check_and_aggregate_yield_operand_types :: proc(c: ^Checker, fn: ^Node, check_mode: Check_Mode) -> (yield_types, next_types: []^Type) {
	ctx := Yield_Aggregate_Ctx{c = c, check_mode = check_mode, is_async = get_function_flags(fn) & FF_Async != 0}
	ctx.yield_types = make([dynamic]^Type, c.allocator)
	ctx.next_types = make([dynamic]^Type, c.allocator)
	for_each_yield_expression(ast.body_of(fn), proc(yield_expression: ^Node, user: rawptr) {
		x := cast(^Yield_Aggregate_Ctx)user
		c := x.c
		p := yield_expression.data.(ast.Pair)
		yield_expression_type := p.second != nil ? check_expression(c, p.second, x.check_mode) : c.undefined_widening_type
		if t := get_yielded_type_of_yield_expression(c, yield_expression, yield_expression_type, c.any_type, x.is_async); t != nil {
			push_if_unique(&x.yield_types, t)
		}
		next_type: ^Type
		if p.first != nil {
			iteration_types := get_iteration_types_of_iterable(c, yield_expression_type, x.is_async ? IU_Async_Yield_Star : IU_Yield_Star, p.second)
			next_type = iteration_types != nil ? iteration_types.next_type : nil
		} else {
			next_type = get_contextual_type(c, yield_expression, CTX_None)
		}
		if next_type != nil { push_if_unique(&x.next_types, next_type) }
	}, &ctx)
	return ctx.yield_types[:], ctx.next_types[:]
}

get_yielded_type_of_yield_expression :: proc(c: ^Checker, node: ^Node, expression_type, sent_type: ^Type, is_async: bool) -> ^Type {
	if expression_type == c.silent_never_type { return c.silent_never_type }
	p := node.data.(ast.Pair)
	error_node := p.second != nil ? p.second : node
	yielded_type := p.first != nil ? check_iterated_type_or_element_type(c, is_async ? IU_Async_Yield_Star : IU_Yield_Star, expression_type, sent_type, error_node) : expression_type
	if !is_async { return yielded_type }
	return get_awaited_type(c, yielded_type, error_node, p.first != nil ? diag.Type_of_iterated_elements_of_a_yield_Asterisk_operand_must_either_be_a_valid_promise_or_must_not_contain_a_callable_then_member : diag.Type_of_yield_operand_in_an_async_generator_must_either_be_a_valid_promise_or_must_not_contain_a_callable_then_member)
}

is_exhaustive_switch_statement :: proc(c: ^Checker, node: ^Node) -> bool {
	links := get_node_links(c, node)
	if v, ok := links.is_exhaustive.?; ok {
		if v == 0 {
			links.is_exhaustive = 1
			return false
		}
		return v == 2
	}
	links.is_exhaustive = 0
	exhaustive := compute_exhaustive_switch_statement(c, node)
	if v, _ := links.is_exhaustive.?; v == 0 {
		links.is_exhaustive = exhaustive ? 2 : 1
	}
	return exhaustive
}

Facts_Ctx :: struct { facts: Type_Facts }

compute_exhaustive_switch_statement :: proc(c: ^Checker, node: ^Node) -> bool {
	expression := node.data.(ast.Pair).first
	if expression.kind == .Type_Of_Expression {
		witnesses, ok := get_switch_clause_type_of_witnesses(c, node)
		if !ok { return false }
		operand_constraint := get_base_constraint_or_type(c, check_expression_cached(c, ast.expression_of(expression)))
		not_equal_facts := get_not_equal_facts_from_typeof_switch(0, 0, witnesses)
		if operand_constraint.flags & TF_Any_Or_Unknown != 0 {
			return TFA_All_Typeof_NE & not_equal_facts == TFA_All_Typeof_NE
		}
		ctx := Facts_Ctx{not_equal_facts}
		return !some_type(c, operand_constraint, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
			f := (cast(^Facts_Ctx)data).facts
			return get_type_facts(c, t, f) == f
		}, &ctx)
	}
	type := get_base_constraint_or_type(c, check_expression_cached(c, expression))
	if !is_literal_type(type) { return false }
	switch_types := get_switch_clause_types(c, node)
	if len(switch_types) == 0 { return false }
	for t in switch_types { if is_neither_unit_type_nor_never(t) { return false } }
	return each_type_contained_in(map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_regular_type_of_literal_type(c, t) }), switch_types)
}

function_has_implicit_return :: proc(c: ^Checker, fn: ^Node) -> bool {
	#partial switch d in fn.data {
	case ast.Function_Like:
		return d.end_flow_node != nil && is_reachable_flow_node(c, d.end_flow_node)
	}
	return false
}

Return_Aggregate_Ctx :: struct {
	c: ^Checker,
	fn: ^Node,
	check_mode: Check_Mode,
	function_flags: int,
	aggregated_types: [dynamic]^Type,
	has_return_with_no_expression, has_return_of_type_never: bool,
}

// check_and_aggregate_return_expression_types: ok=false means the function
// returns never (TS `undefined`), an empty slice means void.
check_and_aggregate_return_expression_types :: proc(c: ^Checker, fn: ^Node, check_mode: Check_Mode) -> ([]^Type, bool) {
	ctx := Return_Aggregate_Ctx{c = c, fn = fn, check_mode = check_mode, function_flags = get_function_flags(fn)}
	ctx.aggregated_types = make([dynamic]^Type, c.allocator)
	ctx.has_return_with_no_expression = function_has_implicit_return(c, fn)
	ast.for_each_return_statement(ast.body_of(fn), proc(return_statement: ^Node, user: rawptr) -> bool {
		x := cast(^Return_Aggregate_Ctx)user
		c := x.c
		expr := ast.expression_of(return_statement)
		if expr == nil {
			x.has_return_with_no_expression = true
			return false
		}
		expr = ast.skip_parentheses_excluding_jsdoc_assertions(expr)
		if x.function_flags & FF_Async != 0 && expr.kind == .Await_Expression {
			expr = ast.skip_parentheses_excluding_jsdoc_assertions(ast.expression_of(expr))
		}
		if expr.kind == .Call_Expression {
			callee := ast.expression_of(expr)
			if callee.kind == .Identifier && check_expression_cached(c, callee).symbol == get_merged_symbol(c, x.fn.symbol) &&
			   (!is_function_expression_or_arrow_function(x.fn.symbol.value_declaration) || is_constant_reference(c, callee)) {
				x.has_return_of_type_never = true
				return false
			}
		}
		type := check_expression_cached(c, expr, x.check_mode & ~CM_Skip_Generic_Functions)
		if x.function_flags & FF_Async != 0 {
			type = unwrap_awaited_type(c, check_awaited_type(c, type, false, x.fn, diag.The_return_type_of_an_async_function_must_either_be_a_valid_promise_or_must_not_contain_a_callable_then_member))
		}
		if type.flags & TF_Never != 0 { x.has_return_of_type_never = true }
		push_if_unique(&x.aggregated_types, type)
		return false
	}, &ctx)
	if len(ctx.aggregated_types) == 0 && !ctx.has_return_with_no_expression && (ctx.has_return_of_type_never || may_return_never(fn)) {
		return nil, false
	}
	if c.strict_null_checks && len(ctx.aggregated_types) > 0 && ctx.has_return_with_no_expression {
		skip := false
		if is_js_constructor(c, fn) {
			for t in ctx.aggregated_types { if t.symbol == fn.symbol { skip = true; break } }
		}
		if !skip { push_if_unique(&ctx.aggregated_types, c.undefined_type) }
	}
	return ctx.aggregated_types[:], true
}

is_function_expression_or_arrow_function :: proc(n: ^Node) -> bool {
	return n != nil && (n.kind == .Function_Expression || n.kind == .Arrow_Function)
}

may_return_never :: proc(fn: ^Node) -> bool {
	#partial switch fn.kind {
	case .Function_Expression, .Arrow_Function: return true
	case .Method_Declaration: return fn.parent.kind == .Object_Literal_Expression
	}
	return false
}

Single_Return_Ctx :: struct { single_return: ^Node }

get_type_predicate_from_body :: proc(c: ^Checker, fn: ^Node) -> ^Type_Predicate {
	#partial switch fn.kind {
	case .Constructor, .Get_Accessor, .Set_Accessor: return nil
	}
	if get_function_flags(fn) != FF_Normal { return nil }
	body := ast.body_of(fn)
	ctx: Single_Return_Ctx
	if body != nil && body.kind != .Block {
		ctx.single_return = body
	} else {
		bailed_early := ast.for_each_return_statement(body, proc(rs: ^Node, user: rawptr) -> bool {
			x := cast(^Single_Return_Ctx)user
			e := ast.expression_of(rs)
			if x.single_return != nil || e == nil { return true }
			x.single_return = e
			return false
		}, &ctx)
		if bailed_early || ctx.single_return == nil || function_has_implicit_return(c, fn) { return nil }
	}
	return check_if_expression_refines_any_parameter(c, fn, ctx.single_return)
}

check_if_expression_refines_any_parameter :: proc(c: ^Checker, fn: ^Node, expr_in: ^Node) -> ^Type_Predicate {
	expr := ast.skip_parentheses_excluding_jsdoc_assertions(expr_in)
	return_type := check_expression_cached(c, expr)
	if return_type.flags & TF_Boolean == 0 { return nil }
	for param, i in ast.parameters_of(fn).nodes {
		init_type := get_type_of_symbol(c, param.symbol)
		pd := param.data.(ast.Variable_Like)
		if init_type == nil || init_type.flags & TF_Boolean != 0 || pd.name.kind != .Identifier || is_symbol_assigned(c, param.symbol) || pd.dot_dot_dot_token != nil {
			continue
		}
		true_type := check_if_expression_refines_parameter(c, fn, expr, param, init_type)
		if true_type != nil {
			return create_type_predicate(c, .Identifier, ast.identifier_text(pd.name), i, true_type)
		}
	}
	return nil
}

new_checker_flow_node :: proc(c: ^Checker, flags: ast.Flow_Flags, node: ^Node, antecedent: ^ast.Flow_Node) -> ^ast.Flow_Node {
	f := new(ast.Flow_Node, c.allocator)
	f.flags = flags
	f.node = node
	f.antecedent = antecedent
	return f
}

check_if_expression_refines_parameter :: proc(c: ^Checker, fn, expr, param: ^Node, init_type: ^Type) -> ^Type {
	antecedent := expr.flow_node
	if antecedent == nil && expr.parent.kind == .Return_Statement { antecedent = expr.parent.flow_node }
	if antecedent == nil { antecedent = new_checker_flow_node(c, {.Start}, nil, nil) }
	true_condition := new_checker_flow_node(c, {.True_Condition}, expr, antecedent)
	name := param.data.(ast.Variable_Like).name
	true_type := get_flow_type_of_reference(c, name, init_type, init_type, fn, true_condition)
	if true_type == init_type { return nil }
	false_condition := new_checker_flow_node(c, {.False_Condition}, expr, antecedent)
	false_subtype := get_reduced_type(c, get_flow_type_of_reference(c, name, init_type, true_type, fn, false_condition))
	return false_subtype.flags & TF_Never != 0 ? true_type : nil
}

Code_Paths_Ctx :: struct { fn: ^Node, return_type: ^Type }

check_all_code_paths_in_non_void_function_return_or_throw :: proc(c: ^Checker, fn: ^Node, return_type: ^Type) {
	ctx := new(Code_Paths_Ctx, c.allocator)
	ctx^ = {fn, return_type}
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		x := cast(^Code_Paths_Ctx)data
		fn := x.fn
		function_flags := get_function_flags(fn)
		type := x.return_type != nil ? unwrap_return_type(c, x.return_type, function_flags) : nil
		if type != nil && (maybe_type_of_kind(c, type, TF_Void) || type.flags & (TF_Any | TF_Undefined) != 0) { return }
		body := ast.body_of(fn)
		if fn.kind == .Method_Signature || body == nil || ast.node_is_missing(body) || body.kind != .Block || !function_has_implicit_return(c, fn) { return }
		has_explicit_return := .Has_Explicit_Return in fn.flags
		error_node := ast.get_effective_return_type_node(fn)
		if error_node == nil { error_node = fn }
		if type != nil && type.flags & TF_Never != 0 {
			error(c, error_node, diag.A_function_returning_never_cannot_have_a_reachable_end_point)
		} else if type != nil && !has_explicit_return {
			error(c, error_node, diag.A_function_whose_declared_type_is_neither_undefined_void_nor_any_must_return_a_value)
		} else if type != nil && c.strict_null_checks && !is_type_assignable_to(c, c.undefined_type, type) {
			error(c, error_node, diag.Function_lacks_ending_return_statement_and_return_type_does_not_include_undefined)
		} else if c.options.no_implicit_returns.? or_else false {
			if type == nil {
				if !has_explicit_return { return }
				inferred_return_type := get_return_type_of_signature(c, get_signature_from_declaration(c, fn))
				if is_unwrapped_return_type_undefined_void_or_any(c, fn, inferred_return_type) { return }
			}
			error(c, error_node, diag.Not_all_code_paths_return_a_value)
		}
	}, ctx)
}

check_function_expression_or_object_literal_method :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	check_node_deferred(c, node)
	if node.kind == .Function_Expression {
		check_collisions_for_declaration_name(c, node, ast.node_name(node))
	}
	if check_mode & CM_Skip_Context_Sensitive != 0 && is_context_sensitive(c, node) {
		if ast.get_effective_return_type_node(node) == nil && !has_context_sensitive_parameters(node) {
			contextual_signature := get_contextual_signature(c, node)
			if contextual_signature != nil && could_contain_type_variables(c, get_return_type_of_signature(c, contextual_signature)) {
				links := get_node_links(c, node)
				if links.context_free_type != nil { return links.context_free_type }
				return_type := get_return_type_from_body(c, node, check_mode)
				return_only_signature := create_signature(c, nil, nil, nil, nil, return_type, nil, 0, SIGF_Is_Non_Inferrable)
				return_only_type := create_anonymous_type(c, node.symbol, c.empty_symbols, clone_slice([]^Signature{return_only_signature}, c.allocator), nil, nil)
				return_only_type.object_flags |= OF_Non_Inferrable_Type
				links.context_free_type = return_only_type
				return return_only_type
			}
		}
		return c.any_function_type
	}
	has_grammar_error := check_grammar_function_like_declaration(c, node)
	if !has_grammar_error && node.kind == .Function_Expression {
		check_grammar_for_generator(c, node)
	}
	contextually_check_function_expression_or_object_literal_method(c, node, check_mode)
	return get_type_of_symbol(c, get_symbol_of_declaration(c, node))
}

contextually_check_function_expression_or_object_literal_method :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) {
	links := get_node_links(c, node)
	if links.flags & NCF_Context_Checked != 0 { return }
	contextual_signature := get_contextual_signature(c, node)
	if links.flags & NCF_Context_Checked != 0 { return }
	links.flags |= NCF_Context_Checked
	sigs := get_signatures_of_type(c, get_type_of_symbol(c, get_symbol_of_declaration(c, node)), .Call)
	if len(sigs) == 0 { return }
	signature := sigs[0]
	if is_context_sensitive(c, node) {
		if contextual_signature != nil {
			inference_context := get_inference_context(c, node)
			instantiated_contextual_signature: ^Signature
			if check_mode & CM_Inferential != 0 {
				infer_from_annotated_parameters_and_return(c, signature, contextual_signature, inference_context)
				rest_type := get_effective_rest_type(c, contextual_signature)
				if rest_type != nil && rest_type.flags & TF_Type_Parameter != 0 {
					instantiated_contextual_signature = instantiate_signature(c, contextual_signature, inference_context.non_fixing_mapper)
				}
			}
			if instantiated_contextual_signature == nil {
				instantiated_contextual_signature = inference_context != nil ? instantiate_signature(c, contextual_signature, inference_context.mapper) : contextual_signature
			}
			assign_contextual_parameter_types(c, signature, instantiated_contextual_signature)
		} else {
			assign_non_contextual_parameter_types(c, signature)
		}
	} else if contextual_signature != nil && node.data.(ast.Function_Like).type_parameters == nil && len(contextual_signature.parameters) > len(ast.parameters_of(node).nodes) {
		inference_context := get_inference_context(c, node)
		if check_mode & CM_Inferential != 0 {
			infer_from_annotated_parameters_and_return(c, signature, contextual_signature, inference_context)
		}
	}
	if contextual_signature != nil && get_return_type_from_annotation(c, node) == nil && signature.resolved_return_type == nil {
		return_type := get_return_type_from_body(c, node, check_mode)
		if signature.resolved_return_type == nil { signature.resolved_return_type = return_type }
	}
	check_signature_declaration(c, node)
}

check_function_expression_or_object_literal_method_deferred :: proc(c: ^Checker, node: ^Node) {
	function_flags := get_function_flags(node)
	return_type := get_return_type_from_annotation(c, node)
	check_all_code_paths_in_non_void_function_return_or_throw(c, node, return_type)
	body := ast.body_of(node)
	if body != nil {
		if ast.get_effective_return_type_node(node) == nil {
			get_return_type_of_signature(c, get_signature_from_declaration(c, node))
		}
		if body.kind == .Block {
			check_source_element(c, body)
		} else {
			expr_type := check_expression(c, body)
			return_or_promised_type := return_type != nil ? unwrap_return_type(c, return_type, function_flags) : nil
			if return_or_promised_type != nil {
				check_return_expression(c, node, return_or_promised_type, body, body, expr_type)
			}
		}
	}
}

check_arithmetic_operand_type :: proc(c: ^Checker, operand: ^Node, type: ^Type, message: Message, is_await_valid := false) -> bool {
	if !is_type_assignable_to(c, type, c.number_or_big_int_type) {
		awaited_type := is_await_valid ? get_awaited_type_of_promise(c, type) : nil
		error_and_maybe_suggest_await(c, operand, awaited_type != nil && is_type_assignable_to(c, awaited_type, c.number_or_big_int_type), message)
		return false
	}
	return true
}

is_readonly_assignment_declaration :: proc(c: ^Checker, d: ^Node) -> bool {
	if d.kind != .Call_Expression || !ast.is_bindable_object_define_property_call(d) { return false }
	args := d.data.(ast.Call).arguments.nodes
	object_lit_type := check_expression_cached(c, args[2])
	value_type := get_type_of_property_of_type(c, object_lit_type, "value")
	if value_type != nil {
		writable_prop := get_property_of_type(c, object_lit_type, "writable")
		writable_type := writable_prop != nil ? get_type_of_symbol(c, writable_prop) : nil
		if writable_type == nil || writable_type == c.false_type || writable_type == c.regular_false_type { return true }
		if writable_prop != nil && writable_prop.value_declaration != nil && writable_prop.value_declaration.kind == .Property_Assignment {
			raw_original_type := check_expression(c, writable_prop.value_declaration.data.(ast.Variable_Like).initializer)
			if raw_original_type == c.false_type || raw_original_type == c.regular_false_type { return true }
		}
		return false
	}
	return get_property_of_type(c, object_lit_type, "set") == nil
}

is_readonly_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	if get_check_flags(symbol) & CF_Readonly != 0 { return true }
	if .Property in symbol.flags && .Readonly in get_declaration_modifier_flags_from_symbol(c, symbol) { return true }
	if symbol.flags & ast.SYMBOL_VARIABLE != {} && get_declaration_node_flags_from_symbol(c, symbol) & NODE_FLAGS_CONSTANT != {} { return true }
	if symbol.flags & ast.SYMBOL_ACCESSOR != {} && .Set_Accessor not_in symbol.flags { return true }
	if .Enum_Member in symbol.flags { return true }
	for d in symbol.declarations { if is_readonly_assignment_declaration(c, d) { return true } }
	return false
}

is_assignment_to_readonly_entity :: proc(c: ^Checker, expr: ^Node, symbol: ^Symbol, assignment_kind: ast.Assignment_Kind) -> bool {
	if assignment_kind == .None { return false }
	if is_readonly_symbol(c, symbol) {
		if .Property in symbol.flags && ast.is_access_expression(expr) && ast.expression_of(expr).kind == .This_Keyword {
			ctor := get_control_flow_container(expr)
			if !(ctor != nil && (ctor.kind == .Constructor || is_js_constructor(c, ctor))) { return true }
			if symbol.value_declaration != nil {
				is_assignment_declaration := symbol.value_declaration.kind == .Binary_Expression
				is_local_property_declaration := ctor.parent == symbol.value_declaration.parent
				is_local_parameter_property := ctor == symbol.value_declaration.parent
				is_local_this_property_assignment := is_assignment_declaration && symbol.parent != nil && symbol.parent.value_declaration == ctor.parent
				is_local_this_property_assignment_constructor_function := is_assignment_declaration && symbol.parent != nil && symbol.parent.value_declaration == ctor
				return !(is_local_property_declaration || is_local_parameter_property || is_local_this_property_assignment || is_local_this_property_assignment_constructor_function)
			}
		}
		return true
	}
	if ast.is_access_expression(expr) {
		node := skip_parentheses(ast.expression_of(expr))
		if node.kind == .Identifier {
			s := get_node_links(c, node).resolved_symbol
			if s != nil && .Alias in s.flags {
				declaration := get_declaration_of_alias_symbol(c, s)
				return declaration != nil && declaration.kind == .Namespace_Import
			}
		}
	}
	return false
}
