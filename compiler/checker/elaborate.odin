package checker

// Error elaboration (elaborateError and friends) and best-match selection for
// union targets.

import "../ast"
import diag "../diagnostics"

// ---------------------------------------------------------------------------
// getBestMatchingType helpers

@(private = "file")
comparer_predicate :: proc(c: ^Checker, data: rawptr, s, t: ^Type) -> bool {
	cmp := cast(^Type_Comparer)data
	return cmp.func(c, cmp.data, s, t, false) != T_False
}

find_matching_discriminant_type :: proc(c: ^Checker, source, target: ^Type, is_related_to: Type_Comparer) -> ^Type {
	if target.flags & TF_Union != 0 && source.flags & (TF_Intersection | TF_Object) != 0 {
		if match := get_matching_union_constituent_for_type(c, target, source); match != nil {
			return match
		}
		source_properties := get_properties_of_type(c, source)
		if len(source_properties) > 0 {
			filtered := find_discriminant_properties(c, source_properties, target)
			if len(filtered) > 0 {
				discriminators := make([]Discriminator, len(filtered), c.allocator)
				for p, i in filtered {
					discriminators[i] = Discriminator{
						get_discriminating_type = proc(c: ^Checker, data: rawptr) -> ^Type { return get_type_of_symbol(c, cast(^Symbol)data) },
						data = p,
						property_name = p.escaped_name,
					}
				}
				cmp := new(Type_Comparer, c.allocator)
				cmp^ = is_related_to
				discriminated := discriminate_type_by_discriminable_items(c, target, discriminators, Type_Relation_Predicate{func = comparer_predicate, data = cmp})
				if discriminated != target {
					return discriminated
				}
			}
		}
	}
	return nil
}

find_matching_type_reference_or_type_alias_reference :: proc(c: ^Checker, source, union_target: ^Type) -> ^Type {
	source_object_flags := get_object_flags(source)
	if source_object_flags & (OF_Reference | OF_Anonymous) != 0 && union_target.flags & TF_Union != 0 {
		for target in union_types(union_target) {
			if target.flags & TF_Object != 0 {
				overlap := source_object_flags & get_object_flags(target)
				if overlap & OF_Reference != 0 {
					if type_target(source) == type_target(target) { return target }
					continue
				}
				if overlap & OF_Anonymous != 0 {
					if source.alias_symbol != nil && source.alias_symbol == target.alias_symbol { return target }
				}
			}
		}
	}
	return nil
}

find_best_type_for_object_literal :: proc(c: ^Checker, source, union_target: ^Type) -> ^Type {
	if get_object_flags(source) & OF_Object_Literal != 0 && union_target.flags & TF_Union_Or_Intersection != 0 {
		some_array_like := false
		for t in union_types(union_target) {
			if is_array_like_type(c, t) { some_array_like = true; break }
		}
		if some_array_like {
			for t in union_types(union_target) {
				if !is_array_like_type(c, t) { return t }
			}
		}
	}
	return nil
}

find_best_type_for_invokable :: proc(c: ^Checker, source, union_target: ^Type) -> ^Type {
	if union_target.flags & TF_Union_Or_Intersection == 0 { return nil }
	kind := Signature_Kind.Call
	has_signatures := len(get_signatures_of_type(c, source, kind)) > 0
	if !has_signatures {
		kind = .Construct
		has_signatures = len(get_signatures_of_type(c, source, kind)) > 0
	}
	if has_signatures {
		for t in union_types(union_target) {
			if len(get_signatures_of_type(c, t, kind)) > 0 { return t }
		}
	}
	return nil
}

find_most_overlappy_type :: proc(c: ^Checker, source, union_target: ^Type) -> ^Type {
	if union_target.flags & TF_Union_Or_Intersection == 0 { return nil }
	best_match: ^Type
	if source.flags & (TF_Primitive | TF_Instantiable_Primitive) == 0 {
		matching_count := 0
		for target in union_types(union_target) {
			if target.flags & (TF_Primitive | TF_Instantiable_Primitive) == 0 {
				pair := []^Type{get_index_type(c, source), get_index_type(c, target)}
				overlap := get_intersection_type(c, pair)
				if overlap.flags & TF_Index != 0 {
					return target
				} else if is_unit_type(overlap) || overlap.flags & TF_Union != 0 {
					n := 1
					if overlap.flags & TF_Union != 0 {
						n = 0
						for t in union_types(overlap) { if is_unit_type(t) { n += 1 } }
					}
					if n >= matching_count {
						best_match = target
						matching_count = n
					}
				}
			}
		}
	}
	return best_match
}

// ---------------------------------------------------------------------------
// elaborateError

@(private = "file")
last_error :: proc(out: ^Error_Output_Container) -> ^Diagnostic {
	return len(out.errors) > 0 ? out.errors[len(out.errors) - 1] : nil
}

elaborate_error :: proc(c: ^Checker, node: ^Node, source, target: ^Type, relation: ^Relation, head_message: Maybe(Message), containing_message_chain: ^Message_Chain_Thunk, error_output_container: ^Error_Output_Container) -> bool {
	if node == nil || is_or_has_generic_conditional(target) { return false }
	if !check_type_related_to(c, source, target, relation, nil) &&
	   elaborate_did_you_mean_to_call_or_construct(c, node, source, target, relation, head_message, containing_message_chain, error_output_container) {
		return true
	}
	#partial switch node.kind {
	case .As_Expression:
		if !is_const_assertion(node) { break }
		return elaborate_error(c, node.data.(ast.Pair).first, source, target, relation, head_message, containing_message_chain, error_output_container)
	case .Jsx_Expression:
		return elaborate_error(c, node.data.(ast.Pair).second, source, target, relation, head_message, containing_message_chain, error_output_container)
	case .Parenthesized_Expression:
		return elaborate_error(c, ast.expression_of(node), source, target, relation, head_message, containing_message_chain, error_output_container)
	case .Binary_Expression:
		b := node.data.(ast.Binary)
		#partial switch b.operator_token.kind {
		case .Equals_Token, .Comma_Token:
			return elaborate_error(c, b.right, source, target, relation, head_message, containing_message_chain, error_output_container)
		}
	case .Object_Literal_Expression:
		return elaborate_object_literal(c, node, source, target, relation, containing_message_chain, error_output_container)
	case .Array_Literal_Expression:
		return elaborate_array_literal(c, node, source, target, relation, containing_message_chain, error_output_container)
	case .Arrow_Function:
		return elaborate_arrow_function(c, node, source, target, relation, containing_message_chain, error_output_container)
	case .Jsx_Attributes:
		return elaborate_jsx_components(c, node, source, target, relation, containing_message_chain, error_output_container)
	}
	return false
}

@(private = "file")
elaborate_did_you_mean_to_call_or_construct :: proc(c: ^Checker, node: ^Node, source, target: ^Type, relation: ^Relation, head_message: Maybe(Message), containing_message_chain: ^Message_Chain_Thunk, error_output_container: ^Error_Output_Container) -> bool {
	call_signatures := get_signatures_of_type(c, source, .Call)
	construct_signatures := get_signatures_of_type(c, source, .Construct)
	for pass in 0 ..< 2 {
		signatures := pass == 0 ? construct_signatures : call_signatures
		found := false
		for s in signatures {
			return_type := get_return_type_of_signature(c, s)
			if return_type.flags & (TF_Any | TF_Never) == 0 && check_type_related_to(c, return_type, target, relation, nil) {
				found = true
				break
			}
		}
		if found {
			local: Error_Output_Container
			out := error_output_container != nil ? error_output_container : &local
			check_type_assignable_to(c, source, target, node, head_message, containing_message_chain, out)
			if d := last_error(out); d != nil {
				add_related_info(d, create_diagnostic_for_node(c, node, pass == 0 ? diag.Did_you_mean_to_use_new_with_this_expression : diag.Did_you_mean_to_call_this_expression))
			}
			return true
		}
	}
	return false
}

@(private = "file")
elaborate_arrow_function :: proc(c: ^Checker, node: ^Node, source, target: ^Type, relation: ^Relation, containing_message_chain: ^Message_Chain_Thunk, error_output_container: ^Error_Output_Container) -> bool {
	f := node.data.(ast.Function_Like)
	if f.body == nil || f.body.kind == .Block { return false }
	for p in ast.nodes(f.parameters) {
		if p.data.(ast.Variable_Like).type != nil { return false }
	}
	source_sig := get_single_call_signature(c, source)
	if source_sig == nil { return false }
	target_signatures := get_signatures_of_type(c, target, .Call)
	if len(target_signatures) == 0 { return false }
	return_expression := f.body
	source_return := get_return_type_of_signature(c, source_sig)
	returns := make([]^Type, len(target_signatures), c.allocator)
	for s, i in target_signatures { returns[i] = get_return_type_of_signature(c, s) }
	target_return := get_union_type(c, returns)
	if !check_type_related_to(c, source_return, target_return, relation, nil) {
		if elaborate_error(c, return_expression, source_return, target_return, relation, nil, containing_message_chain, error_output_container) {
			return true
		}
		local: Error_Output_Container
		out := error_output_container != nil ? error_output_container : &local
		check_type_related_to(c, source_return, target_return, relation, return_expression, nil, containing_message_chain, out)
		if d := last_error(out); d != nil {
			if target.symbol != nil && len(target.symbol.declarations) > 0 {
				add_related_info(d, create_diagnostic_for_node(c, target.symbol.declarations[0], diag.The_expected_type_comes_from_the_return_type_of_this_signature))
			}
			if get_function_flags(node) & FF_Async == 0 && get_type_of_property_of_type(c, source_return, "then") == nil &&
			   check_type_related_to(c, create_promise_type(c, source_return), target_return, relation, nil) {
				add_related_info(d, create_diagnostic_for_node(c, node, diag.Did_you_mean_to_mark_this_function_as_async))
			}
			return true
		}
	}
	return false
}

@(private = "file")
get_best_match_indexed_access_type_or_undefined :: proc(c: ^Checker, source, target, name_type: ^Type) -> ^Type {
	if idx := get_indexed_access_type_or_undefined(c, target, name_type); idx != nil {
		return idx
	}
	if target.flags & TF_Union != 0 {
		if best := get_best_matching_type(c, source, target); best != nil {
			return get_indexed_access_type_or_undefined(c, best, name_type)
		}
	}
	return nil
}

@(private = "file")
check_expression_for_mutable_location_with_contextual_type :: proc(c: ^Checker, next: ^Node, source_prop_type: ^Type) -> ^Type {
	push_contextual_type(c, next, source_prop_type, false)
	result := check_expression_for_mutable_location(c, next, CM_Contextual)
	pop_contextual_type(c)
	return result
}

Elaboration_Element :: struct {
	error_node:      ^Node,
	inner_expression: ^Node,
	name_type:       ^Type,
	error_message:   Maybe(Message),
}

@(private = "file")
elaborate_elementwise :: proc(c: ^Checker, elements: []Elaboration_Element, source, target: ^Type, relation: ^Relation, containing_message_chain: ^Message_Chain_Thunk, error_output_container: ^Error_Output_Container) -> bool {
	reported_error := false
	for value in elements {
		prop := value.error_node
		next := value.inner_expression
		name_type := value.name_type
		target_prop_type := get_best_match_indexed_access_type_or_undefined(c, source, target, name_type)
		if target_prop_type == nil || target_prop_type.flags & TF_Indexed_Access != 0 { continue }
		source_prop_type := get_indexed_access_type_or_undefined(c, source, name_type)
		if source_prop_type == nil { continue }
		prop_name, has_prop_name := get_property_name_from_index(name_type, nil)
		if !check_type_related_to(c, source_prop_type, target_prop_type, relation, nil) {
			elaborated := next != nil && elaborate_error(c, next, source_prop_type, target_prop_type, relation, nil, containing_message_chain, error_output_container)
			reported_error = true
			if elaborated { continue }
			local: Error_Output_Container
			out := error_output_container != nil ? error_output_container : &local
			specific_source := next != nil ? check_expression_for_mutable_location_with_contextual_type(c, next, source_prop_type) : source_prop_type
			if c.exact_optional_property_types && is_exact_optional_property_mismatch(c, specific_source, target_prop_type) {
				d := create_diagnostic_for_node(c, prop, diag.Type_0_is_not_assignable_to_type_1_with_exactOptionalPropertyTypes_Colon_true_Consider_adding_undefined_to_the_type_of_the_target, type_to_string(c, specific_source), type_to_string(c, target_prop_type))
				diagnostic_collection_add(&c.diagnostics, d)
				append(&out.errors, d)
			} else {
				target_is_optional := false
				source_is_optional := false
				if has_prop_name {
					if p := get_property_of_type(c, target, prop_name); p != nil { target_is_optional = .Optional in p.flags }
					if p := get_property_of_type(c, source, prop_name); p != nil { source_is_optional = .Optional in p.flags }
				}
				target_prop_type = remove_missing_type(c, target_prop_type, target_is_optional)
				source_prop_type = remove_missing_type(c, source_prop_type, target_is_optional && source_is_optional)
				result := check_type_related_to(c, specific_source, target_prop_type, relation, prop, value.error_message, containing_message_chain, out)
				if result && specific_source != source_prop_type {
					check_type_related_to(c, source_prop_type, target_prop_type, relation, prop, value.error_message, containing_message_chain, out)
				}
			}
			if reported_diag := last_error(out); reported_diag != nil {
				property_name := ""
				has_property_name := false
				if is_type_usable_as_property_name(name_type) {
					property_name = get_property_name_from_type(name_type)
					has_property_name = true
				}
				target_prop: ^Symbol
				if has_property_name { target_prop = get_property_of_type(c, target, property_name) }
				issued_elaboration := false
				if target_prop == nil {
					index_info := get_applicable_index_info(c, target, name_type)
					if index_info != nil && index_info.declaration != nil && !ast.get_source_file_of_node(index_info.declaration).has_no_default_lib {
						issued_elaboration = true
						add_related_info(reported_diag, create_diagnostic_for_node(c, index_info.declaration, diag.The_expected_type_comes_from_this_index_signature))
					}
				}
				if !issued_elaboration && (target_prop != nil && len(target_prop.declarations) > 0 || target.symbol != nil && len(target.symbol.declarations) > 0) {
					target_node := target_prop != nil && len(target_prop.declarations) > 0 ? target_prop.declarations[0] : target.symbol.declarations[0]
					if !ast.get_source_file_of_node(target_node).has_no_default_lib {
						shown := has_property_name && name_type.flags & TF_Unique_ES_Symbol == 0 ? ast.unescape_leading_underscores(property_name) : type_to_string(c, name_type)
						add_related_info(reported_diag, create_diagnostic_for_node(c, target_node, diag.The_expected_type_comes_from_property_0_which_is_declared_here_on_type_1, shown, type_to_string(c, target)))
					}
				}
			}
		}
	}
	return reported_error
}

@(private = "file")
generate_limited_tuple_elements :: proc(c: ^Checker, node: ^Node, target: ^Type) -> []Elaboration_Element {
	elements := ast.nodes(node.data.(ast.List_Node).list)
	result := make([dynamic]Elaboration_Element, c.allocator)
	for elem, i in elements {
		if is_tuple_like_type(c, target) && get_property_of_type(c, target, itoa(i)) == nil { continue }
		if elem.kind == .Omitted_Expression { continue }
		check_node := get_effective_check_node(elem)
		append(&result, Elaboration_Element{error_node = check_node, inner_expression = check_node, name_type = get_number_literal_type(c, f64(i))})
	}
	return result[:]
}

@(private = "file")
elaborate_array_literal :: proc(c: ^Checker, node: ^Node, source, target: ^Type, relation: ^Relation, containing_message_chain: ^Message_Chain_Thunk, error_output_container: ^Error_Output_Container) -> bool {
	if target.flags & (TF_Primitive | TF_Never) != 0 { return false }
	if is_tuple_like_type(c, source) {
		return elaborate_elementwise(c, generate_limited_tuple_elements(c, node, target), source, target, relation, containing_message_chain, error_output_container)
	}
	push_contextual_type(c, node, target, false)
	tupleized_type := check_array_literal(c, node, CM_Contextual, true)
	pop_contextual_type(c)
	if is_tuple_like_type(c, tupleized_type) {
		return elaborate_elementwise(c, generate_limited_tuple_elements(c, node, target), tupleized_type, target, relation, containing_message_chain, error_output_container)
	}
	return false
}

@(private = "file")
generate_object_literal_elements :: proc(c: ^Checker, node: ^Node) -> []Elaboration_Element {
	result := make([dynamic]Elaboration_Element, c.allocator)
	for prop in ast.nodes(node.data.(ast.List_Node).list) {
		if prop.kind == .Spread_Assignment { continue }
		symbol := get_symbol_of_declaration(c, prop)
		if symbol == nil { continue }
		type := get_literal_type_from_property(c, symbol, TF_String_Or_Number_Literal_Or_Unique)
		if type == nil || type.flags & TF_Never != 0 { continue }
		#partial switch prop.kind {
		case .Set_Accessor, .Get_Accessor, .Method_Declaration, .Shorthand_Property_Assignment:
			append(&result, Elaboration_Element{error_node = ast.node_name(prop), name_type = type})
		case .Property_Assignment:
			name := ast.node_name(prop)
			msg: Maybe(Message)
			if is_computed_non_literal_name(name) { msg = diag.Type_of_computed_property_s_value_is_0_which_is_not_assignable_to_type_1 }
			append(&result, Elaboration_Element{error_node = name, inner_expression = ast.initializer(prop), name_type = type, error_message = msg})
		}
	}
	return result[:]
}

@(private = "file")
elaborate_object_literal :: proc(c: ^Checker, node: ^Node, source, target: ^Type, relation: ^Relation, containing_message_chain: ^Message_Chain_Thunk, error_output_container: ^Error_Output_Container) -> bool {
	if target.flags & (TF_Primitive | TF_Never) != 0 { return false }
	return elaborate_elementwise(c, generate_object_literal_elements(c, node), source, target, relation, containing_message_chain, error_output_container)
}

@(private = "file")
elaborate_iterable_or_array_like_target_elementwise :: proc(c: ^Checker, elements: []Elaboration_Element, source, target: ^Type, relation: ^Relation, containing_message_chain: ^Message_Chain_Thunk, error_output_container: ^Error_Output_Container) -> bool {
	is_aot :: proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_array_or_tuple_like_type(c, t) }
	not_aot :: proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return !is_array_or_tuple_like_type(c, t) }
	tuple_or_array_like_target_parts := filter_type(c, target, is_aot)
	non_tuple_or_array_like_target_parts := filter_type(c, target, not_aot)
	iteration_type: ^Type
	if non_tuple_or_array_like_target_parts != c.never_type {
		iteration_type = get_iteration_type_of_iterable(c, IU_For_Of, .Yield, non_tuple_or_array_like_target_parts, nil)
	}
	reported_error := false
	for value in elements {
		prop := value.error_node
		next := value.inner_expression
		name_type := value.name_type
		target_prop_type := iteration_type
		target_indexed_prop_type: ^Type
		if tuple_or_array_like_target_parts != c.never_type {
			target_indexed_prop_type = get_best_match_indexed_access_type_or_undefined(c, source, tuple_or_array_like_target_parts, name_type)
		}
		if target_indexed_prop_type != nil && target_indexed_prop_type.flags & TF_Indexed_Access == 0 {
			target_prop_type = iteration_type != nil ? get_union_type(c, {iteration_type, target_indexed_prop_type}) : target_indexed_prop_type
		}
		if target_prop_type == nil { continue }
		source_prop_type := get_indexed_access_type_or_undefined(c, source, name_type)
		if source_prop_type == nil { continue }
		prop_name, has_prop_name := get_property_name_from_index(name_type, nil)
		if !check_type_related_to(c, source_prop_type, target_prop_type, relation, nil) {
			elaborated := next != nil && elaborate_error(c, next, source_prop_type, target_prop_type, relation, nil, containing_message_chain, error_output_container)
			reported_error = true
			if elaborated { continue }
			local: Error_Output_Container
			out := error_output_container != nil ? error_output_container : &local
			specific_source := next != nil ? check_expression_for_mutable_location_with_contextual_type(c, next, source_prop_type) : source_prop_type
			if c.exact_optional_property_types && is_exact_optional_property_mismatch(c, specific_source, target_prop_type) {
				d := create_diagnostic_for_node(c, prop, diag.Type_0_is_not_assignable_to_type_1_with_exactOptionalPropertyTypes_Colon_true_Consider_adding_undefined_to_the_type_of_the_target, type_to_string(c, specific_source), type_to_string(c, target_prop_type))
				diagnostic_collection_add(&c.diagnostics, d)
				clear(&out.errors)
				append(&out.errors, d)
			} else {
				target_is_optional := false
				source_is_optional := false
				if has_prop_name {
					if p := get_property_of_type(c, tuple_or_array_like_target_parts, prop_name); p != nil { target_is_optional = .Optional in p.flags }
					if p := get_property_of_type(c, source, prop_name); p != nil { source_is_optional = .Optional in p.flags }
				}
				target_prop_type = remove_missing_type(c, target_prop_type, target_is_optional)
				source_prop_type = remove_missing_type(c, source_prop_type, target_is_optional && source_is_optional)
				result := check_type_related_to(c, specific_source, target_prop_type, relation, prop, value.error_message, containing_message_chain, out)
				if result && specific_source != source_prop_type {
					check_type_related_to(c, source_prop_type, target_prop_type, relation, prop, value.error_message, containing_message_chain, out)
				}
			}
		}
	}
	return reported_error
}

@(private = "file")
generate_jsx_attributes :: proc(c: ^Checker, node: ^Node) -> []Elaboration_Element {
	result := make([dynamic]Elaboration_Element, c.allocator)
	for prop in ast.nodes(node.data.(ast.List_Node).list) {
		if prop.kind == .Jsx_Spread_Attribute { continue }
		p := prop.data.(ast.Pair)
		name := get_escaped_text_of_jsx_attribute_name(c, p.first)
		if is_hyphenated_jsx_name(name) { continue }
		append(&result, Elaboration_Element{error_node = p.first, inner_expression = p.second, name_type = get_string_literal_type(c, name)})
	}
	return result[:]
}

@(private = "file")
get_elaboration_element_for_jsx_child :: proc(c: ^Checker, child: ^Node, name_type: ^Type, invalid_text_diagnostic: Message) -> (Elaboration_Element, bool) {
	#partial switch child.kind {
	case .Jsx_Expression:
		return Elaboration_Element{error_node = child, inner_expression = child.data.(ast.Pair).second, name_type = name_type}, true
	case .Jsx_Text:
		if child.data.(ast.Literal).token_flags & ast.JSX_TEXT_ALL_WHITE_SPACES != 0 { return {}, false }
		return Elaboration_Element{error_node = child, name_type = name_type, error_message = invalid_text_diagnostic}, true
	case .Jsx_Element, .Jsx_Self_Closing_Element, .Jsx_Fragment:
		return Elaboration_Element{error_node = child, inner_expression = child, name_type = name_type}, true
	}
	return {}, false
}

@(private = "file")
elaborate_jsx_components :: proc(c: ^Checker, node: ^Node, source, target: ^Type, relation: ^Relation, containing_message_chain: ^Message_Chain_Thunk, error_output_container: ^Error_Output_Container) -> bool {
	result := elaborate_elementwise(c, generate_jsx_attributes(c, node), source, target, relation, containing_message_chain, error_output_container)
	if !(node.parent.kind == .Jsx_Opening_Element && node.parent.parent.kind == .Jsx_Element) { return result }
	containing_element := node.parent.parent
	child_prop_name, has_child_prop_name := get_jsx_element_children_property_name(c, get_jsx_namespace_at(c, node))
	children_prop_name := has_child_prop_name ? ast.unescape_leading_underscores(child_prop_name) : "children"
	children_name_type := get_string_literal_type(c, children_prop_name)
	children_target_type := get_indexed_access_type(c, target, children_name_type)
	valid_children := get_semantic_jsx_children(c, jsx_children_of(containing_element))
	if len(valid_children) == 0 { return result }
	more_than_one_real_children := len(valid_children) > 1
	array_like_target_parts, non_array_like_target_parts: ^Type
	iterable_type := get_global_iterable_type(c, false)
	if iterable_type != c.empty_generic_type {
		any_iterable := create_iterable_type(c, c.any_type)
		Ctx :: struct { it: ^Type }
		ctx := Ctx{any_iterable}
		array_like_target_parts = filter_type(c, children_target_type, proc(c: ^Checker, t: ^Type, d: rawptr) -> bool { return is_type_assignable_to(c, t, (cast(^Ctx)d).it) }, &ctx)
		non_array_like_target_parts = filter_type(c, children_target_type, proc(c: ^Checker, t: ^Type, d: rawptr) -> bool { return !is_type_assignable_to(c, t, (cast(^Ctx)d).it) }, &ctx)
	} else {
		array_like_target_parts = filter_type(c, children_target_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_array_or_tuple_like_type(c, t) })
		non_array_like_target_parts = filter_type(c, children_target_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return !is_array_or_tuple_like_type(c, t) })
	}
	// TS getInvalidTextualChildDiagnostic: a pre-formatted message
	tag_name_text := text_of_node(node.parent.data.(ast.Jsx_Opening).tag_name)
	invalid_text_base := diag._0_components_don_t_accept_text_as_child_elements_Text_in_JSX_has_the_type_string_but_the_expected_type_of_1_is_2
	invalid_text := invalid_text_base
	invalid_text.text = diag.format_message(invalid_text_base.text, {tag_name_text, children_prop_name, type_to_string(c, children_target_type)}, c.allocator)
	opening_tag := containing_element.data.(ast.Jsx_Element).opening.data.(ast.Jsx_Opening).tag_name
	if more_than_one_real_children {
		if array_like_target_parts != c.never_type {
			real_source := create_tuple_type(c, check_jsx_children(c, containing_element, CM_Normal)[:])
			children := make([dynamic]Elaboration_Element, c.allocator)
			member_offset := 0
			for child, i in jsx_children_of(containing_element) {
				elem, ok := get_elaboration_element_for_jsx_child(c, child, get_number_literal_type(c, f64(i - member_offset)), invalid_text)
				if ok { append(&children, elem) } else { member_offset += 1 }
			}
			result = elaborate_iterable_or_array_like_target_elementwise(c, children[:], real_source, array_like_target_parts, relation, containing_message_chain, error_output_container) || result
		} else if !is_type_related_to(c, get_indexed_access_type(c, source, children_name_type), children_target_type, relation) {
			result = true
			d := error(c, opening_tag, diag.This_JSX_tag_s_0_prop_expects_a_single_child_of_type_1_but_multiple_children_were_provided, children_prop_name, type_to_string(c, children_target_type))
			if error_output_container != nil && error_output_container.skip_logging { append(&error_output_container.errors, d) }
		}
	} else {
		if non_array_like_target_parts != c.never_type {
			child := valid_children[0]
			elem, ok := get_elaboration_element_for_jsx_child(c, child, children_name_type, invalid_text)
			if ok {
				one := make([]Elaboration_Element, 1, c.allocator)
				one[0] = elem
				result = elaborate_elementwise(c, one, source, target, relation, containing_message_chain, error_output_container) || result
			}
		} else if !is_type_related_to(c, get_indexed_access_type(c, source, children_name_type), children_target_type, relation) {
			result = true
			d := error(c, opening_tag, diag.This_JSX_tag_s_0_prop_expects_type_1_which_requires_multiple_children_but_only_a_single_child_was_provided, children_prop_name, type_to_string(c, children_target_type))
			if error_output_container != nil && error_output_container.skip_logging { append(&error_output_container.errors, d) }
		}
	}
	return result
}
