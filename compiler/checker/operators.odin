package checker

import "core:fmt"

import "../ast"
import "../scanner"
import "../binder"
import "../utils"
import diag "../diagnostics"

// Unary, binary, assignment and destructuring expression checks
// (TS checker.ts checkReferenceExpression .. getBaseTypesIfUnrelated).

Predicate_Semantics :: distinct u8
PS_None      :: Predicate_Semantics(0)
PS_Always    :: Predicate_Semantics(1 << 0)
PS_Never     :: Predicate_Semantics(1 << 1)
PS_Sometimes :: PS_Always | PS_Never

check_reference_expression :: proc(c: ^Checker, expr: ^Node, invalid_reference_message, invalid_optional_chain_message: Message) -> bool {
	node := skip_outer_expressions(expr, OEK_Assertions | OEK_Parentheses)
	if node.kind != .Identifier && !ast.is_access_expression(node) {
		error(c, expr, invalid_reference_message)
		return false
	}
	if .Optional_Chain in node.flags {
		error(c, expr, invalid_optional_chain_message)
		return false
	}
	return true
}

check_delete_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	check_expression(c, ast.expression_of(node))
	expr := ast.skip_parentheses(ast.expression_of(node))
	if !ast.is_access_expression(expr) {
		error(c, expr, diag.The_operand_of_a_delete_operator_must_be_a_property_reference)
		return c.boolean_type
	}
	if expr.kind == .Property_Access_Expression && expr.data.(ast.Access).name.kind == .Private_Identifier {
		error(c, expr, diag.The_operand_of_a_delete_operator_cannot_be_a_private_identifier)
	}
	links := get_node_links(c, expr)
	symbol := get_export_symbol_of_value_symbol_if_exported(c, links.resolved_symbol)
	if symbol != nil {
		if is_readonly_symbol(c, symbol) {
			error(c, expr, diag.The_operand_of_a_delete_operator_cannot_be_a_read_only_property)
		} else {
			check_delete_expression_must_be_optional(c, expr, symbol)
		}
	}
	return c.boolean_type
}

check_delete_expression_must_be_optional :: proc(c: ^Checker, expr: ^Node, symbol: ^Symbol) {
	type := get_type_of_symbol(c, symbol)
	exact := c.options.exact_optional_property_types.? or_else false
	if c.strict_null_checks && type.flags & (TF_Any_Or_Unknown | TF_Never) == 0 && !(exact ? .Optional in symbol.flags : has_type_facts(c, type, TFA_Is_Undefined)) {
		error(c, expr, diag.The_operand_of_a_delete_operator_must_be_optional)
	}
}

check_type_of_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	check_expression(c, ast.expression_of(node))
	return c.typeof_type
}

check_void_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	check_node_deferred(c, node)
	return c.undefined_widening_type
}

get_containing_function_or_class_static_block :: proc(node: ^Node) -> ^Node {
	for n := node.parent; n != nil; n = n.parent {
		if ast.is_function_like_declaration(n) || n.kind == .Class_Static_Block_Declaration { return n }
	}
	return nil
}


check_await_grammar :: proc(c: ^Checker, node: ^Node) -> bool {
	has_error := false
	is_await := node.kind == .Await_Expression
	container := get_containing_function_or_class_static_block(node)
	if container != nil && container.kind == .Class_Static_Block_Declaration {
		error(c, node, is_await ? diag.await_expression_cannot_be_used_inside_a_class_static_block : diag.await_using_statements_cannot_be_used_inside_a_class_static_block)
		has_error = true
	} else if .Await_Context not_in node.flags {
		sf := ast.get_source_file_of_node(node)
		if ast.is_in_top_level_context(node) {
			if !has_parse_diagnostics(sf) {
				span := utils.get_span_of_token_at_position(sf, node.pos)
				if !is_effective_external_module(c, sf) {
					message := is_await ? diag.await_expressions_are_only_allowed_at_the_top_level_of_a_file_when_that_file_is_a_module_but_this_file_has_no_imports_or_exports_Consider_adding_an_empty_export_to_make_this_file_a_module : diag.await_using_statements_are_only_allowed_at_the_top_level_of_a_file_when_that_file_is_a_module_but_this_file_has_no_imports_or_exports_Consider_adding_an_empty_export_to_make_this_file_a_module
					diagnostic_collection_add(&c.diagnostics, create_file_diagnostic(c, sf, span.start, span.length, message))
					has_error = true
				}
				ok := false
				#partial switch c.module_kind {
				case .Node16, .Node18, .Node20, .NodeNext:
					if implied_node_format(c, sf) == .Common_JS {
						diagnostic_collection_add(&c.diagnostics, create_file_diagnostic(c, sf, span.start, span.length, diag.The_current_file_is_a_CommonJS_module_and_cannot_use_await_at_the_top_level))
						has_error = true
						ok = true
					} else {
						ok = c.language_version >= .ES2017
					}
				case .ES2022, .ESNext, .Preserve, .System:
					ok = c.language_version >= .ES2017
				}
				if !ok {
					message := is_await ? diag.Top_level_await_expressions_are_only_allowed_when_the_module_option_is_set_to_es2022_esnext_system_node16_node18_node20_nodenext_or_preserve_and_the_target_option_is_set_to_es2017_or_higher : diag.Top_level_await_using_statements_are_only_allowed_when_the_module_option_is_set_to_es2022_esnext_system_node16_node18_node20_nodenext_or_preserve_and_the_target_option_is_set_to_es2017_or_higher
					diagnostic_collection_add(&c.diagnostics, create_file_diagnostic(c, sf, span.start, span.length, message))
					has_error = true
				}
			}
		} else {
			if !has_parse_diagnostics(sf) {
				span := utils.get_span_of_token_at_position(sf, node.pos)
				message := is_await ? diag.await_expressions_are_only_allowed_within_async_functions_and_at_the_top_levels_of_modules : diag.await_using_statements_are_only_allowed_within_async_functions_and_at_the_top_levels_of_modules
				d := create_file_diagnostic(c, sf, span.start, span.length, message)
				if container != nil && container.kind != .Constructor && get_function_flags(container) & FF_Async == 0 {
					add_related_info(d, create_diagnostic_for_node(c, container, diag.Did_you_mean_to_mark_this_function_as_async))
				}
				diagnostic_collection_add(&c.diagnostics, d)
				has_error = true
			}
		}
	}
	if is_await && is_in_parameter_initializer_before_containing_function(node) {
		error(c, node, diag.await_expressions_cannot_be_used_in_a_parameter_initializer)
		has_error = true
	}
	return has_error
}

check_await_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) { check_await_grammar(c, cast(^Node)data) }, node)
	operand_type := check_expression(c, ast.expression_of(node))
	awaited_type := check_awaited_type(c, operand_type, true, node, diag.Type_of_await_operand_must_either_be_a_valid_promise_or_must_not_contain_a_callable_then_member)
	if awaited_type == operand_type && !is_error_type(c, awaited_type) && operand_type.flags & TF_Any_Or_Unknown == 0 {
		add_error_or_suggestion(c, false, create_diagnostic_for_node(c, node, diag.await_has_no_effect_on_the_type_of_this_expression))
	}
	return awaited_type
}

check_prefix_unary_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	d := node.data.(ast.Single)
	operand := d.child
	operand_type := check_expression(c, operand)
	if operand_type == c.silent_never_type { return c.silent_never_type }
	#partial switch operand.kind {
	case .Numeric_Literal:
		v := string_to_number(operand.data.(ast.Literal).text)
		#partial switch d.op {
		case .Minus_Token: return get_fresh_type_of_literal_type(c, get_number_literal_type(c, -v))
		case .Plus_Token: return get_fresh_type_of_literal_type(c, get_number_literal_type(c, v))
		}
	case .Big_Int_Literal:
		if d.op == .Minus_Token {
			return get_fresh_type_of_literal_type(c, get_big_int_literal_type(c, Pseudo_Big_Int{negative = true, base10_value = parse_pseudo_big_int(operand.data.(ast.Literal).text)}))
		}
	}
	#partial switch d.op {
	case .Plus_Token, .Minus_Token, .Tilde_Token:
		check_non_null_type(c, operand_type, operand)
		if maybe_type_of_kind_considering_base_constraint(c, operand_type, TF_ES_Symbol_Like) {
			error(c, operand, diag.The_0_operator_cannot_be_applied_to_type_symbol, ast.token_text(d.op))
		}
		if d.op == .Plus_Token {
			if maybe_type_of_kind_considering_base_constraint(c, operand_type, TF_BigInt_Like) {
				error(c, operand, diag.Operator_0_cannot_be_applied_to_type_1, ast.token_text(d.op), type_to_string(c, get_base_type_of_literal_type(c, operand_type)))
			}
			return c.number_type
		}
		return get_unary_result_type(c, operand_type)
	case .Exclamation_Token:
		check_truthiness_of_type(c, operand_type, operand)
		facts := get_type_facts(c, operand_type, TFA_Truthy | TFA_Falsy)
		if facts == TFA_Truthy { return c.false_type }
		if facts == TFA_Falsy { return c.true_type }
		return c.boolean_type
	case .Plus_Plus_Token, .Minus_Minus_Token:
		ok := check_arithmetic_operand_type(c, operand, check_non_null_type(c, operand_type, operand), diag.An_arithmetic_operand_must_be_of_type_any_number_bigint_or_an_enum_type)
		if ok {
			check_reference_expression(c, operand, diag.The_operand_of_an_increment_or_decrement_operator_must_be_a_variable_or_a_property_access, diag.The_operand_of_an_increment_or_decrement_operator_may_not_be_an_optional_property_access)
		}
		return get_unary_result_type(c, operand_type)
	}
	return c.error_type
}

check_postfix_unary_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	operand := node.data.(ast.Single).child
	operand_type := check_expression(c, operand)
	if operand_type == c.silent_never_type { return c.silent_never_type }
	ok := check_arithmetic_operand_type(c, operand, check_non_null_type(c, operand_type, operand), diag.An_arithmetic_operand_must_be_of_type_any_number_bigint_or_an_enum_type)
	if ok {
		check_reference_expression(c, operand, diag.The_operand_of_an_increment_or_decrement_operator_must_be_a_variable_or_a_property_access, diag.The_operand_of_an_increment_or_decrement_operator_may_not_be_an_optional_property_access)
	}
	return get_unary_result_type(c, operand_type)
}

get_unary_result_type :: proc(c: ^Checker, operand_type: ^Type) -> ^Type {
	if maybe_type_of_kind(c, operand_type, TF_BigInt_Like) {
		return is_type_assignable_to_kind(c, operand_type, TF_Any_Or_Unknown) || maybe_type_of_kind(c, operand_type, TF_Number_Like) ? c.number_or_big_int_type : c.bigint_type
	}
	return c.number_type
}

maybe_type_of_kind_considering_base_constraint :: proc(c: ^Checker, type: ^Type, kind: Type_Flags) -> bool {
	if maybe_type_of_kind(c, type, kind) { return true }
	base_constraint := get_base_constraint_or_type(c, type)
	return base_constraint != nil && maybe_type_of_kind(c, base_constraint, kind)
}

is_type_assignable_to_kind :: proc(c: ^Checker, source: ^Type, kind: Type_Flags, strict := false) -> bool {
	if source.flags & kind != 0 { return true }
	if strict && source.flags & (TF_Any_Or_Unknown | TF_Void | TF_Undefined | TF_Null) != 0 { return false }
	return kind & TF_Number_Like != 0 && is_type_assignable_to(c, source, c.number_type) ||
		kind & TF_BigInt_Like != 0 && is_type_assignable_to(c, source, c.bigint_type) ||
		kind & TF_String_Like != 0 && is_type_assignable_to(c, source, c.string_type) ||
		kind & TF_Boolean_Like != 0 && is_type_assignable_to(c, source, c.boolean_type) ||
		kind & TF_Void != 0 && is_type_assignable_to(c, source, c.void_type) ||
		kind & TF_Never != 0 && is_type_assignable_to(c, source, c.never_type) ||
		kind & TF_Null != 0 && is_type_assignable_to(c, source, c.null_type) ||
		kind & TF_Undefined != 0 && is_type_assignable_to(c, source, c.undefined_type) ||
		kind & TF_ES_Symbol != 0 && is_type_assignable_to(c, source, c.es_symbol_type) ||
		kind & TF_Non_Primitive != 0 && is_type_assignable_to(c, source, c.non_primitive_type)
}

all_types_assignable_to_kind :: proc(c: ^Checker, source: ^Type, kind: Type_Flags, strict := false) -> bool {
	if source.flags & TF_Union != 0 {
		for t in union_types(source) { if !all_types_assignable_to_kind(c, t, kind, strict) { return false } }
		return true
	}
	return is_type_assignable_to_kind(c, source, kind, strict)
}

check_instance_of_expression :: proc(c: ^Checker, left, right: ^Node, left_type, right_type: ^Type, check_mode: Check_Mode) -> ^Type {
	if left_type == c.silent_never_type || right_type == c.silent_never_type { return c.silent_never_type }
	if !is_type_any(left_type) && all_types_assignable_to_kind(c, left_type, TF_Primitive) {
		error(c, left, diag.The_left_hand_side_of_an_instanceof_expression_must_be_of_type_any_an_object_type_or_a_type_parameter)
	}
	signature := get_resolved_signature(c, left.parent, nil, check_mode)
	if signature == c.resolving_signature { return c.silent_never_type }
	return_type := get_return_type_of_signature(c, signature)
	check_type_assignable_to(c, return_type, c.boolean_type, right, diag.An_object_s_Symbol_hasInstance_method_must_return_a_boolean_value_for_it_to_be_used_on_the_right_hand_side_of_an_instanceof_expression)
	return c.boolean_type
}

has_empty_object_intersection :: proc(c: ^Checker, type: ^Type) -> bool {
	return some_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool {
		return t == c.unknown_empty_object_type || t.flags & TF_Intersection != 0 && is_empty_anonymous_object_type(c, get_base_constraint_or_type(c, t))
	})
}

check_in_expression :: proc(c: ^Checker, left, right: ^Node, left_type, right_type: ^Type) -> ^Type {
	if left_type == c.silent_never_type || right_type == c.silent_never_type { return c.silent_never_type }
	if left.kind == .Private_Identifier {
		if c.language_version < .ESNext || !c.use_define_for_class_fields {
			check_external_emit_helpers(c, left, EEH_Class_Private_Field_In)
		}
		if get_node_links(c, left).resolved_symbol == nil && ast.get_containing_class(left) != nil {
			is_unchecked_js := is_unchecked_js_suggestion(c, left, right_type.symbol, true)
			report_nonexistent_property(c, left, right_type, is_unchecked_js)
		}
	} else {
		check_type_assignable_to(c, check_non_null_type(c, left_type, left), c.string_number_symbol_type, left)
	}
	if check_type_assignable_to(c, check_non_null_type(c, right_type, right), c.non_primitive_type, right) {
		if has_empty_object_intersection(c, right_type) {
			error(c, right, diag.Type_0_may_represent_a_primitive_value_which_is_not_permitted_as_the_right_operand_of_the_in_operator, type_to_string(c, right_type))
		}
	}
	return c.boolean_type
}

check_object_literal_assignment :: proc(c: ^Checker, node: ^Node, source_type: ^Type, right_is_this := false) -> ^Type {
	properties := node.data.(ast.List_Node).list
	props := ast.nodes(properties)
	if c.strict_null_checks && len(props) == 0 { return check_non_null_type(c, source_type, node) }
	for i in 0 ..< len(props) {
		check_object_literal_destructuring_property_assignment(c, node, source_type, i, properties, right_is_this)
	}
	return source_type
}

check_object_literal_destructuring_property_assignment :: proc(c: ^Checker, node: ^Node, object_literal_type: ^Type, property_index: int, all_properties: ^ast.Node_List = nil, right_is_this := false) -> ^Type {
	properties := ast.nodes(node.data.(ast.List_Node).list)
	property := properties[property_index]
	if property.kind == .Property_Assignment || property.kind == .Shorthand_Property_Assignment {
		name := property.data.(ast.Variable_Like).name
		expr_type := get_literal_type_from_property_name(c, name)
		if is_type_usable_as_property_name(expr_type) {
			text := get_property_name_from_type(expr_type)
			prop := get_property_of_type(c, object_literal_type, text)
			if prop != nil {
				mark_property_as_referenced(c, prop, property, right_is_this)
				check_property_accessibility(c, property, false, true, object_literal_type, prop)
			}
		}
		access_flags := AF_Expression_Position
		if has_default_value(property) { access_flags |= AF_Allow_Missing }
		element_type := get_indexed_access_type(c, object_literal_type, expr_type, access_flags, name)
		type := get_flow_type_of_destructuring(c, property, element_type)
		target := property.kind == .Shorthand_Property_Assignment ? property : property.data.(ast.Variable_Like).initializer
		return check_destructuring_assignment(c, target, type)
	} else if property.kind == .Spread_Assignment {
		if property_index < len(properties) - 1 {
			error(c, property, diag.A_rest_element_must_be_last_in_a_destructuring_pattern)
		} else {
			if c.language_version < .ES2018 { check_external_emit_helpers(c, property, EEH_Rest) }
			non_rest_names := make([dynamic]^Node, c.allocator)
			for other in ast.nodes(all_properties) {
				if other.kind != .Spread_Assignment { append(&non_rest_names, ast.get_name_of_declaration(other)) }
			}
			type := get_rest_type(c, object_literal_type, non_rest_names[:], object_literal_type.symbol)
			check_grammar_for_disallowed_trailing_comma(c, all_properties, diag.A_rest_parameter_or_binding_pattern_may_not_have_a_trailing_comma)
			return check_destructuring_assignment(c, ast.expression_of(property), type)
		}
	} else {
		error(c, property, diag.Property_assignment_expected)
	}
	return nil
}

check_array_literal_assignment :: proc(c: ^Checker, node: ^Node, source_type: ^Type, check_mode := CM_Normal) -> ^Type {
	elements := ast.nodes(node.data.(ast.List_Node).list)
	if c.language_version < .ES2015 && (c.options.downlevel_iteration.? or_else false) {
		check_external_emit_helpers(c, node, EEH_Read)
	}
	possibly_out_of_bounds_type := check_iterated_type_or_element_type(c, IU_Destructuring | IU_Possibly_Out_Of_Bounds, source_type, c.undefined_type, node)
	if possibly_out_of_bounds_type == nil { possibly_out_of_bounds_type = c.error_type }
	in_bounds_type: ^Type = (c.options.no_unchecked_indexed_access.? or_else false) ? nil : possibly_out_of_bounds_type
	for i in 0 ..< len(elements) {
		type := possibly_out_of_bounds_type
		if elements[i].kind == .Spread_Element {
			if in_bounds_type == nil {
				in_bounds_type = check_iterated_type_or_element_type(c, IU_Destructuring, source_type, c.undefined_type, node)
				if in_bounds_type == nil { in_bounds_type = c.error_type }
			}
			type = in_bounds_type
		}
		check_array_literal_destructuring_element_assignment(c, node, source_type, i, type, check_mode)
	}
	return source_type
}

check_array_literal_destructuring_element_assignment :: proc(c: ^Checker, node: ^Node, source_type: ^Type, element_index: int, element_type: ^Type, check_mode := CM_Normal) -> ^Type {
	list := node.data.(ast.List_Node).list
	elements := ast.nodes(list)
	element := elements[element_index]
	if element.kind != .Omitted_Expression {
		if element.kind != .Spread_Element {
			index_type := get_number_literal_type(c, f64(element_index))
			if is_array_like_type(c, source_type) {
				access_flags := AF_Expression_Position
				if has_default_value(element) { access_flags |= AF_Allow_Missing }
				et := get_indexed_access_type_or_undefined(c, source_type, index_type, access_flags, create_synthetic_expression(c, element, index_type))
				if et == nil { et = c.error_type }
				assigned_type := has_default_value(element) ? get_type_with_facts(c, et, TFA_NE_Undefined) : et
				type := get_flow_type_of_destructuring(c, element, assigned_type)
				return check_destructuring_assignment(c, element, type, check_mode)
			}
			return check_destructuring_assignment(c, element, element_type, check_mode)
		}
		if element_index < len(elements) - 1 {
			error(c, element, diag.A_rest_element_must_be_last_in_a_destructuring_pattern)
		} else {
			rest_expression := ast.expression_of(element)
			if rest_expression.kind == .Binary_Expression && rest_expression.data.(ast.Binary).operator_token.kind == .Equals_Token {
				error(c, rest_expression.data.(ast.Binary).operator_token, diag.A_rest_element_cannot_have_an_initializer)
			} else {
				check_grammar_for_disallowed_trailing_comma(c, list, diag.A_rest_parameter_or_binding_pattern_may_not_have_a_trailing_comma)
				type: ^Type
				if every_type(c, source_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_tuple_type(t) }) {
					idx := element_index
					type = map_type(c, source_type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type { return slice_tuple_type(c, t, (cast(^int)data)^) }, &idx)
				} else {
					type = create_array_type(c, element_type)
				}
				return check_destructuring_assignment(c, rest_expression, type, check_mode)
			}
		}
	}
	return nil
}

check_destructuring_assignment :: proc(c: ^Checker, expr_or_assignment: ^Node, source_type_in: ^Type, check_mode := CM_Normal, right_is_this := false) -> ^Type {
	source_type := source_type_in
	target: ^Node
	if expr_or_assignment.kind == .Shorthand_Property_Assignment {
		prop := expr_or_assignment.data.(ast.Variable_Like)
		if prop.initializer != nil {
			if c.strict_null_checks && !has_type_facts(c, check_expression(c, prop.initializer), TFA_Is_Undefined) {
				source_type = get_type_with_facts(c, source_type, TFA_NE_Undefined)
			}
			check_binary_like_expression(c, prop.name, prop.equals_token, prop.initializer, check_mode)
		}
		target = prop.name
	} else {
		target = expr_or_assignment
	}
	if target.kind == .Binary_Expression && target.data.(ast.Binary).operator_token.kind == .Equals_Token {
		check_binary_expression(c, target, check_mode)
		target = target.data.(ast.Binary).left
		if c.strict_null_checks { source_type = get_type_with_facts(c, source_type, TFA_NE_Undefined) }
	}
	if target.kind == .Object_Literal_Expression { return check_object_literal_assignment(c, target, source_type, right_is_this) }
	if target.kind == .Array_Literal_Expression { return check_array_literal_assignment(c, target, source_type, check_mode) }
	return check_reference_assignment(c, target, source_type, check_mode)
}

check_reference_assignment :: proc(c: ^Checker, target: ^Node, source_type: ^Type, check_mode := CM_Normal) -> ^Type {
	target_type := check_expression(c, target, check_mode)
	in_rest := target.parent.kind == .Spread_Assignment
	err := in_rest ? diag.The_target_of_an_object_rest_assignment_must_be_a_variable_or_a_property_access : diag.The_left_hand_side_of_an_assignment_expression_must_be_a_variable_or_a_property_access
	optional_err := in_rest ? diag.The_target_of_an_object_rest_assignment_may_not_be_an_optional_property_access : diag.The_left_hand_side_of_an_assignment_expression_may_not_be_an_optional_property_access
	if check_reference_expression(c, target, err, optional_err) {
		check_type_assignable_to_and_optionally_elaborate(c, source_type, target_type, target, target)
	}
	if target.kind == .Property_Access_Expression && target.data.(ast.Access).name.kind == .Private_Identifier {
		check_external_emit_helpers(c, target.parent, EEH_Class_Private_Field_Set)
	}
	return source_type
}

is_side_effect_free :: proc(node_in: ^Node) -> bool {
	node := ast.skip_parentheses(node_in)
	#partial switch node.kind {
	case .Identifier, .String_Literal, .Regular_Expression_Literal, .Tagged_Template_Expression, .Template_Expression,
	     .No_Substitution_Template_Literal, .Numeric_Literal, .Big_Int_Literal, .True_Keyword, .False_Keyword,
	     .Null_Keyword, .Undefined_Keyword, .Function_Expression, .Class_Expression, .Arrow_Function,
	     .Array_Literal_Expression, .Object_Literal_Expression, .Type_Of_Expression, .Non_Null_Expression,
	     .Jsx_Self_Closing_Element, .Jsx_Element:
		return true
	case .Conditional_Expression:
		d := node.data.(ast.Conditional_Expression)
		return is_side_effect_free(d.when_true) && is_side_effect_free(d.when_false)
	case .Binary_Expression:
		d := node.data.(ast.Binary)
		if ast.is_assignment_operator(d.operator_token.kind) { return false }
		return is_side_effect_free(d.left) && is_side_effect_free(d.right)
	case .Prefix_Unary_Expression, .Postfix_Unary_Expression:
		#partial switch node.data.(ast.Single).op {
		case .Exclamation_Token, .Plus_Token, .Minus_Token, .Tilde_Token: return true
		}
		return false
	}
	return false
}

is_type_equality_comparable_to :: proc(c: ^Checker, source, target: ^Type) -> bool {
	return target.flags & TF_Nullable != 0 || is_type_comparable_to(c, source, target)
}

// check_binary_expression: TS createCheckBinaryExpression. The trampoline is
// replaced by plain recursion.
check_binary_expression :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	d := node.data.(ast.Binary)
	if ast.is_in_js_file(node) && binder.get_assigned_expando_initializer(node) != nil {
		return check_expression(c, d.right, check_mode)
	}
	check_nullish_coalesce_operands(c, node)
	operator := d.operator_token.kind
	if operator == .Equals_Token && (d.left.kind == .Object_Literal_Expression || d.left.kind == .Array_Literal_Expression) {
		return check_destructuring_assignment(c, d.left, check_expression(c, d.right, check_mode), check_mode, d.right.kind == .This_Keyword)
	}
	left_type := check_expression(c, d.left, check_mode)
	if ast.is_logical_or_coalescing_binary_operator(operator) {
		parent := node.parent
		for parent.kind == .Parenthesized_Expression || ast.is_logical_or_coalescing_binary_expression(parent) { parent = parent.parent }
		if operator == .Ampersand_Ampersand_Token || parent.kind == .If_Statement {
			check_testing_known_truthy_callable_or_awaitable_or_enum_member_type(c, d.left, left_type, parent.kind == .If_Statement ? parent.data.(ast.Triple).second : nil)
		}
		if is_binary_logical_operator(operator) {
			check_truthiness_of_type(c, left_type, d.left)
		}
	}
	right_type := check_expression(c, d.right, check_mode)
	return check_binary_like_expression_worker(c, d.left, d.operator_token, d.right, left_type, right_type, check_mode, node)
}

is_binary_logical_operator :: proc(k: ast.Kind) -> bool {
	return k == .Ampersand_Ampersand_Token || k == .Bar_Bar_Token
}

check_nullish_coalesce_operands :: proc(c: ^Checker, node: ^Node) {
	d := node.data.(ast.Binary)
	if d.operator_token.kind != .Question_Question_Token { return }
	if node.parent.kind == .Binary_Expression {
		pd := node.parent.data.(ast.Binary)
		if pd.left.kind == .Binary_Expression && pd.operator_token.kind == .Bar_Bar_Token {
			grammar_error_on_node(c, pd.left, diag._0_and_1_operations_cannot_be_mixed_without_parentheses, ast.token_text(.Question_Question_Token), ast.token_text(pd.operator_token.kind))
		}
	} else if d.left.kind == .Binary_Expression {
		op := d.left.data.(ast.Binary).operator_token.kind
		if op == .Bar_Bar_Token || op == .Ampersand_Ampersand_Token {
			grammar_error_on_node(c, d.left, diag._0_and_1_operations_cannot_be_mixed_without_parentheses, ast.token_text(op), ast.token_text(.Question_Question_Token))
		}
	} else if d.right.kind == .Binary_Expression {
		op := d.right.data.(ast.Binary).operator_token.kind
		if op == .Ampersand_Ampersand_Token {
			grammar_error_on_node(c, d.right, diag._0_and_1_operations_cannot_be_mixed_without_parentheses, ast.token_text(.Question_Question_Token), ast.token_text(op))
		}
	}
	check_nullish_coalesce_operand_left(c, node)
	check_nullish_coalesce_operand_right(c, node)
}

check_nullish_coalesce_operand_left :: proc(c: ^Checker, node: ^Node) {
	left_target := skip_outer_expressions(node.data.(ast.Binary).left, OEK_All)
	nullish_semantics := get_syntactic_nullishness_semantics(c, left_target)
	if nullish_semantics != PS_Sometimes {
		if nullish_semantics == PS_Always {
			error(c, left_target, diag.This_expression_is_always_nullish)
		} else {
			error(c, left_target, diag.Right_operand_of_is_unreachable_because_the_left_operand_is_never_nullish)
		}
	}
}

check_nullish_coalesce_operand_right :: proc(c: ^Checker, node: ^Node) {
	right_target := skip_outer_expressions(node.data.(ast.Binary).right, OEK_All)
	nullish_semantics := get_syntactic_nullishness_semantics(c, right_target)
	if is_not_within_nullish_coalesce_expression(node) { return }
	if nullish_semantics == PS_Always {
		error(c, right_target, diag.This_expression_is_always_nullish)
	} else if nullish_semantics == PS_Never {
		error(c, right_target, diag.This_expression_is_never_nullish)
	}
}

is_not_within_nullish_coalesce_expression :: proc(node: ^Node) -> bool {
	return node.parent.kind != .Binary_Expression || node.parent.data.(ast.Binary).operator_token.kind != .Question_Question_Token
}

get_syntactic_nullishness_semantics :: proc(c: ^Checker, node_in: ^Node) -> Predicate_Semantics {
	node := skip_outer_expressions(node_in)
	#partial switch node.kind {
	case .Await_Expression, .Call_Expression, .Tagged_Template_Expression, .Element_Access_Expression, .Meta_Property,
	     .New_Expression, .Property_Access_Expression, .Yield_Expression, .This_Keyword:
		return PS_Sometimes
	case .Binary_Expression:
		d := node.data.(ast.Binary)
		#partial switch d.operator_token.kind {
		case .Equals_Token, .Question_Question_Token, .Question_Question_Equals_Token, .Bar_Bar_Token, .Bar_Bar_Equals_Token,
		     .Ampersand_Ampersand_Token, .Ampersand_Ampersand_Equals_Token:
			return PS_Sometimes
		case .Comma_Token:
			return get_syntactic_nullishness_semantics(c, d.right)
		}
		return PS_Never
	case .Conditional_Expression:
		d := node.data.(ast.Conditional_Expression)
		return get_syntactic_nullishness_semantics(c, d.when_true) | get_syntactic_nullishness_semantics(c, d.when_false)
	case .Null_Keyword:
		return PS_Always
	case .Identifier:
		if get_resolved_symbol(c, node) == c.undefined_symbol { return PS_Always }
		return PS_Sometimes
	}
	return PS_Never
}

check_truthiness_of_type :: proc(c: ^Checker, type: ^Type, node: ^Node) -> ^Type {
	if type.flags & TF_Void != 0 {
		error(c, node, diag.An_expression_of_type_void_cannot_be_tested_for_truthiness)
	} else {
		semantics := get_syntactic_truthy_semantics(c, node)
		if semantics != PS_Sometimes {
			error(c, node, semantics == PS_Always ? diag.This_kind_of_expression_is_always_truthy : diag.This_kind_of_expression_is_always_falsy)
		}
	}
	return type
}

get_syntactic_truthy_semantics :: proc(c: ^Checker, node_in: ^Node) -> Predicate_Semantics {
	node := skip_outer_expressions(node_in)
	#partial switch node.kind {
	case .Numeric_Literal:
		text := node.data.(ast.Literal).text
		if text == "0" || text == "1" { return PS_Sometimes }
		return PS_Always
	case .Array_Literal_Expression, .Arrow_Function, .Big_Int_Literal, .Class_Expression, .Function_Expression,
	     .Jsx_Element, .Jsx_Self_Closing_Element, .Object_Literal_Expression, .Regular_Expression_Literal:
		return PS_Always
	case .Void_Expression, .Null_Keyword:
		return PS_Never
	case .No_Substitution_Template_Literal, .String_Literal:
		return node.data.(ast.Literal).text != "" ? PS_Always : PS_Never
	case .Conditional_Expression:
		d := node.data.(ast.Conditional_Expression)
		return get_syntactic_truthy_semantics(c, d.when_true) | get_syntactic_truthy_semantics(c, d.when_false)
	case .Identifier:
		if get_resolved_symbol(c, node) == c.undefined_symbol { return PS_Never }
		return PS_Sometimes
	}
	return PS_Sometimes
}

check_truthiness_expression :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	return check_truthiness_of_type(c, check_expression(c, node, check_mode), node)
}

check_binary_like_expression :: proc(c: ^Checker, left, operator_token, right: ^Node, check_mode := CM_Normal, error_node: ^Node = nil) -> ^Type {
	operator := operator_token.kind
	if operator == .Equals_Token && (left.kind == .Object_Literal_Expression || left.kind == .Array_Literal_Expression) {
		return check_destructuring_assignment(c, left, check_expression(c, right, check_mode), check_mode, right.kind == .This_Keyword)
	}
	left_type: ^Type
	if is_binary_logical_operator(operator) {
		left_type = check_truthiness_expression(c, left, check_mode)
	} else {
		left_type = check_expression(c, left, check_mode)
	}
	right_type := check_expression(c, right, check_mode)
	return check_binary_like_expression_worker(c, left, operator_token, right, left_type, right_type, check_mode, error_node)
}

// Binary_Ctx: the state that TS's nested helper functions of
// checkBinaryLikeExpressionWorker close over.
Binary_Ctx :: struct {
	left, operator_token, right, error_node: ^Node,
	left_type, right_type: ^Type,
	operator: ast.Kind,
}

Type_Relation_Proc :: proc(c: ^Checker, left, right: ^Type) -> bool

both_are_big_int_like :: proc(c: ^Checker, left, right: ^Type) -> bool {
	return is_type_assignable_to_kind(c, left, TF_BigInt_Like) && is_type_assignable_to_kind(c, right, TF_BigInt_Like)
}

close_enough_for_plus :: proc(c: ^Checker, left, right: ^Type) -> bool {
	close_enough_kind := TF_Number_Like | TF_BigInt_Like | TF_String_Like | TF_Any_Or_Unknown
	return is_type_assignable_to_kind(c, left, close_enough_kind) && is_type_assignable_to_kind(c, right, close_enough_kind)
}

comparable_for_relational :: proc(c: ^Checker, left, right: ^Type) -> bool {
	if is_type_any(left) || is_type_any(right) { return true }
	left_assignable_to_number := is_type_assignable_to(c, left, c.number_or_big_int_type)
	right_assignable_to_number := is_type_assignable_to(c, right, c.number_or_big_int_type)
	return left_assignable_to_number && right_assignable_to_number || !left_assignable_to_number && !right_assignable_to_number && are_types_comparable(c, left, right)
}

comparable_for_equality :: proc(c: ^Checker, left, right: ^Type) -> bool {
	return is_type_equality_comparable_to(c, left, right) || is_type_equality_comparable_to(c, right, left)
}

check_binary_like_expression_worker :: proc(c: ^Checker, left, operator_token, right: ^Node, left_type_in, right_type_in: ^Type, check_mode := CM_Normal, error_node: ^Node = nil) -> ^Type {
	bx := Binary_Ctx{left, operator_token, right, error_node, left_type_in, right_type_in, operator_token.kind}
	operator := bx.operator
	#partial switch operator {
	case .Asterisk_Token, .Asterisk_Asterisk_Token, .Asterisk_Equals_Token, .Asterisk_Asterisk_Equals_Token,
	     .Slash_Token, .Slash_Equals_Token, .Percent_Token, .Percent_Equals_Token, .Minus_Token, .Minus_Equals_Token,
	     .Less_Than_Less_Than_Token, .Less_Than_Less_Than_Equals_Token, .Greater_Than_Greater_Than_Token,
	     .Greater_Than_Greater_Than_Equals_Token, .Greater_Than_Greater_Than_Greater_Than_Token,
	     .Greater_Than_Greater_Than_Greater_Than_Equals_Token, .Bar_Token, .Bar_Equals_Token, .Caret_Token,
	     .Caret_Equals_Token, .Ampersand_Token, .Ampersand_Equals_Token:
		if bx.left_type == c.silent_never_type || bx.right_type == c.silent_never_type { return c.silent_never_type }
		bx.left_type = check_non_null_type(c, bx.left_type, left)
		bx.right_type = check_non_null_type(c, bx.right_type, right)
		suggested_operator, has_suggestion := get_suggested_boolean_operator(operator)
		if bx.left_type.flags & TF_Boolean_Like != 0 && bx.right_type.flags & TF_Boolean_Like != 0 && has_suggestion {
			error(c, error_node != nil ? error_node : operator_token, diag.The_0_operator_is_not_allowed_for_boolean_types_Consider_using_1_instead, ast.token_text(operator), ast.token_text(suggested_operator))
			return c.number_type
		}
		left_ok := check_arithmetic_operand_type(c, left, bx.left_type, diag.The_left_hand_side_of_an_arithmetic_operation_must_be_of_type_any_number_bigint_or_an_enum_type, true)
		right_ok := check_arithmetic_operand_type(c, right, bx.right_type, diag.The_right_hand_side_of_an_arithmetic_operation_must_be_of_type_any_number_bigint_or_an_enum_type, true)
		result_type: ^Type
		if is_type_assignable_to_kind(c, bx.left_type, TF_Any_Or_Unknown) && is_type_assignable_to_kind(c, bx.right_type, TF_Any_Or_Unknown) ||
		   !(maybe_type_of_kind(c, bx.left_type, TF_BigInt_Like) || maybe_type_of_kind(c, bx.right_type, TF_BigInt_Like)) {
			result_type = c.number_type
		} else if both_are_big_int_like(c, bx.left_type, bx.right_type) {
			#partial switch operator {
			case .Greater_Than_Greater_Than_Greater_Than_Token, .Greater_Than_Greater_Than_Greater_Than_Equals_Token:
				report_operator_error(c, &bx)
			case .Asterisk_Asterisk_Token, .Asterisk_Asterisk_Equals_Token:
				if c.language_version < .ES2016 {
					error(c, error_node, diag.Exponentiation_cannot_be_performed_on_bigint_values_unless_the_target_option_is_set_to_es2016_or_later)
				}
			}
			result_type = c.bigint_type
		} else {
			report_operator_error(c, &bx, both_are_big_int_like)
			result_type = c.error_type
		}
		if left_ok && right_ok {
			check_assignment_operator(c, &bx, result_type)
			#partial switch operator {
			case .Less_Than_Less_Than_Token, .Less_Than_Less_Than_Equals_Token, .Greater_Than_Greater_Than_Token,
			     .Greater_Than_Greater_Than_Equals_Token, .Greater_Than_Greater_Than_Greater_Than_Token,
			     .Greater_Than_Greater_Than_Greater_Than_Equals_Token:
				rhs_eval := evaluate(c, right)
				if v, ok := rhs_eval.value.(f64); ok && abs(v) >= 32 {
					error_or_suggestion(c, walk_up_parenthesized_expressions(right.parent.parent).kind == .Enum_Member, error_node != nil ? error_node : operator_token, diag.This_operation_can_be_simplified_This_shift_is_identical_to_0_1_2, text_of_node(left), ast.token_text(operator), fmt.aprintf("%v", js_mod(v, 32), allocator = c.allocator))
				}
			}
		}
		return result_type
	case .Plus_Token, .Plus_Equals_Token:
		if bx.left_type == c.silent_never_type || bx.right_type == c.silent_never_type { return c.silent_never_type }
		if !is_type_assignable_to_kind(c, bx.left_type, TF_String_Like) && !is_type_assignable_to_kind(c, bx.right_type, TF_String_Like) {
			bx.left_type = check_non_null_type(c, bx.left_type, left)
			bx.right_type = check_non_null_type(c, bx.right_type, right)
		}
		result_type: ^Type
		if is_type_assignable_to_kind(c, bx.left_type, TF_Number_Like, true) && is_type_assignable_to_kind(c, bx.right_type, TF_Number_Like, true) {
			result_type = c.number_type
		} else if is_type_assignable_to_kind(c, bx.left_type, TF_BigInt_Like, true) && is_type_assignable_to_kind(c, bx.right_type, TF_BigInt_Like, true) {
			result_type = c.bigint_type
		} else if is_type_assignable_to_kind(c, bx.left_type, TF_String_Like, true) || is_type_assignable_to_kind(c, bx.right_type, TF_String_Like, true) {
			result_type = c.string_type
		} else if is_type_any(bx.left_type) || is_type_any(bx.right_type) {
			result_type = is_error_type(c, bx.left_type) || is_error_type(c, bx.right_type) ? c.error_type : c.any_type
		}
		if result_type != nil && !check_for_disallowed_es_symbol_operand(c, &bx, operator) { return result_type }
		if result_type == nil {
			report_operator_error(c, &bx, close_enough_for_plus)
			return c.any_type
		}
		if operator == .Plus_Equals_Token { check_assignment_operator(c, &bx, result_type) }
		return result_type
	case .Less_Than_Token, .Greater_Than_Token, .Less_Than_Equals_Token, .Greater_Than_Equals_Token:
		if check_for_disallowed_es_symbol_operand(c, &bx, operator) {
			bx.left_type = get_base_type_of_literal_type_for_comparison(c, check_non_null_type(c, bx.left_type, left))
			bx.right_type = get_base_type_of_literal_type_for_comparison(c, check_non_null_type(c, bx.right_type, right))
			report_operator_error_unless(c, &bx, comparable_for_relational)
		}
		return c.boolean_type
	case .Equals_Equals_Token, .Exclamation_Equals_Token, .Equals_Equals_Equals_Token, .Exclamation_Equals_Equals_Token:
		if check_mode & CM_Type_Only == 0 {
			if (is_literal_expression_of_object(left) || is_literal_expression_of_object(right)) && (!ast.is_in_js_file(left) || operator == .Equals_Equals_Equals_Token || operator == .Exclamation_Equals_Equals_Token) {
				eq_type := operator == .Equals_Equals_Token || operator == .Equals_Equals_Equals_Token
				error(c, error_node, diag.This_condition_will_always_return_0_since_JavaScript_compares_objects_by_reference_not_value, eq_type ? "false" : "true")
			}
			check_nan_equality(c, error_node, operator, left, right)
			report_operator_error_unless(c, &bx, comparable_for_equality)
		}
		return c.boolean_type
	case .Instance_Of_Keyword:
		return check_instance_of_expression(c, left, right, bx.left_type, bx.right_type, check_mode)
	case .In_Keyword:
		return check_in_expression(c, left, right, bx.left_type, bx.right_type)
	case .Ampersand_Ampersand_Token, .Ampersand_Ampersand_Equals_Token:
		result_type := bx.left_type
		if has_type_facts(c, bx.left_type, TFA_Truthy) {
			ts := [2]^Type{extract_definitely_falsy_types(c, c.strict_null_checks ? bx.left_type : get_base_type_of_literal_type(c, bx.right_type)), bx.right_type}
			result_type = get_union_type(c, ts[:])
		}
		if operator == .Ampersand_Ampersand_Equals_Token { check_assignment_operator(c, &bx, bx.right_type) }
		return result_type
	case .Bar_Bar_Token, .Bar_Bar_Equals_Token:
		result_type := bx.left_type
		if has_type_facts(c, bx.left_type, TFA_Falsy) {
			ts := [2]^Type{get_non_nullable_type(c, remove_definitely_falsy_types(c, bx.left_type)), bx.right_type}
			result_type = get_union_type(c, ts[:], .Subtype)
		}
		if operator == .Bar_Bar_Equals_Token { check_assignment_operator(c, &bx, bx.right_type) }
		return result_type
	case .Question_Question_Token, .Question_Question_Equals_Token:
		result_type := bx.left_type
		if has_type_facts(c, bx.left_type, TFA_EQ_Undefined_Or_Null) {
			ts := [2]^Type{get_non_nullable_type(c, bx.left_type), bx.right_type}
			result_type = get_union_type(c, ts[:], .Subtype)
		}
		if operator == .Question_Question_Equals_Token { check_assignment_operator(c, &bx, bx.right_type) }
		return result_type
	case .Equals_Token:
		decl_kind := left.parent.kind == .Binary_Expression ? ast.get_assignment_declaration_kind(left.parent) : .None
		check_assignment_declaration(c, decl_kind, bx.right_type)
		if is_assignment_declaration(c, &bx, decl_kind) {
			rt := bx.right_type
			if rt.flags & TF_Object == 0 || decl_kind != .Module_Exports && decl_kind != .Prototype && !is_empty_object_type(c, rt) && !is_function_object_type(c, rt) && get_object_flags(rt) & OF_Class == 0 {
				check_assignment_operator(c, &bx, rt)
			}
			return bx.left_type
		}
		check_assignment_operator(c, &bx, bx.right_type)
		return bx.right_type
	case .Comma_Token:
		allow_unreachable := c.options.allow_unreachable_code.? or_else false
		if !allow_unreachable && is_side_effect_free(left) && !is_indirect_call(left.parent) {
			sf := ast.get_source_file_of_node(left)
			start := scanner.skip_trivia(sf.text, left.pos)
			in_2657 := false
			for &d in sf.diagnostics {
				if d.message.code == diag.JSX_expressions_must_have_one_parent_element.code && start >= d.start && start < d.start + d.length {
					in_2657 = true
					break
				}
			}
			if !in_2657 { error(c, left, diag.Left_side_of_comma_operator_is_unused_and_has_no_side_effects) }
		}
		return bx.right_type
	}
	panic("unreachable: check_binary_like_expression_worker")
}

js_mod :: proc(a, b: f64) -> f64 {
	r := a - b * f64(i64(a / b))
	return r
}

is_indirect_call :: proc(node: ^Node) -> bool {
	if node.kind != .Binary_Expression { return false }
	d := node.data.(ast.Binary)
	p := node.parent
	if p.kind != .Parenthesized_Expression || d.left.kind != .Numeric_Literal || d.left.data.(ast.Literal).text != "0" { return false }
	pp := p.parent
	if !(pp.kind == .Call_Expression && ast.expression_of(pp) == p || pp.kind == .Tagged_Template_Expression) { return false }
	return ast.is_access_expression(d.right) || d.right.kind == .Identifier && ast.identifier_text(d.right) == "eval"
}

check_for_disallowed_es_symbol_operand :: proc(c: ^Checker, bx: ^Binary_Ctx, operator: ast.Kind) -> bool {
	offending: ^Node
	if maybe_type_of_kind_considering_base_constraint(c, bx.left_type, TF_ES_Symbol_Like) {
		offending = bx.left
	} else if maybe_type_of_kind_considering_base_constraint(c, bx.right_type, TF_ES_Symbol_Like) {
		offending = bx.right
	}
	if offending != nil {
		error(c, offending, diag.The_0_operator_cannot_be_applied_to_type_symbol, ast.token_text(operator))
		return false
	}
	return true
}

get_suggested_boolean_operator :: proc(operator: ast.Kind) -> (ast.Kind, bool) {
	#partial switch operator {
	case .Bar_Token, .Bar_Equals_Token: return .Bar_Bar_Token, true
	case .Caret_Token, .Caret_Equals_Token: return .Exclamation_Equals_Equals_Token, true
	case .Ampersand_Token, .Ampersand_Equals_Token: return .Ampersand_Ampersand_Token, true
	}
	return .Unknown, false
}

Assignment_Operator_Ctx :: struct {
	left, right, operator_token: ^Node,
	left_type, value_type: ^Type,
}

check_assignment_operator :: proc(c: ^Checker, bx: ^Binary_Ctx, value_type: ^Type) {
	if !ast.is_assignment_operator(bx.operator) { return }
	ac := new(Assignment_Operator_Ctx, c.allocator)
	ac^ = {bx.left, bx.right, bx.operator_token, bx.left_type, value_type}
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		x := cast(^Assignment_Operator_Ctx)data
		left := x.left
		assignee_type := x.left_type
		if is_compound_assignment(x.operator_token.kind) && left.kind == .Property_Access_Expression {
			assignee_type = check_property_access_expression(c, left, CM_Normal, true)
		}
		if check_reference_expression(c, left, diag.The_left_hand_side_of_an_assignment_expression_must_be_a_variable_or_a_property_access, diag.The_left_hand_side_of_an_assignment_expression_may_not_be_an_optional_property_access) {
			head_message: Maybe(Message)
			if (c.options.exact_optional_property_types.? or_else false) && left.kind == .Property_Access_Expression && maybe_type_of_kind(c, x.value_type, TF_Undefined) {
				target := get_type_of_property_of_type(c, get_type_of_expression(c, ast.expression_of(left)), escaped_text_of(left.data.(ast.Access).name))
				if is_exact_optional_property_mismatch(c, x.value_type, target) {
					head_message = diag.Type_0_is_not_assignable_to_type_1_with_exactOptionalPropertyTypes_Colon_true_Consider_adding_undefined_to_the_type_of_the_target
				}
			}
			check_type_assignable_to_and_optionally_elaborate(c, x.value_type, assignee_type, left, x.right, head_message)
		}
	}, ac)
}

is_compound_assignment :: proc(k: ast.Kind) -> bool {
	return k >= .Plus_Equals_Token && k <= .Caret_Equals_Token
}

is_assignment_declaration :: proc(c: ^Checker, bx: ^Binary_Ctx, kind: ast.Assignment_Declaration_Kind) -> bool {
	#partial switch kind {
	case .Module_Exports:
		return true
	case .Exports_Property, .Property, .Prototype, .Prototype_Property, .This_Property:
		symbol := get_symbol_of_node(c, bx.left)
		init := binder.get_assigned_expando_initializer(bx.right)
		return init != nil && init.kind == .Object_Literal_Expression && symbol != nil && symbol.exports != nil && len(symbol.exports.symbols) > 0
	}
	return false
}

report_operator_error_unless :: proc(c: ^Checker, bx: ^Binary_Ctx, types_are_compatible: Type_Relation_Proc) -> bool {
	if !types_are_compatible(c, bx.left_type, bx.right_type) {
		report_operator_error(c, bx, types_are_compatible)
		return true
	}
	return false
}

report_operator_error :: proc(c: ^Checker, bx: ^Binary_Ctx, is_related: Type_Relation_Proc = nil) {
	would_work_with_await := false
	err_node := bx.error_node != nil ? bx.error_node : bx.operator_token
	if is_related != nil {
		awaited_left_type := get_awaited_type_no_alias(c, bx.left_type)
		awaited_right_type := get_awaited_type_no_alias(c, bx.right_type)
		would_work_with_await = !(awaited_left_type == bx.left_type && awaited_right_type == bx.right_type) && awaited_left_type != nil && awaited_right_type != nil && is_related(c, awaited_left_type, awaited_right_type)
	}
	effective_left := bx.left_type
	effective_right := bx.right_type
	if !would_work_with_await && is_related != nil {
		effective_left, effective_right = get_base_types_if_unrelated(c, bx.left_type, bx.right_type, is_related)
	}
	left_str, right_str := get_type_names_for_error_display(c, effective_left, effective_right)
	#partial switch bx.operator_token.kind {
	case .Equals_Equals_Equals_Token, .Equals_Equals_Token, .Exclamation_Equals_Equals_Token, .Exclamation_Equals_Token:
		error_and_maybe_suggest_await(c, err_node, would_work_with_await, diag.This_comparison_appears_to_be_unintentional_because_the_types_0_and_1_have_no_overlap, left_str, right_str)
		return
	}
	error_and_maybe_suggest_await(c, err_node, would_work_with_await, diag.Operator_0_cannot_be_applied_to_types_1_and_2, ast.token_text(bx.operator_token.kind), left_str, right_str)
}

get_type_names_for_error_display :: proc(c: ^Checker, left, right: ^Type) -> (string, string) {
	left_str := symbol_value_declaration_is_context_sensitive(c, left.symbol) ? type_to_string(c, left, left.symbol.value_declaration) : type_to_string(c, left)
	right_str := symbol_value_declaration_is_context_sensitive(c, right.symbol) ? type_to_string(c, right, right.symbol.value_declaration) : type_to_string(c, right)
	if left_str == right_str {
		left_str = type_to_string(c, left, nil, TFF_Use_Fully_Qualified_Type)
		right_str = type_to_string(c, right, nil, TFF_Use_Fully_Qualified_Type)
	}
	return left_str, right_str
}

symbol_value_declaration_is_context_sensitive :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	return symbol != nil && symbol.value_declaration != nil && ast.is_expression(symbol.value_declaration) && !is_context_sensitive(c, symbol.value_declaration)
}

check_nan_equality :: proc(c: ^Checker, error_node: ^Node, operator: ast.Kind, left, right: ^Node) {
	is_left_nan := is_global_nan(c, ast.skip_parentheses(left))
	is_right_nan := is_global_nan(c, ast.skip_parentheses(right))
	if is_left_nan || is_right_nan {
		err := error(c, error_node, diag.This_condition_will_always_return_0, ast.token_text(operator == .Equals_Equals_Equals_Token || operator == .Equals_Equals_Token ? .False_Keyword : .True_Keyword))
		if is_left_nan && is_right_nan { return }
		operator_string := operator == .Exclamation_Equals_Equals_Token || operator == .Exclamation_Equals_Token ? "!" : ""
		location := is_left_nan ? right : left
		expression := ast.skip_parentheses(location)
		name := ast.is_entity_name_expression(expression) ? entity_name_to_string(expression) : "..."
		add_related_info(err, create_diagnostic_for_node(c, location, diag.Did_you_mean_0, fmt.aprintf("%sNumber.isNaN(%s)", operator_string, name, allocator = c.allocator)))
	}
}

is_global_nan :: proc(c: ^Checker, expr: ^Node) -> bool {
	if expr.kind == .Identifier && ast.identifier_text(expr) == "NaN" {
		global_nan_symbol := get_global_nan_symbol(c)
		return global_nan_symbol != nil && global_nan_symbol == get_resolved_symbol(c, expr)
	}
	return false
}

get_base_types_if_unrelated :: proc(c: ^Checker, left_type, right_type: ^Type, is_related: Type_Relation_Proc) -> (^Type, ^Type) {
	left_base := get_base_type_of_literal_type(c, left_type)
	right_base := get_base_type_of_literal_type(c, right_type)
	if !is_related(c, left_base, right_base) { return left_base, right_base }
	return left_type, right_type
}

is_literal_expression_of_object :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Object_Literal_Expression, .Array_Literal_Expression, .Regular_Expression_Literal, .Function_Expression, .Class_Expression:
		return true
	}
	return false
}

// check_assignment_declaration: TS checkAssignmentDeclaration (a class
// exported through `module.exports = {...}` colliding with a @typedef).
check_assignment_declaration :: proc(c: ^Checker, kind: ast.Assignment_Declaration_Kind, right_type: ^Type) {
	if kind != .Module_Exports { return }
	for prop in get_properties_of_object_type(c, right_type) {
		prop_type := get_type_of_symbol(c, prop)
		if prop_type.symbol != nil && .Class in prop_type.symbol.flags {
			name := prop.escaped_name
			symbol := resolve_name(c, prop.value_declaration, name, ast.SYMBOL_TYPE, nil, false)
			if symbol == nil { continue }
			has_typedef := false
			for d in symbol.declarations { if d.kind == .JSDoc_Typedef_Tag { has_typedef = true; break } }
			if has_typedef {
				add_duplicate_declaration_errors_for_symbols(c, symbol, diag.Duplicate_identifier_0, ast.symbol_name(prop), prop)
				add_duplicate_declaration_errors_for_symbols(c, prop, diag.Duplicate_identifier_0, ast.symbol_name(prop), symbol)
			}
		}
	}
}
