package checker

// Type relation entry points, signature relations and simple relations
// (checker.ts isTypeDerivedFrom .. getNormalizedTupleType, without the
// expression elaboration helpers which live in elaborate.odin).

import "core:fmt"

import "../ast"
import "../jsnum"
import diag "../diagnostics"

Error_Reporter :: struct {
	func: proc(c: ^Checker, data: rawptr, message: Message, args: []string),
	data: rawptr,
}

report :: proc(c: ^Checker, r: ^Error_Reporter, message: Message, args: ..string) {
	if r != nil && r.func != nil { r.func(c, r.data, message, args) }
}

Incompatible_Error_Reporter :: struct {
	func: proc(c: ^Checker, data: rawptr, source, target: ^Type),
	data: rawptr,
}

// Message_Chain_Thunk: TS `containingMessageChain: () => DiagnosticMessageChain`.
Message_Chain_Thunk :: struct {
	func: proc(c: ^Checker, data: rawptr) -> ^Message_Chain,
	data: rawptr,
}

Error_Output_Container :: struct {
	errors:       [dynamic]^Diagnostic,
	skip_logging: bool,
}

compare :: #force_inline proc(c: ^Checker, cmp: Type_Comparer, s, t: ^Type, report_errors := false) -> Ternary {
	return cmp.func(c, cmp.data, s, t, report_errors)
}

compare_types_assignable_comparer :: Type_Comparer{func = proc(c: ^Checker, _: rawptr, s, t: ^Type, _: bool) -> Ternary { return compare_types_assignable(c, s, t) }}
compare_types_identical_comparer :: Type_Comparer{func = proc(c: ^Checker, _: rawptr, s, t: ^Type, _: bool) -> Ternary { return compare_types_identical(c, s, t) }}
compare_types_subtype_of_comparer :: Type_Comparer{func = proc(c: ^Checker, _: rawptr, s, t: ^Type, _: bool) -> Ternary { return compare_types_subtype_of(c, s, t) }}

is_type_identical_to :: proc(c: ^Checker, source, target: ^Type) -> bool {
	return is_type_related_to(c, source, target, &c.identity_relation)
}

compare_types_identical :: proc(c: ^Checker, source, target: ^Type) -> Ternary {
	return is_type_related_to(c, source, target, &c.identity_relation) ? T_True : T_False
}

compare_types_assignable :: proc(c: ^Checker, source, target: ^Type) -> Ternary {
	return is_type_related_to(c, source, target, &c.assignable_relation) ? T_True : T_False
}

compare_types_subtype_of :: proc(c: ^Checker, source, target: ^Type) -> Ternary {
	return is_type_related_to(c, source, target, &c.subtype_relation) ? T_True : T_False
}

is_type_subtype_of :: proc(c: ^Checker, source, target: ^Type) -> bool {
	return is_type_related_to(c, source, target, &c.subtype_relation)
}

is_type_strict_subtype_of :: proc(c: ^Checker, source, target: ^Type) -> bool {
	return is_type_related_to(c, source, target, &c.strict_subtype_relation)
}

is_type_assignable_to :: proc(c: ^Checker, source, target: ^Type) -> bool {
	return is_type_related_to(c, source, target, &c.assignable_relation)
}

is_type_derived_from :: proc(c: ^Checker, source, target: ^Type) -> bool {
	if source.flags & TF_Union != 0 {
		for t in union_types(source) { if !is_type_derived_from(c, t, target) { return false } }
		return true
	}
	if target.flags & TF_Union != 0 {
		for t in union_types(target) { if is_type_derived_from(c, source, t) { return true } }
		return false
	}
	if source.flags & TF_Intersection != 0 {
		for t in union_types(source) { if is_type_derived_from(c, t, target) { return true } }
		return false
	}
	if source.flags & TF_Instantiable_Non_Primitive != 0 {
		bc := get_base_constraint_of_type(c, source)
		return is_type_derived_from(c, bc != nil ? bc : c.unknown_type, target)
	}
	if is_empty_anonymous_object_type(c, target) { return source.flags & (TF_Object | TF_Non_Primitive) != 0 }
	if target == c.global_object_type { return source.flags & (TF_Object | TF_Non_Primitive) != 0 && !is_empty_anonymous_object_type(c, source) }
	if target == c.global_function_type { return source.flags & TF_Object != 0 && is_function_object_type(c, source) }
	return has_base_type(c, source, get_target_type(target)) || (is_array_type(c, target) && !is_readonly_array_type(c, target) && is_type_derived_from(c, source, c.global_readonly_array_type))
}

is_type_comparable_to :: proc(c: ^Checker, source, target: ^Type) -> bool {
	return is_type_related_to(c, source, target, &c.comparable_relation)
}

are_types_comparable :: proc(c: ^Checker, type1, type2: ^Type) -> bool {
	return is_type_comparable_to(c, type1, type2) || is_type_comparable_to(c, type2, type1)
}

check_type_assignable_to :: proc(c: ^Checker, source, target: ^Type, error_node: ^Node, head_message: Maybe(Message) = nil, containing_message_chain: ^Message_Chain_Thunk = nil, error_output_object: ^Error_Output_Container = nil) -> bool {
	return check_type_related_to(c, source, target, &c.assignable_relation, error_node, head_message, containing_message_chain, error_output_object)
}

check_type_assignable_to_and_optionally_elaborate :: proc(c: ^Checker, source, target: ^Type, error_node: ^Node, expr: ^Node, head_message: Maybe(Message) = nil, containing_message_chain: ^Message_Chain_Thunk = nil) -> bool {
	return check_type_related_to_and_optionally_elaborate(c, source, target, &c.assignable_relation, error_node, expr, head_message, containing_message_chain, nil)
}

check_type_related_to_and_optionally_elaborate :: proc(c: ^Checker, source, target: ^Type, relation: ^Relation, error_node: ^Node, expr: ^Node, head_message: Maybe(Message), containing_message_chain: ^Message_Chain_Thunk, error_output_container: ^Error_Output_Container) -> bool {
	if is_type_related_to(c, source, target, relation) { return true }
	if error_node == nil || !elaborate_error(c, expr, source, target, relation, head_message, containing_message_chain, error_output_container) {
		return check_type_related_to(c, source, target, relation, error_node, head_message, containing_message_chain, error_output_container)
	}
	return false
}

is_or_has_generic_conditional :: proc(type: ^Type) -> bool {
	if type.flags & TF_Conditional != 0 { return true }
	if type.flags & TF_Intersection != 0 {
		for t in union_types(type) { if is_or_has_generic_conditional(t) { return true } }
	}
	return false
}

check_type_comparable_to :: proc(c: ^Checker, source, target: ^Type, error_node: ^Node, head_message: Maybe(Message) = nil, containing_message_chain: ^Message_Chain_Thunk = nil) -> bool {
	return check_type_related_to(c, source, target, &c.comparable_relation, error_node, head_message, containing_message_chain)
}

is_signature_assignable_to :: proc(c: ^Checker, source, target: ^Signature, ignore_return_types: bool) -> bool {
	return compare_signatures_related(c, source, target, ignore_return_types ? SCM_Ignore_Return_Types : SCM_None, false, nil, nil, compare_types_assignable_comparer, nil) != T_False
}

is_top_signature :: proc(c: ^Checker, s: ^Signature) -> bool {
	if s.type_parameters == nil && (s.this_parameter == nil || is_type_any(get_type_of_parameter(c, s.this_parameter))) && len(s.parameters) == 1 && signature_has_rest_parameter(s) {
		param_type := get_type_of_parameter(c, s.parameters[0])
		rest_type := is_array_type(c, param_type) ? get_type_arguments(c, param_type)[0] : param_type
		return rest_type.flags & (TF_Any | TF_Never) != 0 && get_return_type_of_signature(c, s).flags & TF_Any_Or_Unknown != 0
	}
	return false
}

compare_signatures_related :: proc(c: ^Checker, source_in, target_in: ^Signature, check_mode: Signature_Check_Mode, report_errors: bool, error_reporter: ^Error_Reporter, incompatible_error_reporter: ^Incompatible_Error_Reporter, compare_types: Type_Comparer, report_unreliable_markers: ^Type_Mapper) -> Ternary {
	source, target := source_in, target_in
	if source == target { return T_True }
	if !(check_mode & SCM_Strict_Top_Signature != 0 && is_top_signature(c, source)) && is_top_signature(c, target) { return T_True }
	if check_mode & SCM_Strict_Top_Signature != 0 && is_top_signature(c, source) && !is_top_signature(c, target) { return T_False }
	target_count := get_parameter_count(c, target)
	source_has_more_parameters := !has_effective_rest_parameter(c, target) &&
		(check_mode & SCM_Strict_Arity != 0 ? has_effective_rest_parameter(c, source) || get_parameter_count(c, source) > target_count : get_min_argument_count(c, source) > target_count)
	if source_has_more_parameters {
		if report_errors && check_mode & SCM_Strict_Arity == 0 {
			report(c, error_reporter, diag.Target_signature_provides_too_few_arguments_Expected_0_or_more_but_got_1, itoa(get_min_argument_count(c, source)), itoa(target_count))
		}
		return T_False
	}
	if source.type_parameters != nil && raw_data(source.type_parameters) != raw_data(target.type_parameters) {
		target = get_canonical_signature(c, target)
		source = instantiate_signature_in_context_of(c, source, target, nil, compare_types)
	}
	source_count := get_parameter_count(c, source)
	source_rest_type := get_non_array_rest_type(c, source)
	target_rest_type := get_non_array_rest_type(c, target)
	if source_rest_type != nil || target_rest_type != nil {
		instantiate_type(c, source_rest_type != nil ? source_rest_type : target_rest_type, report_unreliable_markers)
	}
	kind := target.declaration != nil ? target.declaration.kind : ast.Kind.Unknown
	strict_variance := check_mode & SCM_Callback == 0 && c.strict_function_types && kind != .Method_Declaration && kind != .Method_Signature && kind != .Constructor
	result := T_True
	source_this_type := get_this_type_of_signature(c, source)
	if source_this_type != nil && source_this_type != c.void_type {
		target_this_type := get_this_type_of_signature(c, target)
		if target_this_type != nil {
			related := !strict_variance ? compare(c, compare_types, source_this_type, target_this_type, false) : T_False
			if related == T_False { related = compare(c, compare_types, target_this_type, source_this_type, report_errors) }
			if related == T_False {
				if report_errors { report(c, error_reporter, diag.The_this_types_of_each_signature_are_incompatible) }
				return T_False
			}
			result &= related
		}
	}
	param_count := source_rest_type != nil || target_rest_type != nil ? min(source_count, target_count) : max(source_count, target_count)
	rest_index := source_rest_type != nil || target_rest_type != nil ? param_count - 1 : -1
	for i in 0 ..< param_count {
		source_type := i == rest_index ? get_rest_or_any_type_at_position(c, source, i) : try_get_type_at_position(c, source, i)
		target_type := i == rest_index ? get_rest_or_any_type_at_position(c, target, i) : try_get_type_at_position(c, target, i)
		if source_type != nil && target_type != nil && (source_type != target_type || check_mode & SCM_Strict_Arity != 0) {
			source_sig: ^Signature
			target_sig: ^Signature
			if !(check_mode & SCM_Callback != 0 || is_instantiated_generic_parameter(c, source, i)) {
				source_sig = get_single_call_signature(c, get_non_nullable_type(c, source_type))
			}
			if !(check_mode & SCM_Callback != 0 || is_instantiated_generic_parameter(c, target, i)) {
				target_sig = get_single_call_signature(c, get_non_nullable_type(c, target_type))
			}
			callbacks := source_sig != nil && target_sig != nil && get_type_predicate_of_signature(c, source_sig) == nil && get_type_predicate_of_signature(c, target_sig) == nil &&
				get_type_facts(c, source_type, TFA_Is_Undefined_Or_Null) == get_type_facts(c, target_type, TFA_Is_Undefined_Or_Null)
			related: Ternary
			if callbacks {
				related = compare_signatures_related(c, target_sig, source_sig, (check_mode & SCM_Strict_Arity) | (strict_variance ? SCM_Strict_Callback : SCM_Bivariant_Callback), report_errors, error_reporter, incompatible_error_reporter, compare_types, report_unreliable_markers)
			} else {
				if check_mode & SCM_Callback == 0 && !strict_variance { related = compare(c, compare_types, source_type, target_type, false) }
				if related == T_False { related = compare(c, compare_types, target_type, source_type, report_errors) }
			}
			if related != T_False && check_mode & SCM_Strict_Arity != 0 && i >= get_min_argument_count(c, source) && i < get_min_argument_count(c, target) && compare(c, compare_types, source_type, target_type, false) != T_False {
				related = T_False
			}
			if related == T_False {
				if report_errors {
					report(c, error_reporter, diag.Types_of_parameters_0_and_1_are_incompatible, ast.unescape_leading_underscores(get_parameter_name_at_position(c, source, i)), ast.unescape_leading_underscores(get_parameter_name_at_position(c, target, i)))
				}
				return T_False
			}
			result &= related
		}
	}
	if check_mode & SCM_Ignore_Return_Types == 0 {
		target_return_type: ^Type
		if is_resolving_return_type_of_signature(c, target) {
			target_return_type = c.any_type
		} else if target.declaration != nil && is_js_constructor(c, target.declaration) {
			target_return_type = get_declared_type_of_class_or_interface(c, get_merged_symbol(c, target.declaration.symbol))
		} else {
			target_return_type = get_return_type_of_signature(c, target)
		}
		if target_return_type == c.void_type || target_return_type == c.any_type { return result }
		source_return_type: ^Type
		if is_resolving_return_type_of_signature(c, source) {
			source_return_type = c.any_type
		} else if source.declaration != nil && is_js_constructor(c, source.declaration) {
			source_return_type = get_declared_type_of_class_or_interface(c, get_merged_symbol(c, source.declaration.symbol))
		} else {
			source_return_type = get_return_type_of_signature(c, source)
		}
		target_type_predicate := get_type_predicate_of_signature(c, target)
		if target_type_predicate != nil {
			source_type_predicate := get_type_predicate_of_signature(c, source)
			if source_type_predicate != nil {
				result &= compare_type_predicate_related_to(c, source_type_predicate, target_type_predicate, report_errors, error_reporter, compare_types)
			} else if target_type_predicate.kind == .Identifier || target_type_predicate.kind == .This {
				if report_errors { report(c, error_reporter, diag.Signature_0_must_be_a_type_predicate, signature_to_string(c, source)) }
				return T_False
			}
		} else {
			r: Ternary
			if check_mode & SCM_Bivariant_Callback != 0 { r = compare(c, compare_types, target_return_type, source_return_type, false) }
			if r == T_False { r = compare(c, compare_types, source_return_type, target_return_type, report_errors) }
			result &= r
			if result == T_False && report_errors && incompatible_error_reporter != nil {
				incompatible_error_reporter.func(c, incompatible_error_reporter.data, source_return_type, target_return_type)
			}
		}
	}
	return result
}

compare_type_predicate_related_to :: proc(c: ^Checker, source, target: ^Type_Predicate, report_errors: bool, error_reporter: ^Error_Reporter, compare_types: Type_Comparer) -> Ternary {
	if source.kind != target.kind {
		if report_errors {
			report(c, error_reporter, diag.A_this_based_type_guard_is_not_compatible_with_a_parameter_based_type_guard)
			report(c, error_reporter, diag.Type_predicate_0_is_not_assignable_to_1, type_predicate_to_string(c, source), type_predicate_to_string(c, target))
		}
		return T_False
	}
	if source.kind == .Identifier || source.kind == .Asserts_Identifier {
		if source.parameter_index != target.parameter_index {
			if report_errors {
				report(c, error_reporter, diag.Parameter_0_is_not_in_the_same_position_as_parameter_1, source.parameter_name, target.parameter_name)
				report(c, error_reporter, diag.Type_predicate_0_is_not_assignable_to_1, type_predicate_to_string(c, source), type_predicate_to_string(c, target))
			}
			return T_False
		}
	}
	related: Ternary
	if source.type == target.type {
		related = T_True
	} else if source.type != nil && target.type != nil {
		related = compare(c, compare_types, source.type, target.type, report_errors)
	}
	if related == T_False && report_errors {
		report(c, error_reporter, diag.Type_predicate_0_is_not_assignable_to_1, type_predicate_to_string(c, source), type_predicate_to_string(c, target))
	}
	return related
}

is_implementation_compatible_with_overload :: proc(c: ^Checker, implementation, overload: ^Signature) -> bool {
	erased_source := get_erased_signature(c, implementation)
	erased_target := get_erased_signature(c, overload)
	source_return_type := get_return_type_of_signature(c, erased_source)
	target_return_type := get_return_type_of_signature(c, erased_target)
	if target_return_type == c.void_type || is_type_related_to(c, target_return_type, source_return_type, &c.assignable_relation) || is_type_related_to(c, source_return_type, target_return_type, &c.assignable_relation) {
		return is_signature_assignable_to(c, erased_source, erased_target, true)
	}
	return false
}

is_unknown_like_union_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if c.strict_null_checks && type.flags & TF_Union != 0 {
		if type.object_flags & OF_Is_Unknown_Like_Union_Computed == 0 {
			types := union_types(type)
			is_unknown_like := false
			if len(types) >= 3 && types[0].flags & TF_Undefined != 0 && types[1].flags & TF_Null != 0 {
				for t in types { if is_empty_anonymous_object_type(c, t) { is_unknown_like = true; break } }
			}
			type.object_flags |= OF_Is_Unknown_Like_Union_Computed | (is_unknown_like ? OF_Is_Unknown_Like_Union : 0)
		}
		return type.object_flags & OF_Is_Unknown_Like_Union != 0
	}
	return false
}

contains_undefined_type :: proc(type: ^Type) -> bool {
	t := type.flags & TF_Union != 0 ? union_types(type)[0] : type
	return t.flags & TF_Undefined != 0
}

contains_non_missing_undefined_type :: proc(c: ^Checker, type: ^Type) -> bool {
	candidate := type.flags & TF_Union != 0 ? union_types(type)[0] : type
	return candidate.flags & TF_Undefined != 0 && candidate != c.missing_type
}

@(private = "file")
enum_value_string :: proc(v: Evaluated_Value) -> string {
	switch x in v {
	case string: return fmt.aprintf("\"%s\"", escape_string(x))
	case f64: return jsnum.to_string(x)
	}
	return ""
}

is_enum_type_related_to :: proc(c: ^Checker, source, target: ^Symbol, error_reporter: ^Error_Reporter = nil) -> bool {
	source_symbol := .Enum_Member in source.flags ? get_parent_of_symbol(c, source) : source
	target_symbol := .Enum_Member in target.flags ? get_parent_of_symbol(c, target) : target
	if source_symbol == target_symbol { return true }
	if source_symbol.escaped_name != target_symbol.escaped_name || .Regular_Enum not_in source_symbol.flags || .Regular_Enum not_in target_symbol.flags { return false }
	id := fmt.aprintf("%d,%d", symbol_id(source_symbol), symbol_id(target_symbol))
	if entry, ok := c.enum_relation[id]; ok && !(entry & RCR_Failed != 0 && error_reporter != nil) {
		return entry & RCR_Succeeded != 0
	}
	target_enum_type := get_type_of_symbol(c, target_symbol)
	for source_property in get_properties_of_type(c, get_type_of_symbol(c, source_symbol)) {
		if .Enum_Member not_in source_property.flags { continue }
		target_property := get_property_of_type(c, target_enum_type, source_property.escaped_name)
		if target_property == nil || .Enum_Member not_in target_property.flags {
			if error_reporter != nil {
				report(c, error_reporter, diag.Property_0_is_missing_in_type_1, ast.symbol_name(source_property), type_to_string(c, get_declared_type_of_symbol(c, target_symbol), nil, TFF_Use_Fully_Qualified_Type))
			}
			c.enum_relation[id] = RCR_Failed
			return false
		}
		source_value := get_enum_member_value(c, get_declaration_of_kind(source_property, .Enum_Member)).value
		target_value := get_enum_member_value(c, get_declaration_of_kind(target_property, .Enum_Member)).value
		if source_value != target_value {
			_, source_is_string := source_value.(string)
			_, target_is_string := target_value.(string)
			if source_value != nil && target_value != nil {
				if error_reporter != nil {
					report(c, error_reporter, diag.Each_declaration_of_0_1_differs_in_its_value_where_2_was_expected_but_3_was_given, ast.symbol_name(target_symbol), ast.symbol_name(target_property), enum_value_string(target_value), enum_value_string(source_value))
				}
				c.enum_relation[id] = RCR_Failed
				return false
			}
			if source_is_string || target_is_string {
				if error_reporter != nil {
					known := source_value != nil ? source_value : target_value
					report(c, error_reporter, diag.One_value_of_0_1_is_the_string_2_and_the_other_is_assumed_to_be_an_unknown_numeric_value, ast.symbol_name(target_symbol), ast.symbol_name(target_property), enum_value_string(known))
				}
				c.enum_relation[id] = RCR_Failed
				return false
			}
		}
	}
	c.enum_relation[id] = RCR_Succeeded
	return true
}

@(private = "file")
literal_values_equal :: proc(a, b: ^Type) -> bool {
	return a.data.(Literal_Data).value == b.data.(Literal_Data).value
}

is_simple_type_related_to :: proc(c: ^Checker, source, target: ^Type, relation: ^Relation, error_reporter: ^Error_Reporter = nil) -> bool {
	s := source.flags
	t := target.flags
	if t & TF_Any != 0 || s & TF_Never != 0 || source == c.wildcard_type { return true }
	if t & TF_Unknown != 0 && !(relation == &c.strict_subtype_relation && s & TF_Any != 0) { return true }
	if t & TF_Never != 0 { return false }
	if s & TF_String_Like != 0 && t & TF_String != 0 { return true }
	if s & TF_String_Literal != 0 && s & TF_Enum_Literal != 0 && t & TF_String_Literal != 0 && t & TF_Enum_Literal == 0 && literal_values_equal(source, target) { return true }
	if s & TF_Number_Like != 0 && t & TF_Number != 0 { return true }
	if s & TF_Number_Literal != 0 && s & TF_Enum_Literal != 0 && t & TF_Number_Literal != 0 && t & TF_Enum_Literal == 0 && literal_values_equal(source, target) { return true }
	if s & TF_BigInt_Like != 0 && t & TF_BigInt != 0 { return true }
	if s & TF_Boolean_Like != 0 && t & TF_Boolean != 0 { return true }
	if s & TF_ES_Symbol_Like != 0 && t & TF_ES_Symbol != 0 { return true }
	if s & TF_Enum != 0 && t & TF_Enum != 0 && source.symbol.escaped_name == target.symbol.escaped_name && is_enum_type_related_to(c, source.symbol, target.symbol, error_reporter) { return true }
	if s & TF_Enum_Literal != 0 && t & TF_Enum_Literal != 0 {
		if s & TF_Union != 0 && t & TF_Union != 0 && is_enum_type_related_to(c, source.symbol, target.symbol, error_reporter) { return true }
		if s & TF_Literal != 0 && t & TF_Literal != 0 && literal_values_equal(source, target) && is_enum_type_related_to(c, source.symbol, target.symbol, error_reporter) { return true }
	}
	if s & TF_Undefined != 0 && (!c.strict_null_checks && t & TF_Union_Or_Intersection == 0 || t & (TF_Undefined | TF_Void) != 0) { return true }
	if s & TF_Null != 0 && (!c.strict_null_checks && t & TF_Union_Or_Intersection == 0 || t & TF_Null != 0) { return true }
	if s & TF_Object != 0 && t & TF_Non_Primitive != 0 && !(relation == &c.strict_subtype_relation && is_empty_anonymous_object_type(c, source) && get_object_flags(source) & OF_Fresh_Literal == 0) { return true }
	if relation == &c.assignable_relation || relation == &c.comparable_relation {
		if s & TF_Any != 0 { return true }
		if s & TF_Number != 0 && (t & TF_Enum != 0 || t & TF_Number_Literal != 0 && t & TF_Enum_Literal != 0) { return true }
		if s & TF_Number_Literal != 0 && s & TF_Enum_Literal == 0 && (t & TF_Enum != 0 || t & TF_Number_Literal != 0 && t & TF_Enum_Literal != 0 && literal_values_equal(source, target)) { return true }
		if is_unknown_like_union_type(c, target) { return true }
	}
	return false
}

is_type_related_to :: proc(c: ^Checker, source_in, target_in: ^Type, relation: ^Relation) -> bool {
	source, target := source_in, target_in
	if is_fresh_literal_type(source) { source = source.regular_type }
	if is_fresh_literal_type(target) { target = target.regular_type }
	if source == target { return true }
	if relation != &c.identity_relation {
		if relation == &c.comparable_relation && target.flags & TF_Never == 0 && is_simple_type_related_to(c, target, source, relation) || is_simple_type_related_to(c, source, target, relation) {
			return true
		}
	} else if (source.flags | target.flags) & (TF_Union_Or_Intersection | TF_Indexed_Access | TF_Conditional | TF_Substitution) == 0 {
		if source.flags != target.flags { return false }
		if source.flags & TF_Singleton != 0 { return true }
	}
	if source.flags & TF_Object != 0 && target.flags & TF_Object != 0 {
		if related, ok := relation[get_relation_key(c, source, target, IS_None, relation, false)]; ok {
			return related & RCR_Succeeded != 0
		}
	}
	if source.flags & TF_Structured_Or_Instantiable != 0 || target.flags & TF_Structured_Or_Instantiable != 0 {
		return check_type_related_to(c, source, target, relation, nil)
	}
	return false
}

is_ignored_jsx_property :: proc(source: ^Type, source_prop: ^Symbol) -> bool {
	return get_object_flags(source) & OF_Jsx_Attributes != 0 && ast.is_hyphenated_jsx_name(source_prop.escaped_name)
}

get_normalized_type :: proc(c: ^Checker, type_in: ^Type, writing: bool) -> ^Type {
	type := type_in
	for {
		t: ^Type
		if is_fresh_literal_type(type) {
			t = type.regular_type
		} else if is_generic_tuple_type(c, type) {
			t = get_normalized_tuple_type(c, type, writing)
		} else if get_object_flags(type) & OF_Reference != 0 {
			if type_ref(type).node != nil {
				t = create_type_reference(c, type_ref(type).target, get_type_arguments(c, type))
			} else {
				t = get_single_base_for_non_augmenting_subtype(c, type)
				if t == nil { t = type }
			}
		} else if type.flags & TF_Union_Or_Intersection != 0 {
			t = get_normalized_union_or_intersection_type(c, type, writing)
		} else if type.flags & TF_Substitution != 0 {
			t = writing ? type.data.(Substitution_Data).base_type : get_substitution_intersection(c, type)
		} else if type.flags & TF_Simplifiable != 0 {
			t = get_simplified_type(c, type, writing)
		} else {
			t = type
		}
		if t == type { return t }
		type = t
	}
}

get_normalized_union_or_intersection_type :: proc(c: ^Checker, type: ^Type, writing: bool) -> ^Type {
	reduced := get_reduced_type(c, type)
	if reduced != type { return reduced }
	if type.flags & TF_Intersection != 0 && should_normalize_intersection(c, type) {
		types := union_types(type)
		normalized: []^Type
		for t, i in types {
			n := get_normalized_type(c, t, writing)
			if normalized == nil && n != t {
				normalized = make([]^Type, len(types), c.allocator)
				copy(normalized, types[:i])
			}
			if normalized != nil { normalized[i] = n }
		}
		if normalized != nil { return get_intersection_type(c, normalized) }
	}
	return type
}

should_normalize_intersection :: proc(c: ^Checker, type: ^Type) -> bool {
	has_instantiable := false
	has_nullable_or_empty := false
	for t in union_types(type) {
		has_instantiable ||= t.flags & TF_Instantiable != 0
		has_nullable_or_empty ||= t.flags & TF_Nullable != 0 || is_empty_anonymous_object_type(c, t)
		if has_instantiable && has_nullable_or_empty { return true }
	}
	return false
}

get_normalized_tuple_type :: proc(c: ^Checker, type: ^Type, writing: bool) -> ^Type {
	elements := get_element_types(c, type)
	normalized: []^Type
	for t, i in elements {
		n := t.flags & TF_Simplifiable != 0 ? get_simplified_type(c, t, writing) : t
		if normalized == nil && n != t {
			normalized = make([]^Type, len(elements), c.allocator)
			copy(normalized, elements[:i])
		}
		if normalized != nil { normalized[i] = n }
	}
	return normalized != nil ? create_normalized_tuple_type(c, type_target(type), normalized) : type
}
