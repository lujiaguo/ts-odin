package checker

// Port of checkTypeRelatedTo and supporting machinery (checker.ts).

import "core:fmt"
import "core:strings"

import "../ast"
import "../core"
import diag "../diagnostics"

Intersection_State :: distinct u8
IS_None   :: Intersection_State(0)
IS_Source :: Intersection_State(1 << 0)
IS_Target :: Intersection_State(1 << 1)

Recursion_Flags :: distinct u8
RF_None   :: Recursion_Flags(0)
RF_Source :: Recursion_Flags(1 << 0)
RF_Target :: Recursion_Flags(1 << 1)
RF_Both   :: RF_Source | RF_Target

Expanding_Flags :: distinct u8
XF_None   :: Expanding_Flags(0)
XF_Source :: Expanding_Flags(1)
XF_Target :: Expanding_Flags(1 << 1)
XF_Both   :: XF_Source | XF_Target

Diagnostic_And_Arguments :: struct {
	message: Message,
	args:    []string,
}

// Relater: the closure state of TS checkTypeRelatedTo.
Relater :: struct {
	c:                        ^Checker,
	relation:                 ^Relation,
	error_node:               ^Node,
	error_info:               ^Message_Chain,
	related_info:             [dynamic]^Diagnostic,
	maybe_keys:               [dynamic]string,
	maybe_keys_set:           map[string]bool,
	source_stack:             [dynamic]^Type,
	target_stack:             [dynamic]^Type,
	maybe_count:              int,
	source_depth:             int,
	target_depth:             int,
	expanding_flags:          Expanding_Flags,
	overflow:                 bool,
	override_next_error_info: int,
	skip_parent_counter:      int,
	last_skipped_info:        [2]^Type, // [0] == nil when unset
	has_last_skipped_info:    bool,
	incompatible_stack:       [dynamic]Diagnostic_And_Arguments,
	has_incompatible_stack:   bool,
	relation_count:           int,
	head_message:             Maybe(Message),
}

Error_Calculation_State :: struct {
	error_info:               ^Message_Chain,
	last_skipped_info:        [2]^Type,
	has_last_skipped_info:    bool,
	incompatible_stack:       [dynamic]Diagnostic_And_Arguments,
	has_incompatible_stack:   bool,
	override_next_error_info: int,
	skip_parent_counter:      int,
	related_info:             [dynamic]^Diagnostic,
}

check_type_related_to :: proc(c: ^Checker, source, target: ^Type, relation: ^Relation, error_node: ^Node, head_message: Maybe(Message) = nil, containing_message_chain: ^Message_Chain_Thunk = nil, error_output_container: ^Error_Output_Container = nil) -> bool {
	r := Relater{c = c, relation = relation, error_node = error_node, head_message = head_message}
	r.relation_count = (16_000_000 - len(relation)) >> 3
	assert(relation != &c.identity_relation || error_node == nil, "no error reporting in identity checking")

	result := rel_is_related_to(&r, source, target, RF_Both, error_node != nil, head_message)
	if r.has_incompatible_stack {
		rel_report_incompatible_stack(&r)
	}
	if r.overflow {
		id := get_relation_key(c, source, target, IS_None, relation, false)
		relation[id] = RCR_Failed | (r.relation_count <= 0 ? RCR_Complexity_Overflow : RCR_Stack_Depth_Overflow)
		message := r.relation_count <= 0 ? diag.Excessive_complexity_comparing_types_0_and_1 : diag.Excessive_stack_depth_comparing_types_0_and_1
		d := error(c, r.error_node != nil ? r.error_node : c.current_node, message, type_to_string(c, source), type_to_string(c, target))
		if error_output_container != nil {
			append(&error_output_container.errors, d)
		}
	} else if r.error_info != nil {
		if containing_message_chain != nil {
			chain := containing_message_chain.func(c, containing_message_chain.data)
			if chain != nil {
				concatenate_diagnostic_message_chains(chain, r.error_info)
				r.error_info = chain
			}
		}
		related_information: [dynamic]Diagnostic
		if _, has_head := head_message.?; has_head && error_node != nil && result == T_False && source.symbol != nil {
			links := get_symbol_links(c, source.symbol)
			if links.originating_import != nil && !ast.is_import_call(links.originating_import) {
				helpful_retry := check_type_related_to(c, get_type_of_symbol(c, links.target), target, relation, nil)
				if helpful_retry {
					d := create_diagnostic_for_node(c, links.originating_import, diag.Type_originates_at_this_import_A_namespace_style_import_cannot_be_called_or_constructed_and_will_cause_a_failure_at_runtime_Consider_using_a_default_import_or_import_require_here_instead)
					append(&related_information, d^)
				}
			}
		}
		d := create_diagnostic_for_node_from_message_chain(c, ast.get_source_file_of_node(r.error_node), r.error_node, r.error_info, related_information[:])
		if len(r.related_info) > 0 {
			add_related_info(d, ..r.related_info[:])
		}
		if error_output_container != nil {
			append(&error_output_container.errors, d)
		}
		if error_output_container == nil || !error_output_container.skip_logging {
			diagnostic_collection_add(&c.diagnostics, d)
		}
	}
	return result != T_False
}

rel_reset_error_info :: proc(r: ^Relater, saved: Error_Calculation_State) {
	r.error_info = saved.error_info
	r.last_skipped_info = saved.last_skipped_info
	r.has_last_skipped_info = saved.has_last_skipped_info
	r.incompatible_stack = saved.incompatible_stack
	r.has_incompatible_stack = saved.has_incompatible_stack
	r.override_next_error_info = saved.override_next_error_info
	r.skip_parent_counter = saved.skip_parent_counter
	r.related_info = saved.related_info
}

rel_capture_error_calculation_state :: proc(r: ^Relater) -> Error_Calculation_State {
	s := Error_Calculation_State{
		error_info = r.error_info,
		last_skipped_info = r.last_skipped_info,
		has_last_skipped_info = r.has_last_skipped_info,
		has_incompatible_stack = r.has_incompatible_stack,
		override_next_error_info = r.override_next_error_info,
		skip_parent_counter = r.skip_parent_counter,
	}
	if r.has_incompatible_stack {
		s.incompatible_stack = make([dynamic]Diagnostic_And_Arguments, 0, len(r.incompatible_stack))
		append(&s.incompatible_stack, ..r.incompatible_stack[:])
	}
	if len(r.related_info) > 0 {
		s.related_info = make([dynamic]^Diagnostic, 0, len(r.related_info))
		append(&s.related_info, ..r.related_info[:])
	}
	return s
}

rel_report_incompatible_error :: proc(r: ^Relater, message: Message, args: ..string) {
	r.override_next_error_info += 1
	r.has_last_skipped_info = false
	r.has_incompatible_stack = true
	append(&r.incompatible_stack, Diagnostic_And_Arguments{message, clone_strings(args)})
}

clone_strings :: proc(args: []string) -> []string {
	out := make([]string, len(args))
	copy(out, args)
	return out
}

rel_report_incompatible_stack :: proc(r: ^Relater) {
	c := r.c
	stack := r.incompatible_stack
	r.incompatible_stack = nil
	r.has_incompatible_stack = false
	info := r.last_skipped_info
	has_info := r.has_last_skipped_info
	r.has_last_skipped_info = false
	if len(stack) == 1 {
		rel_report_error(r, stack[0].message, ..stack[0].args)
		if has_info {
			rel_report_relation_error(r, nil, info[0], info[1])
		}
		return
	}
	path := ""
	secondary_root_errors: [dynamic]Diagnostic_And_Arguments
	for len(stack) > 0 {
		entry := pop(&stack)
		msg, args := entry.message, entry.args
		switch msg.code {
		case diag.Types_of_property_0_are_incompatible.code:
			if len(path) >= 4 && path[:4] == "new " {
				path = fmt.aprintf("(%s)", path)
			}
			str := args[0]
			if len(path) == 0 {
				path = str
			} else if is_identifier_text_for_target(str, core.get_emit_script_target(c.options)) {
				path = fmt.aprintf("%s.%s", path, str)
			} else if len(str) > 0 && str[0] == '[' && str[len(str) - 1] == ']' {
				path = fmt.aprintf("%s%s", path, str)
			} else {
				path = fmt.aprintf("%s[%s]", path, str)
			}
		case diag.Call_signature_return_types_0_and_1_are_incompatible.code,
		     diag.Construct_signature_return_types_0_and_1_are_incompatible.code,
		     diag.Call_signatures_with_no_arguments_have_incompatible_return_types_0_and_1.code,
		     diag.Construct_signatures_with_no_arguments_have_incompatible_return_types_0_and_1.code:
			if len(path) == 0 {
				mapped_msg := msg
				if msg.code == diag.Call_signatures_with_no_arguments_have_incompatible_return_types_0_and_1.code {
					mapped_msg = diag.Call_signature_return_types_0_and_1_are_incompatible
				} else if msg.code == diag.Construct_signatures_with_no_arguments_have_incompatible_return_types_0_and_1.code {
					mapped_msg = diag.Construct_signature_return_types_0_and_1_are_incompatible
				}
				inject_at(&secondary_root_errors, 0, Diagnostic_And_Arguments{mapped_msg, clone_strings([]string{args[0], args[1]})})
			} else {
				is_construct := msg.code == diag.Construct_signature_return_types_0_and_1_are_incompatible.code || msg.code == diag.Construct_signatures_with_no_arguments_have_incompatible_return_types_0_and_1.code
				no_args := msg.code == diag.Call_signatures_with_no_arguments_have_incompatible_return_types_0_and_1.code || msg.code == diag.Construct_signatures_with_no_arguments_have_incompatible_return_types_0_and_1.code
				prefix := is_construct ? "new " : ""
				params := no_args ? "" : "..."
				path = fmt.aprintf("%s%s(%s)", prefix, path, params)
			}
		case diag.Type_at_position_0_in_source_is_not_compatible_with_type_at_position_1_in_target.code:
			inject_at(&secondary_root_errors, 0, Diagnostic_And_Arguments{diag.Type_at_position_0_in_source_is_not_compatible_with_type_at_position_1_in_target, clone_strings([]string{args[0], args[1]})})
		case diag.Type_at_positions_0_through_1_in_source_is_not_compatible_with_type_at_position_2_in_target.code:
			inject_at(&secondary_root_errors, 0, Diagnostic_And_Arguments{diag.Type_at_positions_0_through_1_in_source_is_not_compatible_with_type_at_position_2_in_target, clone_strings([]string{args[0], args[1], args[2]})})
		case:
			panic(fmt.tprintf("Unhandled Diagnostic: %d", msg.code))
		}
	}
	if len(path) > 0 {
		rel_report_error(r, path[len(path) - 1] == ')' ? diag.The_types_returned_by_0_are_incompatible_between_these_types : diag.The_types_of_0_are_incompatible_between_these_types, path)
	} else if len(secondary_root_errors) > 0 {
		ordered_remove(&secondary_root_errors, 0)
	}
	for e in secondary_root_errors {
		msg := e.message
		msg.elided_in_compatability_pyramid = false // temporarily override elision
		rel_report_error(r, msg, ..e.args)
	}
	if has_info {
		rel_report_relation_error(r, nil, info[0], info[1])
	}
}

rel_report_error :: proc(r: ^Relater, message: Message, args: ..string) {
	assert(r.error_node != nil)
	if r.has_incompatible_stack { rel_report_incompatible_stack(r) }
	if message.elided_in_compatability_pyramid { return }
	if r.skip_parent_counter == 0 {
		r.error_info = chain_diagnostic_messages(r.c, r.error_info, message, ..args)
	} else {
		r.skip_parent_counter -= 1
	}
}

rel_report_parent_skipped_error :: proc(r: ^Relater, message: Message, args: ..string) {
	rel_report_error(r, message, ..args)
	r.skip_parent_counter += 1
}

rel_associate_related_info :: proc(r: ^Relater, info: ^Diagnostic) {
	assert(r.error_info != nil)
	append(&r.related_info, info)
}

rel_error_reporter :: proc(r: ^Relater) -> Error_Reporter {
	return Error_Reporter{
		func = proc(c: ^Checker, data: rawptr, message: Message, args: []string) {
			rel_report_error(cast(^Relater)data, message, ..args)
		},
		data = r,
	}
}

rel_report_relation_error :: proc(r: ^Relater, message_in: Maybe(Message), source, target: ^Type) {
	c := r.c
	message := message_in
	if r.has_incompatible_stack { rel_report_incompatible_stack(r) }
	source_type, target_type := get_type_names_for_error_display(c, source, target)
	generalized_source := source
	generalized_source_type := source_type

	if target.flags & TF_Never == 0 && is_literal_type(source) && !type_could_have_top_level_singleton_types(c, target) {
		generalized_source = get_base_type_of_literal_type(c, source)
		assert(!is_type_assignable_to(c, generalized_source, target), "generalized source shouldn't be assignable")
		generalized_source_type = get_type_name_for_error_display(c, generalized_source)
	}

	target_flags := target.flags & TF_Indexed_Access != 0 && source.flags & TF_Indexed_Access == 0 ? indexed_access_data(target).object_type.flags : target.flags

	if target_flags & TF_Type_Parameter != 0 && target != c.marker_super_type_for_check && target != c.marker_sub_type_for_check {
		constraint := get_base_constraint_of_type(c, target)
		needs_original_source := false
		related_to_constraint := false
		if constraint != nil {
			related_to_constraint = is_type_assignable_to(c, generalized_source, constraint)
			if !related_to_constraint {
				needs_original_source = is_type_assignable_to(c, source, constraint)
				related_to_constraint = needs_original_source
			}
		}
		if related_to_constraint {
			rel_report_error(r, diag._0_is_assignable_to_the_constraint_of_type_1_but_1_could_be_instantiated_with_a_different_subtype_of_constraint_2, needs_original_source ? source_type : generalized_source_type, target_type, type_to_string(c, constraint))
		} else {
			r.error_info = nil
			rel_report_error(r, diag._0_could_be_instantiated_with_an_arbitrary_type_which_could_be_unrelated_to_1, target_type, generalized_source_type)
		}
	}

	if m, ok := message.?; !ok {
		if r.relation == &c.comparable_relation {
			message = diag.Type_0_is_not_comparable_to_type_1
		} else if source_type == target_type {
			message = diag.Type_0_is_not_assignable_to_type_1_Two_different_types_with_this_name_exist_but_they_are_unrelated
		} else if c.exact_optional_property_types && len(get_exact_optional_unassignable_properties(c, source, target)) > 0 {
			message = diag.Type_0_is_not_assignable_to_type_1_with_exactOptionalPropertyTypes_Colon_true_Consider_adding_undefined_to_the_types_of_the_target_s_properties
		} else {
			if source.flags & TF_String_Literal != 0 && target.flags & TF_Union != 0 {
				suggested_type := get_suggested_type_for_nonexistent_string_literal_type(c, source, target)
				if suggested_type != nil {
					rel_report_error(r, diag.Type_0_is_not_assignable_to_type_1_Did_you_mean_2, generalized_source_type, target_type, type_to_string(c, suggested_type))
					return
				}
			}
			message = diag.Type_0_is_not_assignable_to_type_1
		}
	} else if m.code == diag.Argument_of_type_0_is_not_assignable_to_parameter_of_type_1.code && c.exact_optional_property_types && len(get_exact_optional_unassignable_properties(c, source, target)) > 0 {
		message = diag.Argument_of_type_0_is_not_assignable_to_parameter_of_type_1_with_exactOptionalPropertyTypes_Colon_true_Consider_adding_undefined_to_the_types_of_the_target_s_properties
	}
	rel_report_error(r, message.?, generalized_source_type, target_type)
}

rel_try_elaborate_errors_for_primitives_and_objects :: proc(r: ^Relater, source, target: ^Type) {
	c := r.c
	source_type := symbol_value_declaration_is_context_sensitive(c, source.symbol) ? type_to_string(c, source, source.symbol.value_declaration) : type_to_string(c, source)
	target_type := symbol_value_declaration_is_context_sensitive(c, target.symbol) ? type_to_string(c, target, target.symbol.value_declaration) : type_to_string(c, target)
	if (c.global_string_type == source && c.string_type == target) ||
	   (c.global_number_type == source && c.number_type == target) ||
	   (c.global_boolean_type == source && c.boolean_type == target) ||
	   (get_global_es_symbol_type(c) == source && c.es_symbol_type == target) {
		rel_report_error(r, diag._0_is_a_primitive_but_1_is_a_wrapper_object_Prefer_using_0_when_possible, target_type, source_type)
	}
}

rel_try_elaborate_array_like_errors :: proc(r: ^Relater, source, target: ^Type, report_errors: bool) -> bool {
	c := r.c
	if is_tuple_type(source) {
		if iface(type_target(source)).tuple.readonly && is_mutable_array_or_tuple(c, target) {
			if report_errors {
				rel_report_error(r, diag.The_type_0_is_readonly_and_cannot_be_assigned_to_the_mutable_type_1, type_to_string(c, source), type_to_string(c, target))
			}
			return false
		}
		return is_array_or_tuple_type(c, target)
	}
	if is_readonly_array_type(c, source) && is_mutable_array_or_tuple(c, target) {
		if report_errors {
			rel_report_error(r, diag.The_type_0_is_readonly_and_cannot_be_assigned_to_the_mutable_type_1, type_to_string(c, source), type_to_string(c, target))
		}
		return false
	}
	if is_tuple_type(target) {
		return is_array_type(c, source)
	}
	return true
}

rel_is_related_to_worker :: proc(r: ^Relater, source, target: ^Type, report_errors: bool) -> Ternary {
	return rel_is_related_to(r, source, target, RF_Both, report_errors)
}

// rel_comparer: isRelatedTo as a Type_Comparer callback.
rel_comparer :: proc(r: ^Relater) -> Type_Comparer {
	return Type_Comparer{
		func = proc(c: ^Checker, data: rawptr, s, t: ^Type, report_errors: bool) -> Ternary {
			return rel_is_related_to(cast(^Relater)data, s, t, RF_Both, report_errors)
		},
		data = r,
	}
}

// isRelatedTo: compare two types and return Ternary.True if they are related
// with no assumptions, Ternary.Maybe if related with assumptions of other
// relationships, or Ternary.False if they are not related.
rel_is_related_to :: proc(r: ^Relater, original_source, original_target: ^Type, recursion_flags: Recursion_Flags = RF_Both, report_errors := false, head_message: Maybe(Message) = nil, intersection_state := IS_None) -> Ternary {
	c := r.c
	if original_source == original_target { return T_True }

	// Before normalization: if `source` is an object type and `target` is
	// primitive, just return the isSimpleTypeRelatedTo result.
	if original_source.flags & TF_Object != 0 && original_target.flags & TF_Primitive != 0 {
		reporter := rel_error_reporter(r)
		if r.relation == &c.comparable_relation && original_target.flags & TF_Never == 0 && is_simple_type_related_to(c, original_target, original_source, r.relation) ||
		   is_simple_type_related_to(c, original_source, original_target, r.relation, report_errors ? &reporter : nil) {
			return T_True
		}
		if report_errors {
			rel_report_error_results(r, original_source, original_target, original_source, original_target, head_message)
		}
		return T_False
	}

	source := get_normalized_type(c, original_source, false)
	target := get_normalized_type(c, original_target, true)

	if source == target { return T_True }

	if r.relation == &c.identity_relation {
		if source.flags != target.flags { return T_False }
		if source.flags & TF_Singleton != 0 { return T_True }
		return rel_recursive_type_related_to(r, source, target, false, IS_None, recursion_flags)
	}

	// Fast path: a type parameter compared to exactly its constraint.
	if source.flags & TF_Type_Parameter != 0 && get_constraint_of_type(c, source) == target {
		return T_True
	}

	// Relating a definitely non-nullable type to a union of null and/or
	// undefined plus a single non-nullable type: remove null/undefined.
	if source.flags & TF_Definitely_Non_Nullable != 0 && target.flags & TF_Union != 0 {
		types := union_types(target)
		candidate: ^Type
		if len(types) == 2 && types[0].flags & TF_Nullable != 0 {
			candidate = types[1]
		} else if len(types) == 3 && types[0].flags & TF_Nullable != 0 && types[1].flags & TF_Nullable != 0 {
			candidate = types[2]
		}
		if candidate != nil && candidate.flags & TF_Nullable == 0 {
			target = get_normalized_type(c, candidate, true)
			if source == target { return T_True }
		}
	}

	{
		reporter := rel_error_reporter(r)
		if r.relation == &c.comparable_relation && target.flags & TF_Never == 0 && is_simple_type_related_to(c, target, source, r.relation) ||
		   is_simple_type_related_to(c, source, target, r.relation, report_errors ? &reporter : nil) {
			return T_True
		}
	}

	if source.flags & TF_Structured_Or_Instantiable != 0 || target.flags & TF_Structured_Or_Instantiable != 0 {
		is_performing_excess_property_checks := intersection_state & IS_Target == 0 && (is_object_literal_type(source) && get_object_flags(source) & OF_Fresh_Literal != 0)
		if is_performing_excess_property_checks {
			if rel_has_excess_properties(r, source, target, report_errors) {
				if report_errors {
					rel_report_relation_error(r, head_message, source, original_target.alias_symbol != nil ? original_target : target)
				}
				return T_False
			}
		}

		is_performing_common_property_checks := (r.relation != &c.comparable_relation || is_unit_type(source)) &&
			intersection_state & IS_Target == 0 &&
			source.flags & (TF_Primitive | TF_Object | TF_Intersection) != 0 && source != c.global_object_type &&
			target.flags & (TF_Object | TF_Intersection) != 0 && is_weak_type(c, target) &&
			(len(get_properties_of_type(c, source)) > 0 || type_has_call_or_construct_signatures(c, source))
		is_comparing_jsx_attributes := get_object_flags(source) & OF_Jsx_Attributes != 0
		if is_performing_common_property_checks && !has_common_properties(c, source, target, is_comparing_jsx_attributes) {
			if report_errors {
				source_string := type_to_string(c, original_source.alias_symbol != nil ? original_source : source)
				target_string := type_to_string(c, original_target.alias_symbol != nil ? original_target : target)
				calls := get_signatures_of_type(c, source, .Call)
				constructs := get_signatures_of_type(c, source, .Construct)
				if len(calls) > 0 && rel_is_related_to(r, get_return_type_of_signature(c, calls[0]), target, RF_Source, false) != T_False ||
				   len(constructs) > 0 && rel_is_related_to(r, get_return_type_of_signature(c, constructs[0]), target, RF_Source, false) != T_False {
					rel_report_error(r, diag.Value_of_type_0_has_no_properties_in_common_with_type_1_Did_you_mean_to_call_it, source_string, target_string)
				} else {
					rel_report_error(r, diag.Type_0_has_no_properties_in_common_with_type_1, source_string, target_string)
				}
			}
			return T_False
		}

		skip_caching := source.flags & TF_Union != 0 && len(union_types(source)) < 4 && target.flags & TF_Union == 0 ||
			target.flags & TF_Union != 0 && len(union_types(target)) < 4 && source.flags & TF_Structured_Or_Instantiable == 0
		result := skip_caching ? rel_union_or_intersection_related_to(r, source, target, report_errors, intersection_state) : rel_recursive_type_related_to(r, source, target, report_errors, intersection_state, recursion_flags)
		if result != T_False {
			return result
		}
	}

	if report_errors {
		rel_report_error_results(r, original_source, original_target, source, target, head_message)
	}
	return T_False
}

rel_report_error_results :: proc(r: ^Relater, original_source, original_target, source_in, target_in: ^Type, head_message: Maybe(Message)) {
	c := r.c
	source_has_base := get_single_base_for_non_augmenting_subtype(c, original_source) != nil
	target_has_base := get_single_base_for_non_augmenting_subtype(c, original_target) != nil
	source := (original_source.alias_symbol != nil || source_has_base) ? original_source : source_in
	target := (original_target.alias_symbol != nil || target_has_base) ? original_target : target_in
	maybe_suppress := r.override_next_error_info > 0
	if maybe_suppress {
		r.override_next_error_info -= 1
	}
	if source.flags & TF_Object != 0 && target.flags & TF_Object != 0 {
		current_error := r.error_info
		rel_try_elaborate_array_like_errors(r, source, target, true)
		if r.error_info != current_error {
			maybe_suppress = r.error_info != nil
		}
	}
	if source.flags & TF_Object != 0 && target.flags & TF_Primitive != 0 {
		rel_try_elaborate_errors_for_primitives_and_objects(r, source, target)
	} else if source.symbol != nil && source.flags & TF_Object != 0 && c.global_object_type == source {
		rel_report_error(r, diag.The_Object_type_is_assignable_to_very_few_other_types_Did_you_mean_to_use_the_any_type_instead)
	} else if get_object_flags(source) & OF_Jsx_Attributes != 0 && target.flags & TF_Intersection != 0 {
		target_types := union_types(target)
		intrinsic_attributes := get_jsx_type(c, JSX_NAMES_INTRINSIC_ATTRIBUTES, r.error_node)
		intrinsic_class_attributes := get_jsx_type(c, JSX_NAMES_INTRINSIC_CLASS_ATTRIBUTES, r.error_node)
		if !is_error_type(c, intrinsic_attributes) && !is_error_type(c, intrinsic_class_attributes) &&
		   (slice_contains(target_types, intrinsic_attributes) || slice_contains(target_types, intrinsic_class_attributes)) {
			// do not report top error
			return
		}
	} else {
		r.error_info = elaborate_never_intersection(c, r.error_info, original_target)
	}
	// Used by, eg, missing property checking to replace the top-level message
	// with a more informative one.
	if _, has_head := head_message.?; !has_head && maybe_suppress {
		saved_error_state := rel_capture_error_calculation_state(r)
		rel_report_relation_error(r, head_message, source, target)
		// TS records a canonical head for deduplication here; omitted.
		rel_reset_error_info(r, saved_error_state)
		r.last_skipped_info = {source, target}
		r.has_last_skipped_info = true
		return
	}
	rel_report_relation_error(r, head_message, source, target)
	if source.flags & TF_Type_Parameter != 0 && source.symbol != nil && len(source.symbol.declarations) > 0 && get_constraint_of_type(c, source) == nil {
		synthetic_param := clone_type_parameter(c, source)
		type_param(synthetic_param).constraint = instantiate_type(c, target, make_unary_type_mapper(c, source, synthetic_param))
		if has_non_circular_base_constraint(c, synthetic_param) {
			target_constraint_string := type_to_string(c, target, source.symbol.declarations[0])
			rel_associate_related_info(r, create_diagnostic_for_node(c, source.symbol.declarations[0], diag.This_type_parameter_might_need_an_extends_0_constraint, target_constraint_string))
		}
	}
}

slice_contains :: proc(s: []^Type, t: ^Type) -> bool {
	for x in s {
		if x == t { return true }
	}
	return false
}

rel_get_type_of_property_in_types :: proc(r: ^Relater, types: []^Type, name: string) -> ^Type {
	c := r.c
	prop_types: [dynamic]^Type
	for t in types {
		type := get_apparent_type(c, t)
		prop := type.flags & TF_Union_Or_Intersection != 0 ? get_property_of_union_or_intersection_type(c, type, name) : get_property_of_object_type(c, type, name)
		prop_type: ^Type
		if prop != nil { prop_type = get_type_of_symbol(c, prop) }
		if prop_type == nil {
			if info := get_applicable_index_info_for_name(c, type, name); info != nil { prop_type = info.type }
		}
		if prop_type == nil { prop_type = c.undefined_type }
		append(&prop_types, prop_type)
	}
	return get_union_type(c, prop_types[:])
}

rel_has_excess_properties :: proc(r: ^Relater, source, target: ^Type, report_errors: bool) -> bool {
	c := r.c
	if !is_excess_property_check_target(target) || !c.no_implicit_any && get_object_flags(target) & OF_JS_Literal != 0 {
		return false // Disable excess property checks on JS literals outside of noImplicitAny
	}
	is_comparing_jsx_attributes := get_object_flags(source) & OF_Jsx_Attributes != 0
	if (r.relation == &c.assignable_relation || r.relation == &c.comparable_relation) &&
	   (is_type_subset_of(c, c.global_object_type, target) || (!is_comparing_jsx_attributes && is_empty_object_type(c, target))) {
		return false
	}
	reduced_target := target
	check_types: []^Type
	if target.flags & TF_Union != 0 {
		reduced_target = find_matching_discriminant_type(c, source, target, rel_comparer(r))
		if reduced_target == nil { reduced_target = filter_primitives_if_contains_non_primitive(c, target) }
		check_types = reduced_target.flags & TF_Union != 0 ? union_types(reduced_target) : clone_types([]^Type{reduced_target})
	}
	for prop in get_properties_of_type(c, source) {
		if rel_should_check_as_excess_property(prop, source.symbol) && !is_ignored_jsx_property(source, prop) {
			if !is_known_property(c, reduced_target, prop.escaped_name, is_comparing_jsx_attributes) {
				if report_errors {
					// Report error in terms of object types in the target as those
					// are the only ones we check in isKnownProperty.
					error_target := filter_type(c, reduced_target, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_excess_property_check_target(t) })
					assert(r.error_node != nil)
					if ast.is_jsx_attributes(r.error_node) || ast.is_jsx_opening_like_element(r.error_node) || (r.error_node.parent != nil && ast.is_jsx_opening_like_element(r.error_node.parent)) {
						if prop.value_declaration != nil && ast.is_jsx_attribute(prop.value_declaration) && ast.get_source_file_of_node(r.error_node) == ast.get_source_file_of_node(ast.get_name_of_declaration(prop.value_declaration)) {
							r.error_node = ast.get_name_of_declaration(prop.value_declaration)
						}
						prop_name := symbol_to_string(c, prop)
						suggestion_symbol := get_suggested_symbol_for_nonexistent_jsx_attribute(c, prop_name, error_target)
						if suggestion_symbol != nil {
							rel_report_error(r, diag.Property_0_does_not_exist_on_type_1_Did_you_mean_2, prop_name, type_to_string(c, error_target), symbol_to_string(c, suggestion_symbol))
						} else {
							rel_report_error(r, diag.Property_0_does_not_exist_on_type_1, prop_name, type_to_string(c, error_target))
						}
					} else {
						// Use the property's value declaration if the property is
						// assigned inside the literal itself.
						object_literal_declaration: ^Node
						if source.symbol != nil && len(source.symbol.declarations) > 0 { object_literal_declaration = source.symbol.declarations[0] }
						suggestion: string
						has_suggestion := false
						if prop.value_declaration != nil && object_literal_declaration != nil && node_is_or_descends_from(prop.value_declaration, object_literal_declaration) && ast.get_source_file_of_node(object_literal_declaration) == ast.get_source_file_of_node(r.error_node) {
							name := ast.get_name_of_declaration(prop.value_declaration)
							if name != nil {
								r.error_node = name
								if name.kind == .Identifier {
									suggestion, has_suggestion = get_suggestion_for_nonexistent_property(c, name, ast.identifier_text(name), error_target)
								}
							}
						}
						if has_suggestion {
							rel_report_parent_skipped_error(r, diag.Object_literal_may_only_specify_known_properties_but_0_does_not_exist_in_type_1_Did_you_mean_to_write_2, symbol_to_string(c, prop), type_to_string(c, error_target), suggestion)
						} else {
							rel_report_parent_skipped_error(r, diag.Object_literal_may_only_specify_known_properties_and_0_does_not_exist_in_type_1, symbol_to_string(c, prop), type_to_string(c, error_target))
						}
					}
				}
				return true
			}
			if check_types != nil && rel_is_related_to(r, get_type_of_symbol(c, prop), rel_get_type_of_property_in_types(r, check_types, prop.escaped_name), RF_Both, report_errors) == T_False {
				if report_errors {
					rel_report_incompatible_error(r, diag.Types_of_property_0_are_incompatible, symbol_to_string(c, prop))
				}
				return true
			}
		}
	}
	return false
}

node_is_or_descends_from :: proc(node, ancestor: ^Node) -> bool {
	for n := node; n != nil; n = n.parent {
		if n == ancestor { return true }
	}
	return false
}

clone_types :: proc(types: []^Type) -> []^Type {
	out := make([]^Type, len(types))
	copy(out, types)
	return out
}

rel_should_check_as_excess_property :: proc(prop: ^Symbol, container: ^Symbol) -> bool {
	return prop.value_declaration != nil && container != nil && container.value_declaration != nil && prop.value_declaration.parent == container.value_declaration
}

rel_union_or_intersection_related_to :: proc(r: ^Relater, source_in, target: ^Type, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	c := r.c
	source := source_in
	// Note that these checks are specifically ordered to produce correct results.
	if source.flags & TF_Union != 0 {
		if target.flags & TF_Union != 0 {
			// Fast path: the source union originated in an intersection that
			// contains the target type.
			source_origin := union_data(source).origin
			if source_origin != nil && source_origin.flags & TF_Intersection != 0 && target.alias_symbol != nil && slice_contains(union_types(source_origin), target) {
				return T_True
			}
			// Similarly, in unions of unions we preserve the original list of unions.
			target_origin := union_data(target).origin
			if target_origin != nil && target_origin.flags & TF_Union != 0 && source.alias_symbol != nil && slice_contains(union_types(target_origin), source) {
				return T_True
			}
		}
		return r.relation == &c.comparable_relation ? rel_some_type_related_to_type(r, source, target, report_errors && source.flags & TF_Primitive == 0, intersection_state) : rel_each_type_related_to_type(r, source, target, report_errors && source.flags & TF_Primitive == 0, intersection_state)
	}
	if target.flags & TF_Union != 0 {
		return rel_type_related_to_some_type(r, get_regular_type_of_object_literal(c, source), target, report_errors && source.flags & TF_Primitive == 0 && target.flags & TF_Primitive == 0, intersection_state)
	}
	if target.flags & TF_Intersection != 0 {
		return rel_type_related_to_each_type(r, source, target, report_errors, IS_Target)
	}
	// Source is an intersection. For the comparable relation, if the target is
	// a primitive type we hoist the constraints of all non-primitive types in
	// the source into a new intersection.
	if r.relation == &c.comparable_relation && target.flags & TF_Primitive != 0 {
		types := union_types(source)
		constraints := make([]^Type, len(types))
		changed := false
		for t, i in types {
			constraints[i] = t
			if t.flags & TF_Instantiable != 0 {
				constraints[i] = get_base_constraint_of_type(c, t)
				if constraints[i] == nil { constraints[i] = c.unknown_type }
			}
			if constraints[i] != t { changed = true }
		}
		if changed {
			source = get_intersection_type(c, constraints)
			if source.flags & TF_Never != 0 {
				return T_False
			}
			if source.flags & TF_Intersection == 0 {
				if res := rel_is_related_to(r, source, target, RF_Source, false); res != T_False { return res }
				return rel_is_related_to(r, target, source, RF_Source, false)
			}
		}
	}
	// Check to see if any constituents of the intersection are immediately
	// related to the target, without reporting errors.
	return rel_some_type_related_to_type(r, source, target, false, IS_Source)
}

rel_each_type_related_to_some_type :: proc(r: ^Relater, source, target: ^Type) -> Ternary {
	result := T_True
	for source_type in union_types(source) {
		related := rel_type_related_to_some_type(r, source_type, target, false, IS_None)
		if related == T_False {
			return T_False
		}
		result &= related
	}
	return result
}

rel_type_related_to_some_type :: proc(r: ^Relater, source, target: ^Type, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	c := r.c
	target_types := union_types(target)
	if target.flags & TF_Union != 0 {
		if contains_type(target_types, source) {
			return T_True
		}
		if r.relation != &c.comparable_relation && get_object_flags(target) & OF_Primitive_Union != 0 && source.flags & TF_Enum_Literal == 0 && (
			source.flags & (TF_String_Literal | TF_Boolean_Literal | TF_BigInt_Literal) != 0 ||
			(r.relation == &c.subtype_relation || r.relation == &c.strict_subtype_relation) && source.flags & TF_Number_Literal != 0) {
			// When relating a literal type to a union of primitive types, the
			// relation is false unless the union contains the base primitive type
			// or the literal type in one of its fresh/regular forms.
			alternate_form := source == source.regular_type ? source.fresh_type : source.regular_type
			primitive: ^Type
			if source.flags & TF_String_Literal != 0 {
				primitive = c.string_type
			} else if source.flags & TF_Number_Literal != 0 {
				primitive = c.number_type
			} else if source.flags & TF_BigInt_Literal != 0 {
				primitive = c.bigint_type
			}
			return primitive != nil && contains_type(target_types, primitive) || alternate_form != nil && contains_type(target_types, alternate_form) ? T_True : T_False
		}
		match := get_matching_union_constituent_for_type(c, target, source)
		if match != nil {
			related := rel_is_related_to(r, source, match, RF_Target, false, nil, intersection_state)
			if related != T_False {
				return related
			}
		}
	}
	for type in target_types {
		related := rel_is_related_to(r, source, type, RF_Target, false, nil, intersection_state)
		if related != T_False {
			return related
		}
	}
	if report_errors {
		// Elaborate only if we can find a best matching type in the target union.
		best_matching_type := get_best_matching_type(c, source, target, rel_comparer(r))
		if best_matching_type != nil {
			rel_is_related_to(r, source, best_matching_type, RF_Target, true, nil, intersection_state)
		}
	}
	return T_False
}

rel_type_related_to_each_type :: proc(r: ^Relater, source, target: ^Type, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	result := T_True
	for target_type in union_types(target) {
		related := rel_is_related_to(r, source, target_type, RF_Target, report_errors, nil, intersection_state)
		if related == T_False {
			return T_False
		}
		result &= related
	}
	return result
}

rel_some_type_related_to_type :: proc(r: ^Relater, source, target: ^Type, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	source_types := union_types(source)
	if source.flags & TF_Union != 0 && contains_type(source_types, target) {
		return T_True
	}
	n := len(source_types)
	for i in 0 ..< n {
		related := rel_is_related_to(r, source_types[i], target, RF_Source, report_errors && i == n - 1, nil, intersection_state)
		if related != T_False {
			return related
		}
	}
	return T_False
}

rel_get_undefined_stripped_target_if_needed :: proc(r: ^Relater, source, target: ^Type) -> ^Type {
	if source.flags & TF_Union != 0 && target.flags & TF_Union != 0 &&
	   union_types(source)[0].flags & TF_Undefined == 0 && union_types(target)[0].flags & TF_Undefined != 0 {
		return extract_types_of_kind(r.c, target, ~TF_Undefined)
	}
	return target
}

rel_each_type_related_to_type :: proc(r: ^Relater, source, target: ^Type, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	result := T_True
	source_types := union_types(source)
	// Strip `undefined` from the target if the source trivially doesn't
	// contain it, for the correspondence-checking fast path.
	undefined_stripped_target := rel_get_undefined_stripped_target_if_needed(r, source, target)
	for source_type, i in source_types {
		if undefined_stripped_target.flags & TF_Union != 0 {
			stripped_types := union_types(undefined_stripped_target)
			if len(source_types) >= len(stripped_types) && len(source_types) % len(stripped_types) == 0 {
				// Many unions are mappings of one another; compare members at the same index.
				related := rel_is_related_to(r, source_type, stripped_types[i % len(stripped_types)], RF_Both, false, nil, intersection_state)
				if related != T_False {
					result &= related
					continue
				}
			}
		}
		related := rel_is_related_to(r, source_type, target, RF_Source, report_errors, nil, intersection_state)
		if related == T_False {
			return T_False
		}
		result &= related
	}
	return result
}

rel_type_arguments_related_to :: proc(r: ^Relater, sources, targets: []^Type, variances: []Variance_Flags, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	c := r.c
	if len(sources) != len(targets) && r.relation == &c.identity_relation {
		return T_False
	}
	n := min(len(sources), len(targets))
	result := T_True
	for i in 0 ..< n {
		// When variance information isn't available we default to covariance.
		variance_flags := i < len(variances) ? variances[i] : VF_Covariant
		variance := variance_flags & VF_Variance_Mask
		// We ignore arguments for independent type parameters.
		if variance != VF_Independent {
			s := sources[i]
			t := targets[i]
			related := T_True
			if variance_flags & VF_Unmeasurable != 0 {
				// Even an Unmeasurable variance works out without a structural
				// check if the source and target are identical.
				related = r.relation == &c.identity_relation ? rel_is_related_to(r, s, t, RF_Both, false) : compare_types_identical(c, s, t)
			} else if variance == VF_Covariant {
				related = rel_is_related_to(r, s, t, RF_Both, report_errors, nil, intersection_state)
			} else if variance == VF_Contravariant {
				related = rel_is_related_to(r, t, s, RF_Both, report_errors, nil, intersection_state)
			} else if variance == VF_Bivariant {
				// Compare contravariantly without errors first, then covariantly
				// with error reporting.
				related = rel_is_related_to(r, t, s, RF_Both, false)
				if related == T_False {
					related = rel_is_related_to(r, s, t, RF_Both, report_errors, nil, intersection_state)
				}
			} else {
				// Invariant: covariant first, then contravariant.
				related = rel_is_related_to(r, s, t, RF_Both, report_errors, nil, intersection_state)
				if related != T_False {
					related &= rel_is_related_to(r, t, s, RF_Both, report_errors, nil, intersection_state)
				}
			}
			if related == T_False {
				return T_False
			}
			result &= related
		}
	}
	return result
}

Propagating_Variance_Handler :: struct {
	original:      proc(c: ^Checker, only_unreliable: bool),
	original_data: rawptr,
	flags:         Relation_Comparison_Result,
}

propagating_variance_handler :: proc(c: ^Checker, only_unreliable: bool) {
	h := cast(^Propagating_Variance_Handler)c.outofband_variance_marker_handler_data
	h.flags |= only_unreliable ? RCR_Reports_Unreliable : RCR_Reports_Unmeasurable
	// Call the original handler with its own data in place.
	c.outofband_variance_marker_handler = h.original
	c.outofband_variance_marker_handler_data = h.original_data
	h.original(c, only_unreliable)
	c.outofband_variance_marker_handler = propagating_variance_handler
	c.outofband_variance_marker_handler_data = h
}

// recursiveTypeRelatedTo: determine if possibly recursive types are related.
rel_recursive_type_related_to :: proc(r: ^Relater, source, target: ^Type, report_errors: bool, intersection_state: Intersection_State, recursion_flags: Recursion_Flags) -> Ternary {
	c := r.c
	if r.overflow {
		return T_False
	}
	id := get_relation_key(c, source, target, intersection_state, r.relation, false)
	if entry, ok := r.relation^[id]; ok {
		if report_errors && entry & RCR_Failed != 0 && entry & RCR_Overflow == 0 {
			// We are elaborating errors and the cached result is a failure not
			// due to overflow, so do the comparison again to generate an error.
		} else {
			if c.outofband_variance_marker_handler != nil {
				// In the middle of variance checking: integrate any
				// unmeasurable/unreliable flags from this cached component.
				saved := entry & RCR_Reports_Mask
				if saved & RCR_Reports_Unmeasurable != 0 {
					instantiate_type(c, source, c.report_unmeasurable_mapper)
				}
				if saved & RCR_Reports_Unreliable != 0 {
					instantiate_type(c, source, c.report_unreliable_mapper)
				}
			}
			if report_errors && entry & RCR_Overflow != 0 {
				message := entry & RCR_Complexity_Overflow != 0 ? diag.Excessive_complexity_comparing_types_0_and_1 : diag.Excessive_stack_depth_comparing_types_0_and_1
				rel_report_error(r, message, type_to_string(c, source), type_to_string(c, target))
				r.override_next_error_info += 1
			}
			return entry & RCR_Succeeded != 0 ? T_True : T_False
		}
	}
	if r.relation_count <= 0 {
		r.overflow = true
		return T_False
	}
	if r.maybe_keys_set == nil {
		r.maybe_keys_set = make(map[string]bool)
	} else {
		// If source and target are already being compared, consider them
		// related with assumptions.
		if id in r.maybe_keys_set {
			return T_Maybe
		}
		// A key that starts with "*" indicates type references to constrained
		// type parameters; also check the key with all type parameters
		// unconstrained.
		if len(id) > 0 && id[0] == '*' {
			broadest_equivalent_id := get_relation_key(c, source, target, intersection_state, r.relation, true)
			if broadest_equivalent_id in r.maybe_keys_set {
				return T_Maybe
			}
		}
		if r.source_depth == 100 || r.target_depth == 100 {
			r.overflow = true
			return T_False
		}
	}
	maybe_start := r.maybe_count
	if r.maybe_count < len(r.maybe_keys) {
		r.maybe_keys[r.maybe_count] = id
	} else {
		append(&r.maybe_keys, id)
	}
	r.maybe_keys_set[id] = true
	r.maybe_count += 1
	save_expanding_flags := r.expanding_flags
	if recursion_flags & RF_Source != 0 {
		stack_set(&r.source_stack, r.source_depth, source)
		r.source_depth += 1
		if r.expanding_flags & XF_Source == 0 && is_deeply_nested_type(c, source, r.source_stack[:], r.source_depth) { r.expanding_flags |= XF_Source }
	}
	if recursion_flags & RF_Target != 0 {
		stack_set(&r.target_stack, r.target_depth, target)
		r.target_depth += 1
		if r.expanding_flags & XF_Target == 0 && is_deeply_nested_type(c, target, r.target_stack[:], r.target_depth) { r.expanding_flags |= XF_Target }
	}
	handler: Propagating_Variance_Handler
	saved_handler := c.outofband_variance_marker_handler
	saved_handler_data := c.outofband_variance_marker_handler_data
	if c.outofband_variance_marker_handler != nil {
		handler.original = saved_handler
		handler.original_data = saved_handler_data
		c.outofband_variance_marker_handler = propagating_variance_handler
		c.outofband_variance_marker_handler_data = &handler
	}

	result: Ternary
	if r.expanding_flags == XF_Both {
		result = T_Maybe
	} else {
		result = rel_structured_type_related_to(r, source, target, report_errors, intersection_state)
	}

	if saved_handler != nil {
		c.outofband_variance_marker_handler = saved_handler
		c.outofband_variance_marker_handler_data = saved_handler_data
	}
	propagating_variance_flags := handler.flags
	if recursion_flags & RF_Source != 0 {
		r.source_depth -= 1
	}
	if recursion_flags & RF_Target != 0 {
		r.target_depth -= 1
	}
	r.expanding_flags = save_expanding_flags
	if result != T_False {
		if result == T_True || (r.source_depth == 0 && r.target_depth == 0) {
			// Record Ternary.Maybe results as having succeeded once we reach
			// depth 0, but never record Ternary.Unknown results.
			rel_reset_maybe_stack(r, maybe_start, result == T_True || result == T_Maybe, propagating_variance_flags)
		}
	} else {
		// A false result goes straight into the global cache.
		r.relation[id] = RCR_Failed | propagating_variance_flags
		r.relation_count -= 1
		rel_reset_maybe_stack(r, maybe_start, false, propagating_variance_flags)
	}
	return result
}

stack_set :: proc(stack: ^[dynamic]^Type, i: int, t: ^Type) {
	if i < len(stack) {
		stack[i] = t
	} else {
		append(stack, t)
	}
}

rel_reset_maybe_stack :: proc(r: ^Relater, maybe_start: int, mark_all_as_succeeded: bool, propagating_variance_flags: Relation_Comparison_Result) {
	for i in maybe_start ..< r.maybe_count {
		delete_key(&r.maybe_keys_set, r.maybe_keys[i])
		if mark_all_as_succeeded {
			r.relation[r.maybe_keys[i]] = RCR_Succeeded | propagating_variance_flags
			r.relation_count -= 1
		}
	}
	r.maybe_count = maybe_start
}

rel_structured_type_related_to :: proc(r: ^Relater, source, target: ^Type, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	c := r.c
	save_error_info := rel_capture_error_calculation_state(r)
	result := rel_structured_type_related_to_worker(r, source, target, report_errors, intersection_state, save_error_info)
	if r.relation != &c.identity_relation {
		// The combined constraint of an intersection type is the intersection
		// of the constraints of the constituents.
		if result == T_False && (source.flags & TF_Intersection != 0 || source.flags & TF_Type_Parameter != 0 && target.flags & TF_Union != 0) {
			constraint := get_effective_constraint_of_intersection(c, source.flags & TF_Intersection != 0 ? union_types(source) : []^Type{source}, target.flags & TF_Union != 0)
			if constraint != nil && every_type(c, constraint, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool { return t != cast(^Type)data }, source) {
				result = rel_is_related_to(r, constraint, target, RF_Source, false, nil, intersection_state)
			}
		}
		// When the target is an intersection we need an extra property check in
		// order to detect nested excess properties and nested weak types.
		if result != T_False && intersection_state & IS_Target == 0 && target.flags & TF_Intersection != 0 &&
		   !is_generic_object_type(c, target) && source.flags & (TF_Object | TF_Intersection) != 0 {
			result &= rel_properties_related_to(r, source, target, report_errors, nil, false, IS_None)
			if result != T_False && is_object_literal_type(source) && get_object_flags(source) & OF_Fresh_Literal != 0 {
				result &= rel_index_signatures_related_to(r, source, target, false, report_errors, IS_None)
			}
		} else if result != T_False && is_non_generic_object_type(c, target) && !is_array_or_tuple_type(c, target) &&
		          source.flags & TF_Intersection != 0 && get_apparent_type(c, source).flags & TF_Structured_Type != 0 &&
		          !rel_some_is_target_or_non_inferrable(union_types(source), target) {
			// When the source is an intersection we need an extra check of any
			// optional properties in the target.
			result &= rel_properties_related_to(r, source, target, report_errors, nil, true, intersection_state)
		}
	}
	if result != T_False {
		rel_reset_error_info(r, save_error_info)
	}
	return result
}

rel_some_is_target_or_non_inferrable :: proc(types: []^Type, target: ^Type) -> bool {
	for t in types {
		if t == target || get_object_flags(t) & OF_Non_Inferrable_Type != 0 { return true }
	}
	return false
}

rel_get_apparent_mapped_type_keys :: proc(r: ^Relater, name_type: ^Type, target_type: ^Type) -> ^Type {
	c := r.c
	modifiers_type := get_apparent_type(c, get_modifiers_type_from_mapped_type(c, target_type))
	Ctx :: struct { name_type, target_type: ^Type, keys: [dynamic]^Type }
	ctx := Ctx{name_type = name_type, target_type = target_type}
	for_each_mapped_type_property_key_type_and_index_signature_key_type(c, modifiers_type, TF_String_Or_Number_Literal_Or_Unique, false, proc(c: ^Checker, t: ^Type, data: rawptr) {
		x := cast(^Ctx)data
		append(&x.keys, instantiate_type(c, x.name_type, append_type_mapping(c, mapped_data(x.target_type).mapper, get_type_parameter_from_mapped_type(c, x.target_type), t)))
	}, &ctx)
	return get_union_type(c, ctx.keys[:])
}

// The variance computation in progress marker (TS returns emptyArray from
// getVariances for a recursive invocation).
@(private) variances_in_progress_marker: [1]Variance_Flags
variances_in_progress :: proc() -> []Variance_Flags { return variances_in_progress_marker[:0] }
is_variances_in_progress :: proc(v: []Variance_Flags) -> bool { return raw_data(v) == raw_data(variances_in_progress_marker[:]) }

Structured_State :: struct {
	r:                     ^Relater,
	result:                Ternary,
	original_error_info:   ^Message_Chain,
	variance_check_failed: bool,
	report_errors:         bool,
	save_error_info:       Error_Calculation_State,
}

count_message_chain_breadth :: proc(info: []^Message_Chain) -> int {
	n := 0
	for chain in info {
		n += 1 + count_message_chain_breadth(chain.next[:])
	}
	return n
}

// relateVariances: returns (result, true) when decided, (_, false) when a
// structural comparison should follow.
rel_relate_variances :: proc(st: ^Structured_State, source_type_arguments, target_type_arguments: []^Type, variances: []Variance_Flags, intersection_state: Intersection_State) -> (Ternary, bool) {
	r := st.r
	st.result = rel_type_arguments_related_to(r, source_type_arguments, target_type_arguments, variances, st.report_errors, intersection_state)
	if st.result != T_False {
		return st.result, true
	}
	for v in variances {
		if v & VF_Allows_Structural_Fallback != 0 {
			// Some type parameter was Unmeasurable or Unreliable: allow a
			// structural fallback check, eliding the variance-based errors.
			st.original_error_info = nil
			rel_reset_error_info(r, st.save_error_info)
			return T_False, false
		}
	}
	allow_structural_fallback := target_type_arguments != nil && has_covariant_void_argument(r.c, target_type_arguments, variances)
	st.variance_check_failed = !allow_structural_fallback
	// The type arguments did not relate appropriately, but it may be because
	// we have no variance information, or the target has a covariant 'void'
	// type argument. Otherwise the instantiations aren't related.
	if !is_variances_in_progress(variances) && !allow_structural_fallback {
		// If any type parameter is invariant, force a structural comparison to
		// reveal the reason.
		has_invariant := false
		for v in variances {
			if v & VF_Variance_Mask == VF_Invariant { has_invariant = true; break }
		}
		if st.variance_check_failed && !(st.report_errors && has_invariant) {
			return T_False, true
		}
		st.original_error_info = r.error_info
		rel_reset_error_info(r, st.save_error_info)
	}
	return T_False, false
}

rel_structured_type_related_to_worker :: proc(r: ^Relater, source_in, target: ^Type, report_errors: bool, intersection_state: Intersection_State, save_error_info: Error_Calculation_State) -> Ternary {
	c := r.c
	source := source_in
	st := Structured_State{r = r, report_errors = report_errors, save_error_info = save_error_info}
	result: Ternary
	source_flags := source.flags
	target_flags := target.flags
	if r.relation == &c.identity_relation {
		// We've already checked that source.flags and target.flags are identical.
		if source_flags & TF_Union_Or_Intersection != 0 {
			res := rel_each_type_related_to_some_type(r, source, target)
			if res != T_False {
				res &= rel_each_type_related_to_some_type(r, target, source)
			}
			return res
		}
		if source_flags & TF_Index != 0 {
			return rel_is_related_to(r, source.data.(Index_Data).type, target.data.(Index_Data).type, RF_Both, false)
		}
		if source_flags & TF_Indexed_Access != 0 {
			s, t := indexed_access_data(source), indexed_access_data(target)
			if result = rel_is_related_to(r, s.object_type, t.object_type, RF_Both, false); result != T_False {
				if result &= rel_is_related_to(r, s.index_type, t.index_type, RF_Both, false); result != T_False {
					return result
				}
			}
		}
		if source_flags & TF_Conditional != 0 {
			s, t := conditional_data(source), conditional_data(target)
			if s.root.is_distributive == t.root.is_distributive {
				if result = rel_is_related_to(r, s.check_type, t.check_type, RF_Both, false); result != T_False {
					if result &= rel_is_related_to(r, s.extends_type, t.extends_type, RF_Both, false); result != T_False {
						if result &= rel_is_related_to(r, get_true_type_from_conditional_type(c, source), get_true_type_from_conditional_type(c, target), RF_Both, false); result != T_False {
							if result &= rel_is_related_to(r, get_false_type_from_conditional_type(c, source), get_false_type_from_conditional_type(c, target), RF_Both, false); result != T_False {
								return result
							}
						}
					}
				}
			}
		}
		if source_flags & TF_Substitution != 0 {
			s, t := source.data.(Substitution_Data), target.data.(Substitution_Data)
			if result = rel_is_related_to(r, s.base_type, t.base_type, RF_Both, false); result != T_False {
				if result &= rel_is_related_to(r, s.constraint, t.constraint, RF_Both, false); result != T_False {
					return result
				}
			}
		}
		if source_flags & TF_Template_Literal != 0 {
			s, t := source.data.(Template_Literal_Data), target.data.(Template_Literal_Data)
			if strings_equal(s.texts, t.texts) {
				result = T_True
				for i in 0 ..< len(s.types) {
					if result &= rel_is_related_to(r, s.types[i], t.types[i], RF_Both, false); result == T_False {
						break
					}
				}
				return result
			}
		}
		if source_flags & TF_String_Mapping != 0 {
			if source.symbol == target.symbol {
				return rel_is_related_to(r, source.data.(String_Mapping_Data).type, target.data.(String_Mapping_Data).type, RF_Both, false)
			}
		}
		if source_flags & TF_Object == 0 {
			return T_False
		}
	} else if source_flags & TF_Union_Or_Intersection != 0 || target_flags & TF_Union_Or_Intersection != 0 {
		if result = rel_union_or_intersection_related_to(r, source, target, report_errors, intersection_state); result != T_False {
			return result
		}
		// The ordered decomposition above doesn't handle all cases.
		if !(source_flags & TF_Instantiable != 0 ||
		     source_flags & TF_Object != 0 && target_flags & TF_Union != 0 ||
		     source_flags & TF_Intersection != 0 && target_flags & (TF_Object | TF_Union | TF_Instantiable) != 0) {
			return T_False
		}
	}

	// Alias variance probing, limited to object and conditional types.
	if source_flags & (TF_Object | TF_Conditional) != 0 && source.alias_symbol != nil && source.alias_type_arguments != nil &&
	   source.alias_symbol == target.alias_symbol && !(is_marker_type(c, source) || is_marker_type(c, target)) {
		variances := get_alias_variances(c, source.alias_symbol)
		if is_variances_in_progress(variances) {
			return T_Unknown
		}
		params := get_symbol_links(c, source.alias_symbol).type_parameters
		min_params := get_min_type_argument_count(c, params)
		is_js := ast.is_in_js_file(source.alias_symbol.value_declaration)
		source_types := fill_missing_type_arguments(c, source.alias_type_arguments, params, min_params, is_js)
		target_types := fill_missing_type_arguments(c, target.alias_type_arguments, params, min_params, is_js)
		if variance_result, decided := rel_relate_variances(&st, source_types, target_types, variances, intersection_state); decided {
			return variance_result
		}
	}

	// For a generic type T and a type U assignable to T, [...U] is assignable
	// to T, U is assignable to readonly [...T], and U is assignable to [...T]
	// when U is constrained to a mutable array or tuple type.
	if is_single_element_generic_tuple_type(c, source) && !iface(type_target(source)).tuple.readonly {
		if result = rel_is_related_to(r, get_type_arguments(c, source)[0], target, RF_Source); result != T_False {
			return result
		}
	}
	if is_single_element_generic_tuple_type(c, target) {
		base := get_base_constraint_of_type(c, source)
		if iface(type_target(target)).tuple.readonly || is_mutable_array_or_tuple(c, base != nil ? base : source) {
			if result = rel_is_related_to(r, source, get_type_arguments(c, target)[0], RF_Target); result != T_False {
				return result
			}
		}
	}

	if target_flags & TF_Type_Parameter != 0 {
		// A source type { [P in Q]: X } is related to a target type T if keyof T
		// is related to Q and X is related to T[Q].
		if get_object_flags(source) & OF_Mapped != 0 && mapped_name_type_node(source) == nil && rel_is_related_to(r, get_index_type(c, target), get_constraint_type_from_mapped_type(c, source), RF_Both) != T_False {
			if get_mapped_type_modifiers(source) & MTM_Include_Optional == 0 {
				template_type := get_template_type_from_mapped_type(c, source)
				indexed_access_type := get_indexed_access_type(c, target, get_type_parameter_from_mapped_type(c, source))
				if result = rel_is_related_to(r, template_type, indexed_access_type, RF_Both, report_errors); result != T_False {
					return result
				}
			}
		}
		if r.relation == &c.comparable_relation && source_flags & TF_Type_Parameter != 0 {
			// Forbid comparing a type parameter with another type parameter
			// unless one extends the other.
			constraint := get_constraint_of_type_parameter(c, source)
			for constraint != nil && some_type(c, constraint, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return t.flags & TF_Type_Parameter != 0 }) {
				if result = rel_is_related_to(r, constraint, target, RF_Source, false); result != T_False {
					return result
				}
				constraint = get_constraint_of_type_parameter(c, constraint)
			}
			return T_False
		}
	} else if target_flags & TF_Index != 0 {
		target_type := target.data.(Index_Data).type
		// A keyof S is related to a keyof T if T is related to S.
		if source_flags & TF_Index != 0 {
			if result = rel_is_related_to(r, target_type, source.data.(Index_Data).type, RF_Both, false); result != T_False {
				return result
			}
		}
		if is_tuple_type(target_type) {
			// An index type can have a tuple type target when the tuple type
			// contains variadic elements.
			if result = rel_is_related_to(r, source, get_known_keys_of_tuple_type(c, target_type), RF_Target, report_errors); result != T_False {
				return result
			}
		} else {
			// A type S is assignable to keyof T if S is assignable to keyof C,
			// where C is the simplified form of T or, if T doesn't simplify, the
			// constraint of T.
			constraint := get_simplified_type_or_constraint(c, target_type)
			if constraint != nil {
				// Require Ternary.True so circular constraints don't cause false positives.
				if rel_is_related_to(r, source, get_index_type(c, constraint, target.data.(Index_Data).index_flags | IXF_No_Reducible_Check), RF_Target, report_errors) == T_True {
					return T_True
				}
			} else if is_generic_mapped_type(c, target_type) {
				// Generic mapped types that don't simplify still have a simple
				// set of keys: their nameType or constraintType.
				name_type := get_name_type_from_mapped_type(c, target_type)
				constraint_type := get_constraint_type_from_mapped_type(c, target_type)
				target_keys: ^Type
				if name_type != nil && is_mapped_type_with_keyof_constraint_declaration(target_type) {
					mapped_keys := rel_get_apparent_mapped_type_keys(r, name_type, target_type)
					target_keys = get_union_type(c, []^Type{mapped_keys, name_type})
				} else {
					target_keys = name_type != nil ? name_type : constraint_type
				}
				if rel_is_related_to(r, source, target_keys, RF_Target, report_errors) == T_True {
					return T_True
				}
			}
		}
	} else if target_flags & TF_Indexed_Access != 0 {
		if source_flags & TF_Indexed_Access != 0 {
			// A type S[K] is related to a type T[J] if S is related to T and K is related to J.
			s, t := indexed_access_data(source), indexed_access_data(target)
			if result = rel_is_related_to(r, s.object_type, t.object_type, RF_Both, report_errors); result != T_False {
				result &= rel_is_related_to(r, s.index_type, t.index_type, RF_Both, report_errors)
			}
			if result != T_False {
				return result
			}
			if report_errors {
				st.original_error_info = r.error_info
			}
		}
		// A type S is related to a type T[K] if S is related to C, where C is
		// the base constraint of T[K] for writing.
		if r.relation == &c.assignable_relation || r.relation == &c.comparable_relation {
			object_type := indexed_access_data(target).object_type
			index_type := indexed_access_data(target).index_type
			base_object_type := get_base_constraint_of_type(c, object_type)
			if base_object_type == nil { base_object_type = object_type }
			base_index_type := get_base_constraint_of_type(c, index_type)
			if base_index_type == nil { base_index_type = index_type }
			if !is_generic_object_type(c, base_object_type) && !is_generic_index_type(c, base_index_type) {
				access_flags := AF_Writing | (base_object_type != object_type ? AF_No_Index_Signatures : AF_None)
				constraint := get_indexed_access_type_or_undefined(c, base_object_type, base_index_type, access_flags)
				if constraint != nil {
					if report_errors && st.original_error_info != nil {
						// create a new chain for the constraint error
						rel_reset_error_info(r, save_error_info)
					}
					if result = rel_is_related_to(r, source, constraint, RF_Target, report_errors, nil, intersection_state); result != T_False {
						return result
					}
					// Prefer the shorter of the constraint comparison chain and the direct comparison chain.
					if report_errors && st.original_error_info != nil && r.error_info != nil {
						r.error_info = count_message_chain_breadth([]^Message_Chain{st.original_error_info}) <= count_message_chain_breadth([]^Message_Chain{r.error_info}) ? st.original_error_info : r.error_info
					}
				}
			}
		}
		if report_errors {
			st.original_error_info = nil
		}
	} else if is_generic_mapped_type(c, target) && r.relation != &c.identity_relation {
		// Check if source type S is related to target type { [P in Q]: T } or { [P in Q as R]: T }.
		keys_remapped := mapped_name_type_node(target) != nil
		template_type := get_template_type_from_mapped_type(c, target)
		modifiers := get_mapped_type_modifiers(target)
		if modifiers & MTM_Exclude_Optional == 0 {
			// If the mapped type has shape { [P in Q]: T[P] }, S is related to
			// the target if T = S.
			if !keys_remapped && template_type.flags & TF_Indexed_Access != 0 && indexed_access_data(template_type).object_type == source &&
			   indexed_access_data(template_type).index_type == get_type_parameter_from_mapped_type(c, target) {
				return T_True
			}
			if !is_generic_mapped_type(c, source) {
				// If target has shape { [P in Q as R]: T }, its keys have type R;
				// if { [P in Q]: T }, its keys have type Q.
				target_keys := keys_remapped ? get_name_type_from_mapped_type(c, target) : get_constraint_type_from_mapped_type(c, target)
				source_keys := get_index_type(c, source, IXF_No_Index_Signatures)
				include_optional := modifiers & MTM_Include_Optional != 0
				filtered_by_applicability := include_optional ? intersect_types(c, target_keys, source_keys) : nil
				if include_optional ? filtered_by_applicability.flags & TF_Never == 0 : rel_is_related_to(r, target_keys, source_keys, RF_Both) != T_False {
					type_parameter := get_type_parameter_from_mapped_type(c, target)
					// Fast path: when the template type has the form Obj[P], compare S with Obj directly.
					non_null_component := extract_types_of_kind(c, template_type, ~TF_Nullable)
					if !keys_remapped && non_null_component.flags & TF_Indexed_Access != 0 && indexed_access_data(non_null_component).index_type == type_parameter {
						if result = rel_is_related_to(r, source, indexed_access_data(non_null_component).object_type, RF_Target, report_errors); result != T_False {
							return result
						}
					} else {
						indexing_type: ^Type
						if keys_remapped {
							indexing_type = filtered_by_applicability != nil ? filtered_by_applicability : target_keys
						} else if filtered_by_applicability != nil {
							indexing_type = get_intersection_type(c, []^Type{filtered_by_applicability, type_parameter})
						} else {
							indexing_type = type_parameter
						}
						indexed_access_type := get_indexed_access_type(c, source, indexing_type)
						// Compare S[indexingType] to T.
						if result = rel_is_related_to(r, indexed_access_type, template_type, RF_Both, report_errors); result != T_False {
							return result
						}
					}
				}
				st.original_error_info = r.error_info
				rel_reset_error_info(r, save_error_info)
			}
		}
	} else if target_flags & TF_Conditional != 0 {
		// 10 levels of nesting for the same conditional type: assume infinitely
		// expanding and bail out with Ternary.Maybe.
		if is_deeply_nested_type(c, target, r.target_stack[:], r.target_depth, 10) {
			return T_Maybe
		}
		cd := conditional_data(target)
		// Relate to a conditional type target only when it has no 'infer'
		// positions, is not distribution dependent, and the source isn't an
		// instantiation of the same conditional type.
		if cd.root.infer_type_parameters == nil && !is_distribution_dependent(c, cd.root) && !(source.flags & TF_Conditional != 0 && conditional_data(source).root == cd.root) {
			// Check if the conditional is always true or always false but still
			// deferred for distribution purposes.
			skip_true := !is_type_assignable_to(c, get_permissive_instantiation(c, cd.check_type), get_permissive_instantiation(c, cd.extends_type))
			skip_false := !skip_true && is_type_assignable_to(c, get_restrictive_instantiation(c, cd.check_type), get_restrictive_instantiation(c, cd.extends_type))
			result = skip_true ? T_True : rel_is_related_to(r, source, get_true_type_from_conditional_type(c, target), RF_Target, false, nil, intersection_state)
			if result != T_False {
				result &= skip_false ? T_True : rel_is_related_to(r, source, get_false_type_from_conditional_type(c, target), RF_Target, false, nil, intersection_state)
				if result != T_False {
					return result
				}
			}
		}
	} else if target_flags & TF_Template_Literal != 0 {
		if source_flags & TF_Template_Literal != 0 {
			if r.relation == &c.comparable_relation {
				return template_literal_types_definitely_unrelated(c, source, target) ? T_False : T_True
			}
			// Report unreliable variance for type variables referenced in
			// template literal type placeholders.
			instantiate_type(c, source, c.report_unreliable_mapper)
		}
		if is_type_matched_by_template_literal_type(c, source, target) {
			return T_True
		}
	} else if target.flags & TF_String_Mapping != 0 {
		if source.flags & TF_String_Mapping == 0 {
			if is_member_of_string_mapping(c, source, target) {
				return T_True
			}
		}
	}

	if source_flags & TF_Type_Variable != 0 {
		// IndexedAccess comparisons are handled above in the target IndexedAccess branch.
		if !(source_flags & TF_Indexed_Access != 0 && target_flags & TF_Indexed_Access != 0) {
			constraint := get_constraint_of_type(c, source)
			if constraint == nil { constraint = c.unknown_type }
			// Fast no-this-instantiation check first.
			if result = rel_is_related_to(r, constraint, target, RF_Source, false, nil, intersection_state); result != T_False {
				return result
			} else if result = rel_is_related_to(r, get_type_with_this_argument(c, constraint, source), target, RF_Source, report_errors && constraint != c.unknown_type && target_flags & source_flags & TF_Type_Parameter == 0, nil, intersection_state); result != T_False {
				// Slower, fuller, this-instantiated check.
				return result
			}
			if is_mapped_type_generic_indexed_access(c, source) {
				// For { [P in K]: E }[X], also explore { [P in K]: E }[C], where C is the constraint of X.
				index_constraint := get_constraint_of_type(c, indexed_access_data(source).index_type)
				if index_constraint != nil {
					if result = rel_is_related_to(r, get_indexed_access_type(c, indexed_access_data(source).object_type, index_constraint), target, RF_Source, report_errors); result != T_False {
						return result
					}
				}
			}
		}
	} else if source_flags & TF_Index != 0 {
		idx := source.data.(Index_Data)
		is_deferred_mapped_index := should_defer_index_type(c, idx.type, idx.index_flags) && get_object_flags(idx.type) & OF_Mapped != 0
		if result = rel_is_related_to(r, c.string_number_symbol_type, target, RF_Source, report_errors && !is_deferred_mapped_index); result != T_False {
			return result
		}
		if is_deferred_mapped_index {
			mapped_type := idx.type
			name_type := get_name_type_from_mapped_type(c, mapped_type)
			// On the source side we do *not* include the generic part of the nameType.
			source_mapped_keys: ^Type
			if name_type != nil && is_mapped_type_with_keyof_constraint_declaration(mapped_type) {
				source_mapped_keys = rel_get_apparent_mapped_type_keys(r, name_type, mapped_type)
			} else {
				source_mapped_keys = name_type != nil ? name_type : get_constraint_type_from_mapped_type(c, mapped_type)
			}
			if result = rel_is_related_to(r, source_mapped_keys, target, RF_Source, report_errors); result != T_False {
				return result
			}
		}
	} else if source_flags & TF_Template_Literal != 0 && target_flags & TF_Object == 0 {
		if target_flags & TF_Template_Literal == 0 {
			constraint := get_base_constraint_of_type(c, source)
			if constraint != nil && constraint != source {
				if result = rel_is_related_to(r, constraint, target, RF_Source, report_errors); result != T_False {
					return result
				}
			}
		}
	} else if source_flags & TF_String_Mapping != 0 {
		if target_flags & TF_String_Mapping != 0 {
			if source.symbol != target.symbol {
				return T_False
			}
			if result = rel_is_related_to(r, source.data.(String_Mapping_Data).type, target.data.(String_Mapping_Data).type, RF_Both, report_errors); result != T_False {
				return result
			}
		} else {
			constraint := get_base_constraint_of_type(c, source)
			if constraint != nil {
				if result = rel_is_related_to(r, constraint, target, RF_Source, report_errors); result != T_False {
					return result
				}
			}
		}
	} else if source_flags & TF_Conditional != 0 {
		if is_deeply_nested_type(c, source, r.source_stack[:], r.source_depth, 10) {
			return T_Maybe
		}
		if target_flags & TF_Conditional != 0 {
			// Two conditional types 'T1 extends U1 ? X1 : Y1' and 'T2 extends U2 ? X2 : Y2'
			// are related if one of T1 and T2 is related to the other, U1 and U2 are
			// identical types, X1 is related to X2, and Y1 is related to Y2.
			sd, td := conditional_data(source), conditional_data(target)
			source_params := sd.root.infer_type_parameters
			source_extends := sd.extends_type
			mapper: ^Type_Mapper
			if source_params != nil {
				// Instantiate the source's infer type parameters in the context of the target.
				ctx := create_inference_context(c, source_params, nil, IF_None, rel_comparer(r))
				infer_types(c, ctx.inferences[:], td.extends_type, source_extends, IP_No_Constraints | IP_Always_Strict)
				source_extends = instantiate_type(c, source_extends, ctx.mapper)
				mapper = ctx.mapper
			}
			if is_type_identical_to(c, source_extends, td.extends_type) &&
			   (rel_is_related_to(r, sd.check_type, td.check_type, RF_Both) != T_False || rel_is_related_to(r, td.check_type, sd.check_type, RF_Both) != T_False) {
				if result = rel_is_related_to(r, instantiate_type(c, get_true_type_from_conditional_type(c, source), mapper), get_true_type_from_conditional_type(c, target), RF_Both, report_errors); result != T_False {
					result &= rel_is_related_to(r, get_false_type_from_conditional_type(c, source), get_false_type_from_conditional_type(c, target), RF_Both, report_errors)
				}
				if result != T_False {
					return result
				}
			}
		}
		// Conditionals can be related to one another via their default constraint.
		default_constraint := get_default_constraint_of_conditional_type(c, source)
		if default_constraint != nil {
			if result = rel_is_related_to(r, default_constraint, target, RF_Source, report_errors); result != T_False {
				return result
			}
		}
		// Conditionals aren't related to one another via distributive constraint.
		distributive_constraint: ^Type
		if target_flags & TF_Conditional == 0 && has_non_circular_base_constraint(c, source) {
			distributive_constraint = get_constraint_of_distributive_conditional_type(c, source)
		}
		if distributive_constraint != nil {
			rel_reset_error_info(r, save_error_info)
			if result = rel_is_related_to(r, distributive_constraint, target, RF_Source, report_errors); result != T_False {
				return result
			}
		}
	} else {
		// An empty object type is related to any mapped type that includes a '?' modifier.
		if r.relation != &c.subtype_relation && r.relation != &c.strict_subtype_relation && is_partial_mapped_type(target) && is_empty_object_type(c, source) {
			return T_True
		}
		if is_generic_mapped_type(c, target) {
			if is_generic_mapped_type(c, source) {
				if result = rel_mapped_type_related_to(r, source, target, report_errors); result != T_False {
					return result
				}
			}
			return T_False
		}
		source_is_primitive := source_flags & TF_Primitive != 0
		if r.relation != &c.identity_relation {
			source = get_apparent_type(c, source)
			source_flags = source.flags
		} else if is_generic_mapped_type(c, source) {
			return T_False
		}
		if get_object_flags(source) & OF_Reference != 0 && get_object_flags(target) & OF_Reference != 0 && type_target(source) == type_target(target) &&
		   !is_tuple_type(source) && !(is_marker_type(c, source) || is_marker_type(c, target)) {
			// When strictNullChecks is disabled, the element type of the empty
			// array literal is undefinedWideningType.
			if is_empty_array_literal_type(c, source) {
				return T_True
			}
			// Type references to the same generic type: relate the type
			// arguments according to the variances.
			variances := get_variances(c, type_target(source))
			if is_variances_in_progress(variances) {
				return T_Unknown
			}
			if variance_result, decided := rel_relate_variances(&st, get_type_arguments(c, source), get_type_arguments(c, target), variances, intersection_state); decided {
				return variance_result
			}
		} else if is_readonly_array_type(c, target) ? every_type(c, source, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_array_or_tuple_type(c, t) }) : is_array_type(c, target) && every_type(c, source, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_tuple_type(t) && !iface(type_target(t)).tuple.readonly }) {
			if r.relation != &c.identity_relation {
				s := get_index_type_of_type(c, source, c.number_type)
				t := get_index_type_of_type(c, target, c.number_type)
				return rel_is_related_to(r, s != nil ? s : c.any_type, t != nil ? t : c.any_type, RF_Both, report_errors)
			} else {
				// The types cannot be identical, by construction.
				return T_False
			}
		} else if is_generic_tuple_type(source) && is_tuple_type(target) && !is_generic_tuple_type(target) {
			constraint := get_base_constraint_or_type(c, source)
			if constraint != source {
				return rel_is_related_to(r, constraint, target, RF_Source, report_errors)
			}
		} else if (r.relation == &c.subtype_relation || r.relation == &c.strict_subtype_relation) && is_empty_object_type(c, target) && get_object_flags(target) & OF_Fresh_Literal != 0 && !is_empty_object_type(c, source) {
			// A fresh empty object type is never a subtype of a non-empty object type.
			return T_False
		}
		// Even if the relationship doesn't hold for unions, intersections, or
		// generic type references, it may hold in a structural comparison.
		if source_flags & (TF_Object | TF_Intersection) != 0 && target_flags & TF_Object != 0 {
			// Report structural errors only if we haven't reported any errors yet.
			report_structural_errors := report_errors && r.error_info == save_error_info.error_info && !source_is_primitive
			result = rel_properties_related_to(r, source, target, report_structural_errors, nil, false, intersection_state)
			if result != T_False {
				result &= rel_signatures_related_to(r, source, target, .Call, report_structural_errors, intersection_state)
				if result != T_False {
					result &= rel_signatures_related_to(r, source, target, .Construct, report_structural_errors, intersection_state)
					if result != T_False {
						result &= rel_index_signatures_related_to(r, source, target, source_is_primitive, report_structural_errors, intersection_state)
					}
				}
			}
			if st.variance_check_failed && result != T_False {
				// Use the variance error (there is no structural one) and return false.
				if st.original_error_info != nil {
					r.error_info = st.original_error_info
				} else if r.error_info == nil {
					r.error_info = save_error_info.error_info
				}
			} else if result != T_False {
				return result
			}
		}
		// If S is an object type and T is a discriminated union, S may be related
		// to T if there exists a constituent of T for every combination of the
		// discriminants of S with respect to T.
		if source_flags & (TF_Object | TF_Intersection) != 0 && target_flags & TF_Union != 0 {
			object_only_target := extract_types_of_kind(c, target, TF_Object | TF_Intersection | TF_Substitution)
			if object_only_target.flags & TF_Union != 0 {
				res := rel_type_related_to_discriminated_type(r, source, object_only_target)
				if res != T_False {
					return res
				}
			}
		}
	}
	return T_False
}

strings_equal :: proc(a, b: []string) -> bool {
	if len(a) != len(b) { return false }
	for i in 0 ..< len(a) {
		if a[i] != b[i] { return false }
	}
	return true
}

// mapped_name_type_node: the `as` clause of a mapped type's declaration.
mapped_name_type_node :: proc(type: ^Type) -> ^Node {
	decl := mapped_data(type).declaration
	if decl == nil { return nil }
	return decl.data.(ast.Mapped_Type).name_type
}

// mappedTypeRelatedTo: a type [P in S]: X is related to a type [Q in T]: Y if
// T is related to S and X' is related to Y, where X' is an instantiation of
// X in which P is replaced with Q.
rel_mapped_type_related_to :: proc(r: ^Relater, source, target: ^Type, report_errors: bool) -> Ternary {
	c := r.c
	modifiers_related := r.relation == &c.comparable_relation || (r.relation == &c.identity_relation ? get_mapped_type_modifiers(source) == get_mapped_type_modifiers(target) : get_combined_mapped_type_optionality(c, source) <= get_combined_mapped_type_optionality(c, target))
	if modifiers_related {
		target_constraint := get_constraint_type_from_mapped_type(c, target)
		source_constraint := instantiate_type(c, get_constraint_type_from_mapped_type(c, source), get_combined_mapped_type_optionality(c, source) < 0 ? c.report_unmeasurable_mapper : c.report_unreliable_mapper)
		if result := rel_is_related_to(r, target_constraint, source_constraint, RF_Both, report_errors); result != T_False {
			mapper := create_type_mapper(c, []^Type{get_type_parameter_from_mapped_type(c, source)}, []^Type{get_type_parameter_from_mapped_type(c, target)})
			if instantiate_type(c, get_name_type_from_mapped_type(c, source), mapper) == instantiate_type(c, get_name_type_from_mapped_type(c, target), mapper) {
				return result & rel_is_related_to(r, instantiate_type(c, get_template_type_from_mapped_type(c, source), mapper), get_template_type_from_mapped_type(c, target), RF_Both, report_errors)
			}
		}
	}
	return T_False
}

// Source_Property_Type_Getter: TS `getTypeOfSourceProperty: (sym) => Type`.
Source_Property_Type_Getter :: struct {
	func: proc(c: ^Checker, data: rawptr, sym: ^Symbol) -> ^Type,
	data: rawptr,
}

non_missing_type_getter :: Source_Property_Type_Getter{func = proc(c: ^Checker, _: rawptr, sym: ^Symbol) -> ^Type { return get_non_missing_type_of_symbol(c, sym) }}

rel_type_related_to_discriminated_type :: proc(r: ^Relater, source, target: ^Type) -> Ternary {
	c := r.c
	// 1. Generate the combinations of discriminant properties & types 'source' can satisfy.
	// 2. Filter 'target' to the subset of types whose discriminants exist in the matrix.
	// 3. For each type in the filtered 'target', determine if all non-discriminant
	//    properties of 'target' are related to a property in 'source'.
	source_properties := get_properties_of_type(c, source)
	source_properties_filtered := find_discriminant_properties(c, source_properties, target)
	if source_properties_filtered == nil { return T_False }

	// Compute the number of combinations first to stay under the fixed limit.
	num_combinations := 1
	for source_property in source_properties_filtered {
		num_combinations *= count_types(get_non_missing_type_of_symbol(c, source_property))
		if num_combinations > 25 {
			return T_False
		}
	}

	// Compute the set of types for each discriminant property.
	source_discriminant_types := make([][]^Type, len(source_properties_filtered))
	excluded_properties := make(map[string]bool)
	for source_property, i in source_properties_filtered {
		source_property_type := get_non_missing_type_of_symbol(c, source_property)
		source_discriminant_types[i] = source_property_type.flags & TF_Union != 0 ? union_types(source_property_type) : clone_types([]^Type{source_property_type})
		excluded_properties[source_property.escaped_name] = true
	}

	// Match each combination of the cartesian product of discriminant
	// properties to one or more constituents of 'target'.
	discriminant_combinations := cartesian_product(source_discriminant_types)
	matching_types: [dynamic]^Type
	Single_Type :: struct { type: ^Type }
	for combination in discriminant_combinations {
		has_match := false
		outer: for type in union_types(target) {
			for source_property, i in source_properties_filtered {
				target_property := get_property_of_type(c, type, source_property.escaped_name)
				if target_property == nil { continue outer }
				if source_property == target_property { continue }
				// Compare the source property to the target in the context of a
				// single discriminant type.
				single := Single_Type{combination[i]}
				getter := Source_Property_Type_Getter{func = proc(c: ^Checker, data: rawptr, _: ^Symbol) -> ^Type { return (cast(^Single_Type)data).type }, data = &single}
				related := rel_property_related_to(r, source, target, source_property, target_property, getter, false, IS_None, c.strict_null_checks || r.relation == &c.comparable_relation)
				if related == T_False {
					continue outer
				}
			}
			if !slice_contains(matching_types[:], type) {
				append(&matching_types, type)
			}
			has_match = true
		}
		if !has_match {
			// We failed to match any type for this combination.
			return T_False
		}
	}

	// Compare the remaining non-discriminant properties of each match.
	result := T_True
	for type in matching_types {
		result &= rel_properties_related_to(r, source, type, false, &excluded_properties, false, IS_None)
		if result != T_False {
			result &= rel_signatures_related_to(r, source, type, .Call, false, IS_None)
			if result != T_False {
				result &= rel_signatures_related_to(r, source, type, .Construct, false, IS_None)
				if result != T_False && !(is_tuple_type(source) && is_tuple_type(type)) {
					// Comparing numeric index types when both are tuples is unnecessary.
					result &= rel_index_signatures_related_to(r, source, type, false, false, IS_None)
				}
			}
		}
		if result == T_False {
			return result
		}
	}
	return result
}

cartesian_product :: proc(arrays: [][]^Type) -> [][]^Type {
	result: [dynamic][]^Type
	current := make([]^Type, len(arrays))
	cartesian_product_worker(arrays, current, 0, &result)
	return result[:]
}

@(private="file")
cartesian_product_worker :: proc(arrays: [][]^Type, current: []^Type, index: int, out: ^[dynamic][]^Type) {
	if index == len(arrays) {
		append(out, clone_types(current))
		return
	}
	for t in arrays[index] {
		current[index] = t
		cartesian_product_worker(arrays, current, index + 1, out)
	}
}

exclude_properties :: proc(properties: []^Symbol, excluded_properties: ^map[string]bool) -> []^Symbol {
	if excluded_properties == nil || len(properties) == 0 { return properties }
	result: [dynamic]^Symbol
	has_result := false
	for p, i in properties {
		if p.escaped_name not_in excluded_properties^ {
			if has_result {
				append(&result, p)
			}
		} else if !has_result {
			has_result = true
			append(&result, ..properties[:i])
		}
	}
	return has_result ? result[:] : properties
}

rel_is_property_symbol_type_related :: proc(r: ^Relater, source_prop, target_prop: ^Symbol, get_type_of_source_property: Source_Property_Type_Getter, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	c := r.c
	target_is_optional := c.strict_null_checks && get_check_flags(target_prop) & CF_Partial != 0
	effective_target := add_optionality(c, get_non_missing_type_of_symbol(c, target_prop), false, target_is_optional)
	// source could resolve to `any` and that's not related to `unknown` target
	// under the strict subtype relation
	if effective_target.flags & (r.relation == &c.strict_subtype_relation ? TF_Any : TF_Any_Or_Unknown) != 0 {
		return T_True
	}
	effective_source := get_type_of_source_property.func(c, get_type_of_source_property.data, source_prop)
	return rel_is_related_to(r, effective_source, effective_target, RF_Both, report_errors, nil, intersection_state)
}

rel_property_related_to :: proc(r: ^Relater, source, target: ^Type, source_prop, target_prop: ^Symbol, get_type_of_source_property: Source_Property_Type_Getter, report_errors: bool, intersection_state: Intersection_State, skip_optional: bool) -> Ternary {
	c := r.c
	source_prop_flags := get_declaration_modifier_flags_from_symbol(c, source_prop)
	target_prop_flags := get_declaration_modifier_flags_from_symbol(c, target_prop)
	if .Private in source_prop_flags || .Private in target_prop_flags {
		if source_prop.value_declaration != target_prop.value_declaration {
			if report_errors {
				if .Private in source_prop_flags && .Private in target_prop_flags {
					rel_report_error(r, diag.Types_have_separate_declarations_of_a_private_property_0, symbol_to_string(c, target_prop))
				} else {
					private_source := .Private in source_prop_flags
					rel_report_error(r, diag.Property_0_is_private_in_type_1_but_not_in_type_2, symbol_to_string(c, target_prop), type_to_string(c, private_source ? source : target), type_to_string(c, private_source ? target : source))
				}
			}
			return T_False
		}
	} else if .Protected in target_prop_flags {
		if !is_valid_override_of(c, source_prop, target_prop) {
			if report_errors {
				source_class := get_declaring_class(c, source_prop)
				target_class := get_declaring_class(c, target_prop)
				rel_report_error(r, diag.Property_0_is_protected_but_type_1_is_not_a_class_derived_from_2, symbol_to_string(c, target_prop), type_to_string(c, source_class != nil ? source_class : source), type_to_string(c, target_class != nil ? target_class : target))
			}
			return T_False
		}
	} else if .Protected in source_prop_flags {
		if report_errors {
			rel_report_error(r, diag.Property_0_is_protected_in_type_1_but_public_in_type_2, symbol_to_string(c, target_prop), type_to_string(c, source), type_to_string(c, target))
		}
		return T_False
	}

	// Ensure {readonly a: whatever} is not a strict subtype of {a: whatever}.
	if r.relation == &c.strict_subtype_relation && is_readonly_symbol(c, source_prop) && !is_readonly_symbol(c, target_prop) {
		return T_False
	}
	// If the target comes from a partial union prop, allow `undefined` in the target type.
	related := rel_is_property_symbol_type_related(r, source_prop, target_prop, get_type_of_source_property, report_errors, intersection_state)
	if related == T_False {
		if report_errors {
			rel_report_incompatible_error(r, diag.Types_of_property_0_are_incompatible, symbol_to_string(c, target_prop))
		}
		return T_False
	}
	// When checking for comparability, be more lenient with optional properties.
	if !skip_optional && .Optional in source_prop.flags && target_prop.flags & ast.SYMBOL_CLASS_MEMBER != {} && .Optional not_in target_prop.flags {
		// TypeScript 1.0 spec (April 2014): 3.8.3 — a required property M in T
		// requires a required property N in S.
		if report_errors {
			rel_report_error(r, diag.Property_0_is_optional_in_type_1_but_required_in_type_2, symbol_to_string(c, target_prop), type_to_string(c, source), type_to_string(c, target))
		}
		return T_False
	}
	return related
}

rel_report_unmatched_property :: proc(r: ^Relater, source, target: ^Type, unmatched_property: ^Symbol, require_optional_properties: bool) {
	c := r.c
	should_skip_elaboration := false
	// Give a specific error when private names have the same description.
	if unmatched_property.value_declaration != nil && source.symbol != nil && .Class in source.symbol.flags {
		name := ast.get_name_of_declaration(unmatched_property.value_declaration)
		if name != nil && name.kind == .Private_Identifier {
			private_identifier_description := ast.identifier_text(name)
			symbol_table_key := get_symbol_name_for_private_identifier(c, source.symbol, private_identifier_description)
			if symbol_table_key != "" && get_property_of_type(c, source, symbol_table_key) != nil {
				source_name := ast.get_name_of_declaration(source.symbol.value_declaration)
				target_name := ast.get_name_of_declaration(target.symbol.value_declaration)
				source_text := source_name != nil ? ast.identifier_text(source_name) : ""
				target_text := target_name != nil ? ast.identifier_text(target_name) : ""
				rel_report_error(r, diag.Property_0_in_type_1_refers_to_a_different_member_that_cannot_be_accessed_from_within_type_2,
					private_identifier_description,
					source_text == "" ? "(Anonymous class)" : source_text,
					target_text == "" ? "(Anonymous class)" : target_text)
				return
			}
		}
	}
	props := get_unmatched_properties(c, source, target, require_optional_properties, false)
	if hm, ok := r.head_message.?; !ok || (hm.code != diag.Class_0_incorrectly_implements_interface_1.code &&
	   hm.code != diag.Class_0_incorrectly_implements_class_1_Did_you_mean_to_extend_1_and_inherit_its_members_as_a_subclass.code) {
		should_skip_elaboration = true // Retain top-level error for interface implementing issues, otherwise omit it
	}
	if len(props) == 1 {
		prop_name := symbol_to_string(c, unmatched_property, nil, ast.Symbol_Flags{}, SFF_Allow_Any_Node_Kind | SFF_Write_Computed_Props)
		source_name, target_name := get_type_names_for_error_display(c, source, target)
		rel_report_error(r, diag.Property_0_is_missing_in_type_1_but_required_in_type_2, prop_name, source_name, target_name)
		if len(unmatched_property.declarations) > 0 {
			rel_associate_related_info(r, create_diagnostic_for_node(c, unmatched_property.declarations[0], diag._0_is_declared_here, prop_name))
		}
		if should_skip_elaboration && r.error_info != nil {
			r.override_next_error_info += 1
		}
	} else if rel_try_elaborate_array_like_errors(r, source, target, false) {
		if len(props) > 5 { // arbitrary cutoff for too-long list form
			names := make([]string, 4)
			for i in 0 ..< 4 { names[i] = symbol_to_string(c, props[i]) }
			rel_report_error(r, diag.Type_0_is_missing_the_following_properties_from_type_1_Colon_2_and_3_more, type_to_string(c, source), type_to_string(c, target), strings.join(names, ", "), itoa(len(props) - 4))
		} else {
			names := make([]string, len(props))
			for p, i in props { names[i] = symbol_to_string(c, p) }
			rel_report_error(r, diag.Type_0_is_missing_the_following_properties_from_type_1_Colon_2, type_to_string(c, source), type_to_string(c, target), strings.join(names, ", "))
		}
		if should_skip_elaboration && r.error_info != nil {
			r.override_next_error_info += 1
		}
	}
	// No array like or unmatched property error - just issue top level error.
}

rel_properties_related_to :: proc(r: ^Relater, source, target: ^Type, report_errors: bool, excluded_properties: ^map[string]bool, optionals_only: bool, intersection_state: Intersection_State) -> Ternary {
	c := r.c
	if r.relation == &c.identity_relation {
		return rel_properties_identical_to(r, source, target, excluded_properties)
	}
	result := T_True
	if is_tuple_type(target) {
		target_tuple := iface(type_target(target)).tuple
		if is_array_or_tuple_type(c, source) {
			if !target_tuple.readonly && (is_readonly_array_type(c, source) || is_tuple_type(source) && iface(type_target(source)).tuple.readonly) {
				return T_False
			}
			source_arity := get_type_reference_arity(source)
			target_arity := get_type_reference_arity(target)
			source_tuple := is_tuple_type(source) ? iface(type_target(source)).tuple : nil
			source_rest_flag := source_tuple != nil ? source_tuple.combined_flags & EF_Rest : EF_Rest
			target_has_rest_element := target_tuple.combined_flags & EF_Variable != 0
			source_min_length := source_tuple != nil ? source_tuple.min_length : 0
			target_min_length := target_tuple.min_length
			if source_rest_flag == {} && source_arity < target_min_length {
				if report_errors {
					rel_report_error(r, diag.Source_has_0_element_s_but_target_requires_1, itoa(source_arity), itoa(target_min_length))
				}
				return T_False
			}
			if !target_has_rest_element && target_arity < source_min_length {
				if report_errors {
					rel_report_error(r, diag.Source_has_0_element_s_but_target_allows_only_1, itoa(source_min_length), itoa(target_arity))
				}
				return T_False
			}
			if !target_has_rest_element && (source_rest_flag != {} || target_arity < source_arity) {
				if report_errors {
					if source_min_length < target_min_length {
						rel_report_error(r, diag.Target_requires_0_element_s_but_source_may_have_fewer, itoa(target_min_length))
					} else {
						rel_report_error(r, diag.Target_allows_only_0_element_s_but_source_may_have_more, itoa(target_arity))
					}
				}
				return T_False
			}
			source_type_arguments := get_type_arguments(c, source)
			target_type_arguments := get_type_arguments(c, target)
			target_start_count := get_start_element_count(type_target(target), EF_Non_Rest)
			target_end_count := get_end_element_count(type_target(target), EF_Non_Rest)
			can_exclude_discriminants := excluded_properties != nil
			for source_position in 0 ..< source_arity {
				source_flags := source_tuple != nil ? source_tuple.element_flags[source_position] : EF_Rest
				source_position_from_end := source_arity - 1 - source_position

				target_position := target_has_rest_element && source_position >= target_start_count ? target_arity - 1 - min(source_position_from_end, target_end_count) : source_position

				if target_position < 0 || target_position >= len(target_tuple.element_flags) { return T_False } // defensive: TS never gets here
				target_flags := target_tuple.element_flags[target_position]

				if target_flags & EF_Variadic != {} && source_flags & EF_Variadic == {} {
					if report_errors {
						rel_report_error(r, diag.Source_provides_no_match_for_variadic_element_at_position_0_in_target, itoa(target_position))
					}
					return T_False
				}
				if source_flags & EF_Variadic != {} && target_flags & EF_Variable == {} {
					if report_errors {
						rel_report_error(r, diag.Variadic_element_at_position_0_in_source_does_not_match_element_at_position_1_in_target, itoa(source_position), itoa(target_position))
					}
					return T_False
				}
				if target_flags & EF_Required != {} && source_flags & EF_Required == {} {
					if report_errors {
						rel_report_error(r, diag.Source_provides_no_match_for_required_element_at_position_0_in_target, itoa(target_position))
					}
					return T_False
				}
				// We can only exclude discriminant properties if we have not yet
				// encountered a variable-length element.
				if can_exclude_discriminants {
					if source_flags & EF_Variable != {} || target_flags & EF_Variable != {} {
						can_exclude_discriminants = false
					}
					if can_exclude_discriminants && itoa(source_position) in excluded_properties^ {
						continue
					}
				}

				source_type := remove_missing_type(c, source_type_arguments[source_position], source_flags & target_flags & EF_Optional != {})
				target_type := target_type_arguments[target_position]

				target_check_type := source_flags & EF_Variadic != {} && target_flags & EF_Rest != {} ? create_array_type(c, target_type) : remove_missing_type(c, target_type, target_flags & EF_Optional != {})
				related := rel_is_related_to(r, source_type, target_check_type, RF_Both, report_errors, nil, intersection_state)
				if related == T_False {
					if report_errors && (target_arity > 1 || source_arity > 1) {
						if target_has_rest_element && source_position >= target_start_count && source_position_from_end >= target_end_count && target_start_count != source_arity - target_end_count - 1 {
							rel_report_incompatible_error(r, diag.Type_at_positions_0_through_1_in_source_is_not_compatible_with_type_at_position_2_in_target, itoa(target_start_count), itoa(source_arity - target_end_count - 1), itoa(target_position))
						} else {
							rel_report_incompatible_error(r, diag.Type_at_position_0_in_source_is_not_compatible_with_type_at_position_1_in_target, itoa(source_position), itoa(target_position))
						}
					}
					return T_False
				}
				result &= related
			}
			return result
		}
		if target_tuple.combined_flags & EF_Variable != {} {
			return T_False
		}
	}
	require_optional_properties := (r.relation == &c.subtype_relation || r.relation == &c.strict_subtype_relation) && !is_object_literal_type(source) && !is_empty_array_literal_type(c, source) && !is_tuple_type(source)
	unmatched_property := get_unmatched_property(c, source, target, require_optional_properties, false)
	if unmatched_property != nil {
		if report_errors && rel_should_report_unmatched_property_error(r, source, target) {
			rel_report_unmatched_property(r, source, target, unmatched_property, require_optional_properties)
		}
		return T_False
	}
	if is_object_literal_type(target) {
		for source_prop in exclude_properties(get_properties_of_type(c, source), excluded_properties) {
			if get_property_of_object_type(c, target, source_prop.escaped_name) == nil {
				source_type := get_type_of_symbol(c, source_prop)
				if source_type.flags & TF_Undefined == 0 {
					if report_errors {
						rel_report_error(r, diag.Property_0_does_not_exist_on_type_1, symbol_to_string(c, source_prop), type_to_string(c, target))
					}
					return T_False
				}
			}
		}
	}
	// For union targets (excess property checking) get all possible props
	// from the target union, across all members.
	properties := get_properties_of_type(c, target)
	numeric_names_only := is_tuple_type(source) && is_tuple_type(target)
	for target_prop in exclude_properties(properties, excluded_properties) {
		name := target_prop.escaped_name
		if .Prototype not_in target_prop.flags && (!numeric_names_only || is_numeric_literal_name(name) || name == "length") && (!optionals_only || .Optional in target_prop.flags) {
			source_prop := get_property_of_type(c, source, name)
			if source_prop != nil && source_prop != target_prop {
				related := rel_property_related_to(r, source, target, source_prop, target_prop, non_missing_type_getter, report_errors, intersection_state, r.relation == &c.comparable_relation)
				if related == T_False {
					return T_False
				}
				result &= related
			}
		}
	}
	return result
}

rel_properties_identical_to :: proc(r: ^Relater, source, target: ^Type, excluded_properties: ^map[string]bool) -> Ternary {
	c := r.c
	if !(source.flags & TF_Object != 0 && target.flags & TF_Object != 0) {
		return T_False
	}
	source_properties := exclude_properties(get_properties_of_object_type(c, source), excluded_properties)
	target_properties := exclude_properties(get_properties_of_object_type(c, target), excluded_properties)
	if len(source_properties) != len(target_properties) {
		return T_False
	}
	result := T_True
	for source_prop in source_properties {
		target_prop := get_property_of_object_type(c, target, source_prop.escaped_name)
		if target_prop == nil {
			return T_False
		}
		related := compare_properties(c, source_prop, target_prop, rel_comparer(r))
		if related == T_False {
			return T_False
		}
		result &= related
	}
	return result
}

Incompatible_Return_Reporter :: struct {
	r:       ^Relater,
	message: Message,
}

rel_incompatible_reporter :: proc(r: ^Relater, kind: Signature_Kind, siga, sigb: ^Signature, storage: ^Incompatible_Return_Reporter) -> Incompatible_Error_Reporter {
	no_args := len(siga.parameters) == 0 && len(sigb.parameters) == 0
	if kind == .Construct {
		storage.message = no_args ? diag.Construct_signatures_with_no_arguments_have_incompatible_return_types_0_and_1 : diag.Construct_signature_return_types_0_and_1_are_incompatible
	} else {
		storage.message = no_args ? diag.Call_signatures_with_no_arguments_have_incompatible_return_types_0_and_1 : diag.Call_signature_return_types_0_and_1_are_incompatible
	}
	storage.r = r
	return Incompatible_Error_Reporter{
		func = proc(c: ^Checker, data: rawptr, source, target: ^Type) {
			x := cast(^Incompatible_Return_Reporter)data
			rel_report_incompatible_error(x.r, x.message, type_to_string(c, source), type_to_string(c, target))
		},
		data = storage,
	}
}

rel_signatures_related_to :: proc(r: ^Relater, source, target: ^Type, kind: Signature_Kind, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	c := r.c
	if r.relation == &c.identity_relation {
		return rel_signatures_identical_to(r, source, target, kind)
	}
	if target == c.any_function_type || source == c.any_function_type {
		return T_True
	}

	source_is_js_constructor := source.symbol != nil && is_js_constructor(c, source.symbol.value_declaration)
	target_is_js_constructor := target.symbol != nil && is_js_constructor(c, target.symbol.value_declaration)

	source_signatures := get_signatures_of_type(c, source, (source_is_js_constructor && kind == .Construct) ? .Call : kind)
	target_signatures := get_signatures_of_type(c, target, (target_is_js_constructor && kind == .Construct) ? .Call : kind)

	if kind == .Construct && len(source_signatures) > 0 && len(target_signatures) > 0 {
		source_is_abstract := source_signatures[0].flags & SIGF_Abstract != 0
		target_is_abstract := target_signatures[0].flags & SIGF_Abstract != 0
		if source_is_abstract && !target_is_abstract {
			// An abstract constructor type is not assignable to a non-abstract constructor type.
			if report_errors {
				rel_report_error(r, diag.Cannot_assign_an_abstract_constructor_type_to_a_non_abstract_constructor_type)
			}
			return T_False
		}
		if !rel_constructor_visibilities_are_compatible(r, source_signatures[0], target_signatures[0], report_errors) {
			return T_False
		}
	}

	result := T_True
	storage: Incompatible_Return_Reporter
	source_object_flags := get_object_flags(source)
	target_object_flags := get_object_flags(target)
	if source_object_flags & OF_Instantiated != 0 && target_object_flags & OF_Instantiated != 0 && source.symbol == target.symbol ||
	   source_object_flags & OF_Reference != 0 && target_object_flags & OF_Reference != 0 && type_target(source) == type_target(target) {
		// Instantiations of the same anonymous type: pairwise comparison of the
		// signatures, erasing type parameters.
		assert(len(source_signatures) == len(target_signatures))
		for i in 0 ..< len(target_signatures) {
			related := rel_signature_related_to(r, source_signatures[i], target_signatures[i], true, report_errors, intersection_state, rel_incompatible_reporter(r, kind, source_signatures[i], target_signatures[i], &storage))
			if related == T_False {
				return T_False
			}
			result &= related
		}
	} else if len(source_signatures) == 1 && len(target_signatures) == 1 {
		// For simple functions we only erase type parameters for the comparable
		// relation.
		erase_generics := r.relation == &c.comparable_relation
		source_signature := source_signatures[0]
		target_signature := target_signatures[0]
		result = rel_signature_related_to(r, source_signature, target_signature, erase_generics, report_errors, intersection_state, rel_incompatible_reporter(r, kind, source_signature, target_signature, &storage))
		if result == T_False && report_errors && kind == .Construct && (source_object_flags & target_object_flags) != {} &&
		   ((target_signature.declaration != nil && target_signature.declaration.kind == .Constructor) || (source_signature.declaration != nil && source_signature.declaration.kind == .Constructor)) {
			rel_report_error(r, diag.Type_0_is_not_assignable_to_type_1, signature_to_string(c, source_signature, nil, TFF_Write_Arrow_Style_Signature, kind), signature_to_string(c, target_signature, nil, TFF_Write_Arrow_Style_Signature, kind))
			rel_report_error(r, diag.Types_of_construct_signatures_are_incompatible)
			return result
		}
	} else {
		outer: for t in target_signatures {
			save_error_info := rel_capture_error_calculation_state(r)
			// Only elaborate errors from the first failure.
			should_elaborate_errors := report_errors
			for s in source_signatures {
				related := rel_signature_related_to(r, s, t, true, should_elaborate_errors, intersection_state, rel_incompatible_reporter(r, kind, s, t, &storage))
				if related != T_False {
					result &= related
					rel_reset_error_info(r, save_error_info)
					continue outer
				}
				should_elaborate_errors = false
			}
			if should_elaborate_errors {
				rel_report_error(r, diag.Type_0_provides_no_match_for_the_signature_1, type_to_string(c, source), signature_to_string(c, t, nil, TFF_None, kind))
			}
			return T_False
		}
	}
	return result
}

rel_should_report_unmatched_property_error :: proc(r: ^Relater, source, target: ^Type) -> bool {
	c := r.c
	type_call_signatures := get_signatures_of_structured_type(c, source, .Call)
	type_construct_signatures := get_signatures_of_structured_type(c, source, .Construct)
	type_properties := get_properties_of_object_type(c, source)
	if (len(type_call_signatures) > 0 || len(type_construct_signatures) > 0) && len(type_properties) == 0 {
		if (len(get_signatures_of_type(c, target, .Call)) > 0 && len(type_call_signatures) > 0) ||
		   (len(get_signatures_of_type(c, target, .Construct)) > 0 && len(type_construct_signatures) > 0) {
			return true // target has similar signature kinds to source, still focus on the unmatched property
		}
		return false
	}
	return true
}

Signature_Relater_Ctx :: struct {
	r:                  ^Relater,
	intersection_state: Intersection_State,
}

// signatureRelatedTo: see signatureAssignableTo, compareSignaturesIdentical.
rel_signature_related_to :: proc(r: ^Relater, source, target: ^Signature, erase: bool, report_errors: bool, intersection_state: Intersection_State, incompatible_reporter: Incompatible_Error_Reporter) -> Ternary {
	c := r.c
	check_mode := r.relation == &c.subtype_relation ? SCM_Strict_Top_Signature : r.relation == &c.strict_subtype_relation ? SCM_Strict_Top_Signature | SCM_Strict_Arity : SCM_None
	ctx := Signature_Relater_Ctx{r, intersection_state}
	compare_types := Type_Comparer{
		func = proc(c: ^Checker, data: rawptr, s, t: ^Type, report_errors: bool) -> Ternary {
			x := cast(^Signature_Relater_Ctx)data
			return rel_is_related_to(x.r, s, t, RF_Both, report_errors, nil, x.intersection_state)
		},
		data = &ctx,
	}
	reporter := rel_error_reporter(r)
	incompatible := incompatible_reporter
	return compare_signatures_related(c, erase ? get_erased_signature(c, source) : source, erase ? get_erased_signature(c, target) : target, check_mode, report_errors, &reporter, &incompatible, compare_types, c.report_unreliable_mapper)
}

rel_signatures_identical_to :: proc(r: ^Relater, source, target: ^Type, kind: Signature_Kind) -> Ternary {
	c := r.c
	source_signatures := get_signatures_of_type(c, source, kind)
	target_signatures := get_signatures_of_type(c, target, kind)
	if len(source_signatures) != len(target_signatures) {
		return T_False
	}
	result := T_True
	for i in 0 ..< len(source_signatures) {
		related := compare_signatures_identical(c, source_signatures[i], target_signatures[i], false, false, false, rel_comparer(r))
		if related == T_False {
			return T_False
		}
		result &= related
	}
	return result
}

rel_members_related_to_index_info :: proc(r: ^Relater, source: ^Type, target_info: ^Index_Info, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	c := r.c
	result := T_True
	key_type := target_info.key_type
	props := source.flags & TF_Intersection != 0 ? get_properties_of_union_or_intersection_type(c, source) : get_properties_of_object_type(c, source)
	for prop in props {
		// Skip over ignored JSX and symbol-named members.
		if is_ignored_jsx_property(source, prop) {
			continue
		}
		if is_applicable_index_type(c, get_literal_type_from_property(c, prop, TF_String_Or_Number_Literal_Or_Unique), key_type) {
			prop_type := get_non_missing_type_of_symbol(c, prop)
			type := c.exact_optional_property_types || prop_type.flags & TF_Undefined != 0 || key_type == c.number_type || .Optional not_in prop.flags ? prop_type : get_type_with_facts(c, prop_type, TFA_NE_Undefined)
			related := rel_is_related_to(r, type, target_info.type, RF_Both, report_errors, nil, intersection_state)
			if related == T_False {
				if report_errors {
					rel_report_error(r, diag.Property_0_is_incompatible_with_index_signature, symbol_to_string(c, prop))
				}
				return T_False
			}
			result &= related
		}
	}
	for info in get_index_infos_of_type(c, source) {
		if is_applicable_index_type(c, info.key_type, key_type) {
			related := rel_index_info_related_to(r, info, target_info, report_errors, intersection_state)
			if related == T_False {
				return T_False
			}
			result &= related
		}
	}
	return result
}

rel_index_info_related_to :: proc(r: ^Relater, source_info, target_info: ^Index_Info, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	c := r.c
	related := rel_is_related_to(r, source_info.type, target_info.type, RF_Both, report_errors, nil, intersection_state)
	if related == T_False && report_errors {
		if source_info.key_type == target_info.key_type {
			rel_report_error(r, diag._0_index_signatures_are_incompatible, type_to_string(c, source_info.key_type))
		} else {
			rel_report_error(r, diag._0_and_1_index_signatures_are_incompatible, type_to_string(c, source_info.key_type), type_to_string(c, target_info.key_type))
		}
	}
	return related
}

rel_index_signatures_related_to :: proc(r: ^Relater, source, target: ^Type, source_is_primitive: bool, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	c := r.c
	if r.relation == &c.identity_relation {
		return rel_index_signatures_identical_to(r, source, target)
	}
	index_infos := get_index_infos_of_type(c, target)
	target_has_string_index := false
	for info in index_infos {
		if info.key_type == c.string_type { target_has_string_index = true; break }
	}
	result := T_True
	for target_info in index_infos {
		related: Ternary
		if r.relation != &c.strict_subtype_relation && !source_is_primitive && target_has_string_index && target_info.type.flags & TF_Any != 0 {
			related = T_True
		} else if is_generic_mapped_type(c, source) && target_has_string_index {
			related = rel_is_related_to(r, get_template_type_from_mapped_type(c, source), target_info.type, RF_Both, report_errors)
		} else {
			related = rel_type_related_to_index_info(r, source, target_info, report_errors, intersection_state)
		}
		if related == T_False {
			return T_False
		}
		result &= related
	}
	return result
}

rel_type_related_to_index_info :: proc(r: ^Relater, source: ^Type, target_info: ^Index_Info, report_errors: bool, intersection_state: Intersection_State) -> Ternary {
	c := r.c
	source_info := get_applicable_index_info(c, source, target_info.key_type)
	if source_info != nil {
		return rel_index_info_related_to(r, source_info, target_info, report_errors, intersection_state)
	}
	// Intersection constituents are never considered to have an inferred index
	// signature. In the strict subtype relation, only fresh object literals are
	// considered to have inferred index signatures.
	if intersection_state & IS_Source == 0 && (r.relation != &c.strict_subtype_relation || get_object_flags(source) & OF_Fresh_Literal != 0) && is_object_type_with_inferable_index(c, source) {
		return rel_members_related_to_index_info(r, source, target_info, report_errors, intersection_state)
	}
	if report_errors {
		rel_report_error(r, diag.Index_signature_for_type_0_is_missing_in_type_1, type_to_string(c, target_info.key_type), type_to_string(c, source))
	}
	return T_False
}

rel_index_signatures_identical_to :: proc(r: ^Relater, source, target: ^Type) -> Ternary {
	c := r.c
	source_infos := get_index_infos_of_type(c, source)
	target_infos := get_index_infos_of_type(c, target)
	if len(source_infos) != len(target_infos) {
		return T_False
	}
	for target_info in target_infos {
		source_info := get_index_info_of_type(c, source, target_info.key_type)
		if !(source_info != nil && rel_is_related_to(r, source_info.type, target_info.type, RF_Both) != T_False && source_info.is_readonly == target_info.is_readonly) {
			return T_False
		}
	}
	return T_True
}

rel_constructor_visibilities_are_compatible :: proc(r: ^Relater, source_signature, target_signature: ^Signature, report_errors: bool) -> bool {
	if source_signature.declaration == nil || target_signature.declaration == nil {
		return true
	}
	source_accessibility := ast.get_effective_modifier_flags(source_signature.declaration) & ast.MODIFIER_NON_PUBLIC_ACCESSIBILITY
	target_accessibility := ast.get_effective_modifier_flags(target_signature.declaration) & ast.MODIFIER_NON_PUBLIC_ACCESSIBILITY

	// A public, protected and private signature is assignable to a private signature.
	if target_accessibility == {.Private} {
		return true
	}
	// A public and protected signature is assignable to a protected signature.
	if target_accessibility == {.Protected} && source_accessibility != {.Private} {
		return true
	}
	// Only a public signature is assignable to a public signature.
	if target_accessibility != {.Protected} && source_accessibility == {} {
		return true
	}
	if report_errors {
		rel_report_error(r, diag.Cannot_assign_a_0_constructor_type_to_a_1_constructor_type, visibility_to_string(source_accessibility), visibility_to_string(target_accessibility))
	}
	return false
}
