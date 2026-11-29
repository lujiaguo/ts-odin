package checker

import "core:strings"

import "../ast"
import diag "../diagnostics"

// Promises, awaited types and iteration types (TS checker.ts
// getAwaitedTypeOfPromise .. getIterationTypesOfGeneratorFunctionReturnType).

type_caches :: proc(c: ^Checker, t: ^Type) -> ^Type_Caches {
	if t.caches == nil { t.caches = new(Type_Caches, c.allocator) }
	return t.caches
}

NO_MESSAGE :: Message{}

get_awaited_type_of_promise :: proc(c: ^Checker, type: ^Type, error_node: ^Node = nil, message := NO_MESSAGE, args: ..string) -> ^Type {
	promised_type := get_promised_type_of_promise(c, type, error_node)
	return promised_type != nil ? get_awaited_type(c, promised_type, error_node, message, ..args) : nil
}

get_type_of_first_parameter_of_signature :: proc(c: ^Checker, signature: ^Signature) -> ^Type {
	return get_type_of_first_parameter_of_signature_with_fallback(c, signature, c.never_type)
}

get_type_of_first_parameter_of_signature_with_fallback :: proc(c: ^Checker, signature: ^Signature, fallback_type: ^Type) -> ^Type {
	return len(signature.parameters) > 0 ? get_type_at_position(c, signature, 0) : fallback_type
}

get_promised_type_of_promise :: proc(c: ^Checker, type: ^Type, error_node: ^Node = nil, this_type_for_error_out: ^^Type = nil) -> ^Type {
	if is_type_any(type) { return nil }
	tc := type_caches(c, type)
	if tc.promised_type_of_promise != nil { return tc.promised_type_of_promise }
	if is_reference_to_type(type, get_global_promise_type(c, false)) {
		tc.promised_type_of_promise = get_type_arguments(c, type)[0]
		return tc.promised_type_of_promise
	}
	if all_types_assignable_to_kind(c, get_base_constraint_or_type(c, type), TF_Primitive | TF_Never) { return nil }
	then_function := get_type_of_property_of_type(c, type, "then")
	if then_function != nil && is_type_any(then_function) { return nil }
	then_signatures := then_function != nil ? get_signatures_of_type(c, then_function, .Call) : nil
	if len(then_signatures) == 0 {
		if error_node != nil { error(c, error_node, diag.A_promise_must_have_a_then_method) }
		return nil
	}
	this_type_for_error: ^Type
	candidates := make([dynamic]^Type, c.allocator)
	for then_signature in then_signatures {
		this_type := get_this_type_of_signature(c, then_signature)
		if this_type != nil && this_type != c.void_type && !is_type_related_to(c, type, this_type, &c.subtype_relation) {
			this_type_for_error = this_type
		} else {
			append(&candidates, get_type_of_first_parameter_of_signature(c, then_signature))
		}
	}
	if len(candidates) == 0 {
		if this_type_for_error_out != nil { this_type_for_error_out^ = this_type_for_error }
		if error_node != nil {
			error(c, error_node, diag.The_this_context_of_type_0_is_not_assignable_to_method_s_this_of_type_1, type_to_string(c, type), type_to_string(c, this_type_for_error))
		}
		return nil
	}
	onfulfilled_parameter_type := get_type_with_facts(c, get_union_type(c, candidates[:]), TFA_NE_Undefined_Or_Null)
	if is_type_any(onfulfilled_parameter_type) { return nil }
	onfulfilled_parameter_signatures := get_signatures_of_type(c, onfulfilled_parameter_type, .Call)
	if len(onfulfilled_parameter_signatures) == 0 {
		if error_node != nil { error(c, error_node, diag.The_first_parameter_of_the_then_method_of_a_promise_must_be_a_callback) }
		return nil
	}
	types := make([]^Type, len(onfulfilled_parameter_signatures), c.allocator)
	for s, i in onfulfilled_parameter_signatures { types[i] = get_type_of_first_parameter_of_signature(c, s) }
	tc.promised_type_of_promise = get_union_type(c, types, .Subtype)
	return tc.promised_type_of_promise
}

check_awaited_type :: proc(c: ^Checker, type: ^Type, with_alias: bool, error_node: ^Node, message: Message, args: ..string) -> ^Type {
	awaited_type := with_alias ? get_awaited_type(c, type, error_node, message, ..args) : get_awaited_type_no_alias(c, type, error_node, message, ..args)
	return awaited_type != nil ? awaited_type : c.error_type
}

is_thenable_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if all_types_assignable_to_kind(c, get_base_constraint_or_type(c, type), TF_Primitive | TF_Never) { return false }
	then_function := get_type_of_property_of_type(c, type, "then")
	return then_function != nil && len(get_signatures_of_type(c, get_type_with_facts(c, then_function, TFA_NE_Undefined_Or_Null), .Call)) > 0
}

is_awaited_type_instantiation :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Conditional != 0 {
		awaited_symbol := get_global_awaited_symbol(c, false)
		return awaited_symbol != nil && type.alias_symbol == awaited_symbol && len(type.alias_type_arguments) == 1
	}
	return false
}

unwrap_awaited_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Union != 0 {
		return map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return unwrap_awaited_type(c, t) })
	}
	return is_awaited_type_instantiation(c, type) ? type.alias_type_arguments[0] : type
}

is_awaited_type_needed :: proc(c: ^Checker, type: ^Type) -> bool {
	if is_type_any(type) || is_awaited_type_instantiation(c, type) { return false }
	if is_generic_object_type(c, type) {
		base_constraint := get_base_constraint_of_type(c, type)
		if base_constraint != nil {
			if base_constraint.flags & TF_Any_Or_Unknown != 0 || is_empty_object_type(c, base_constraint) ||
			   some_type(c, base_constraint, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_thenable_type(c, t) }) {
				return true
			}
		} else if maybe_type_of_kind(c, type, TF_Type_Variable) {
			return true
		}
	}
	return false
}

try_create_awaited_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	awaited_symbol := get_global_awaited_symbol(c, true)
	if awaited_symbol != nil {
		return get_type_alias_instantiation(c, awaited_symbol, {unwrap_awaited_type(c, type)})
	}
	return nil
}

create_awaited_type_if_needed :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if is_awaited_type_needed(c, type) {
		if t := try_create_awaited_type(c, type); t != nil { return t }
	}
	return type
}

get_awaited_type :: proc(c: ^Checker, type: ^Type, error_node: ^Node = nil, message := NO_MESSAGE, args: ..string) -> ^Type {
	awaited_type := get_awaited_type_no_alias(c, type, error_node, message, ..args)
	return awaited_type != nil ? create_awaited_type_if_needed(c, awaited_type) : nil
}

awaited_stack_contains :: proc(c: ^Checker, id: Type_Id) -> bool {
	for x in c.awaited_type_stack { if x == id { return true } }
	return false
}

Awaited_Map_Ctx :: struct { error_node: ^Node, message: Message, args: []string }

get_awaited_type_no_alias :: proc(c: ^Checker, type: ^Type, error_node: ^Node = nil, message := NO_MESSAGE, args: ..string) -> ^Type {
	if is_type_any(type) { return type }
	if is_awaited_type_instantiation(c, type) { return type }
	tc := type_caches(c, type)
	if tc.awaited_type_of_type != nil { return tc.awaited_type_of_type }
	if type.flags & TF_Union != 0 {
		if awaited_stack_contains(c, type.id) {
			if error_node != nil { error(c, error_node, diag.Type_is_referenced_directly_or_indirectly_in_the_fulfillment_callback_of_its_own_then_method) }
			return nil
		}
		ctx := Awaited_Map_Ctx{error_node, message, args}
		append(&c.awaited_type_stack, type.id)
		mapped := map_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
			x := cast(^Awaited_Map_Ctx)data
			return get_awaited_type_no_alias(c, t, x.error_node, x.message, ..x.args)
		}, &ctx)
		pop(&c.awaited_type_stack)
		tc.awaited_type_of_type = mapped
		return mapped
	}
	if is_awaited_type_needed(c, type) {
		tc.awaited_type_of_type = type
		return type
	}
	this_type_for_error_out: ^Type
	promised_type := get_promised_type_of_promise(c, type, nil, &this_type_for_error_out)
	if promised_type != nil {
		if type.id == promised_type.id || awaited_stack_contains(c, promised_type.id) {
			if error_node != nil { error(c, error_node, diag.Type_is_referenced_directly_or_indirectly_in_the_fulfillment_callback_of_its_own_then_method) }
			return nil
		}
		append(&c.awaited_type_stack, type.id)
		awaited_type := get_awaited_type_no_alias(c, promised_type, error_node, message, ..args)
		pop(&c.awaited_type_stack)
		if awaited_type == nil { return nil }
		tc.awaited_type_of_type = awaited_type
		return awaited_type
	}
	if is_thenable_type(c, type) {
		if error_node != nil {
			chain: ^Message_Chain
			if this_type_for_error_out != nil {
				chain = chain_diagnostic_messages(c, chain, diag.The_this_context_of_type_0_is_not_assignable_to_method_s_this_of_type_1, type_to_string(c, type), type_to_string(c, this_type_for_error_out))
			}
			chain = chain_diagnostic_messages(c, chain, message, ..args)
			diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node_from_message_chain(c, ast.get_source_file_of_node(error_node), error_node, chain))
		}
		return nil
	}
	tc.awaited_type_of_type = type
	return type
}

create_promise_type :: proc(c: ^Checker, promised_type: ^Type) -> ^Type {
	global_promise_type := get_global_promise_type(c, true)
	if global_promise_type != c.empty_generic_type {
		pt := get_awaited_type_no_alias(c, unwrap_awaited_type(c, promised_type))
		if pt == nil { pt = c.unknown_type }
		return create_type_reference(c, global_promise_type, {pt})
	}
	return c.unknown_type
}

create_promise_like_type :: proc(c: ^Checker, promised_type: ^Type) -> ^Type {
	global_promise_like_type := get_global_promise_like_type(c, true)
	if global_promise_like_type != c.empty_generic_type {
		pt := get_awaited_type_no_alias(c, unwrap_awaited_type(c, promised_type))
		if pt == nil { pt = c.unknown_type }
		return create_type_reference(c, global_promise_like_type, {pt})
	}
	return c.unknown_type
}

create_promise_return_type :: proc(c: ^Checker, fn: ^Node, promised_type: ^Type) -> ^Type {
	promise_type := create_promise_type(c, promised_type)
	if promise_type == c.unknown_type {
		error(c, fn, ast.is_import_call(fn) ? diag.A_dynamic_import_call_returns_a_Promise_Make_sure_you_have_a_declaration_for_Promise_or_include_ES2015_in_your_lib_option : diag.An_async_function_or_method_must_return_a_Promise_Make_sure_you_have_a_declaration_for_Promise_or_include_ES2015_in_your_lib_option)
		return c.error_type
	} else if get_global_promise_constructor_symbol(c, true) == nil {
		error(c, fn, ast.is_import_call(fn) ? diag.A_dynamic_import_call_in_ES5_requires_the_Promise_constructor_Make_sure_you_have_a_declaration_for_the_Promise_constructor_or_include_ES2015_in_your_lib_option : diag.An_async_function_or_method_in_ES5_requires_the_Promise_constructor_Make_sure_you_have_a_declaration_for_the_Promise_constructor_or_include_ES2015_in_your_lib_option)
	}
	return promise_type
}

// ---------------------------------------------------------------------------
// Iteration types

Iteration_Cache_Key :: enum u8 { Iterable, Iterator, Async_Iterable, Async_Iterator, Iterator_Result }

Iteration_Types_Resolver :: struct {
	iterable_cache_key, iterator_cache_key: Iteration_Cache_Key,
	iterator_symbol_name: string,
	get_global_iterator_type, get_global_iterable_type, get_global_iterable_iterator_type,
	get_global_iterator_object_type, get_global_generator_type: proc(c: ^Checker, report_errors: bool) -> ^Type,
	get_global_builtin_iterator_types: proc(c: ^Checker) -> []^Type,
	is_async: bool,
	must_have_a_next_method_diagnostic, must_be_a_method_diagnostic, must_have_a_value_diagnostic: Message,
}

async_iteration_types_resolver := Iteration_Types_Resolver{
	.Async_Iterable, .Async_Iterator, "asyncIterator",
	get_global_async_iterator_type, get_global_async_iterable_type, get_global_async_iterable_iterator_type,
	get_global_async_iterator_object_type, get_global_async_generator_type,
	get_global_builtin_async_iterator_types,
	true,
	diag.An_async_iterator_must_have_a_next_method,
	diag.The_0_property_of_an_async_iterator_must_be_a_method,
	diag.The_type_returned_by_the_0_method_of_an_async_iterator_must_be_a_promise_for_a_type_with_a_value_property,
}

sync_iteration_types_resolver := Iteration_Types_Resolver{
	.Iterable, .Iterator, "iterator",
	get_global_iterator_type, get_global_iterable_type, get_global_iterable_iterator_type,
	get_global_iterator_object_type, get_global_generator_type,
	get_global_builtin_iterator_types,
	false,
	diag.An_iterator_must_have_a_next_method,
	diag.The_0_property_of_an_iterator_must_be_a_method,
	diag.The_type_returned_by_the_0_method_of_an_iterator_must_have_a_value_property,
}

resolve_iteration_type :: proc(c: ^Checker, r: ^Iteration_Types_Resolver, type: ^Type, error_node: ^Node) -> ^Type {
	if !r.is_async { return type }
	return get_awaited_type(c, type, error_node, diag.Type_of_await_operand_must_either_be_a_valid_promise_or_must_not_contain_a_callable_then_member)
}

cached_iteration_types_slot :: proc(c: ^Checker, type: ^Type, key: Iteration_Cache_Key) -> ^^Iteration_Types {
	tc := type_caches(c, type)
	switch key {
	case .Iterable:        return &tc.iteration_types_of_iterable
	case .Iterator:        return &tc.iteration_types_of_iterator
	case .Async_Iterable:  return &tc.iteration_types_of_async_iterable
	case .Async_Iterator:  return &tc.iteration_types_of_async_iterator
	case .Iterator_Result: return &tc.iteration_types_of_iterator_result
	}
	return nil
}

get_cached_iteration_types :: proc(c: ^Checker, type: ^Type, key: Iteration_Cache_Key) -> ^Iteration_Types {
	if type.caches == nil { return nil }
	return cached_iteration_types_slot(c, type, key)^
}

set_cached_iteration_types :: proc(c: ^Checker, type: ^Type, key: Iteration_Cache_Key, cached: ^Iteration_Types) -> ^Iteration_Types {
	cached_iteration_types_slot(c, type, key)^ = cached
	return cached
}

iteration_type_of_kind :: proc(t: ^Iteration_Types, kind: Iteration_Type_Kind) -> ^Type {
	switch kind {
	case .Yield:  return t.yield_type
	case .Return: return t.return_type
	case .Next:   return t.next_type
	}
	return nil
}

check_right_hand_side_of_for_of :: proc(c: ^Checker, statement: ^Node) -> ^Type {
	f := statement.data.(ast.For_Like)
	use := f.await_modifier != nil ? IU_For_Await_Of : IU_For_Of
	return check_iterated_type_or_element_type(c, use, check_non_null_expression(c, f.condition), c.undefined_type, f.condition)
}

check_iterated_type_or_element_type :: proc(c: ^Checker, use: int, input_type, sent_type: ^Type, error_node: ^Node) -> ^Type {
	if is_type_any(input_type) { return input_type }
	t := get_iterated_type_or_element_type(c, use, input_type, sent_type, error_node, true)
	return t != nil ? t : c.any_type
}

get_iterated_type_or_element_type :: proc(c: ^Checker, use: int, input_type, sent_type: ^Type, error_node: ^Node, check_assignability: bool) -> ^Type {
	allow_async_iterables := use & IU_Allows_Async_Iterables_Flag != 0
	if input_type == c.never_type {
		if error_node != nil { report_type_not_iterable_error(c, error_node, input_type, allow_async_iterables) }
		return nil
	}
	uplevel_iteration := c.language_version >= .ES2015
	downlevel_iteration := !uplevel_iteration && (c.options.downlevel_iteration.? or_else false)
	no_unchecked := c.options.no_unchecked_indexed_access.? or_else false
	possible_out_of_bounds := no_unchecked && use & IU_Possibly_Out_Of_Bounds != 0
	if uplevel_iteration || downlevel_iteration || allow_async_iterables {
		iteration_types := get_iteration_types_of_iterable(c, input_type, use, uplevel_iteration ? error_node : nil)
		if check_assignability && iteration_types != nil {
			message: Maybe(Message)
			if use & IU_For_Of_Flag != 0 {
				message = diag.Cannot_iterate_value_because_the_next_method_of_its_iterator_expects_type_1_but_for_of_will_always_send_0
			} else if use & IU_Spread_Flag != 0 {
				message = diag.Cannot_iterate_value_because_the_next_method_of_its_iterator_expects_type_1_but_array_spread_will_always_send_0
			} else if use & IU_Destructuring_Flag != 0 {
				message = diag.Cannot_iterate_value_because_the_next_method_of_its_iterator_expects_type_1_but_array_destructuring_will_always_send_0
			} else if use & IU_Yield_Star_Flag != 0 {
				message = diag.Cannot_delegate_iteration_to_value_because_the_next_method_of_its_iterator_expects_type_1_but_the_containing_generator_will_always_send_0
			}
			if m, ok := message.?; ok {
				check_type_assignable_to(c, sent_type, iteration_types.next_type, error_node, m)
			}
		}
		if iteration_types != nil || uplevel_iteration {
			yt := iteration_types != nil ? iteration_types.yield_type : nil
			return possible_out_of_bounds ? include_undefined_in_index_signature(c, yt) : yt
		}
	}
	array_type := input_type
	has_string_constituent := false
	if use & IU_Allows_String_Input_Flag != 0 {
		if array_type.flags & TF_Union != 0 {
			array_types := union_types(input_type)
			filtered := make([dynamic]^Type, c.allocator)
			for t in array_types { if t.flags & TF_String_Like == 0 { append(&filtered, t) } }
			if len(filtered) != len(array_types) {
				array_type = get_union_type(c, filtered[:], .Subtype)
			}
		} else if array_type.flags & TF_String_Like != 0 {
			array_type = c.never_type
		}
		has_string_constituent = array_type != input_type
		if has_string_constituent && array_type.flags & TF_Never != 0 {
			return possible_out_of_bounds ? include_undefined_in_index_signature(c, c.string_type) : c.string_type
		}
	}
	if !is_array_like_type(c, array_type) {
		if error_node != nil {
			allows_strings := use & IU_Allows_String_Input_Flag != 0 && !has_string_constituent
			default_diagnostic: Message
			maybe_missing_await := true
			if downlevel_iteration {
				default_diagnostic = allows_strings ? diag.Type_0_is_not_an_array_type_or_a_string_type_or_does_not_have_a_Symbol_iterator_method_that_returns_an_iterator : diag.Type_0_is_not_an_array_type_or_does_not_have_a_Symbol_iterator_method_that_returns_an_iterator
			} else if get_iteration_type_of_iterable(c, use, .Yield, input_type, nil) != nil {
				default_diagnostic = diag.Type_0_can_only_be_iterated_through_when_using_the_downlevelIteration_flag_or_with_a_target_of_es2015_or_higher
				maybe_missing_await = false
			} else if input_type.symbol != nil && is_es2015_or_later_iterable(input_type.symbol.escaped_name) {
				default_diagnostic = diag.Type_0_can_only_be_iterated_through_when_using_the_downlevelIteration_flag_or_with_a_target_of_es2015_or_higher
			} else {
				default_diagnostic = allows_strings ? diag.Type_0_is_not_an_array_type_or_a_string_type : diag.Type_0_is_not_an_array_type
			}
			error_and_maybe_suggest_await(c, error_node, maybe_missing_await && get_awaited_type_of_promise(c, array_type) != nil, default_diagnostic, type_to_string(c, array_type))
		}
		if has_string_constituent {
			return possible_out_of_bounds ? include_undefined_in_index_signature(c, c.string_type) : c.string_type
		}
		return nil
	}
	array_element_type := get_index_type_of_type(c, array_type, c.number_type)
	if has_string_constituent && array_element_type != nil {
		if array_element_type.flags & TF_String_Like != 0 && !no_unchecked { return c.string_type }
		if possible_out_of_bounds {
			return get_union_type(c, {array_element_type, c.string_type, c.undefined_type}, .Subtype)
		}
		return get_union_type(c, {array_element_type, c.string_type}, .Subtype)
	}
	return use & IU_Possibly_Out_Of_Bounds != 0 ? include_undefined_in_index_signature(c, array_element_type) : array_element_type
}

is_es2015_or_later_iterable :: proc(n: string) -> bool {
	switch n {
	case "Float32Array", "Float64Array", "Int16Array", "Int32Array", "Int8Array", "NodeList", "Uint16Array", "Uint32Array", "Uint8Array", "Uint8ClampedArray":
		return true
	}
	return false
}

get_iteration_type_of_iterable :: proc(c: ^Checker, use: int, type_kind: Iteration_Type_Kind, input_type: ^Type, error_node: ^Node) -> ^Type {
	if is_type_any(input_type) { return nil }
	iteration_types := get_iteration_types_of_iterable(c, input_type, use, error_node)
	return iteration_types != nil ? iteration_type_of_kind(iteration_types, type_kind) : nil
}

create_iteration_types_cached :: proc(c: ^Checker, yield_type: ^Type = nil, return_type: ^Type = nil, next_type: ^Type = nil) -> ^Iteration_Types {
	y := yield_type != nil ? yield_type : c.never_type
	r := return_type != nil ? return_type : c.never_type
	n := next_type != nil ? next_type : c.unknown_type
	simple := TF_Any | TF_Never | TF_Unknown | TF_Void | TF_Undefined
	if y.flags & TF_Intrinsic != 0 && r.flags & simple != 0 && n.flags & simple != 0 {
		id := get_type_list_id({y, r, n})
		if it, ok := c.iteration_types_cache[id]; ok { return it }
		it := create_iteration_types(c, y, r, n)
		c.iteration_types_cache[strings.clone(id, c.allocator)] = it
		return it
	}
	return create_iteration_types(c, y, r, n)
}

combine_iteration_types :: proc(c: ^Checker, array: []^Iteration_Types) -> ^Iteration_Types {
	yield_types, return_types, next_types: [dynamic]^Type
	for iteration_types in array {
		if iteration_types == nil || iteration_types == c.no_iteration_types { continue }
		if iteration_types == c.any_iteration_types { return c.any_iteration_types }
		append(&yield_types, iteration_types.yield_type)
		append(&return_types, iteration_types.return_type)
		append(&next_types, iteration_types.next_type)
	}
	if len(yield_types) > 0 {
		return create_iteration_types_cached(c, get_union_type(c, yield_types[:]), get_union_type(c, return_types[:]), get_intersection_type(c, next_types[:]))
	}
	return c.no_iteration_types
}

get_iteration_types_of_iterable :: proc(c: ^Checker, type: ^Type, use: int, error_node: ^Node) -> ^Iteration_Types {
	if type == c.silent_never_type { return c.silent_never_iteration_types }
	if is_type_any(type) { return c.any_iteration_types }
	if type.flags & TF_Union == 0 {
		eoc: Error_Output_Container
		eoc.skip_logging = true
		eocp := error_node != nil ? &eoc : nil
		iteration_types := get_iteration_types_of_iterable_worker(c, type, use, error_node, eocp)
		if iteration_types == c.no_iteration_types {
			if error_node != nil {
				root_diag := report_type_not_iterable_error(c, error_node, type, use & IU_Allows_Async_Iterables_Flag != 0)
				if len(eoc.errors) > 0 { add_related_info(root_diag, ..eoc.errors[:]) }
			}
			return nil
		} else if len(eoc.errors) > 0 {
			for d in eoc.errors { diagnostic_collection_add(&c.diagnostics, d) }
		}
		return iteration_types
	}
	cache_key: Iteration_Cache_Key = use & IU_Allows_Async_Iterables_Flag != 0 ? .Async_Iterable : .Iterable
	cached_types := get_cached_iteration_types(c, type, cache_key)
	if cached_types != nil { return cached_types == c.no_iteration_types ? nil : cached_types }
	all_iteration_types := make([dynamic]^Iteration_Types, c.allocator)
	for constituent in union_types(type) {
		eoc: Error_Output_Container
		eocp := error_node != nil ? &eoc : nil
		iteration_types := get_iteration_types_of_iterable_worker(c, constituent, use, error_node, eocp)
		if iteration_types == c.no_iteration_types {
			if error_node != nil {
				root_diag := report_type_not_iterable_error(c, error_node, type, use & IU_Allows_Async_Iterables_Flag != 0)
				if len(eoc.errors) > 0 { add_related_info(root_diag, ..eoc.errors[:]) }
			}
			set_cached_iteration_types(c, type, cache_key, c.no_iteration_types)
			return nil
		} else if len(eoc.errors) > 0 {
			for d in eoc.errors { diagnostic_collection_add(&c.diagnostics, d) }
		}
		append(&all_iteration_types, iteration_types)
	}
	iteration_types := len(all_iteration_types) > 0 ? combine_iteration_types(c, all_iteration_types[:]) : c.no_iteration_types
	set_cached_iteration_types(c, type, cache_key, iteration_types)
	return iteration_types == c.no_iteration_types ? nil : iteration_types
}

get_async_from_sync_iteration_types :: proc(c: ^Checker, iteration_types: ^Iteration_Types, error_node: ^Node) -> ^Iteration_Types {
	if iteration_types == c.no_iteration_types { return c.no_iteration_types }
	if iteration_types == c.any_iteration_types { return c.any_iteration_types }
	if error_node != nil { get_global_awaited_symbol(c, true) }
	y := get_awaited_type(c, iteration_types.yield_type, error_node)
	r := get_awaited_type(c, iteration_types.return_type, error_node)
	return create_iteration_types_cached(c, y != nil ? y : c.any_type, r != nil ? r : c.any_type, iteration_types.next_type)
}

get_iteration_types_of_iterable_worker :: proc(c: ^Checker, type: ^Type, use: int, error_node: ^Node, eoc: ^Error_Output_Container) -> ^Iteration_Types {
	if is_type_any(type) { return c.any_iteration_types }
	no_cache := false
	if use & IU_Allows_Async_Iterables_Flag != 0 {
		iteration_types := get_cached_iteration_types(c, type, async_iteration_types_resolver.iterable_cache_key)
		if iteration_types == nil { iteration_types = get_iteration_types_of_iterable_fast(c, type, &async_iteration_types_resolver) }
		if iteration_types != nil {
			if iteration_types == c.no_iteration_types && error_node != nil {
				no_cache = true
			} else {
				return use & IU_For_Of_Flag != 0 ? get_async_from_sync_iteration_types(c, iteration_types, error_node) : iteration_types
			}
		}
	}
	if use & IU_Allows_Sync_Iterables_Flag != 0 {
		iteration_types := get_cached_iteration_types(c, type, sync_iteration_types_resolver.iterable_cache_key)
		if iteration_types == nil { iteration_types = get_iteration_types_of_iterable_fast(c, type, &sync_iteration_types_resolver) }
		if iteration_types != nil {
			if iteration_types == c.no_iteration_types && error_node != nil {
				no_cache = true
			} else if use & IU_Allows_Async_Iterables_Flag != 0 {
				if iteration_types != c.no_iteration_types {
					iteration_types = get_async_from_sync_iteration_types(c, iteration_types, error_node)
					return no_cache ? iteration_types : set_cached_iteration_types(c, type, .Async_Iterable, iteration_types)
				}
			} else {
				return iteration_types
			}
		}
	}
	if use & IU_Allows_Async_Iterables_Flag != 0 {
		iteration_types := get_iteration_types_of_iterable_slow(c, type, &async_iteration_types_resolver, error_node, eoc, no_cache)
		if iteration_types != c.no_iteration_types { return iteration_types }
	}
	if use & IU_Allows_Sync_Iterables_Flag != 0 {
		iteration_types := get_iteration_types_of_iterable_slow(c, type, &sync_iteration_types_resolver, error_node, eoc, no_cache)
		if iteration_types != c.no_iteration_types {
			if use & IU_Allows_Async_Iterables_Flag != 0 {
				iteration_types = get_async_from_sync_iteration_types(c, iteration_types, error_node)
				return no_cache ? iteration_types : set_cached_iteration_types(c, type, .Async_Iterable, iteration_types)
			}
			return iteration_types
		}
	}
	return c.no_iteration_types
}

get_iteration_types_of_iterable_fast :: proc(c: ^Checker, type: ^Type, r: ^Iteration_Types_Resolver) -> ^Iteration_Types {
	if is_reference_to_type(type, r.get_global_iterable_type(c, false)) ||
	   is_reference_to_type(type, r.get_global_iterator_object_type(c, false)) ||
	   is_reference_to_type(type, r.get_global_iterable_iterator_type(c, false)) ||
	   is_reference_to_type(type, r.get_global_generator_type(c, false)) {
		args := get_type_arguments(c, type)
		yt := resolve_iteration_type(c, r, args[0], nil)
		rt := resolve_iteration_type(c, r, args[1], nil)
		return set_cached_iteration_types(c, type, r.iterable_cache_key, create_iteration_types_cached(c, yt != nil ? yt : args[0], rt != nil ? rt : args[1], args[2]))
	}
	if is_reference_to_some_type(type, r.get_global_builtin_iterator_types(c)) {
		args := get_type_arguments(c, type)
		return_type := get_builtin_iterator_return_type(c)
		yt := resolve_iteration_type(c, r, args[0], nil)
		rt := resolve_iteration_type(c, r, return_type, nil)
		return set_cached_iteration_types(c, type, r.iterable_cache_key, create_iteration_types_cached(c, yt != nil ? yt : args[0], rt != nil ? rt : return_type, c.unknown_type))
	}
	return nil
}

get_property_name_for_known_symbol_name :: proc(c: ^Checker, symbol_name: string) -> string {
	ctor_type := get_global_es_symbol_constructor_symbol(c, false)
	unique_type := ctor_type != nil ? get_type_of_property_of_type(c, get_type_of_symbol(c, ctor_type), ast.escape_leading_underscores(symbol_name)) : nil
	if unique_type != nil && is_type_usable_as_property_name(unique_type) { return get_property_name_from_type(unique_type) }
	return concat("__@", symbol_name)
}

get_iteration_types_of_iterable_slow :: proc(c: ^Checker, type: ^Type, r: ^Iteration_Types_Resolver, error_node: ^Node, eoc: ^Error_Output_Container, no_cache: bool) -> ^Iteration_Types {
	method := get_property_of_type(c, type, get_property_name_for_known_symbol_name(c, r.iterator_symbol_name))
	method_type := method != nil && .Optional not_in method.flags ? get_type_of_symbol(c, method) : nil
	if method_type != nil && is_type_any(method_type) {
		return no_cache ? c.any_iteration_types : set_cached_iteration_types(c, type, r.iterable_cache_key, c.any_iteration_types)
	}
	all_signatures := method_type != nil ? get_signatures_of_type(c, method_type, .Call) : nil
	valid := make([dynamic]^Type, c.allocator)
	for sig in all_signatures {
		if get_min_argument_count(c, sig) == 0 { append(&valid, get_return_type_of_signature(c, sig)) }
	}
	if len(valid) == 0 {
		if error_node != nil && len(all_signatures) > 0 {
			check_type_assignable_to(c, type, r.get_global_iterable_type(c, true), error_node, nil, nil, eoc)
		}
		return no_cache ? c.no_iteration_types : set_cached_iteration_types(c, type, r.iterable_cache_key, c.no_iteration_types)
	}
	iterator_type := get_intersection_type(c, valid[:])
	iteration_types := get_iteration_types_of_iterator_worker(c, iterator_type, r, error_node, eoc, no_cache)
	if iteration_types == nil { iteration_types = c.no_iteration_types }
	return no_cache ? iteration_types : set_cached_iteration_types(c, type, r.iterable_cache_key, iteration_types)
}

report_type_not_iterable_error :: proc(c: ^Checker, error_node: ^Node, type: ^Type, allow_async_iterables: bool) -> ^Diagnostic {
	message := allow_async_iterables ? diag.Type_0_must_have_a_Symbol_asyncIterator_method_that_returns_an_async_iterator : diag.Type_0_must_have_a_Symbol_iterator_method_that_returns_an_iterator
	suggest_await := get_awaited_type_of_promise(c, type) != nil
	if !suggest_await && !allow_async_iterables && error_node.parent.kind == .For_Of_Statement && error_node.parent.data.(ast.For_Like).condition == error_node {
		ait := get_global_async_iterable_type(c, false)
		suggest_await = ait != c.empty_generic_type && is_type_assignable_to(c, type, create_type_from_generic_global_type(c, ait, {c.any_type, c.any_type, c.any_type}))
	}
	return error_and_maybe_suggest_await(c, error_node, suggest_await, message, type_to_string(c, type))
}

get_iteration_types_of_iterator :: proc(c: ^Checker, type: ^Type, r: ^Iteration_Types_Resolver, error_node: ^Node, eoc: ^Error_Output_Container) -> ^Iteration_Types {
	return get_iteration_types_of_iterator_worker(c, type, r, error_node, eoc, false)
}

get_iteration_types_of_iterator_worker :: proc(c: ^Checker, type: ^Type, r: ^Iteration_Types_Resolver, error_node: ^Node, eoc: ^Error_Output_Container, no_cache_in: bool) -> ^Iteration_Types {
	if is_type_any(type) { return c.any_iteration_types }
	no_cache := no_cache_in
	iteration_types := get_cached_iteration_types(c, type, r.iterator_cache_key)
	if iteration_types == nil { iteration_types = get_iteration_types_of_iterator_fast(c, type, r) }
	if iteration_types == c.no_iteration_types && error_node != nil {
		iteration_types = nil
		no_cache = true
	}
	if iteration_types == nil { iteration_types = get_iteration_types_of_iterator_slow(c, type, r, error_node, eoc, no_cache) }
	return iteration_types == c.no_iteration_types ? nil : iteration_types
}

get_iteration_types_of_iterator_fast :: proc(c: ^Checker, type: ^Type, r: ^Iteration_Types_Resolver) -> ^Iteration_Types {
	if is_reference_to_type(type, r.get_global_iterable_iterator_type(c, false)) ||
	   is_reference_to_type(type, r.get_global_iterator_type(c, false)) ||
	   is_reference_to_type(type, r.get_global_iterator_object_type(c, false)) ||
	   is_reference_to_type(type, r.get_global_generator_type(c, false)) {
		args := get_type_arguments(c, type)
		return set_cached_iteration_types(c, type, r.iterator_cache_key, create_iteration_types_cached(c, args[0], args[1], args[2]))
	}
	if is_reference_to_some_type(type, r.get_global_builtin_iterator_types(c)) {
		args := get_type_arguments(c, type)
		return set_cached_iteration_types(c, type, r.iterator_cache_key, create_iteration_types_cached(c, args[0], get_builtin_iterator_return_type(c), c.unknown_type))
	}
	return nil
}

is_iterator_result :: proc(c: ^Checker, type: ^Type, kind: Iteration_Type_Kind) -> bool {
	done_type := get_type_of_property_of_type(c, type, "done")
	if done_type == nil { done_type = c.false_type }
	return is_type_assignable_to(c, kind == .Yield ? c.false_type : c.true_type, done_type)
}

get_iteration_types_of_iterator_result :: proc(c: ^Checker, type: ^Type) -> ^Iteration_Types {
	if is_type_any(type) { return c.any_iteration_types }
	cached := get_cached_iteration_types(c, type, .Iterator_Result)
	if cached != nil { return cached }
	if is_reference_to_type(type, get_global_iterator_yield_result_type(c, false)) {
		return set_cached_iteration_types(c, type, .Iterator_Result, create_iteration_types_cached(c, get_type_arguments(c, type)[0], nil, nil))
	}
	if is_reference_to_type(type, get_global_iterator_return_result_type(c, false)) {
		return set_cached_iteration_types(c, type, .Iterator_Result, create_iteration_types_cached(c, nil, get_type_arguments(c, type)[0], nil))
	}
	yield_iterator_result := filter_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_iterator_result(c, t, .Yield) })
	yield_type := yield_iterator_result != c.never_type ? get_type_of_property_of_type(c, yield_iterator_result, "value") : nil
	return_iterator_result := filter_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_iterator_result(c, t, .Return) })
	return_type := return_iterator_result != c.never_type ? get_type_of_property_of_type(c, return_iterator_result, "value") : nil
	if yield_type == nil && return_type == nil {
		return set_cached_iteration_types(c, type, .Iterator_Result, c.no_iteration_types)
	}
	return set_cached_iteration_types(c, type, .Iterator_Result, create_iteration_types_cached(c, yield_type, return_type != nil ? return_type : c.void_type, nil))
}

get_iteration_types_of_method :: proc(c: ^Checker, type: ^Type, r: ^Iteration_Types_Resolver, method_name: string, error_node: ^Node, eoc: ^Error_Output_Container) -> ^Iteration_Types {
	method := get_property_of_type(c, type, method_name)
	if method == nil && method_name != "next" { return nil }
	method_type: ^Type
	if method != nil && !(method_name == "next" && .Optional in method.flags) {
		method_type = method_name == "next" ? get_type_of_symbol(c, method) : get_type_with_facts(c, get_type_of_symbol(c, method), TFA_NE_Undefined_Or_Null)
	}
	if method_type != nil && is_type_any(method_type) { return c.any_iteration_types }
	method_signatures := method_type != nil ? get_signatures_of_type(c, method_type, .Call) : nil
	if len(method_signatures) == 0 {
		if error_node != nil {
			message := method_name == "next" ? r.must_have_a_next_method_diagnostic : r.must_be_a_method_diagnostic
			if eoc != nil {
				append(&eoc.errors, create_diagnostic_for_node(c, error_node, message, method_name))
			} else {
				error(c, error_node, message, method_name)
			}
		}
		return method_name == "next" ? c.no_iteration_types : nil
	}
	if method_type.symbol != nil && len(method_signatures) == 1 {
		global_generator_type := r.get_global_generator_type(c, false)
		global_iterator_type := r.get_global_iterator_type(c, false)
		is_generator_method := global_generator_type.symbol != nil && global_generator_type.symbol.members != nil && ast.symbol_table_get(global_generator_type.symbol.members, method_name) == method_type.symbol
		is_iterator_method := !is_generator_method && global_iterator_type.symbol != nil && global_iterator_type.symbol.members != nil && ast.symbol_table_get(global_iterator_type.symbol.members, method_name) == method_type.symbol
		if is_generator_method || is_iterator_method {
			global_type := is_generator_method ? global_generator_type : global_iterator_type
			mapper := object_mapper(method_type)
			tps := iface(global_type).type_parameters
			return create_iteration_types_cached(c, get_mapped_type(c, tps[0], mapper), get_mapped_type(c, tps[1], mapper), method_name == "next" ? get_mapped_type(c, tps[2], mapper) : nil)
		}
	}
	method_parameter_types, method_return_types, return_types: [dynamic]^Type
	for signature in method_signatures {
		if method_name != "throw" && len(signature.parameters) > 0 {
			append(&method_parameter_types, get_type_at_position(c, signature, 0))
		}
		append(&method_return_types, get_return_type_of_signature(c, signature))
	}
	next_type: ^Type
	if method_name != "throw" {
		method_parameter_type := len(method_parameter_types) > 0 ? get_union_type(c, method_parameter_types[:]) : c.unknown_type
		if method_name == "next" {
			next_type = method_parameter_type
		} else if method_name == "return" {
			resolved := resolve_iteration_type(c, r, method_parameter_type, error_node)
			append(&return_types, resolved != nil ? resolved : c.any_type)
		}
	}
	yield_type: ^Type
	method_return_type := len(method_return_types) > 0 ? get_intersection_type(c, method_return_types[:]) : c.never_type
	resolved_method_return_type := resolve_iteration_type(c, r, method_return_type, error_node)
	if resolved_method_return_type == nil { resolved_method_return_type = c.any_type }
	iteration_types := get_iteration_types_of_iterator_result(c, resolved_method_return_type)
	if iteration_types == c.no_iteration_types {
		if error_node != nil {
			if eoc != nil {
				append(&eoc.errors, create_diagnostic_for_node(c, error_node, r.must_have_a_value_diagnostic, method_name))
			} else {
				error(c, error_node, r.must_have_a_value_diagnostic, method_name)
			}
		}
		yield_type = c.any_type
		append(&return_types, c.any_type)
	} else {
		yield_type = iteration_types.yield_type
		append(&return_types, iteration_types.return_type)
	}
	return create_iteration_types_cached(c, yield_type, get_union_type(c, return_types[:]), next_type)
}

get_iteration_types_of_iterator_slow :: proc(c: ^Checker, type: ^Type, r: ^Iteration_Types_Resolver, error_node: ^Node, eoc: ^Error_Output_Container, no_cache: bool) -> ^Iteration_Types {
	iteration_types := combine_iteration_types(c, {
		get_iteration_types_of_method(c, type, r, "next", error_node, eoc),
		get_iteration_types_of_method(c, type, r, "return", error_node, eoc),
		get_iteration_types_of_method(c, type, r, "throw", error_node, eoc),
	})
	return no_cache ? iteration_types : set_cached_iteration_types(c, type, r.iterator_cache_key, iteration_types)
}

get_iteration_type_of_generator_function_return_type :: proc(c: ^Checker, kind: Iteration_Type_Kind, return_type: ^Type, is_async_generator: bool) -> ^Type {
	if is_type_any(return_type) { return nil }
	iteration_types := get_iteration_types_of_generator_function_return_type(c, return_type, is_async_generator)
	return iteration_types != nil ? iteration_type_of_kind(iteration_types, kind) : nil
}

get_iteration_types_of_generator_function_return_type :: proc(c: ^Checker, type: ^Type, is_async_generator: bool) -> ^Iteration_Types {
	if is_type_any(type) { return c.any_iteration_types }
	use := is_async_generator ? IU_Async_Generator_Return_Type : IU_Generator_Return_Type
	r := is_async_generator ? &async_iteration_types_resolver : &sync_iteration_types_resolver
	if it := get_iteration_types_of_iterable(c, type, use, nil); it != nil { return it }
	return get_iteration_types_of_iterator(c, type, r, nil, nil)
}

create_generator_type :: proc(c: ^Checker, yield_type_in, return_type_in, next_type: ^Type, is_async_generator: bool) -> ^Type {
	r := is_async_generator ? &async_iteration_types_resolver : &sync_iteration_types_resolver
	global_generator_type := r.get_global_generator_type(c, false)
	yield_type := resolve_iteration_type(c, r, yield_type_in, nil)
	if yield_type == nil { yield_type = c.unknown_type }
	return_type := resolve_iteration_type(c, r, return_type_in, nil)
	if return_type == nil { return_type = c.unknown_type }
	if global_generator_type == c.empty_generic_type {
		global_iterable_iterator_type := r.get_global_iterable_iterator_type(c, false)
		if global_iterable_iterator_type != c.empty_generic_type {
			return create_type_from_generic_global_type(c, global_iterable_iterator_type, {yield_type, return_type, next_type})
		}
		r.get_global_iterable_iterator_type(c, true)
		return c.empty_object_type
	}
	return create_type_from_generic_global_type(c, global_generator_type, {yield_type, return_type, next_type})
}

unwrap_return_type :: proc(c: ^Checker, return_type: ^Type, function_flags: int) -> ^Type {
	is_generator := function_flags & FF_Generator != 0
	is_async := function_flags & FF_Async != 0
	if is_generator {
		return_iteration_type := get_iteration_type_of_generator_function_return_type(c, .Return, return_type, is_async)
		if return_iteration_type == nil { return c.error_type }
		return is_async ? get_awaited_type_no_alias(c, unwrap_awaited_type(c, return_iteration_type)) : return_iteration_type
	}
	if is_async {
		t := get_awaited_type_no_alias(c, return_type)
		return t != nil ? t : c.error_type
	}
	return return_type
}

is_unwrapped_return_type_undefined_void_or_any :: proc(c: ^Checker, fn: ^Node, return_type: ^Type) -> bool {
	type := unwrap_return_type(c, return_type, get_function_flags(fn))
	return type != nil && (maybe_type_of_kind(c, type, TF_Void) || type.flags & (TF_Any | TF_Undefined) != 0)
}
