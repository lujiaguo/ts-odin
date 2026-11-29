package checker

// Type, signature and index info construction and the checker's intrinsic
// types (checker.ts createType .. getResolvedTypeWithoutAbstractConstructSignatures,
// and the intrinsic type variables of createTypeChecker).

import "core:mem"
import "../ast"
import diag "../diagnostics"

create_type :: proc(c: ^Checker, flags: Type_Flags) -> ^Type {
	t := new(Type, c.allocator)
	t.flags = flags
	c.type_count += 1
	t.id = Type_Id(c.type_count)
	return t
}

create_type_with_symbol :: proc(c: ^Checker, flags: Type_Flags, symbol: ^Symbol) -> ^Type {
	t := create_type(c, flags)
	t.symbol = symbol
	return t
}

// create_origin_type: a type without an id, used as the `origin` of unions.
create_origin_type :: proc(c: ^Checker, flags: Type_Flags) -> ^Type {
	t := new(Type, c.allocator)
	t.flags = flags
	return t
}

create_intrinsic_type :: proc(c: ^Checker, kind: Type_Flags, intrinsic_name: string, object_flags: Object_Flags = 0, debug_intrinsic_name := "") -> ^Type {
	key := concat(intrinsic_name, ",", debug_intrinsic_name)
	if key in c.seen_intrinsic_names {
		panic("Duplicate intrinsic type name")
	}
	c.seen_intrinsic_names[key] = {}
	t := create_type(c, kind)
	t.data = Intrinsic_Data{intrinsic_name, debug_intrinsic_name}
	t.object_flags = object_flags | OF_Could_Contain_Type_Variables_Computed | OF_Is_Generic_Type_Computed | OF_Is_Unknown_Like_Union_Computed | OF_Is_Never_Intersection_Computed
	return t
}

intrinsic_name :: proc(t: ^Type) -> string {
	if d, ok := t.data.(Intrinsic_Data); ok { return d.intrinsic_name }
	return ""
}

create_object_type :: proc(c: ^Checker, object_flags: Object_Flags, symbol: ^Symbol = nil) -> ^Type {
	t := create_type_with_symbol(c, TF_Object, symbol)
	t.object_flags = object_flags
	// Anonymous by default; class/interface/reference creation replaces data
	t.data = Anonymous_Data{}
	return t
}

create_type_parameter :: proc(c: ^Checker, symbol: ^Symbol = nil) -> ^Type {
	t := create_type_with_symbol(c, TF_Type_Parameter, symbol)
	t.data = Type_Parameter_Data{}
	return t
}

type_param :: #force_inline proc(t: ^Type) -> ^Type_Parameter_Data {
	if d, ok := &t.data.(Type_Parameter_Data); ok { return d }
	// a mapper may substitute a non-type-parameter (e.g. the wildcard type)
	// where TS reads TypeParameter fields that are then undefined
	return new(Type_Parameter_Data, context.temp_allocator)
}

// is_reserved_member_name: starts with two underscores but the third
// character is not `_`, `@` or `#`.
is_reserved_member_name :: proc(name: string) -> bool {
	return len(name) >= 2 && name[0] == '_' && name[1] == '_' && (len(name) < 3 || name[2] != '_' && name[2] != '@' && name[2] != '#')
}

get_named_members :: proc(c: ^Checker, members: ^Symbol_Table) -> []^Symbol {
	result: [dynamic]^Symbol
	for id, i in members.names {
		symbol := members.symbols[i]
		if is_named_member(c, symbol, id) {
			if result == nil { result = make([dynamic]^Symbol, c.allocator) }
			append(&result, symbol)
		}
	}
	return result[:]
}

is_named_member :: proc(c: ^Checker, member: ^Symbol, escaped_name: string) -> bool {
	return !is_reserved_member_name(escaped_name) && symbol_is_value(c, member)
}

get_named_or_index_signature_members :: proc(c: ^Checker, members: ^Symbol_Table) -> []^Symbol {
	result := get_named_members(c, members)
	index := get_index_symbol_from_symbol_table(members)
	if index == nil { return result }
	out := make([]^Symbol, len(result) + 1, c.allocator)
	copy(out, result)
	out[len(result)] = index
	return out
}

set_structured_type_members :: proc(c: ^Checker, type: ^Type, members: ^Symbol_Table, call_signatures, construct_signatures: []^Signature, index_infos: []^Index_Info) -> ^Type {
	r := type.resolved
	if r == nil {
		r = new(Resolved_Members, c.allocator)
	}
	r.members = members
	r.properties = nil
	r.call_signatures = call_signatures
	r.construct_signatures = construct_signatures
	r.index_infos = index_infos
	type.resolved = r
	if members != c.empty_symbols {
		r.properties = get_named_members(c, members)
	}
	return type
}

create_anonymous_type :: proc(c: ^Checker, symbol: ^Symbol, members: ^Symbol_Table, call_signatures, construct_signatures: []^Signature, index_infos: []^Index_Info) -> ^Type {
	return set_structured_type_members(c, create_object_type(c, OF_Anonymous, symbol), members, call_signatures, construct_signatures, index_infos)
}

get_resolved_type_without_abstract_construct_signatures :: proc(c: ^Checker, type: ^Type) -> ^Type {
	r := type.resolved
	if len(r.construct_signatures) == 0 { return type }
	if r.object_type_without_abstract_construct_signatures != nil { return r.object_type_without_abstract_construct_signatures }
	construct_signatures := make([dynamic]^Signature, c.allocator)
	for s in r.construct_signatures {
		if s.flags & SIGF_Abstract == 0 { append(&construct_signatures, s) }
	}
	if len(construct_signatures) == len(r.construct_signatures) { return type }
	type_copy := create_anonymous_type(c, type.symbol, r.members, r.call_signatures, construct_signatures[:], r.index_infos)
	r.object_type_without_abstract_construct_signatures = type_copy
	type_copy.resolved.object_type_without_abstract_construct_signatures = type_copy
	return type_copy
}

create_signature :: proc(c: ^Checker, declaration: ^Node, type_parameters: []^Type, this_parameter: ^Symbol, parameters: []^Symbol,
	resolved_return_type: ^Type, resolved_type_predicate: ^Type_Predicate, min_argument_count: int, flags: Signature_Flags) -> ^Signature {
	sig := new(Signature, c.allocator)
	sig.flags = flags
	sig.declaration = declaration
	// callers often pass compound literals; keep our own copies
	sig.type_parameters = len(type_parameters) > 0 ? clone_slice(type_parameters, c.allocator) : nil
	sig.parameters = len(parameters) > 0 ? clone_slice(parameters, c.allocator) : nil
	sig.this_parameter = this_parameter
	sig.resolved_return_type = resolved_return_type
	sig.resolved_type_predicate = resolved_type_predicate
	sig.min_argument_count = min_argument_count
	sig.resolved_min_argument_count = -1
	return sig
}

clone_signature :: proc(c: ^Checker, sig: ^Signature) -> ^Signature {
	result := create_signature(c, sig.declaration, sig.type_parameters, sig.this_parameter, sig.parameters, nil, nil, sig.min_argument_count, sig.flags & SIGF_Propagating_Flags)
	result.target = sig.target
	result.mapper = sig.mapper
	result.composite_signatures = sig.composite_signatures
	result.composite_kind = sig.composite_kind
	return result
}

create_union_signature :: proc(c: ^Checker, signature: ^Signature, union_signatures: []^Signature) -> ^Signature {
	result := clone_signature(c, signature)
	result.composite_signatures = union_signatures
	result.composite_kind = TF_Union
	result.target = nil
	result.mapper = nil
	return result
}

get_optional_call_signature :: proc(c: ^Checker, signature: ^Signature, call_chain_flags: Signature_Flags) -> ^Signature {
	if signature.flags & SIGF_Call_Chain_Flags == call_chain_flags {
		return signature
	}
	if call_chain_flags == SIGF_Is_Inner_Call_Chain {
		if signature.optional_call_signature_cache_inner == nil {
			signature.optional_call_signature_cache_inner = create_optional_call_signature(c, signature, call_chain_flags)
		}
		return signature.optional_call_signature_cache_inner
	}
	if signature.optional_call_signature_cache_outer == nil {
		signature.optional_call_signature_cache_outer = create_optional_call_signature(c, signature, call_chain_flags)
	}
	return signature.optional_call_signature_cache_outer
}

create_optional_call_signature :: proc(c: ^Checker, signature: ^Signature, call_chain_flags: Signature_Flags) -> ^Signature {
	result := clone_signature(c, signature)
	result.flags |= call_chain_flags
	return result
}

create_index_info :: proc(c: ^Checker, key_type, type: ^Type, is_readonly: bool, declaration: ^Node = nil, components: []^Node = nil) -> ^Index_Info {
	info := new(Index_Info, c.allocator)
	info^ = {key_type, type, is_readonly, declaration, components}
	return info
}

create_type_predicate :: proc(c: ^Checker, kind: Type_Predicate_Kind, parameter_name: string, parameter_index: int, type: ^Type) -> ^Type_Predicate {
	p := new(Type_Predicate, c.allocator)
	p^ = {kind, parameter_name, parameter_index, type}
	return p
}

create_iteration_types :: proc(c: ^Checker, yield_type: ^Type = nil, return_type: ^Type = nil, next_type: ^Type = nil) -> ^Iteration_Types {
	t := new(Iteration_Types, c.allocator)
	t.yield_type = yield_type != nil ? yield_type : c.never_type
	t.return_type = return_type != nil ? return_type : c.never_type
	t.next_type = next_type != nil ? next_type : c.unknown_type
	return t
}

create_typeof_type :: proc(c: ^Checker) -> ^Type {
	names := [?]string{"string", "number", "bigint", "boolean", "symbol", "undefined", "object", "function"}
	types := make([]^Type, len(names), c.allocator)
	for n, i in names { types[i] = get_string_literal_type(c, n) }
	return get_union_type(c, types)
}

make_function_type_mapper :: proc(c: ^Checker, func: proc(c: ^Checker, data: rawptr, t: ^Type) -> ^Type, data: rawptr = nil) -> ^Type_Mapper {
	m := new(Type_Mapper, c.allocator)
	m.kind = .Function
	m.func = func
	m.func_data = data
	return m
}

// init_intrinsic_types creates the intrinsic and marker types, in the order
// TypeScript declares them so type ids match.
init_intrinsic_types :: proc(c: ^Checker) {
	c.seen_intrinsic_names = make(map[string]struct{}, c.allocator)
	c.any_type = create_intrinsic_type(c, TF_Any, "any")
	c.auto_type = create_intrinsic_type(c, TF_Any, "any", OF_Non_Inferrable_Type, "auto")
	c.wildcard_type = create_intrinsic_type(c, TF_Any, "any", 0, "wildcard")
	c.blocked_string_type = create_intrinsic_type(c, TF_Any, "any", 0, "blocked string")
	c.error_type = create_intrinsic_type(c, TF_Any, "error")
	c.unresolved_type = create_intrinsic_type(c, TF_Any, "unresolved")
	c.non_inferrable_any_type = create_intrinsic_type(c, TF_Any, "any", OF_Contains_Widening_Type, "non-inferrable")
	c.intrinsic_marker_type = create_intrinsic_type(c, TF_Any, "intrinsic")
	c.unknown_type = create_intrinsic_type(c, TF_Unknown, "unknown")
	c.undefined_type = create_intrinsic_type(c, TF_Undefined, "undefined")
	c.undefined_widening_type = c.strict_null_checks ? c.undefined_type : create_intrinsic_type(c, TF_Undefined, "undefined", OF_Contains_Widening_Type, "widening")
	c.missing_type = create_intrinsic_type(c, TF_Undefined, "undefined", 0, "missing")
	c.undefined_or_missing_type = c.exact_optional_property_types ? c.missing_type : c.undefined_type
	c.optional_type = create_intrinsic_type(c, TF_Undefined, "undefined", 0, "optional")
	c.null_type = create_intrinsic_type(c, TF_Null, "null")
	c.null_widening_type = c.strict_null_checks ? c.null_type : create_intrinsic_type(c, TF_Null, "null", OF_Contains_Widening_Type, "widening")
	c.string_type = create_intrinsic_type(c, TF_String, "string")
	c.number_type = create_intrinsic_type(c, TF_Number, "number")
	c.bigint_type = create_intrinsic_type(c, TF_BigInt, "bigint")
	c.false_type = create_intrinsic_type(c, TF_Boolean_Literal, "false", 0, "fresh")
	c.regular_false_type = create_intrinsic_type(c, TF_Boolean_Literal, "false")
	c.true_type = create_intrinsic_type(c, TF_Boolean_Literal, "true", 0, "fresh")
	c.regular_true_type = create_intrinsic_type(c, TF_Boolean_Literal, "true")
	c.true_type.regular_type = c.regular_true_type
	c.true_type.fresh_type = c.true_type
	c.regular_true_type.regular_type = c.regular_true_type
	c.regular_true_type.fresh_type = c.true_type
	c.false_type.regular_type = c.regular_false_type
	c.false_type.fresh_type = c.false_type
	c.regular_false_type.regular_type = c.regular_false_type
	c.regular_false_type.fresh_type = c.false_type
	c.boolean_type = get_union_type(c, {c.regular_false_type, c.regular_true_type})
	c.es_symbol_type = create_intrinsic_type(c, TF_ES_Symbol, "symbol")
	c.void_type = create_intrinsic_type(c, TF_Void, "void")
	c.never_type = create_intrinsic_type(c, TF_Never, "never")
	c.silent_never_type = create_intrinsic_type(c, TF_Never, "never", OF_Non_Inferrable_Type, "silent")
	c.implicit_never_type = create_intrinsic_type(c, TF_Never, "never", 0, "implicit")
	c.unreachable_never_type = create_intrinsic_type(c, TF_Never, "never", 0, "unreachable")
	c.non_primitive_type = create_intrinsic_type(c, TF_Non_Primitive, "object")
	c.string_or_number_type = get_union_type(c, {c.string_type, c.number_type})
	c.string_number_symbol_type = get_union_type(c, {c.string_type, c.number_type, c.es_symbol_type})
	c.number_or_big_int_type = get_union_type(c, {c.number_type, c.bigint_type})
	c.template_constraint_type = get_union_type(c, {c.string_type, c.number_type, c.boolean_type, c.bigint_type, c.null_type, c.undefined_type})
	c.numeric_string_type = get_template_literal_type(c, {"", ""}, {c.number_type})

	c.restrictive_mapper = make_function_type_mapper(c, proc(c: ^Checker, _: rawptr, t: ^Type) -> ^Type {
		return t.flags & TF_Type_Parameter != 0 ? get_restrictive_type_parameter(c, t) : t
	})
	c.permissive_mapper = make_function_type_mapper(c, proc(c: ^Checker, _: rawptr, t: ^Type) -> ^Type {
		return t.flags & TF_Type_Parameter != 0 ? c.wildcard_type : t
	})
	c.unique_literal_type = create_intrinsic_type(c, TF_Never, "never", 0, "unique literal")
	c.unique_literal_mapper = make_function_type_mapper(c, proc(c: ^Checker, _: rawptr, t: ^Type) -> ^Type {
		return t.flags & TF_Type_Parameter != 0 ? c.unique_literal_type : t
	})
	c.report_unreliable_mapper = make_function_type_mapper(c, proc(c: ^Checker, _: rawptr, t: ^Type) -> ^Type {
		if c.outofband_variance_marker_handler != nil && (t == c.marker_super_type || t == c.marker_sub_type || t == c.marker_other_type) {
			c.outofband_variance_marker_handler(c, true)
		}
		return t
	})
	c.report_unmeasurable_mapper = make_function_type_mapper(c, proc(c: ^Checker, _: rawptr, t: ^Type) -> ^Type {
		if c.outofband_variance_marker_handler != nil && (t == c.marker_super_type || t == c.marker_sub_type || t == c.marker_other_type) {
			c.outofband_variance_marker_handler(c, false)
		}
		return t
	})

	c.empty_object_type = create_anonymous_type(c, nil, c.empty_symbols, nil, nil, nil)
	c.empty_jsx_object_type = create_anonymous_type(c, nil, c.empty_symbols, nil, nil, nil)
	c.empty_jsx_object_type.object_flags |= OF_Jsx_Attributes
	c.empty_fresh_jsx_object_type = create_anonymous_type(c, nil, c.empty_symbols, nil, nil, nil)
	c.empty_fresh_jsx_object_type.object_flags |= OF_Jsx_Attributes | OF_Fresh_Literal | OF_Object_Literal | OF_Contains_Object_Or_Array_Literal

	c.empty_type_literal_symbol = create_symbol(c, {.Type_Literal}, ast.NAME_TYPE)
	c.empty_type_literal_symbol.members = ast.symbol_table_make(c.allocator)
	c.empty_type_literal_type = create_anonymous_type(c, c.empty_type_literal_symbol, c.empty_symbols, nil, nil, nil)

	c.unknown_empty_object_type = create_anonymous_type(c, nil, c.empty_symbols, nil, nil, nil)
	c.unknown_union_type = c.strict_null_checks ? get_union_type(c, {c.undefined_type, c.null_type, c.unknown_empty_object_type}) : c.unknown_type

	c.empty_generic_type = create_anonymous_type(c, nil, c.empty_symbols, nil, nil, nil)

	c.any_function_type = create_anonymous_type(c, nil, c.empty_symbols, nil, nil, nil)
	c.any_function_type.object_flags |= OF_Non_Inferrable_Type

	c.no_constraint_type = create_anonymous_type(c, nil, c.empty_symbols, nil, nil, nil)
	c.circular_constraint_type = create_anonymous_type(c, nil, c.empty_symbols, nil, nil, nil)
	c.resolving_default_type = create_anonymous_type(c, nil, c.empty_symbols, nil, nil, nil)

	c.marker_super_type = create_type_parameter(c)
	c.marker_sub_type = create_type_parameter(c)
	type_param(c.marker_sub_type).constraint = c.marker_super_type
	c.marker_other_type = create_type_parameter(c)

	c.marker_super_type_for_check = create_type_parameter(c)
	c.marker_sub_type_for_check = create_type_parameter(c)
	type_param(c.marker_sub_type_for_check).constraint = c.marker_super_type_for_check

	c.no_type_predicate = create_type_predicate(c, .Identifier, "<<unresolved>>", 0, c.any_type)

	c.any_signature = create_signature(c, nil, nil, nil, nil, c.any_type, nil, 0, SIGF_None)
	c.unknown_signature = create_signature(c, nil, nil, nil, nil, c.error_type, nil, 0, SIGF_None)
	c.resolving_signature = create_signature(c, nil, nil, nil, nil, c.any_type, nil, 0, SIGF_None)
	c.silent_never_signature = create_signature(c, nil, nil, nil, nil, c.silent_never_type, nil, 0, SIGF_None)

	c.enum_number_index_info = create_index_info(c, c.number_type, c.string_type, true)
	c.any_base_type_index_info = create_index_info(c, c.string_type, c.any_type, false)

	c.no_iteration_types = new(Iteration_Types, c.allocator)
	c.any_iteration_types = create_iteration_types(c, c.any_type, c.any_type, c.any_type)
	c.silent_never_iteration_types = create_iteration_types(c, c.silent_never_type, c.silent_never_type, c.silent_never_type)

	c.empty_string_type = get_string_literal_type(c, "")
	c.zero_type = get_number_literal_type(c, 0)
	c.zero_big_int_type = get_big_int_literal_type(c, Pseudo_Big_Int{false, "0"})
	c.typeof_type = create_typeof_type(c)
	_ = diag.Message{}
}

clone_slice :: proc(s: []$T, allocator: mem.Allocator) -> []T {
	r := make([]T, len(s), allocator)
	copy(r, s)
	return r
}
