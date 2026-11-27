package checker

// Union and intersection construction (checker.ts containsType ..
// getTypeFromIntersectionTypeNode) and the type iteration helpers
// (someType, everyType, filterType, mapType).

import "core:fmt"
import "core:slice"

import "../ast"
import diag "../diagnostics"

Union_Reduction :: enum u8 {
	None,
	Literal,
	Subtype,
}

Intersection_Flag :: enum u8 {
	No_Supertype_Reduction,
	No_Constraint_Reduction,
}
Intersection_Flags :: bit_set[Intersection_Flag; u8]

Type_Predicate_Proc :: proc(c: ^Checker, t: ^Type, data: rawptr) -> bool
Type_Map_Proc :: proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type

// binary_search_types: the index of `type` in the id-sorted list, or the
// bitwise complement of its insertion point.
binary_search_types :: proc(types: []^Type, type: ^Type) -> int {
	lo, hi := 0, len(types) - 1
	id := type.id
	for lo <= hi {
		mid := lo + (hi - lo) / 2
		mid_id := types[mid].id
		if mid_id == id { return mid }
		if mid_id < id { lo = mid + 1 } else { hi = mid - 1 }
	}
	return ~lo
}

contains_type :: proc(types: []^Type, type: ^Type) -> bool {
	return binary_search_types(types, type) >= 0
}

insert_type :: proc(types: ^[dynamic]^Type, type: ^Type) -> bool {
	index := binary_search_types(types[:], type)
	if index < 0 {
		inject_at(types, ~index, type)
		return true
	}
	return false
}

add_type_to_union :: proc(c: ^Checker, type_set: ^[dynamic]^Type, includes_in: Type_Flags, type: ^Type) -> Type_Flags {
	includes := includes_in
	flags := type.flags
	if flags & TF_Never == 0 {
		includes |= flags & TF_Includes_Mask
		if flags & TF_Instantiable != 0 { includes |= TF_Includes_Instantiable }
		if flags & TF_Intersection != 0 && get_object_flags(type) & OF_Is_Constrained_Type_Variable != 0 { includes |= TF_Includes_Constrained_Type_Variable }
		if type == c.wildcard_type { includes |= TF_Includes_Wildcard }
		if is_error_type(c, type) { includes |= TF_Includes_Error }
		if !c.strict_null_checks && flags & TF_Nullable != 0 {
			if get_object_flags(type) & OF_Contains_Widening_Type == 0 { includes |= TF_Includes_Non_Widening_Type }
		} else {
			n := len(type_set)
			index := n > 0 && type.id > type_set[n - 1].id ? ~n : binary_search_types(type_set[:], type)
			if index < 0 { inject_at(type_set, ~index, type) }
		}
	}
	return includes
}

add_types_to_union :: proc(c: ^Checker, type_set: ^[dynamic]^Type, includes_in: Type_Flags, types: []^Type) -> Type_Flags {
	includes := includes_in
	last_type: ^Type
	for type in types {
		if type != last_type {
			if type.flags & TF_Union != 0 {
				includes = add_types_to_union(c, type_set, includes | (is_named_union_type(type) ? TF_Union : 0), union_types(type))
			} else {
				includes = add_type_to_union(c, type_set, includes, type)
			}
			last_type = type
		}
	}
	return includes
}

is_empty_resolved_type :: proc(c: ^Checker, t: ^Type) -> bool {
	r := t.resolved
	return t != c.any_function_type && len(r.properties) == 0 && len(r.call_signatures) == 0 && len(r.construct_signatures) == 0 && len(r.index_infos) == 0
}

is_empty_object_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Object != 0 {
		if is_generic_mapped_type(c, type) { return false }
		resolve_structured_type_members(c, type)
		return is_empty_resolved_type(c, type)
	}
	if type.flags & TF_Non_Primitive != 0 { return true }
	if type.flags & TF_Union != 0 {
		for t in union_types(type) { if is_empty_object_type(c, t) { return true } }
		return false
	}
	if type.flags & TF_Intersection != 0 {
		for t in union_types(type) { if !is_empty_object_type(c, t) { return false } }
		return true
	}
	return false
}

is_empty_anonymous_object_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if get_object_flags(type) & OF_Anonymous == 0 { return false }
	if type.resolved != nil && type.resolved.members != nil && is_empty_resolved_type(c, type) { return true }
	if type.symbol != nil && .Type_Literal in type.symbol.flags {
		m := get_members_of_symbol(c, type.symbol)
		return m == nil || len(m.names) == 0
	}
	return false
}

is_unit_type :: proc(type: ^Type) -> bool {
	return type.flags & TF_Unit != 0
}

contains_missing_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return type == c.missing_type || type.flags & TF_Union != 0 && union_types(type)[0] == c.missing_type
}

remove_subtypes :: proc(c: ^Checker, types: ^[dynamic]^Type, has_object_types: bool) -> bool {
	if len(types) < 2 { return true }
	id := get_type_list_id(types[:])
	if match, ok := c.subtype_reduction_cache[id]; ok {
		clear(types)
		append(types, ..match)
		return true
	}
	has_empty_object := false
	if has_object_types {
		for t in types {
			if t.flags & TF_Object != 0 && !is_generic_mapped_type(c, t) {
				resolve_structured_type_members(c, t)
				if is_empty_resolved_type(c, t) { has_empty_object = true; break }
			}
		}
	}
	n := len(types)
	i := n
	count := 0
	for i > 0 {
		i -= 1
		source := types[i]
		if has_empty_object || source.flags & TF_Structured_Or_Instantiable != 0 {
			if source.flags & TF_Type_Parameter != 0 && get_base_constraint_or_type(c, source).flags & TF_Union != 0 {
				others := make([]^Type, len(types), c.allocator)
				for t, k in types { others[k] = t == source ? c.never_type : t }
				if is_type_related_to(c, source, get_union_type(c, others), &c.strict_subtype_relation) {
					ordered_remove(types, i)
				}
				continue
			}
			key_property: ^Symbol
			if source.flags & (TF_Object | TF_Intersection | TF_Instantiable_Non_Primitive) != 0 {
				for p in get_properties_of_type(c, source) {
					if is_unit_type(get_type_of_symbol(c, p)) { key_property = p; break }
				}
			}
			key_property_type := key_property != nil ? get_regular_type_of_literal_type(c, get_type_of_symbol(c, key_property)) : nil
			for target in types {
				if source == target { continue }
				if count == 100_000 {
					estimated_count := (f64(count) / f64(n - i)) * f64(n)
					if estimated_count > 1_000_000 {
						error(c, c.current_node, diag.Expression_produces_a_union_type_that_is_too_complex_to_represent)
						return false
					}
				}
				count += 1
				if key_property != nil && target.flags & (TF_Object | TF_Intersection | TF_Instantiable_Non_Primitive) != 0 {
					t := get_type_of_property_of_type(c, target, key_property.escaped_name)
					if t != nil && is_unit_type(t) && get_regular_type_of_literal_type(c, t) != key_property_type { continue }
				}
				if is_type_related_to(c, source, target, &c.strict_subtype_relation) &&
				   (get_object_flags(get_target_type(source)) & OF_Class == 0 || get_object_flags(get_target_type(target)) & OF_Class == 0 || is_type_derived_from(c, source, target)) {
					ordered_remove(types, i)
					break
				}
			}
		}
	}
	c.subtype_reduction_cache[id] = slice.clone(types[:], c.allocator)
	return true
}

remove_redundant_literal_types :: proc(c: ^Checker, types: ^[dynamic]^Type, includes: Type_Flags, reduce_void_undefined: bool) {
	i := len(types)
	for i > 0 {
		i -= 1
		t := types[i]
		flags := t.flags
		remove := flags & (TF_String_Literal | TF_Template_Literal | TF_String_Mapping) != 0 && includes & TF_String != 0 ||
			flags & TF_Number_Literal != 0 && includes & TF_Number != 0 ||
			flags & TF_BigInt_Literal != 0 && includes & TF_BigInt != 0 ||
			flags & TF_Unique_ES_Symbol != 0 && includes & TF_ES_Symbol != 0 ||
			reduce_void_undefined && flags & TF_Undefined != 0 && includes & TF_Void != 0 ||
			is_fresh_literal_type(t) && contains_type(types[:], t.regular_type)
		if remove { ordered_remove(types, i) }
	}
}

remove_string_literals_matched_by_template_literals :: proc(c: ^Checker, types: ^[dynamic]^Type) {
	templates := make([dynamic]^Type, context.temp_allocator)
	for t in types { if is_pattern_literal_type(c, t) { append(&templates, t) } }
	if len(templates) == 0 { return }
	i := len(types)
	for i > 0 {
		i -= 1
		t := types[i]
		if t.flags & TF_String_Literal != 0 {
			for template in templates {
				if is_type_matched_by_template_literal_or_string_mapping(c, t, template) {
					ordered_remove(types, i)
					break
				}
			}
		}
	}
}

is_type_matched_by_template_literal_or_string_mapping :: proc(c: ^Checker, type, template: ^Type) -> bool {
	return template.flags & TF_Template_Literal != 0 ? is_type_matched_by_template_literal_type(c, type, template) : is_member_of_string_mapping(c, type, template)
}

@(private = "file")
constrained_type_variable_index :: proc(type: ^Type) -> int {
	return union_types(type)[0].flags & TF_Type_Variable != 0 ? 0 : 1
}

@(private = "file")
is_constraining_intersection :: proc(type: ^Type) -> bool {
	return type.flags & TF_Intersection != 0 && get_object_flags(type) & OF_Is_Constrained_Type_Variable != 0
}

remove_constrained_type_variables :: proc(c: ^Checker, types: ^[dynamic]^Type) {
	type_variables := make([dynamic]^Type, context.temp_allocator)
	for type in types {
		if is_constraining_intersection(type) {
			tv := union_types(type)[constrained_type_variable_index(type)]
			if !slice.contains(type_variables[:], tv) { append(&type_variables, tv) }
		}
	}
	for type_variable in type_variables {
		primitives := make([dynamic]^Type, c.allocator)
		for type in types {
			if is_constraining_intersection(type) {
				index := constrained_type_variable_index(type)
				if union_types(type)[index] == type_variable {
					insert_type(&primitives, union_types(type)[1 - index])
				}
			}
		}
		constraint := get_base_constraint_of_type(c, type_variable)
		covered := true
		for t in (constraint.flags & TF_Union != 0 ? union_types(constraint) : []^Type{constraint}) {
			if !contains_type(primitives[:], t) { covered = false; break }
		}
		if covered {
			i := len(types)
			for i > 0 {
				i -= 1
				type := types[i]
				if is_constraining_intersection(type) {
					index := constrained_type_variable_index(type)
					if union_types(type)[index] == type_variable && contains_type(primitives[:], union_types(type)[1 - index]) {
						ordered_remove(types, i)
					}
				}
			}
			insert_type(types, type_variable)
		}
	}
}

is_named_union_type :: proc(type: ^Type) -> bool {
	return type.flags & TF_Union != 0 && (type.alias_symbol != nil || union_data(type).origin != nil)
}

add_named_unions :: proc(named_unions: ^[dynamic]^Type, types: []^Type) {
	for t in types {
		if t.flags & TF_Union != 0 {
			origin := union_data(t).origin
			if t.alias_symbol != nil || origin != nil && origin.flags & TF_Union == 0 {
				if !slice.contains(named_unions[:], t) { append(named_unions, t) }
			} else if origin != nil && origin.flags & TF_Union != 0 {
				add_named_unions(named_unions, union_types(origin))
			}
		}
	}
}

create_origin_union_or_intersection_type :: proc(c: ^Checker, flags: Type_Flags, types: []^Type) -> ^Type {
	result := create_origin_type(c, flags)
	result.data = Union_Data{types = types}
	return result
}

get_union_type :: proc(c: ^Checker, types: []^Type, union_reduction := Union_Reduction.Literal, alias_symbol: ^Symbol = nil, alias_type_arguments: []^Type = nil, origin: ^Type = nil) -> ^Type {
	if len(types) == 0 { return c.never_type }
	if len(types) == 1 { return types[0] }
	if len(types) == 2 && origin == nil && (types[0].flags & TF_Union != 0 || types[1].flags & TF_Union != 0) {
		infix := union_reduction == .None ? "N" : union_reduction == .Subtype ? "S" : "L"
		index := types[0].id < types[1].id ? 0 : 1
		id := fmt.aprintf("%d%s%d%s", types[index].id, infix, types[1 - index].id, get_alias_id(alias_symbol, alias_type_arguments))
		type, ok := c.union_of_union_types[id]
		if !ok {
			type = get_union_type_worker(c, types, union_reduction, alias_symbol, alias_type_arguments, nil)
			c.union_of_union_types[id] = type
		}
		return type
	}
	return get_union_type_worker(c, types, union_reduction, alias_symbol, alias_type_arguments, origin)
}

get_union_type_worker :: proc(c: ^Checker, types: []^Type, union_reduction: Union_Reduction, alias_symbol: ^Symbol, alias_type_arguments: []^Type, origin_in: ^Type) -> ^Type {
	origin := origin_in
	type_set := make([dynamic]^Type, c.allocator)
	includes := add_types_to_union(c, &type_set, 0, types)
	if union_reduction != .None {
		if includes & TF_Any_Or_Unknown != 0 {
			if includes & TF_Any != 0 {
				return includes & TF_Includes_Wildcard != 0 ? c.wildcard_type : includes & TF_Includes_Error != 0 ? c.error_type : c.any_type
			}
			return c.unknown_type
		}
		if includes & TF_Undefined != 0 {
			if len(type_set) >= 2 && type_set[0] == c.undefined_type && type_set[1] == c.missing_type {
				ordered_remove(&type_set, 1)
			}
		}
		if includes & (TF_Enum | TF_Literal | TF_Unique_ES_Symbol | TF_Template_Literal | TF_String_Mapping) != 0 || includes & TF_Void != 0 && includes & TF_Undefined != 0 {
			remove_redundant_literal_types(c, &type_set, includes, union_reduction == .Subtype)
		}
		if includes & TF_String_Literal != 0 && includes & (TF_Template_Literal | TF_String_Mapping) != 0 {
			remove_string_literals_matched_by_template_literals(c, &type_set)
		}
		if includes & TF_Includes_Constrained_Type_Variable != 0 {
			remove_constrained_type_variables(c, &type_set)
		}
		if union_reduction == .Subtype {
			if !remove_subtypes(c, &type_set, includes & TF_Object != 0) { return c.error_type }
		}
		if len(type_set) == 0 {
			if includes & TF_Null != 0 { return includes & TF_Includes_Non_Widening_Type != 0 ? c.null_type : c.null_widening_type }
			if includes & TF_Undefined != 0 { return includes & TF_Includes_Non_Widening_Type != 0 ? c.undefined_type : c.undefined_widening_type }
			return c.never_type
		}
	}
	if origin == nil && includes & TF_Union != 0 {
		named_unions := make([dynamic]^Type, c.allocator)
		add_named_unions(&named_unions, types)
		reduced_types := make([dynamic]^Type, c.allocator)
		for t in type_set {
			in_named := false
			for u in named_unions { if contains_type(union_types(u), t) { in_named = true; break } }
			if !in_named { append(&reduced_types, t) }
		}
		if alias_symbol == nil && len(named_unions) == 1 && len(reduced_types) == 0 {
			return named_unions[0]
		}
		named_types_count := 0
		for u in named_unions { named_types_count += len(union_types(u)) }
		if named_types_count + len(reduced_types) == len(type_set) {
			for t in named_unions { insert_type(&reduced_types, t) }
			origin = create_origin_union_or_intersection_type(c, TF_Union, reduced_types[:])
		}
	}
	object_flags := (includes & TF_Not_Primitive_Union != 0 ? 0 : OF_Primitive_Union) | (includes & TF_Intersection != 0 ? OF_Contains_Intersections : 0)
	return get_union_type_from_sorted_list(c, type_set[:], object_flags, alias_symbol, alias_type_arguments, origin)
}

get_union_or_intersection_type_predicate :: proc(c: ^Checker, signatures: []^Signature, kind: Type_Flags) -> ^Type_Predicate {
	last: ^Type_Predicate
	types := make([dynamic]^Type, c.allocator)
	for sig in signatures {
		pred := get_type_predicate_of_signature(c, sig)
		if pred != nil {
			if pred.kind != .This && pred.kind != .Identifier || last != nil && !type_predicate_kinds_match(last, pred) {
				return nil
			}
			last = pred
			append(&types, pred.type)
		} else {
			return_type := kind != TF_Intersection ? get_return_type_of_signature(c, sig) : nil
			if return_type != c.false_type && return_type != c.regular_false_type { return nil }
		}
	}
	if last == nil { return nil }
	composite_type := get_union_or_intersection_type(c, types[:], kind)
	return create_type_predicate(c, last.kind, last.parameter_name, last.parameter_index, composite_type)
}

type_predicate_kinds_match :: proc(a, b: ^Type_Predicate) -> bool {
	return a.kind == b.kind && a.parameter_index == b.parameter_index
}

// get_union_type_from_sorted_list assumes the list is sorted and
// deduplicated; it takes ownership of `types`.
get_union_type_from_sorted_list :: proc(c: ^Checker, types: []^Type, precomputed_object_flags: Object_Flags, alias_symbol: ^Symbol = nil, alias_type_arguments: []^Type = nil, origin: ^Type = nil) -> ^Type {
	if len(types) == 0 { return c.never_type }
	if len(types) == 1 { return types[0] }
	type_key: string
	if origin == nil {
		type_key = get_type_list_id(types)
	} else if origin.flags & TF_Union != 0 {
		type_key = concat("|", get_type_list_id(union_types(origin)))
	} else if origin.flags & TF_Intersection != 0 {
		type_key = concat("&", get_type_list_id(union_types(origin)))
	} else {
		type_key = fmt.aprintf("#%d|%s", origin.data.(Index_Data).type.id, get_type_list_id(types))
	}
	id := concat(type_key, get_alias_id(alias_symbol, alias_type_arguments))
	type, ok := c.union_types[id]
	if !ok {
		type = create_type(c, TF_Union)
		type.object_flags = precomputed_object_flags | get_propagating_flags_of_types(types, TF_Nullable)
		owned := slice.clone(types, c.allocator)
		type.data = Union_Data{types = owned, origin = origin}
		type.alias_symbol = alias_symbol
		type.alias_type_arguments = alias_type_arguments
		if len(owned) == 2 && owned[0].flags & TF_Boolean_Literal != 0 && owned[1].flags & TF_Boolean_Literal != 0 {
			type.flags |= TF_Boolean
		}
		c.union_types[id] = type
	}
	return type
}

get_type_from_union_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		alias_symbol := get_alias_symbol_for_type_node(c, node)
		nodes := node.data.(ast.List_Node).list.nodes
		types := make([]^Type, len(nodes), c.allocator)
		for n, i in nodes { types[i] = get_type_from_type_node(c, n) }
		links.resolved_type = get_union_type(c, types, .Literal, alias_symbol, get_type_arguments_for_alias_symbol(c, alias_symbol))
	}
	return links.resolved_type
}

// Intersection type set: insertion-ordered with membership by id.
@(private = "file")
Intersection_Set :: struct {
	types: [dynamic]^Type,
	ids:   map[Type_Id]int,
}

@(private = "file")
intersection_set_put :: proc(s: ^Intersection_Set, type: ^Type) {
	if idx, ok := s.ids[type.id]; ok {
		s.types[idx] = type
		return
	}
	s.ids[type.id] = len(s.types)
	append(&s.types, type)
}

@(private = "file")
add_type_to_intersection :: proc(c: ^Checker, type_set: ^Intersection_Set, includes_in: Type_Flags, type_in: ^Type) -> Type_Flags {
	includes := includes_in
	type := type_in
	flags := type.flags
	if flags & TF_Intersection != 0 {
		return add_types_to_intersection(c, type_set, includes, union_types(type))
	}
	if is_empty_anonymous_object_type(c, type) {
		if includes & TF_Includes_Empty_Object == 0 {
			includes |= TF_Includes_Empty_Object
			intersection_set_put(type_set, type)
		}
	} else {
		if flags & TF_Any_Or_Unknown != 0 {
			if type == c.wildcard_type { includes |= TF_Includes_Wildcard }
			if is_error_type(c, type) { includes |= TF_Includes_Error }
		} else if c.strict_null_checks || flags & TF_Nullable == 0 {
			if type == c.missing_type {
				includes |= TF_Includes_Missing_Type
				type = c.undefined_type
			}
			if type.id not_in type_set.ids {
				if type.flags & TF_Unit != 0 && includes & TF_Unit != 0 {
					includes |= TF_Non_Primitive
				}
				intersection_set_put(type_set, type)
			}
		}
		includes |= flags & TF_Includes_Mask
	}
	return includes
}

@(private = "file")
add_types_to_intersection :: proc(c: ^Checker, type_set: ^Intersection_Set, includes_in: Type_Flags, types: []^Type) -> Type_Flags {
	includes := includes_in
	for type in types {
		includes = add_type_to_intersection(c, type_set, includes, get_regular_type_of_literal_type(c, type))
	}
	return includes
}

remove_redundant_supertypes :: proc(c: ^Checker, types: ^[dynamic]^Type, includes: Type_Flags) {
	i := len(types)
	for i > 0 {
		i -= 1
		t := types[i]
		remove := t.flags & TF_String != 0 && includes & (TF_String_Literal | TF_Template_Literal | TF_String_Mapping) != 0 ||
			t.flags & TF_Number != 0 && includes & TF_Number_Literal != 0 ||
			t.flags & TF_BigInt != 0 && includes & TF_BigInt_Literal != 0 ||
			t.flags & TF_ES_Symbol != 0 && includes & TF_Unique_ES_Symbol != 0 ||
			t.flags & TF_Void != 0 && includes & TF_Undefined != 0 ||
			is_empty_anonymous_object_type(c, t) && includes & TF_Definitely_Non_Nullable != 0
		if remove { ordered_remove(types, i) }
	}
}

each_union_contains :: proc(c: ^Checker, unions: []^Type, type: ^Type) -> bool {
	for u in unions {
		ut := union_types(u)
		if !contains_type(ut, type) {
			if type == c.missing_type { return contains_type(ut, c.undefined_type) }
			if type == c.undefined_type { return contains_type(ut, c.missing_type) }
			primitive: ^Type
			if type.flags & TF_String_Literal != 0 {
				primitive = c.string_type
			} else if type.flags & (TF_Enum | TF_Number_Literal) != 0 {
				primitive = c.number_type
			} else if type.flags & TF_BigInt_Literal != 0 {
				primitive = c.bigint_type
			} else if type.flags & TF_Unique_ES_Symbol != 0 {
				primitive = c.es_symbol_type
			}
			if primitive == nil || !contains_type(ut, primitive) { return false }
		}
	}
	return true
}

extract_redundant_template_literals :: proc(c: ^Checker, types: ^[dynamic]^Type) -> bool {
	literals := make([dynamic]^Type, context.temp_allocator)
	for t in types { if t.flags & TF_String_Literal != 0 { append(&literals, t) } }
	i := len(types)
	for i > 0 {
		i -= 1
		t := types[i]
		if t.flags & (TF_Template_Literal | TF_String_Mapping) == 0 { continue }
		for t2 in literals {
			if is_type_subtype_of(c, t2, t) {
				ordered_remove(types, i)
				break
			} else if is_pattern_literal_type(c, t) {
				return true
			}
		}
	}
	return false
}

remove_from_each :: proc(c: ^Checker, types: []^Type, flag: Type_Flags) {
	f := flag
	for &t in types {
		t = filter_type(c, t, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool { return t.flags & (cast(^Type_Flags)data)^ == 0 }, &f)
	}
}

intersect_unions_of_primitive_types :: proc(c: ^Checker, types: ^[dynamic]^Type) -> bool {
	index := -1
	for t, i in types { if get_object_flags(t) & OF_Primitive_Union != 0 { index = i; break } }
	if index < 0 { return false }
	unions: [dynamic]^Type
	i := index + 1
	for i < len(types) {
		t := types[i]
		if get_object_flags(t) & OF_Primitive_Union != 0 {
			if unions == nil {
				unions = make([dynamic]^Type, c.allocator)
				append(&unions, types[index])
			}
			append(&unions, t)
			ordered_remove(types, i)
		} else {
			i += 1
		}
	}
	if unions == nil { return false }
	checked := make([dynamic]^Type, c.allocator)
	result := make([dynamic]^Type, c.allocator)
	for u in unions {
		for t in union_types(u) {
			if insert_type(&checked, t) {
				if each_union_contains(c, unions[:], t) {
					if t == c.undefined_type && len(result) > 0 && result[0] == c.missing_type { continue }
					if t == c.missing_type && len(result) > 0 && result[0] == c.undefined_type {
						result[0] = c.missing_type
						continue
					}
					insert_type(&result, t)
				}
			}
		}
	}
	types[index] = get_union_type_from_sorted_list(c, result[:], OF_Primitive_Union)
	return true
}

create_intersection_type :: proc(c: ^Checker, types: []^Type, object_flags: Object_Flags, alias_symbol: ^Symbol = nil, alias_type_arguments: []^Type = nil) -> ^Type {
	result := create_type(c, TF_Intersection)
	result.object_flags = object_flags | get_propagating_flags_of_types(types, TF_Nullable)
	result.data = Union_Data{types = slice.clone(types, c.allocator)}
	result.alias_symbol = alias_symbol
	result.alias_type_arguments = alias_type_arguments
	return result
}

get_intersection_type :: proc(c: ^Checker, types: []^Type, flags: Intersection_Flags = {}, alias_symbol: ^Symbol = nil, alias_type_arguments: []^Type = nil) -> ^Type {
	set := Intersection_Set{types = make([dynamic]^Type, c.allocator), ids = make(map[Type_Id]int, context.temp_allocator)}
	includes := add_types_to_intersection(c, &set, 0, types)
	type_set := set.types
	object_flags: Object_Flags
	if includes & TF_Never != 0 {
		return slice.contains(type_set[:], c.silent_never_type) ? c.silent_never_type : c.never_type
	}
	if c.strict_null_checks && includes & TF_Nullable != 0 && includes & (TF_Object | TF_Non_Primitive | TF_Includes_Empty_Object) != 0 ||
	   includes & TF_Non_Primitive != 0 && includes & (TF_Disjoint_Domains & ~TF_Non_Primitive) != 0 ||
	   includes & TF_String_Like != 0 && includes & (TF_Disjoint_Domains & ~TF_String_Like) != 0 ||
	   includes & TF_Number_Like != 0 && includes & (TF_Disjoint_Domains & ~TF_Number_Like) != 0 ||
	   includes & TF_BigInt_Like != 0 && includes & (TF_Disjoint_Domains & ~TF_BigInt_Like) != 0 ||
	   includes & TF_ES_Symbol_Like != 0 && includes & (TF_Disjoint_Domains & ~TF_ES_Symbol_Like) != 0 ||
	   includes & TF_Void_Like != 0 && includes & (TF_Disjoint_Domains & ~TF_Void_Like) != 0 {
		return c.never_type
	}
	if includes & (TF_Template_Literal | TF_String_Mapping) != 0 && includes & TF_String_Literal != 0 && extract_redundant_template_literals(c, &type_set) {
		return c.never_type
	}
	if includes & TF_Any != 0 {
		return includes & TF_Includes_Wildcard != 0 ? c.wildcard_type : includes & TF_Includes_Error != 0 ? c.error_type : c.any_type
	}
	if !c.strict_null_checks && includes & TF_Nullable != 0 {
		return includes & TF_Includes_Empty_Object != 0 ? c.never_type : includes & TF_Undefined != 0 ? c.undefined_type : c.null_type
	}
	if includes & TF_String != 0 && includes & (TF_String_Literal | TF_Template_Literal | TF_String_Mapping) != 0 ||
	   includes & TF_Number != 0 && includes & TF_Number_Literal != 0 ||
	   includes & TF_BigInt != 0 && includes & TF_BigInt_Literal != 0 ||
	   includes & TF_ES_Symbol != 0 && includes & TF_Unique_ES_Symbol != 0 ||
	   includes & TF_Void != 0 && includes & TF_Undefined != 0 ||
	   includes & TF_Includes_Empty_Object != 0 && includes & TF_Definitely_Non_Nullable != 0 {
		if .No_Supertype_Reduction not_in flags { remove_redundant_supertypes(c, &type_set, includes) }
	}
	if includes & TF_Includes_Missing_Type != 0 {
		if idx, found := slice.linear_search(type_set[:], c.undefined_type); found { type_set[idx] = c.missing_type }
	}
	if len(type_set) == 0 { return c.unknown_type }
	if len(type_set) == 1 { return type_set[0] }
	if len(type_set) == 2 && .No_Constraint_Reduction not_in flags {
		type_var_index := type_set[0].flags & TF_Type_Variable != 0 ? 0 : 1
		type_variable := type_set[type_var_index]
		primitive_type := type_set[1 - type_var_index]
		if type_variable.flags & TF_Type_Variable != 0 &&
		   (primitive_type.flags & (TF_Primitive | TF_Non_Primitive) != 0 && !is_generic_string_like_type(c, primitive_type) || includes & TF_Includes_Empty_Object != 0) {
			constraint := get_base_constraint_of_type(c, type_variable)
			if constraint != nil && every_type(c, constraint, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool {
				return t.flags & (TF_Primitive | TF_Non_Primitive) != 0 || is_empty_anonymous_object_type(c, t)
			}, nil) {
				if is_type_strict_subtype_of(c, constraint, primitive_type) { return type_variable }
				pt := primitive_type
				if !(constraint.flags & TF_Union != 0 && some_type(c, constraint, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
					return is_type_strict_subtype_of(c, t, cast(^Type)data)
				}, pt)) {
					if !is_type_strict_subtype_of(c, primitive_type, constraint) { return c.never_type }
				}
				object_flags = OF_Is_Constrained_Type_Variable
			}
		}
	}
	id := concat(get_type_list_id(type_set[:]), .No_Constraint_Reduction in flags ? "*" : get_alias_id(alias_symbol, alias_type_arguments))
	result, ok := c.intersection_types[id]
	if !ok {
		if includes & TF_Union != 0 {
			all_undefined, all_null := true, true
			for t in type_set {
				if !(t.flags & TF_Union != 0 && union_types(t)[0].flags & TF_Undefined != 0) { all_undefined = false }
				if !(t.flags & TF_Union != 0 && (union_types(t)[0].flags & TF_Null != 0 || union_types(t)[1].flags & TF_Null != 0)) { all_null = false }
			}
			if intersect_unions_of_primitive_types(c, &type_set) {
				result = get_intersection_type(c, type_set[:], flags, alias_symbol, alias_type_arguments)
			} else if all_undefined {
				contained_undefined_type := c.undefined_type
				for t in type_set { if contains_missing_type(c, t) { contained_undefined_type = c.missing_type; break } }
				remove_from_each(c, type_set[:], TF_Undefined)
				result = get_union_type(c, {get_intersection_type(c, type_set[:], flags), contained_undefined_type}, .Literal, alias_symbol, alias_type_arguments)
			} else if all_null {
				remove_from_each(c, type_set[:], TF_Null)
				result = get_union_type(c, {get_intersection_type(c, type_set[:], flags), c.null_type}, .Literal, alias_symbol, alias_type_arguments)
			} else if len(type_set) >= 3 && len(types) > 2 {
				middle := len(type_set) / 2
				result = get_intersection_type(c, {get_intersection_type(c, type_set[:middle], flags), get_intersection_type(c, type_set[middle:], flags)}, flags, alias_symbol, alias_type_arguments)
			} else {
				if !check_cross_product_union(c, type_set[:]) { return c.error_type }
				constituents := get_cross_product_intersections(c, type_set[:], flags)
				has_intersection := false
				for t in constituents { if t.flags & TF_Intersection != 0 { has_intersection = true; break } }
				origin: ^Type
				if has_intersection && get_constituent_count_of_types(constituents) > get_constituent_count_of_types(type_set[:]) {
					origin = create_origin_union_or_intersection_type(c, TF_Intersection, slice.clone(type_set[:], c.allocator))
				}
				result = get_union_type(c, constituents, .Literal, alias_symbol, alias_type_arguments, origin)
			}
		} else {
			result = create_intersection_type(c, type_set[:], object_flags, alias_symbol, alias_type_arguments)
		}
		c.intersection_types[id] = result
	}
	return result
}

get_cross_product_union_size :: proc(types: []^Type) -> int {
	n := 1
	for t in types {
		if t.flags & TF_Union != 0 {
			n *= len(union_types(t))
		} else if t.flags & TF_Never != 0 {
			n = 0
		}
	}
	return n
}

check_cross_product_union :: proc(c: ^Checker, types: []^Type) -> bool {
	size := get_cross_product_union_size(types)
	if size >= 100_000 {
		error(c, c.current_node, diag.Expression_produces_a_union_type_that_is_too_complex_to_represent)
		return false
	}
	return true
}

get_cross_product_intersections :: proc(c: ^Checker, types: []^Type, flags: Intersection_Flags) -> []^Type {
	count := get_cross_product_union_size(types)
	intersections := make([dynamic]^Type, c.allocator)
	constituents := make([]^Type, len(types), context.temp_allocator)
	for i in 0 ..< count {
		copy(constituents, types)
		n := i
		for j := len(types) - 1; j >= 0; j -= 1 {
			if types[j].flags & TF_Union != 0 {
				source_types := union_types(types[j])
				length := len(source_types)
				constituents[j] = source_types[n % length]
				n = n / length
			}
		}
		t := get_intersection_type(c, constituents, flags)
		if t.flags & TF_Never == 0 { append(&intersections, t) }
	}
	return intersections[:]
}

get_constituent_count :: proc(type: ^Type) -> int {
	if type.flags & TF_Union_Or_Intersection == 0 || type.alias_symbol != nil { return 1 }
	if type.flags & TF_Union != 0 && union_data(type).origin != nil { return get_constituent_count(union_data(type).origin) }
	return get_constituent_count_of_types(union_types(type))
}

get_constituent_count_of_types :: proc(types: []^Type) -> int {
	n := 0
	for t in types { n += get_constituent_count(t) }
	return n
}

get_type_from_intersection_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		alias_symbol := get_alias_symbol_for_type_node(c, node)
		nodes := node.data.(ast.List_Node).list.nodes
		types := make([]^Type, len(nodes), c.allocator)
		for n, i in nodes { types[i] = get_type_from_type_node(c, n) }
		empty_index := -1
		if len(types) == 2 {
			if types[0] == c.empty_type_literal_type { empty_index = 0 } else if types[1] == c.empty_type_literal_type { empty_index = 1 }
		}
		t := empty_index >= 0 ? types[1 - empty_index] : c.unknown_type
		no_supertype_reduction := t.flags & (TF_String | TF_Number | TF_BigInt) != 0 || t.flags & TF_Template_Literal != 0 && is_pattern_literal_type(c, t)
		links.resolved_type = get_intersection_type(c, types, no_supertype_reduction ? {.No_Supertype_Reduction} : {}, alias_symbol, get_type_arguments_for_alias_symbol(c, alias_symbol))
	}
	return links.resolved_type
}

// --- type iteration helpers ---

some_type :: proc(c: ^Checker, type: ^Type, f: Type_Predicate_Proc, data: rawptr = nil) -> bool {
	if type.flags & TF_Union != 0 {
		for t in union_types(type) { if f(c, t, data) { return true } }
		return false
	}
	return f(c, type, data)
}

every_type :: proc(c: ^Checker, type: ^Type, f: Type_Predicate_Proc, data: rawptr = nil) -> bool {
	if type.flags & TF_Union != 0 {
		for t in union_types(type) { if !f(c, t, data) { return false } }
		return true
	}
	return f(c, type, data)
}

every_contained_type :: proc(c: ^Checker, type: ^Type, f: Type_Predicate_Proc, data: rawptr = nil) -> bool {
	if type.flags & TF_Union_Or_Intersection != 0 {
		for t in union_types(type) { if !f(c, t, data) { return false } }
		return true
	}
	return f(c, type, data)
}

filter_type :: proc(c: ^Checker, type: ^Type, f: Type_Predicate_Proc, data: rawptr = nil) -> ^Type {
	if type.flags & TF_Union != 0 {
		types := union_types(type)
		filtered := make([dynamic]^Type, c.allocator)
		for t in types { if f(c, t, data) { append(&filtered, t) } }
		if len(filtered) == len(types) { return type }
		origin := union_data(type).origin
		new_origin: ^Type
		if origin != nil && origin.flags & TF_Union != 0 {
			origin_types := union_types(origin)
			origin_filtered := make([dynamic]^Type, c.allocator)
			for t in origin_types { if t.flags & TF_Union != 0 || f(c, t, data) { append(&origin_filtered, t) } }
			if len(origin_types) - len(origin_filtered) == len(types) - len(filtered) {
				if len(origin_filtered) == 1 { return origin_filtered[0] }
				new_origin = create_origin_union_or_intersection_type(c, TF_Union, origin_filtered[:])
			}
		}
		return get_union_type_from_sorted_list(c, filtered[:], type.object_flags & (OF_Primitive_Union | OF_Contains_Intersections), nil, nil, new_origin)
	}
	return type.flags & TF_Never != 0 || f(c, type, data) ? type : c.never_type
}

remove_type :: proc(c: ^Checker, type, target_type: ^Type) -> ^Type {
	tt := target_type
	return filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool { return t != cast(^Type)data }, tt)
}

count_types :: proc(type: ^Type) -> int {
	return type.flags & TF_Union != 0 ? len(union_types(type)) : 1
}

// map_type: the mapper may return nil to drop a constituent.
map_type :: proc(c: ^Checker, type: ^Type, mapper: Type_Map_Proc, data: rawptr = nil, no_reductions := false) -> ^Type {
	if type.flags & TF_Never != 0 { return type }
	if type.flags & TF_Union == 0 { return mapper(c, type, data) }
	origin := union_data(type).origin
	types := origin != nil && origin.flags & TF_Union != 0 ? union_types(origin) : union_types(type)
	mapped_types: [dynamic]^Type
	changed := false
	for t in types {
		mapped := t.flags & TF_Union != 0 ? map_type(c, t, mapper, data, no_reductions) : mapper(c, t, data)
		changed ||= t != mapped
		if mapped != nil {
			if mapped_types == nil { mapped_types = make([dynamic]^Type, c.allocator) }
			append(&mapped_types, mapped)
		}
	}
	if !changed { return type }
	if mapped_types == nil { return nil }
	return get_union_type(c, mapped_types[:], no_reductions ? .None : .Literal)
}

map_type_with_alias :: proc(c: ^Checker, type: ^Type, mapper: Type_Map_Proc, data: rawptr, alias_symbol: ^Symbol, alias_type_arguments: []^Type) -> ^Type {
	if type.flags & TF_Union != 0 && alias_symbol != nil {
		types := union_types(type)
		mapped := make([]^Type, len(types), c.allocator)
		for t, i in types { mapped[i] = mapper(c, t, data) }
		return get_union_type(c, mapped, .Literal, alias_symbol, alias_type_arguments)
	}
	return map_type(c, type, mapper, data)
}

extract_types_of_kind :: proc(c: ^Checker, type: ^Type, kind: Type_Flags) -> ^Type {
	k := kind
	return filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool { return t.flags & (cast(^Type_Flags)data)^ != 0 }, &k)
}
