package checker

// Base constraints, type parameter defaults, apparent types, union and
// intersection properties, reduced types, properties/signatures/index infos
// of types (checker.ts getBaseConstraintOfType .. fillMissingTypeArguments).

import "core:fmt"

import "../ast"
import diag "../diagnostics"

get_base_constraint_of_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & (TF_Instantiable_Non_Primitive | TF_Union_Or_Intersection | TF_Template_Literal | TF_String_Mapping) != 0 || is_generic_tuple_type(type) {
		constraint := get_resolved_base_constraint(c, type)
		return constraint != c.no_constraint_type && constraint != c.circular_constraint_type ? constraint : nil
	}
	return type.flags & TF_Index != 0 ? c.string_number_symbol_type : nil
}

get_base_constraint_or_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	t := get_base_constraint_of_type(c, type)
	return t != nil ? t : type
}

has_non_circular_base_constraint :: proc(c: ^Checker, type: ^Type) -> bool {
	return get_resolved_base_constraint(c, type) != c.circular_constraint_type
}

@(private = "file")
Base_Constraint_State :: struct {
	stack: [dynamic]rawptr,
}

get_resolved_base_constraint :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.resolved_base_constraint != nil {
		return type.resolved_base_constraint
	}
	st := Base_Constraint_State{stack = make([dynamic]rawptr, context.temp_allocator)}
	type.resolved_base_constraint = get_immediate_base_constraint(c, &st, type)
	return type.resolved_base_constraint
}

@(private = "file")
get_immediate_base_constraint :: proc(c: ^Checker, st: ^Base_Constraint_State, t: ^Type) -> ^Type {
	if t.immediate_base_constraint == nil {
		if !push_type_resolution(c, t, .Immediate_Base_Constraint) {
			return c.circular_constraint_type
		}
		result: ^Type
		identity := get_recursion_identity(c, t)
		contains := false
		for s in st.stack { if s == identity { contains = true; break } }
		if len(st.stack) < 10 || len(st.stack) < 50 && !contains {
			append(&st.stack, identity)
			result = compute_base_constraint(c, st, get_simplified_type(c, t, false))
			pop(&st.stack)
		}
		if !pop_type_resolution(c) {
			if t.flags & TF_Type_Parameter != 0 {
				error_node := get_constraint_declaration(t)
				if error_node != nil {
					d := error(c, error_node, diag.Type_parameter_0_has_a_circular_constraint, type_to_string(c, t))
					if c.current_node != nil && !is_node_descendant_of(error_node, c.current_node) && !is_node_descendant_of(c.current_node, error_node) {
						add_related_info(d, create_diagnostic_for_node(c, c.current_node, diag.Circularity_originates_in_type_at_this_location))
					}
				}
			}
			result = c.circular_constraint_type
		}
		if t.immediate_base_constraint == nil {
			t.immediate_base_constraint = result != nil ? result : c.no_constraint_type
		}
	}
	return t.immediate_base_constraint
}

@(private = "file")
get_base_constraint :: proc(c: ^Checker, st: ^Base_Constraint_State, t: ^Type) -> ^Type {
	r := get_immediate_base_constraint(c, st, t)
	return r != c.no_constraint_type && r != c.circular_constraint_type ? r : nil
}

@(private = "file")
compute_base_constraint :: proc(c: ^Checker, st: ^Base_Constraint_State, t: ^Type) -> ^Type {
	if t.flags & TF_Type_Parameter != 0 {
		constraint := get_constraint_from_type_parameter(c, t)
		return type_param(t).is_this_type || constraint == nil ? constraint : get_base_constraint(c, st, constraint)
	}
	if t.flags & TF_Union_Or_Intersection != 0 {
		types := union_types(t)
		base_types := make([dynamic]^Type, c.allocator)
		different := false
		for type in types {
			base_type := get_base_constraint(c, st, type)
			if base_type != nil {
				if base_type != type { different = true }
				append(&base_types, base_type)
			} else {
				different = true
			}
		}
		if !different {
			return t
		}
		if t.flags & TF_Union != 0 && len(base_types) == len(types) { return get_union_type(c, base_types[:]) }
		if t.flags & TF_Intersection != 0 && len(base_types) > 0 { return get_intersection_type(c, base_types[:]) }
		return nil
	}
	if t.flags & TF_Index != 0 {
		return c.string_number_symbol_type
	}
	if t.flags & TF_Template_Literal != 0 {
		tl := t.data.(Template_Literal_Data)
		constraints := make([dynamic]^Type, c.allocator)
		for type in tl.types {
			if bc := get_base_constraint(c, st, type); bc != nil { append(&constraints, bc) }
		}
		return len(constraints) == len(tl.types) ? get_template_literal_type(c, tl.texts, constraints[:]) : c.string_type
	}
	if t.flags & TF_String_Mapping != 0 {
		inner := t.data.(String_Mapping_Data).type
		constraint := get_base_constraint(c, st, inner)
		return constraint != nil && constraint != inner ? get_string_mapping_type(c, t.symbol, constraint) : c.string_type
	}
	if t.flags & TF_Indexed_Access != 0 {
		ia := indexed_access_data(t)
		if is_mapped_type_generic_indexed_access(c, t) {
			return get_base_constraint(c, st, substitute_indexed_mapped_type(c, ia.object_type, ia.index_type))
		}
		base_object_type := get_base_constraint(c, st, ia.object_type)
		base_index_type := get_base_constraint(c, st, ia.index_type)
		base_indexed_access: ^Type
		if base_object_type != nil && base_index_type != nil {
			base_indexed_access = get_indexed_access_type_or_undefined(c, base_object_type, base_index_type, ia.access_flags)
		}
		return base_indexed_access != nil ? get_base_constraint(c, st, base_indexed_access) : nil
	}
	if t.flags & TF_Conditional != 0 {
		constraint := get_constraint_from_conditional_type(c, t)
		return constraint != nil ? get_base_constraint(c, st, constraint) : nil
	}
	if t.flags & TF_Substitution != 0 {
		return get_base_constraint(c, st, get_substitution_intersection(c, t))
	}
	if is_generic_tuple_type(t) {
		target := iface(type_target(t))
		element_types := get_element_types(c, t)
		new_elements := make([]^Type, len(element_types), c.allocator)
		for v, i in element_types {
			constraint := v
			if v.flags & TF_Type_Parameter != 0 && target.tuple.element_flags[i] & EF_Variadic != 0 {
				if bc := get_base_constraint(c, st, v); bc != nil { constraint = bc }
			}
			ok := constraint != v && every_type(c, constraint, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool {
				return is_array_or_tuple_type(c, t) && !is_generic_tuple_type(t)
			})
			new_elements[i] = ok ? constraint : v
		}
		return create_tuple_type(c, new_elements, target.tuple.element_flags, target.tuple.readonly, target.tuple.labeled_element_declarations)
	}
	return t
}

get_apparent_type_of_intersection_type :: proc(c: ^Checker, type: ^Type, this_argument: ^Type) -> ^Type {
	ud := union_data(type)
	if type == this_argument {
		if ud.resolved_apparent_type == nil {
			ud.resolved_apparent_type = get_type_with_this_argument(c, type, this_argument, true)
		}
		return ud.resolved_apparent_type
	}
	key := fmt.aprintf("I%d,%d", type.id, this_argument.id, allocator = c.allocator)
	if t, ok := c.cached_types[key]; ok { return t }
	t := get_type_with_this_argument(c, type, this_argument, true)
	c.cached_types[key] = t
	return t
}

get_resolved_type_parameter_default :: proc(c: ^Checker, type_parameter: ^Type) -> ^Type {
	// a mapper may have replaced the type parameter (e.g. by the wildcard type)
	if _, ok := type_parameter.data.(Type_Parameter_Data); !ok { return c.no_constraint_type }
	tp := type_param(type_parameter)
	if tp.default_type == nil {
		if tp.target != nil {
			target_default := get_resolved_type_parameter_default(c, tp.target)
			tp.default_type = target_default != nil ? instantiate_type(c, target_default, tp.mapper) : c.no_constraint_type
		} else {
			tp.default_type = c.resolving_default_type
			default_declaration: ^Node
			if type_parameter.symbol != nil {
				for decl in type_parameter.symbol.declarations {
					if decl.kind == .Type_Parameter && decl.data.(ast.Type_Parameter).default_ != nil {
						default_declaration = decl.data.(ast.Type_Parameter).default_
						break
					}
				}
			}
			default_type := default_declaration != nil ? get_type_from_type_node(c, default_declaration) : c.no_constraint_type
			if tp.default_type == c.resolving_default_type {
				tp.default_type = default_type
			}
		}
	} else if tp.default_type == c.resolving_default_type {
		tp.default_type = c.circular_constraint_type
	}
	return tp.default_type
}

get_default_from_type_parameter :: proc(c: ^Checker, type_parameter: ^Type) -> ^Type {
	default_type := get_resolved_type_parameter_default(c, type_parameter)
	return default_type != c.no_constraint_type && default_type != c.circular_constraint_type ? default_type : nil
}

has_non_circular_type_parameter_default :: proc(c: ^Checker, type_parameter: ^Type) -> bool {
	return get_resolved_type_parameter_default(c, type_parameter) != c.circular_constraint_type
}

has_type_parameter_default :: proc(type_parameter: ^Type) -> bool {
	if type_parameter.symbol == nil { return false }
	for decl in type_parameter.symbol.declarations {
		if decl.kind == .Type_Parameter && decl.data.(ast.Type_Parameter).default_ != nil { return true }
	}
	return false
}

get_apparent_type_of_mapped_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	md := mapped_data(type)
	if md.resolved_apparent_type == nil {
		md.resolved_apparent_type = get_resolved_apparent_type_of_mapped_type(c, type)
	}
	return md.resolved_apparent_type
}

get_resolved_apparent_type_of_mapped_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	md := mapped_data(type)
	target := md.target != nil ? md.target : type
	type_variable := get_homomorphic_type_variable(c, target)
	if type_variable != nil && mapped_data(target).declaration.data.(ast.Mapped_Type).name_type == nil {
		modifiers_type := get_modifiers_type_from_mapped_type(c, type)
		base_constraint := is_generic_mapped_type(c, modifiers_type) ? get_apparent_type_of_mapped_type(c, modifiers_type) : get_base_constraint_of_type(c, modifiers_type)
		if base_constraint != nil && every_type(c, base_constraint, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool {
			return is_array_or_tuple_type(c, t) || is_array_or_tuple_or_intersection(c, t)
		}) {
			return instantiate_type(c, target, prepend_type_mapping(c, type_variable, base_constraint, md.mapper))
		}
	}
	return type
}

is_array_or_tuple_or_intersection :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Intersection == 0 { return false }
	for t in union_types(type) { if !is_array_or_tuple_type(c, t) { return false } }
	return true
}

is_mapped_type_generic_indexed_access :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Indexed_Access == 0 { return false }
	object_type := indexed_access_data(type).object_type
	return get_object_flags(object_type) & OF_Mapped != 0 && !is_generic_mapped_type(c, object_type) &&
		is_generic_index_type(c, indexed_access_data(type).index_type) &&
		get_mapped_type_modifiers(object_type) & MTM_Exclude_Optional == 0 &&
		mapped_data(object_type).declaration.data.(ast.Mapped_Type).name_type == nil
}

get_apparent_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	t := type
	if type.flags & TF_Instantiable != 0 {
		t = get_base_constraint_of_type(c, type)
		if t == nil { t = c.unknown_type }
	}
	object_flags := get_object_flags(t)
	if object_flags & OF_Mapped != 0 { return get_apparent_type_of_mapped_type(c, t) }
	if object_flags & OF_Reference != 0 && t != type { return get_type_with_this_argument(c, t, type) }
	if t.flags & TF_Intersection != 0 { return get_apparent_type_of_intersection_type(c, t, type) }
	if t.flags & TF_String_Like != 0 { return c.global_string_type }
	if t.flags & TF_Number_Like != 0 { return c.global_number_type }
	if t.flags & TF_BigInt_Like != 0 { return get_global_big_int_type(c) }
	if t.flags & TF_Boolean_Like != 0 { return c.global_boolean_type }
	if t.flags & TF_ES_Symbol_Like != 0 { return get_global_es_symbol_type(c) }
	if t.flags & TF_Non_Primitive != 0 { return c.empty_object_type }
	if t.flags & TF_Index != 0 { return c.string_number_symbol_type }
	if t.flags & TF_Unknown != 0 && !c.strict_null_checks { return c.empty_object_type }
	return t
}

get_reduced_apparent_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return get_reduced_type(c, get_apparent_type(c, get_reduced_type(c, type)))
}

create_union_or_intersection_property :: proc(c: ^Checker, containing_type: ^Type, name: string, skip_object_function_property_augment := false) -> ^Symbol {
	prop_flags: Symbol_Flags
	single_prop: ^Symbol
	prop_set: [dynamic]^Symbol // ordered by insertion, unique by identity
	index_types: [dynamic]^Type
	is_union := containing_type.flags & TF_Union != 0
	optional_flag: Symbol_Flags
	optional_flag_set := false
	synthetic_flag := CF_Synthetic_Method
	check_flags: u32 = is_union ? 0 : CF_Readonly
	merged_instantiations := false
	for current in union_types(containing_type) {
		type := get_apparent_type(c, current)
		if is_error_type(c, type) || type.flags & TF_Never != 0 { continue }
		prop := get_property_of_type(c, type, name, skip_object_function_property_augment)
		modifiers: ast.Modifier_Flags
		if prop != nil { modifiers = get_declaration_modifier_flags_from_symbol(c, prop) }
		if prop != nil {
			if prop.flags & ast.SYMBOL_CLASS_MEMBER != {} {
				if !optional_flag_set {
					optional_flag = is_union ? {} : {.Optional}
					optional_flag_set = true
				}
				if is_union {
					optional_flag += prop.flags & {.Optional}
				} else {
					optional_flag &= prop.flags
				}
			}
			if single_prop == nil {
				single_prop = prop
				prop_flags = prop.flags & ast.SYMBOL_ACCESSOR
				if prop_flags == {} { prop_flags = {.Property} }
			} else if prop != single_prop {
				pt := get_target_symbol(c, prop)
				st := get_target_symbol(c, single_prop)
				is_instantiation := (pt != nil ? pt : prop) == (st != nil ? st : single_prop)
				if is_instantiation && compare_properties(c, single_prop, prop, Type_Comparer{func = proc(c: ^Checker, _: rawptr, a, b: ^Type, _: bool) -> Ternary { return a == b ? T_True : T_False }}) == T_True {
					merged_instantiations = single_prop.parent != nil && len(get_local_type_parameters_of_class_or_interface_or_type_alias(c, single_prop.parent)) > 0
				} else {
					if prop_set == nil {
						prop_set = make([dynamic]^Symbol, c.allocator)
						append(&prop_set, single_prop)
					}
					append_unique(&prop_set, prop)
				}
				if prop_flags & ast.SYMBOL_ACCESSOR != {} && prop.flags & ast.SYMBOL_ACCESSOR != prop_flags & ast.SYMBOL_ACCESSOR {
					prop_flags = (prop_flags - ast.SYMBOL_ACCESSOR) + {.Property}
				}
			}
			if is_union && is_readonly_symbol(c, prop) {
				check_flags |= CF_Readonly
			} else if !is_union && !is_readonly_symbol(c, prop) {
				check_flags &= ~CF_Readonly
			}
			if modifiers & ast.MODIFIER_NON_PUBLIC_ACCESSIBILITY == {} { check_flags |= CF_Contains_Public }
			if .Protected in modifiers { check_flags |= CF_Contains_Protected }
			if .Private in modifiers { check_flags |= CF_Contains_Private }
			if .Static in modifiers { check_flags |= CF_Contains_Static }
			if !is_prototype_property(c, prop) {
				synthetic_flag = CF_Synthetic_Property
			}
		} else if is_union {
			index_info := is_late_bound_name(name) ? nil : get_applicable_index_info_for_name(c, type, name)
			if index_info != nil {
				prop_flags = (prop_flags - ast.SYMBOL_ACCESSOR) + {.Property}
				check_flags |= CF_Write_Partial | (index_info.is_readonly ? CF_Readonly : 0)
				if index_types == nil { index_types = make([dynamic]^Type, c.allocator) }
				if is_tuple_type(type) {
					rt := get_rest_type_of_tuple_type(c, type)
					append(&index_types, rt != nil ? rt : c.undefined_type)
				} else {
					append(&index_types, index_info.type)
				}
			} else if is_object_literal_type(type) && get_object_flags(type) & OF_Contains_Spread == 0 {
				check_flags |= CF_Write_Partial
				if index_types == nil { index_types = make([dynamic]^Type, c.allocator) }
				append(&index_types, c.undefined_type)
			} else {
				check_flags |= CF_Read_Partial
			}
		}
	}
	if single_prop == nil || is_union && (prop_set != nil || check_flags & CF_Partial != 0) &&
	   check_flags & (CF_Contains_Private | CF_Contains_Protected) != 0 && !(prop_set != nil && has_common_declarations_of_symbols(prop_set[:])) {
		return nil
	}
	if prop_set == nil && check_flags & CF_Read_Partial == 0 && index_types == nil {
		if merged_instantiations {
			links := .Transient in single_prop.flags ? get_symbol_links(c, single_prop) : nil
			clone := create_symbol_with_type(c, single_prop, links != nil ? links.type : nil)
			if single_prop.value_declaration != nil && single_prop.value_declaration.symbol != nil {
				clone.parent = single_prop.value_declaration.symbol.parent
			} else {
				clone.parent = nil
			}
			cl := get_symbol_links(c, clone)
			cl.containing_type = containing_type
			cl.mapper = links != nil ? links.mapper : nil
			cl.write_type = get_write_type_of_symbol(c, single_prop)
			return clone
		}
		return single_prop
	}
	props: []^Symbol
	if prop_set != nil { props = prop_set[:] } else { props = []^Symbol{single_prop} }
	declarations := make([dynamic]^Node, c.allocator)
	first_type: ^Type
	name_type: ^Type
	prop_types := make([dynamic]^Type, c.allocator)
	write_types: [dynamic]^Type
	first_value_declaration: ^Node
	has_non_uniform_value_declaration := false
	for prop in props {
		if first_value_declaration == nil {
			first_value_declaration = prop.value_declaration
		} else if prop.value_declaration != nil && prop.value_declaration != first_value_declaration {
			has_non_uniform_value_declaration = true
		}
		append(&declarations, ..prop.declarations[:])
		type := get_type_of_symbol(c, prop)
		if first_type == nil {
			first_type = type
			name_type = get_symbol_links(c, prop).name_type
		}
		write_type := get_write_type_of_symbol(c, prop)
		if write_types != nil || write_type != type {
			if write_types == nil {
				write_types = make([dynamic]^Type, c.allocator)
				append(&write_types, ..prop_types[:])
			}
			append(&write_types, write_type)
		}
		if type != first_type {
			check_flags |= CF_Has_Non_Uniform_Type
		}
		if is_literal_type(type) || is_pattern_literal_type(c, type) {
			check_flags |= CF_Has_Literal_Type
		}
		if type.flags & TF_Never != 0 && type != c.unique_literal_type {
			check_flags |= CF_Has_Never_Type
		}
		append(&prop_types, type)
	}
	append(&prop_types, ..index_types[:])
	result := create_symbol(c, prop_flags + optional_flag, name, synthetic_flag | check_flags)
	rl := get_symbol_links(c, result)
	rl.containing_type = containing_type
	if !has_non_uniform_value_declaration && first_value_declaration != nil {
		result.value_declaration = first_value_declaration
		if first_value_declaration.symbol.parent != nil {
			result.parent = first_value_declaration.symbol.parent
		}
	}
	result.declarations = declarations
	rl.name_type = name_type
	if len(prop_types) > 2 {
		result.check_flags |= CF_Deferred_Type
		rl.deferral_parent = containing_type
		rl.deferral_constituents = prop_types[:]
		rl.deferral_write_constituents = write_types != nil ? write_types[:] : nil
	} else {
		rl.type = is_union ? get_union_type(c, prop_types[:]) : get_intersection_type(c, prop_types[:])
		if write_types != nil {
			rl.write_type = is_union ? get_union_type(c, write_types[:]) : get_intersection_type(c, write_types[:])
		}
	}
	return result
}

get_union_or_intersection_property :: proc(c: ^Checker, type: ^Type, name: string, skip_object_function_property_augment := false) -> ^Symbol {
	ud := union_data(type)
	property := skip_object_function_property_augment ? ast.symbol_table_get(ud.property_cache_without_object_function_property_augment, name) : ast.symbol_table_get(ud.property_cache, name)
	if property == nil {
		property = create_union_or_intersection_property(c, type, name, skip_object_function_property_augment)
		if property != nil {
			if skip_object_function_property_augment {
				if ud.property_cache_without_object_function_property_augment == nil {
					ud.property_cache_without_object_function_property_augment = ast.symbol_table_make(c.allocator)
				}
				ast.symbol_table_set(ud.property_cache_without_object_function_property_augment, name, property)
				if get_check_flags(property) & CF_Partial == 0 && ast.symbol_table_get(ud.property_cache, name) == nil {
					if ud.property_cache == nil { ud.property_cache = ast.symbol_table_make(c.allocator) }
					ast.symbol_table_set(ud.property_cache, name, property)
				}
			} else {
				if ud.property_cache == nil { ud.property_cache = ast.symbol_table_make(c.allocator) }
				ast.symbol_table_set(ud.property_cache, name, property)
			}
		}
	}
	return property
}

has_common_declarations_of_symbols :: proc(symbols: []^Symbol) -> bool {
	common := make(map[^Node]struct{}, context.temp_allocator)
	first := true
	for symbol in symbols {
		if symbol.declarations == nil {
			return false
		}
		if first {
			for d in symbol.declarations { common[d] = {} }
			first = false
			continue
		}
		to_remove := make([dynamic]^Node, context.temp_allocator)
		for d in common {
			found := false
			for sd in symbol.declarations { if sd == d { found = true; break } }
			if !found { append(&to_remove, d) }
		}
		for d in to_remove { delete_key(&common, d) }
		if len(common) == 0 {
			return false
		}
	}
	return true
}

get_property_of_union_or_intersection_type :: proc(c: ^Checker, type: ^Type, name: string, skip_object_function_property_augment := false) -> ^Symbol {
	property := get_union_or_intersection_property(c, type, name, skip_object_function_property_augment)
	return property != nil && get_check_flags(property) & CF_Read_Partial == 0 ? property : nil
}

get_reduced_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Union != 0 && type.object_flags & OF_Contains_Intersections != 0 {
		ud := union_data(type)
		if ud.resolved_reduced_type == nil { ud.resolved_reduced_type = get_reduced_union_type(c, type) }
		return ud.resolved_reduced_type
	} else if type.flags & TF_Intersection != 0 {
		if type.object_flags & OF_Is_Never_Intersection_Computed == 0 {
			type.object_flags |= OF_Is_Never_Intersection_Computed
			for p in get_properties_of_union_or_intersection_type(c, type) {
				if is_never_reduced_property(c, p) { type.object_flags |= OF_Is_Never_Intersection; break }
			}
		}
		return type.object_flags & OF_Is_Never_Intersection != 0 ? c.never_type : type
	}
	return type
}

get_reduced_union_type :: proc(c: ^Checker, union_type: ^Type) -> ^Type {
	types := union_types(union_type)
	reduced_types: []^Type
	for t, i in types {
		r := get_reduced_type(c, t)
		if r != t && reduced_types == nil {
			reduced_types = make([]^Type, len(types), c.allocator)
			copy(reduced_types, types[:i])
		}
		if reduced_types != nil { reduced_types[i] = r }
	}
	if reduced_types == nil {
		return union_type
	}
	reduced := get_union_type(c, reduced_types)
	if reduced.flags & TF_Union != 0 {
		union_data(reduced).resolved_reduced_type = reduced
	}
	return reduced
}

is_never_reduced_property :: proc(c: ^Checker, prop: ^Symbol) -> bool {
	return is_discriminant_with_never_type(c, prop) || is_conflicting_private_property(prop)
}

is_discriminant_with_never_type :: proc(c: ^Checker, prop: ^Symbol) -> bool {
	return .Optional not_in prop.flags && get_check_flags(prop) & (CF_Discriminant | CF_Has_Never_Type) == CF_Discriminant &&
		get_type_of_symbol(c, prop).flags & TF_Never != 0
}

is_conflicting_private_property :: proc(prop: ^Symbol) -> bool {
	return prop.value_declaration == nil && get_check_flags(prop) & CF_Contains_Private != 0
}

is_generic_reducible_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Union != 0 && type.object_flags & OF_Contains_Intersections != 0 {
		for t in union_types(type) { if is_generic_reducible_type(c, t) { return true } }
		return false
	}
	return type.flags & TF_Intersection != 0 && is_reducible_intersection(c, type)
}

is_reducible_intersection :: proc(c: ^Checker, type: ^Type) -> bool {
	ud := union_data(type)
	if ud.unique_literal_filled_instantiation == nil {
		ud.unique_literal_filled_instantiation = instantiate_type(c, type, c.unique_literal_mapper)
	}
	unique_filled := ud.unique_literal_filled_instantiation
	return get_reduced_type(c, unique_filled) != unique_filled
}

elaborate_never_intersection :: proc(c: ^Checker, error_info: ^diag.Message_Chain, type: ^Type) -> ^diag.Message_Chain {
	if type.flags & TF_Intersection != 0 && get_object_flags(type) & OF_Is_Never_Intersection != 0 {
		for p in get_properties_of_union_or_intersection_type(c, type) {
			if is_discriminant_with_never_type(c, p) {
				return chain_diagnostic_messages(c, error_info, diag.The_intersection_0_was_reduced_to_never_because_property_1_has_conflicting_types_in_some_constituents, type_to_string(c, type, nil, TFF_No_Type_Reduction), symbol_to_string(c, p))
			}
		}
		for p in get_properties_of_union_or_intersection_type(c, type) {
			if is_conflicting_private_property(p) {
				return chain_diagnostic_messages(c, error_info, diag.The_intersection_0_was_reduced_to_never_because_property_1_exists_in_multiple_constituents_and_is_private_in_some, type_to_string(c, type, nil, TFF_No_Type_Reduction), symbol_to_string(c, p))
			}
		}
	}
	return error_info
}

get_property_of_type :: proc(c: ^Checker, type_in: ^Type, name: string, skip_object_function_property_augment := false, include_type_only_members := false) -> ^Symbol {
	type := get_reduced_apparent_type(c, type_in)
	if type.flags & TF_Object != 0 {
		resolved := resolve_structured_type_members(c, type)
		symbol := ast.symbol_table_get(resolved.members, name)
		if symbol != nil && !include_type_only_members && type.symbol != nil && .Value_Module in type.symbol.flags {
			m := get_symbol_links(c, type.symbol).type_only_export_star_map
			if m != nil && name in m^ {
				return nil
			}
		}
		if symbol != nil && symbol_is_value(c, symbol, include_type_only_members) {
			return symbol
		}
		if skip_object_function_property_augment { return nil }
		function_type: ^Type
		if type == c.any_function_type {
			function_type = c.global_function_type
		} else if len(resolved.call_signatures) > 0 {
			function_type = c.global_callable_function_type
		} else if len(resolved.construct_signatures) > 0 {
			function_type = c.global_newable_function_type
		}
		if function_type != nil {
			if s := get_property_of_object_type(c, function_type, name); s != nil {
				return s
			}
		}
		return get_property_of_object_type(c, c.global_object_type, name)
	}
	if type.flags & TF_Intersection != 0 {
		prop := get_property_of_union_or_intersection_type(c, type, name, true)
		if prop != nil {
			return prop
		}
		if !skip_object_function_property_augment {
			return get_property_of_union_or_intersection_type(c, type, name, skip_object_function_property_augment)
		}
		return nil
	}
	if type.flags & TF_Union != 0 {
		return get_property_of_union_or_intersection_type(c, type, name, skip_object_function_property_augment)
	}
	return nil
}

get_signatures_of_structured_type :: proc(c: ^Checker, type: ^Type, kind: Signature_Kind) -> []^Signature {
	if type.flags & TF_Structured_Type != 0 {
		resolved := resolve_structured_type_members(c, type)
		return kind == .Call ? resolved.call_signatures : resolved.construct_signatures
	}
	return nil
}

get_signatures_of_type :: proc(c: ^Checker, type: ^Type, kind: Signature_Kind) -> []^Signature {
	result := get_signatures_of_structured_type(c, get_reduced_apparent_type(c, type), kind)
	if kind == .Call && len(result) == 0 && type.flags & TF_Union != 0 {
		ud := union_data(type)
		if ud.array_fallback_signatures_set {
			return ud.array_fallback_signatures
		}
		member_name := ""
		all := true
		for t in ud.types {
			if t.symbol == nil || t.symbol.parent == nil || !is_array_or_tuple_symbol(c, t.symbol.parent) { all = false; break }
			if member_name == "" {
				member_name = t.symbol.escaped_name
			} else if member_name != t.symbol.escaped_name {
				all = false
				break
			}
		}
		if all {
			array_arg := map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type {
				g := is_readonly_array_symbol(c, t.symbol.parent) ? c.global_readonly_array_type : c.global_array_type
				return get_mapped_type(c, iface(g).type_parameters[0], t.data.(Anonymous_Data).mapper)
			})
			is_ro := some_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_readonly_array_symbol(c, t.symbol.parent) })
			array_type := create_array_type(c, array_arg, is_ro)
			ud.array_fallback_signatures = get_signatures_of_type(c, get_type_of_property_of_type(c, array_type, member_name), kind)
			ud.array_fallback_signatures_set = true
			return ud.array_fallback_signatures
		}
		ud.array_fallback_signatures = result
		ud.array_fallback_signatures_set = true
	}
	return result
}

is_array_or_tuple_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	if symbol == nil || c.global_array_type.symbol == nil || c.global_readonly_array_type.symbol == nil {
		return false
	}
	return get_symbol_if_same_reference(c, symbol, c.global_array_type.symbol) != nil || get_symbol_if_same_reference(c, symbol, c.global_readonly_array_type.symbol) != nil
}

is_readonly_array_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	if symbol == nil || c.global_readonly_array_type.symbol == nil {
		return false
	}
	return get_symbol_if_same_reference(c, symbol, c.global_readonly_array_type.symbol) != nil
}

find_applicable_index_info :: proc(c: ^Checker, index_infos: []^Index_Info, key_type: ^Type) -> ^Index_Info {
	string_index_info: ^Index_Info
	applicable_info: ^Index_Info
	applicable_infos: [dynamic]^Index_Info
	for info in index_infos {
		if info.key_type == c.string_type {
			string_index_info = info
		} else if is_applicable_index_type(c, key_type, info.key_type) {
			if applicable_info == nil {
				applicable_info = info
			} else {
				if applicable_infos == nil {
					applicable_infos = make([dynamic]^Index_Info, c.allocator)
					append(&applicable_infos, applicable_info)
				}
				append(&applicable_infos, info)
			}
		}
	}
	if applicable_infos != nil {
		types := make([]^Type, len(applicable_infos), c.allocator)
		is_readonly := true
		for info, i in applicable_infos {
			types[i] = info.type
			is_readonly = is_readonly && info.is_readonly
		}
		return create_index_info(c, c.unknown_type, get_intersection_type(c, types), is_readonly)
	}
	if applicable_info != nil { return applicable_info }
	if string_index_info != nil && is_applicable_index_type(c, key_type, c.string_type) { return string_index_info }
	return nil
}

is_applicable_index_type :: proc(c: ^Checker, source, target: ^Type) -> bool {
	return is_type_assignable_to(c, source, target) ||
		target == c.string_type && is_type_assignable_to(c, source, c.number_type) ||
		target == c.number_type && (source == c.numeric_string_type || source.flags & TF_String_Literal != 0 && is_numeric_literal_name(source.data.(Literal_Data).value.(string)))
}

get_index_infos_of_structured_type :: proc(c: ^Checker, type: ^Type) -> []^Index_Info {
	if type.flags & TF_Structured_Type != 0 {
		return resolve_structured_type_members(c, type).index_infos
	}
	return nil
}

get_index_infos_of_type :: proc(c: ^Checker, type: ^Type) -> []^Index_Info {
	return get_index_infos_of_structured_type(c, get_reduced_apparent_type(c, type))
}

get_index_info_of_type :: proc(c: ^Checker, type: ^Type, key_type: ^Type) -> ^Index_Info {
	return find_index_info(get_index_infos_of_type(c, type), key_type)
}

get_index_type_of_type :: proc(c: ^Checker, type: ^Type, key_type: ^Type) -> ^Type {
	info := get_index_info_of_type(c, type, key_type)
	return info != nil ? info.type : nil
}

get_applicable_index_infos :: proc(c: ^Checker, type: ^Type, key_type: ^Type) -> []^Index_Info {
	result := make([dynamic]^Index_Info, c.allocator)
	for info in get_index_infos_of_type(c, type) {
		if is_applicable_index_type(c, key_type, info.key_type) { append(&result, info) }
	}
	return result[:]
}

get_applicable_index_info :: proc(c: ^Checker, type: ^Type, key_type: ^Type) -> ^Index_Info {
	return find_applicable_index_info(c, get_index_infos_of_type(c, type), key_type)
}

get_applicable_index_info_for_name :: proc(c: ^Checker, type: ^Type, name: string) -> ^Index_Info {
	return get_applicable_index_info(c, type, is_late_bound_name(name) ? c.es_symbol_type : get_string_literal_type(c, ast.unescape_leading_underscores(name)))
}

get_type_parameters_from_declaration :: proc(c: ^Checker, declaration: ^Node) -> []^Type {
	result := make([dynamic]^Type, c.allocator)
	for node in get_effective_type_parameter_declarations(declaration) {
		append_unique(&result, get_declared_type_of_type_parameter(c, node.symbol))
	}
	if len(result) > 0 { return result[:] }
	if declaration.kind == .Function_Declaration {
		if sig := get_signature_of_type_tag(c, declaration); sig != nil { return sig.type_parameters }
	}
	return nil
}

symbols_to_array :: proc(c: ^Checker, symbols: ^Symbol_Table) -> []^Symbol {
	result := make([dynamic]^Symbol, c.allocator)
	for id, i in symbols.names {
		if !is_reserved_member_name(id) { append(&result, symbols.symbols[i]) }
	}
	return result[:]
}

has_effective_question_token :: proc(node: ^Node) -> bool {
	return ast.question_token(node) != nil || is_optional_jsdoc_property_like_tag(node) || node.kind == .Parameter && is_jsdoc_optional_parameter(node)
}

is_optional_parameter :: proc(c: ^Checker, node: ^Node) -> bool {
	if has_effective_question_token(node) {
		return true
	}
	if node.kind != .Parameter {
		return false
	}
	vl := node.data.(ast.Variable_Like)
	params := node.parent.data.(ast.Function_Like).parameters.nodes
	if vl.initializer != nil {
		signature := get_signature_from_declaration(c, node.parent)
		parameter_index := index_of(params, node)
		assert(parameter_index >= 0)
		return parameter_index >= get_min_argument_count(c, signature, MACF_Strong_Arity_For_Untyped_JS | MACF_Void_Is_Non_Optional)
	}
	iife := ast.get_immediately_invoked_function_expression(node.parent)
	if iife != nil {
		return vl.type == nil && vl.dot_dot_dot_token == nil && index_of(params, node) >= len(get_effective_call_arguments(c, iife))
	}
	return false
}

is_optional_property_declaration :: proc(node: ^Node) -> bool {
	return node.kind == .Property_Declaration && !has_accessor_modifier(node) && node.data.(ast.Variable_Like).question_token != nil
}

get_min_type_argument_count :: proc(c: ^Checker, type_parameters: []^Type) -> int {
	min_type_argument_count := 0
	for tp, i in type_parameters {
		if !has_type_parameter_default(tp) {
			min_type_argument_count = i + 1
		}
	}
	return min_type_argument_count
}

fill_missing_type_arguments :: proc(c: ^Checker, type_arguments: []^Type, type_parameters: []^Type, min_type_argument_count: int, is_java_script_implicit_any: bool) -> []^Type {
	num_type_parameters := len(type_parameters)
	if num_type_parameters == 0 {
		return {}
	}
	num_type_arguments := len(type_arguments)
	if is_java_script_implicit_any || num_type_arguments >= min_type_argument_count && num_type_arguments <= num_type_parameters {
		result := make([]^Type, max(num_type_parameters, num_type_arguments), c.allocator)
		copy(result, type_arguments)
		for i in num_type_arguments ..< num_type_parameters {
			result[i] = c.error_type
		}
		base_default_type := get_default_type_argument_type(c, is_java_script_implicit_any)
		for i in num_type_arguments ..< num_type_parameters {
			default_type := get_default_from_type_parameter(c, type_parameters[i])
			if is_java_script_implicit_any && default_type != nil && (is_type_identical_to(c, default_type, c.unknown_type) || is_type_identical_to(c, default_type, c.empty_object_type)) {
				default_type = c.any_type
			}
			result[i] = default_type != nil ? instantiate_type(c, default_type, create_type_mapper(c, type_parameters, result)) : base_default_type
		}
		return result[:num_type_parameters]
	}
	return type_arguments
}
