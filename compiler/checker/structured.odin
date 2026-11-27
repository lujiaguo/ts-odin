package checker

// Mapped and reverse mapped type members, resolveStructuredTypeMembers,
// properties of types, constraints (checker.ts replaceIndexedAccess ..
// getEffectiveConstraintOfIntersection).

import "../ast"
import diag "../diagnostics"

MTM_Include_Readonly :: 1 << 0
MTM_Exclude_Readonly :: 1 << 1
MTM_Include_Optional :: 1 << 2
MTM_Exclude_Optional :: 1 << 3

Mapped_Type_Name_Type_Kind :: enum u8 { None, Filtering, Remapping }

mapped_data :: #force_inline proc(t: ^Type) -> ^Mapped_Data {
	return &t.data.(Mapped_Data)
}

reverse_mapped_data :: #force_inline proc(t: ^Type) -> ^Reverse_Mapped_Data {
	return &t.data.(Reverse_Mapped_Data)
}

indexed_access_data :: #force_inline proc(t: ^Type) -> ^Indexed_Access_Data {
	return &t.data.(Indexed_Access_Data)
}

conditional_data :: #force_inline proc(t: ^Type) -> ^Conditional_Data {
	return &t.data.(Conditional_Data)
}

replace_indexed_access :: proc(c: ^Checker, instantiable: ^Type, type: ^Type, replacement: ^Type) -> ^Type {
	ia := indexed_access_data(type)
	return instantiate_type(c, instantiable, create_type_mapper(c, []^Type{ia.index_type, ia.object_type}, []^Type{get_number_literal_type(c, 0), create_tuple_type(c, []^Type{replacement})}))
}

get_limited_constraint :: proc(c: ^Checker, type: ^Type) -> ^Type {
	constraint := get_constraint_type_from_mapped_type(c, reverse_mapped_data(type).mapped_type)
	if constraint.flags & (TF_Union | TF_Intersection) == 0 {
		return nil
	}
	origin := constraint.flags & TF_Union != 0 ? union_data(constraint).origin : constraint
	if origin == nil || origin.flags & TF_Intersection == 0 {
		return nil
	}
	ct := reverse_mapped_data(type).constraint_type
	filtered := make([dynamic]^Type, c.allocator)
	for t in union_types(origin) { if t != ct { append(&filtered, t) } }
	limited_constraint := get_intersection_type(c, filtered[:])
	return limited_constraint != c.never_type ? limited_constraint : nil
}

resolve_reverse_mapped_type_members :: proc(c: ^Checker, type: ^Type) {
	rm := reverse_mapped_data(type)
	index_info := get_index_info_of_type(c, rm.source, c.string_type)
	modifiers := get_mapped_type_modifiers(rm.mapped_type)
	readonly_mask := modifiers & MTM_Include_Readonly == 0
	optional_mask := modifiers & MTM_Include_Optional != 0 ? Symbol_Flags{} : Symbol_Flags{.Optional}
	index_infos: []^Index_Info
	if index_info != nil {
		t := infer_reverse_mapped_type(c, index_info.type, rm.mapped_type, rm.constraint_type)
		index_infos = make([]^Index_Info, 1, c.allocator)
		index_infos[0] = create_index_info(c, c.string_type, t != nil ? t : c.unknown_type, readonly_mask && index_info.is_readonly)
	}
	members := ast.symbol_table_make(c.allocator)
	limited_constraint := get_limited_constraint(c, type)
	for prop in get_properties_of_type(c, rm.source) {
		if limited_constraint != nil {
			property_name_type := get_literal_type_from_property(c, prop, TF_String_Or_Number_Literal_Or_Unique)
			if !is_type_assignable_to(c, property_name_type, limited_constraint) {
				continue
			}
		}
		check_flags := CF_Reverse_Mapped | (readonly_mask && is_readonly_symbol(c, prop) ? CF_Readonly : 0)
		inferred_prop := create_symbol(c, {.Property} + (prop.flags & optional_mask), prop.escaped_name, check_flags)
		inferred_prop.declarations = prop.declarations
		il := get_symbol_links(c, inferred_prop)
		il.name_type = get_symbol_links(c, prop).name_type
		il.property_type = get_type_of_symbol(c, prop)
		ct_type := rm.constraint_type.data.(Index_Data).type
		if ct_type.flags & TF_Indexed_Access != 0 && indexed_access_data(ct_type).object_type.flags & TF_Type_Parameter != 0 &&
		   indexed_access_data(ct_type).index_type.flags & TF_Type_Parameter != 0 {
			new_type_param := indexed_access_data(ct_type).object_type
			new_mapped_type := replace_indexed_access(c, rm.mapped_type, ct_type, new_type_param)
			il.mapped_type = new_mapped_type
			il.constraint_type = get_index_type(c, new_type_param)
		} else {
			il.mapped_type = rm.mapped_type
			il.constraint_type = rm.constraint_type
		}
		ast.symbol_table_set(members, prop.escaped_name, inferred_prop)
	}
	set_structured_type_members(c, type, members, nil, nil, index_infos)
}

get_lower_bound_of_key_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Index != 0 {
		t := get_apparent_type(c, type.data.(Index_Data).type)
		return is_generic_tuple_type(c, t) ? get_known_keys_of_tuple_type(c, t) : get_index_type(c, t)
	}
	if type.flags & TF_Conditional != 0 {
		cd := conditional_data(type)
		if cd.root.is_distributive {
			check_type := cd.check_type
			constraint := get_lower_bound_of_key_type(c, check_type)
			if constraint != check_type {
				return get_conditional_type_instantiation(c, type, prepend_type_mapping(c, cd.root.check_type, constraint, cd.mapper), false)
			}
		}
		return type
	}
	if type.flags & TF_Union != 0 {
		return map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_lower_bound_of_key_type(c, t) }, nil, true)
	}
	if type.flags & TF_Intersection != 0 {
		types := union_types(type)
		if len(types) == 2 && types[0].flags & (TF_String | TF_Number | TF_BigInt) != 0 && types[1] == c.empty_type_literal_type {
			return type
		}
		mapped := make([]^Type, len(types), c.allocator)
		changed := false
		for t, i in types {
			mapped[i] = get_lower_bound_of_key_type(c, t)
			if mapped[i] != t { changed = true }
		}
		return get_intersection_type(c, changed ? mapped : types)
	}
	return type
}

get_is_late_check_flag :: proc(s: ^Symbol) -> u32 {
	return get_check_flags(s) & CF_Late
}

@(private = "file")
Mapped_Members_Builder :: struct {
	type:                ^Type,
	members:             ^Symbol_Table,
	index_infos:         [dynamic]^Index_Info,
	type_parameter:      ^Type,
	name_type:           ^Type,
	should_link:         bool,
	template_type:       ^Type,
	modifiers_type:      ^Type,
	template_modifiers:  int,
}

resolve_mapped_type_members :: proc(c: ^Checker, type: ^Type) {
	b := Mapped_Members_Builder{type = type}
	b.members = ast.symbol_table_make(c.allocator)
	set_structured_type_members(c, type, c.empty_symbols, nil, nil, nil)
	md := mapped_data(type)
	b.type_parameter = get_type_parameter_from_mapped_type(c, type)
	constraint_type := get_constraint_type_from_mapped_type(c, type)
	mapped_type := md.target != nil ? md.target : type
	b.name_type = get_name_type_from_mapped_type(c, mapped_type)
	b.should_link = get_mapped_type_name_type_kind(c, mapped_type) != .Remapping
	b.template_type = get_template_type_from_mapped_type(c, mapped_type)
	b.modifiers_type = get_apparent_type(c, get_modifiers_type_from_mapped_type(c, type))
	b.template_modifiers = get_mapped_type_modifiers(type)
	include := TF_String_Or_Number_Literal_Or_Unique
	if is_mapped_type_with_keyof_constraint_declaration(type) {
		for prop in get_properties_of_type(c, b.modifiers_type) {
			add_member_for_key_type(c, &b, get_literal_type_from_property(c, prop, include))
		}
		if b.modifiers_type.flags & TF_Any != 0 {
			add_member_for_key_type(c, &b, c.string_type)
		} else {
			for info in get_index_infos_of_type(c, b.modifiers_type) {
				add_member_for_key_type(c, &b, info.key_type)
			}
		}
	} else {
		lb := get_lower_bound_of_key_type(c, constraint_type)
		if lb.flags & TF_Union != 0 {
			for t in union_types(lb) { add_member_for_key_type(c, &b, t) }
		} else {
			add_member_for_key_type(c, &b, lb)
		}
	}
	set_structured_type_members(c, type, b.members, nil, nil, b.index_infos[:])
}

@(private = "file")
add_member_for_key_type :: proc(c: ^Checker, b: ^Mapped_Members_Builder, key_type: ^Type) {
	prop_name_type := b.name_type != nil ? instantiate_type(c, b.name_type, append_type_mapping(c, mapped_data(b.type).mapper, b.type_parameter, key_type)) : key_type
	if prop_name_type.flags & TF_Union != 0 {
		for t in union_types(prop_name_type) { add_member_for_key_type_worker(c, b, key_type, t) }
	} else {
		add_member_for_key_type_worker(c, b, key_type, prop_name_type)
	}
}

@(private = "file")
add_member_for_key_type_worker :: proc(c: ^Checker, b: ^Mapped_Members_Builder, key_type: ^Type, prop_name_type: ^Type) {
	if is_type_usable_as_property_name(prop_name_type) {
		prop_name := get_property_name_from_type(prop_name_type)
		existing_prop := ast.symbol_table_get(b.members, prop_name)
		if existing_prop != nil {
			el := get_symbol_links(c, existing_prop)
			el.name_type = get_union_type(c, {el.name_type, prop_name_type})
			el.key_type = get_union_type(c, {el.key_type, key_type})
		} else {
			modifiers_prop: ^Symbol
			if is_type_usable_as_property_name(key_type) {
				modifiers_prop = get_property_of_type(c, b.modifiers_type, get_property_name_from_type(key_type))
			}
			tm := b.template_modifiers
			is_optional := tm & MTM_Include_Optional != 0 || tm & MTM_Exclude_Optional == 0 && modifiers_prop != nil && .Optional in modifiers_prop.flags
			is_readonly := tm & MTM_Include_Readonly != 0 || tm & MTM_Exclude_Readonly == 0 && modifiers_prop != nil && is_readonly_symbol(c, modifiers_prop)
			strip_optional := c.strict_null_checks && !is_optional && modifiers_prop != nil && .Optional in modifiers_prop.flags
			late_flag := modifiers_prop != nil ? get_is_late_check_flag(modifiers_prop) : 0
			flags := Symbol_Flags{.Property}
			if is_optional { flags += {.Optional} }
			prop := create_symbol(c, flags, prop_name, late_flag | CF_Mapped | (is_readonly ? CF_Readonly : 0) | (strip_optional ? CF_Strip_Optional : 0))
			pl := get_symbol_links(c, prop)
			pl.mapped_type = b.type
			pl.name_type = prop_name_type
			pl.key_type = key_type
			if modifiers_prop != nil {
				pl.synthetic_origin = modifiers_prop
				if b.should_link { prop.declarations = modifiers_prop.declarations }
			}
			ast.symbol_table_set(b.members, prop_name, prop)
		}
	} else if is_valid_index_key_type(c, prop_name_type) || prop_name_type.flags & (TF_Any | TF_Enum) != 0 {
		index_key_type := prop_name_type
		if prop_name_type.flags & (TF_Any | TF_String) != 0 {
			index_key_type = c.string_type
		} else if prop_name_type.flags & (TF_Number | TF_Enum) != 0 {
			index_key_type = c.number_type
		}
		prop_type := instantiate_type(c, b.template_type, append_type_mapping(c, mapped_data(b.type).mapper, b.type_parameter, key_type))
		modifiers_index_info := get_applicable_index_info(c, b.modifiers_type, prop_name_type)
		tm := b.template_modifiers
		is_readonly := tm & MTM_Include_Readonly != 0 || tm & MTM_Exclude_Readonly == 0 && modifiers_index_info != nil && modifiers_index_info.is_readonly
		index_info := create_index_info(c, index_key_type, prop_type, is_readonly)
		append_index_info(c, &b.index_infos, index_info, true)
	}
}

get_type_of_mapped_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.type == nil {
		mapped_type := links.mapped_type
		if !push_type_resolution(c, symbol, .Type) {
			mapped_data(mapped_type).contains_error = true
			return c.error_type
		}
		md := mapped_data(mapped_type)
		template_type := get_template_type_from_mapped_type(c, md.target != nil ? md.target : mapped_type)
		mapper := append_type_mapping(c, md.mapper, get_type_parameter_from_mapped_type(c, mapped_type), links.key_type)
		prop_type := instantiate_type(c, template_type, mapper)
		type: ^Type
		if c.strict_null_checks && .Optional in symbol.flags && !maybe_type_of_kind(c, prop_type, TF_Undefined | TF_Void) {
			type = get_optional_type(c, prop_type, true)
		} else if symbol.check_flags & CF_Strip_Optional != 0 {
			type = remove_missing_or_undefined_type(c, prop_type)
		} else {
			type = prop_type
		}
		if !pop_type_resolution(c) {
			error(c, c.current_node, diag.Type_of_property_0_circularly_references_itself_in_mapped_type_1, symbol_to_string(c, symbol), type_to_string(c, mapped_type))
			type = c.error_type
		}
		if links.type == nil { links.type = type }
	}
	return links.type
}

get_type_parameter_from_mapped_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	md := mapped_data(type)
	if md.type_parameter == nil {
		md.type_parameter = get_declared_type_of_type_parameter(c, get_symbol_of_declaration(c, md.declaration.data.(ast.Mapped_Type).type_parameter))
	}
	return md.type_parameter
}

get_constraint_type_from_mapped_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	md := mapped_data(type)
	if md.constraint_type == nil {
		ct := get_constraint_of_type_parameter(c, get_type_parameter_from_mapped_type(c, type))
		md.constraint_type = ct != nil ? ct : c.error_type
	}
	return md.constraint_type
}

get_name_type_from_mapped_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	md := mapped_data(type)
	decl := md.declaration.data.(ast.Mapped_Type)
	if decl.name_type == nil { return nil }
	if md.name_type == nil {
		md.name_type = instantiate_type(c, get_type_from_type_node(c, decl.name_type), md.mapper)
	}
	return md.name_type
}

get_template_type_from_mapped_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	md := mapped_data(type)
	if md.template_type == nil {
		decl := md.declaration.data.(ast.Mapped_Type)
		if decl.type != nil {
			md.template_type = instantiate_type(c, add_optionality(c, get_type_from_type_node(c, decl.type), true, get_mapped_type_modifiers(type) & MTM_Include_Optional != 0), md.mapper)
		} else {
			md.template_type = c.error_type
		}
	}
	return md.template_type
}

get_constraint_declaration_for_mapped_type :: proc(type: ^Type) -> ^Node {
	return get_effective_constraint_of_type_parameter(mapped_data(type).declaration.data.(ast.Mapped_Type).type_parameter)
}

is_mapped_type_with_keyof_constraint_declaration :: proc(type: ^Type) -> bool {
	constraint_declaration := get_constraint_declaration_for_mapped_type(type)
	return constraint_declaration != nil && constraint_declaration.kind == .Type_Operator && constraint_declaration.data.(ast.Single).op == .Key_Of_Keyword
}

get_modifiers_type_from_mapped_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	md := mapped_data(type)
	if md.modifiers_type == nil {
		if is_mapped_type_with_keyof_constraint_declaration(type) {
			md.modifiers_type = instantiate_type(c, get_type_from_type_node(c, get_constraint_declaration_for_mapped_type(type).data.(ast.Single).child), md.mapper)
		} else {
			declared_type := get_type_from_mapped_type_node(c, md.declaration)
			constraint := get_constraint_type_from_mapped_type(c, declared_type)
			extended_constraint := constraint
			if constraint != nil && constraint.flags & TF_Type_Parameter != 0 {
				extended_constraint = get_constraint_of_type_parameter(c, constraint)
			}
			if extended_constraint != nil && extended_constraint.flags & TF_Index != 0 {
				md.modifiers_type = instantiate_type(c, extended_constraint.data.(Index_Data).type, md.mapper)
			} else {
				md.modifiers_type = c.unknown_type
			}
		}
	}
	return md.modifiers_type
}

get_mapped_type_modifiers :: proc(type: ^Type) -> int {
	decl := mapped_data(type).declaration.data.(ast.Mapped_Type)
	result := 0
	if decl.readonly_token != nil {
		result |= decl.readonly_token.kind == .Minus_Token ? MTM_Exclude_Readonly : MTM_Include_Readonly
	}
	if decl.question_token != nil {
		result |= decl.question_token.kind == .Minus_Token ? MTM_Exclude_Optional : MTM_Include_Optional
	}
	return result
}

get_mapped_type_optionality :: proc(type: ^Type) -> int {
	modifiers := get_mapped_type_modifiers(type)
	return modifiers & MTM_Exclude_Optional != 0 ? -1 : modifiers & MTM_Include_Optional != 0 ? 1 : 0
}

get_combined_mapped_type_optionality :: proc(c: ^Checker, type: ^Type) -> int {
	if get_object_flags(type) & OF_Mapped != 0 {
		o := get_mapped_type_optionality(type)
		return o != 0 ? o : get_combined_mapped_type_optionality(c, get_modifiers_type_from_mapped_type(c, type))
	}
	if type.flags & TF_Intersection != 0 {
		types := union_types(type)
		optionality := get_combined_mapped_type_optionality(c, types[0])
		for t, i in types {
			if i > 0 && get_combined_mapped_type_optionality(c, t) != optionality { return 0 }
		}
		return optionality
	}
	return 0
}

is_partial_mapped_type :: proc(type: ^Type) -> bool {
	return get_object_flags(type) & OF_Mapped != 0 && get_mapped_type_modifiers(type) & MTM_Include_Optional != 0
}

is_generic_mapped_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if get_object_flags(type) & OF_Mapped != 0 {
		constraint := get_constraint_type_from_mapped_type(c, type)
		if is_generic_index_type(c, constraint) {
			return true
		}
		name_type := get_name_type_from_mapped_type(c, type)
		if name_type != nil && is_generic_index_type(c, instantiate_type(c, name_type, make_unary_type_mapper(c, get_type_parameter_from_mapped_type(c, type), constraint))) {
			return true
		}
	}
	return false
}

get_mapped_type_name_type_kind :: proc(c: ^Checker, type: ^Type) -> Mapped_Type_Name_Type_Kind {
	name_type := get_name_type_from_mapped_type(c, type)
	if name_type == nil {
		return .None
	}
	return is_type_assignable_to(c, name_type, get_type_parameter_from_mapped_type(c, type)) ? .Filtering : .Remapping
}

resolve_structured_type_members :: proc(c: ^Checker, type: ^Type) -> ^Resolved_Members {
	if type.resolved == nil {
		if type.flags & TF_Object != 0 {
			if type.object_flags & OF_Reference != 0 {
				resolve_type_reference_members(c, type)
			} else if type.object_flags & OF_Class_Or_Interface != 0 {
				resolve_class_or_interface_members(c, type)
			} else if type.object_flags & OF_Reverse_Mapped != 0 {
				resolve_reverse_mapped_type_members(c, type)
			} else if type.object_flags & OF_Anonymous != 0 {
				resolve_anonymous_type_members(c, type)
			} else if type.object_flags & OF_Mapped != 0 {
				resolve_mapped_type_members(c, type)
			} else {
				panic("Unhandled object type")
			}
		} else if type.flags & TF_Union != 0 {
			resolve_union_type_members(c, type)
		} else if type.flags & TF_Intersection != 0 {
			resolve_intersection_type_members(c, type)
		} else {
			panic("Unhandled type")
		}
	}
	return type.resolved
}

get_properties_of_object_type :: proc(c: ^Checker, type: ^Type) -> []^Symbol {
	if type.flags & TF_Object != 0 {
		return resolve_structured_type_members(c, type).properties
	}
	return nil
}

get_property_of_object_type :: proc(c: ^Checker, type: ^Type, name: string) -> ^Symbol {
	if type.flags & TF_Object != 0 {
		resolved := resolve_structured_type_members(c, type)
		symbol := ast.symbol_table_get(resolved.members, name)
		if symbol != nil && symbol_is_value(c, symbol) {
			return symbol
		}
	}
	return nil
}

get_properties_of_union_or_intersection_type :: proc(c: ^Checker, type: ^Type) -> []^Symbol {
	ud := union_data(type)
	if !ud.resolved_properties_set {
		members := ast.symbol_table_make(c.allocator)
		for current in ud.types {
			for prop in get_properties_of_type(c, current) {
				if !ast.symbol_table_has(members, prop.escaped_name) {
					combined_prop := get_property_of_union_or_intersection_type(c, type, prop.escaped_name, type.flags & TF_Intersection != 0)
					if combined_prop != nil {
						ast.symbol_table_set(members, prop.escaped_name, combined_prop)
					}
				}
			}
			if type.flags & TF_Union != 0 && len(get_index_infos_of_type(c, current)) == 0 {
				break
			}
		}
		ud.resolved_properties = get_named_members(c, members)
		ud.resolved_properties_set = true
	}
	return ud.resolved_properties
}

get_properties_of_type :: proc(c: ^Checker, type_in: ^Type) -> []^Symbol {
	type := get_reduced_apparent_type(c, type_in)
	return type.flags & TF_Union_Or_Intersection != 0 ? get_properties_of_union_or_intersection_type(c, type) : get_properties_of_object_type(c, type)
}

get_all_possible_properties_of_types :: proc(c: ^Checker, types: []^Type) -> []^Symbol {
	union_type := get_union_type(c, types)
	if union_type.flags & TF_Union == 0 {
		return get_augmented_properties_of_type(c, union_type)
	}
	props := ast.symbol_table_make(c.allocator)
	for member_type in types {
		for p in get_augmented_properties_of_type(c, member_type) {
			if !ast.symbol_table_has(props, p.escaped_name) {
				prop := create_union_or_intersection_property(c, union_type, p.escaped_name)
				if prop != nil { ast.symbol_table_set(props, p.escaped_name, prop) }
			}
		}
	}
	return props.symbols[:]
}

get_constraint_of_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Type_Parameter != 0 { return get_constraint_of_type_parameter(c, type) }
	if type.flags & TF_Indexed_Access != 0 { return get_constraint_of_indexed_access(c, type) }
	if type.flags & TF_Conditional != 0 { return get_constraint_of_conditional_type(c, type) }
	return get_base_constraint_of_type(c, type)
}

get_constraint_of_type_parameter :: proc(c: ^Checker, type_parameter: ^Type) -> ^Type {
	return has_non_circular_base_constraint(c, type_parameter) ? get_constraint_from_type_parameter(c, type_parameter) : nil
}

is_const_mapped_type :: proc(c: ^Checker, type: ^Type, depth: int) -> bool {
	type_variable := get_homomorphic_type_variable(c, type)
	return type_variable != nil && is_const_type_variable(c, type_variable, depth)
}

is_const_type_variable :: proc(c: ^Checker, type: ^Type, depth := 0) -> bool {
	if depth >= 5 || type == nil { return false }
	if type.flags & TF_Type_Parameter != 0 && type.symbol != nil {
		for d in type.symbol.declarations {
			if ast.has_syntactic_modifier(d, .Const) { return true }
		}
	}
	if type.flags & TF_Union_Or_Intersection != 0 {
		for t in union_types(type) { if is_const_type_variable(c, t, depth) { return true } }
	}
	if type.flags & TF_Indexed_Access != 0 && is_const_type_variable(c, indexed_access_data(type).object_type, depth + 1) { return true }
	if type.flags & TF_Conditional != 0 && is_const_type_variable(c, get_constraint_of_conditional_type(c, type), depth + 1) { return true }
	if type.flags & TF_Substitution != 0 && is_const_type_variable(c, type.data.(Substitution_Data).base_type, depth) { return true }
	if get_object_flags(type) & OF_Mapped != 0 && is_const_mapped_type(c, type, depth) { return true }
	if is_generic_tuple_type(c, type) {
		flags := iface(type_target(type)).tuple.element_flags
		for t, i in get_element_types(c, type) {
			if flags[i] & EF_Variadic != 0 && is_const_type_variable(c, t, depth) { return true }
		}
	}
	return false
}

get_constraint_of_indexed_access :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return has_non_circular_base_constraint(c, type) ? get_constraint_from_indexed_access(c, type) : nil
}

get_simplified_type_or_constraint :: proc(c: ^Checker, type: ^Type) -> ^Type {
	simplified := get_simplified_type(c, type, false)
	return simplified != type ? simplified : get_constraint_of_type(c, type)
}

get_constraint_from_indexed_access :: proc(c: ^Checker, type: ^Type) -> ^Type {
	ia := indexed_access_data(type)
	if is_mapped_type_generic_indexed_access(c, type) {
		return substitute_indexed_mapped_type(c, ia.object_type, ia.index_type)
	}
	index_constraint := get_simplified_type_or_constraint(c, ia.index_type)
	if index_constraint != nil && index_constraint != ia.index_type {
		indexed_access := get_indexed_access_type_or_undefined(c, ia.object_type, index_constraint, ia.access_flags)
		if indexed_access != nil {
			return indexed_access
		}
	}
	object_constraint := get_simplified_type_or_constraint(c, ia.object_type)
	if object_constraint != nil && object_constraint != ia.object_type {
		return get_indexed_access_type_or_undefined(c, object_constraint, ia.index_type, ia.access_flags)
	}
	return nil
}

get_default_constraint_of_conditional_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	cd := conditional_data(type)
	if cd.resolved_default_constraint == nil {
		true_constraint := get_inferred_true_type_from_conditional_type(c, type)
		false_constraint := get_false_type_from_conditional_type(c, type)
		if is_type_any(true_constraint) {
			cd.resolved_default_constraint = false_constraint
		} else if is_type_any(false_constraint) {
			cd.resolved_default_constraint = true_constraint
		} else {
			cd.resolved_default_constraint = get_union_type(c, {true_constraint, false_constraint})
		}
	}
	return cd.resolved_default_constraint
}

get_constraint_of_distributive_conditional_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	cd := conditional_data(type)
	if cd.resolved_constraint_of_distributive_set {
		return cd.resolved_constraint_of_distributive
	}
	if cd.root.is_distributive && type.restrictive_instantiation != type {
		simplified := get_simplified_type(c, cd.check_type, false)
		constraint := simplified == cd.check_type ? get_constraint_of_type(c, simplified) : simplified
		if constraint != nil && constraint != cd.check_type {
			instantiated := get_conditional_type_instantiation(c, type, prepend_type_mapping(c, cd.root.check_type, constraint, cd.mapper), true)
			if instantiated.flags & TF_Never == 0 {
				cd.resolved_constraint_of_distributive = instantiated
				cd.resolved_constraint_of_distributive_set = true
				return instantiated
			}
		}
	}
	cd.resolved_constraint_of_distributive = nil
	cd.resolved_constraint_of_distributive_set = true
	return nil
}

get_constraint_from_conditional_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	t := get_constraint_of_distributive_conditional_type(c, type)
	return t != nil ? t : get_default_constraint_of_conditional_type(c, type)
}

get_constraint_of_conditional_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return has_non_circular_base_constraint(c, type) ? get_constraint_from_conditional_type(c, type) : nil
}

get_effective_constraint_of_intersection :: proc(c: ^Checker, types: []^Type, target_is_union: bool) -> ^Type {
	constraints: [dynamic]^Type
	has_disjoint_domain_type := false
	for t in types {
		if t.flags & TF_Instantiable != 0 {
			constraint := get_constraint_of_type(c, t)
			for constraint != nil && constraint.flags & (TF_Type_Parameter | TF_Index | TF_Conditional) != 0 {
				constraint = get_constraint_of_type(c, constraint)
			}
			if constraint != nil {
				if constraints == nil { constraints = make([dynamic]^Type, c.allocator) }
				append(&constraints, constraint)
				if target_is_union {
					append(&constraints, t)
				}
			}
		} else if t.flags & TF_Disjoint_Domains != 0 || is_empty_anonymous_object_type(c, t) {
			has_disjoint_domain_type = true
		}
	}
	if constraints != nil && (target_is_union || has_disjoint_domain_type) {
		if has_disjoint_domain_type {
			for t in types {
				if t.flags & TF_Disjoint_Domains != 0 || is_empty_anonymous_object_type(c, t) {
					append(&constraints, t)
				}
			}
		}
		return get_normalized_type(c, get_intersection_type(c, constraints[:], {.No_Constraint_Reduction}), false)
	}
	return nil
}
