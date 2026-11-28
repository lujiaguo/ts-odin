package checker

// Structured type members: late-bound members/exports, class/interface and
// reference members, union/intersection/anonymous members, union signatures
// (checker.ts getResolvedMembersOrExportsOfSymbol .. resolveAnonymousTypeMembers).

import "core:fmt"

import "../ast"

Members_Or_Exports_Resolution_Kind :: enum u8 { Resolved_Exports, Resolved_Members }

symbol_table_from :: proc(c: ^Checker, symbols: []^Symbol) -> ^Symbol_Table {
	t := ast.symbol_table_make(c.allocator)
	for s in symbols { ast.symbol_table_set(t, s.escaped_name, s) }
	return t
}

get_members_of_declaration :: proc(node: ^Node) -> []^Node {
	#partial switch node.kind {
	case .Interface_Declaration, .Class_Declaration, .Class_Expression:
		m := node.data.(ast.Class_Like).members
		return m != nil ? m.nodes : nil
	case .Type_Literal, .Object_Literal_Expression:
		m := node.data.(ast.List_Node).list
		return m != nil ? m.nodes : nil
	}
	return nil
}

has_static_modifier :: proc(node: ^Node) -> bool {
	return ast.has_syntactic_modifier(node, .Static)
}

get_resolved_members_or_exports_of_symbol :: proc(c: ^Checker, symbol: ^Symbol, resolution_kind: Members_Or_Exports_Resolution_Kind) -> ^Symbol_Table {
	links := get_symbol_links(c, symbol)
	slot := resolution_kind == .Resolved_Exports ? &links.resolved_exports : &links.resolved_members
	if slot^ == nil {
		is_static := resolution_kind == .Resolved_Exports
		early_symbols: ^Symbol_Table
		if !is_static {
			early_symbols = symbol.members
		} else if symbol.flags & ast.SYMBOL_MODULE != {} {
			early_symbols, _ = get_exports_of_module_worker(c, symbol)
		} else {
			early_symbols = symbol.exports
		}
		slot^ = early_symbols != nil ? early_symbols : c.empty_symbols

		late_symbols := ast.symbol_table_make(c.allocator)
		for decl in symbol.declarations {
			for member in get_members_of_declaration(decl) {
				if is_static == has_static_modifier(member) {
					if has_late_bindable_name(c, member) {
						late_bind_member(c, symbol, early_symbols, late_symbols, member)
					} else if has_late_bindable_index_signature(c, member) {
						late_bind_index_signature(c, symbol, early_symbols, late_symbols, member)
					}
				}
			}
		}
		assignments := get_function_expression_parent_symbol_or_symbol(c, symbol).assignment_declaration_members
		if assignments != nil {
			// map iteration order is unspecified; sort by node position for determinism
			decls := make([dynamic]^Node, c.allocator)
			for _, member in assignments^ { append(&decls, member) }
			sort_nodes_by_position(decls[:])
			for member in decls {
				assignment_kind := ast.get_assignment_declaration_kind(member)
				is_instance_member := assignment_kind == .Prototype_Property ||
					member.kind == .Binary_Expression && is_possibly_aliased_this_property(c, member, assignment_kind) ||
					assignment_kind == .Object_Define_Prototype_Property || assignment_kind == .Prototype
				if is_static == !is_instance_member {
					if has_late_bindable_name(c, member) {
						late_bind_member(c, symbol, early_symbols, late_symbols, member)
					}
				}
			}
		}
		resolved := combine_symbol_tables(c, early_symbols, late_symbols)
		if .Transient in symbol.flags && links.cjs_export_merged != nil {
			for decl in symbol.declarations {
				dl := get_symbol_links(c, decl.symbol)
				original := resolution_kind == .Resolved_Exports ? dl.resolved_exports : dl.resolved_members
				if resolved == nil {
					resolved = original
					continue
				}
				if original == nil { continue }
				for name, i in original.names {
					s := original.symbols[i]
					existing := ast.symbol_table_get(resolved, name)
					if existing == nil {
						ast.symbol_table_set(resolved, name, s)
					} else if existing != s {
						ast.symbol_table_set(resolved, name, merge_symbol(c, existing, s))
					}
				}
			}
		}
		slot^ = resolved != nil ? resolved : c.empty_symbols
	}
	return slot^
}

sort_nodes_by_position :: proc(nodes: []^Node) {
	for i in 1 ..< len(nodes) {
		for j := i; j > 0 && nodes[j].pos < nodes[j - 1].pos; j -= 1 {
			nodes[j], nodes[j - 1] = nodes[j - 1], nodes[j]
		}
	}
}

is_possibly_aliased_this_property :: proc(c: ^Checker, declaration: ^Node, kind: ast.Assignment_Declaration_Kind) -> bool {
	if kind == .This_Property { return true }
	if kind != .Property { return false }
	left := declaration.data.(ast.Binary).left
	if !ast.is_access_expression(left) { return false }
	expr := left.data.(ast.Access).expression
	if expr.kind != .Identifier { return false }
	// TODO: isThisInitializedDeclaration via resolveName
	return false
}

get_members_of_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol_Table {
	if symbol.flags & ast.SYMBOL_LATE_BINDING_CONTAINER != {} {
		return get_resolved_members_or_exports_of_symbol(c, symbol, .Resolved_Members)
	}
	return symbol.members != nil ? symbol.members : c.empty_symbols
}

get_late_bound_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol {
	if symbol.flags & ast.SYMBOL_CLASS_MEMBER != {} && symbol.escaped_name == ast.NAME_COMPUTED {
		links := get_symbol_links(c, symbol)
		if links.late_symbol == nil {
			any_late := false
			any_static := false
			for d in symbol.declarations {
				if has_late_bindable_name(c, d) { any_late = true }
				if has_static_modifier(d) { any_static = true }
			}
			if any_late {
				parent := get_merged_symbol(c, symbol.parent)
				if any_static {
					get_exports_of_symbol(c, parent)
				} else {
					get_members_of_symbol(c, parent)
				}
			}
		}
		if links.late_symbol == nil { links.late_symbol = symbol }
		return links.late_symbol
	}
	return symbol
}

get_type_with_this_argument :: proc(c: ^Checker, type: ^Type, this_argument: ^Type = nil, need_apparent_type := false) -> ^Type {
	if get_object_flags(type) & OF_Reference != 0 {
		target := type_target(type)
		type_arguments := get_type_arguments(c, type)
		ti := iface(target)
		if len(ti.type_parameters) == len(type_arguments) {
			args := make([]^Type, len(type_arguments) + 1, c.allocator)
			copy(args, type_arguments)
			args[len(type_arguments)] = this_argument != nil ? this_argument : ti.this_type
			return create_type_reference(c, target, args)
		}
		return type
	} else if type.flags & TF_Intersection != 0 {
		types := union_types(type)
		mapped: []^Type
		for t, i in types {
			nt := get_type_with_this_argument(c, t, this_argument, need_apparent_type)
			if nt != t && mapped == nil {
				mapped = make([]^Type, len(types), c.allocator)
				copy(mapped, types[:i])
			}
			if mapped != nil { mapped[i] = nt }
		}
		return mapped != nil ? get_intersection_type(c, mapped) : type
	}
	return need_apparent_type ? get_apparent_type(c, type) : type
}

@(private = "file")
range_equals :: proc(a, b: []^Type, start, end: int) -> bool {
	if len(a) < end || len(b) < end { return len(a) == len(b) && end == 0 }
	for i in start ..< end {
		if a[i] != b[i] { return false }
	}
	return true
}

find_index_info :: proc(index_infos: []^Index_Info, key_type: ^Type) -> ^Index_Info {
	for info in index_infos {
		if info.key_type == key_type { return info }
	}
	return nil
}

resolve_object_type_members :: proc(c: ^Checker, type: ^Type, source: ^Type, type_parameters: []^Type, type_arguments: []^Type) {
	mapper: ^Type_Mapper
	members: ^Symbol_Table
	call_signatures: []^Signature
	construct_signatures: []^Signature
	index_infos: []^Index_Info
	si := iface(source)
	if range_equals(type_parameters, type_arguments, 0, len(type_parameters)) {
		members = source.symbol != nil ? get_members_of_symbol(c, source.symbol) : symbol_table_from(c, si.declared_properties)
		call_signatures = si.declared_call_signatures
		construct_signatures = si.declared_construct_signatures
		index_infos = si.declared_index_infos
	} else {
		mapper = create_type_mapper(c, type_parameters, type_arguments)
		members = create_instantiated_symbol_table(c, si.declared_properties, mapper, len(type_parameters) == 1)
		call_signatures = instantiate_signatures(c, si.declared_call_signatures, mapper)
		construct_signatures = instantiate_signatures(c, si.declared_construct_signatures, mapper)
		index_infos = instantiate_index_infos(c, si.declared_index_infos, mapper)
	}
	base_types := get_base_types(c, source)
	if len(base_types) > 0 {
		if source.symbol != nil && members == get_members_of_symbol(c, source.symbol) {
			symbol_table := symbol_table_from(c, si.declared_properties)
			source_index := get_index_symbol(c, source.symbol)
			if source_index != nil {
				ast.symbol_table_set(symbol_table, ast.NAME_INDEX, source_index)
			}
			members = symbol_table
		}
		set_structured_type_members(c, type, members, call_signatures, construct_signatures, index_infos)
		this_argument := len(type_arguments) > 0 ? type_arguments[len(type_arguments) - 1] : nil
		for base_type in base_types {
			instantiated_base_type := this_argument != nil ? get_type_with_this_argument(c, instantiate_type(c, base_type, mapper), this_argument) : base_type
			add_inherited_members(c, members, get_properties_of_type(c, instantiated_base_type))
			call_signatures = concat(call_signatures, get_signatures_of_type(c, instantiated_base_type, .Call))
			construct_signatures = concat(construct_signatures, get_signatures_of_type(c, instantiated_base_type, .Construct))
			inherited_index_infos: []^Index_Info
			if instantiated_base_type != c.any_type {
				inherited_index_infos = get_index_infos_of_type(c, instantiated_base_type)
			} else {
				inherited_index_infos = {c.any_base_type_index_info}
			}
			extra := make([dynamic]^Index_Info, c.allocator)
			for info in inherited_index_infos {
				if find_index_info(index_infos, info.key_type) == nil { append(&extra, info) }
			}
			index_infos = concat(index_infos, extra[:])
		}
	}
	set_structured_type_members(c, type, members, call_signatures, construct_signatures, index_infos)
}

resolve_class_or_interface_members :: proc(c: ^Checker, type: ^Type) {
	resolve_object_type_members(c, type, resolve_declared_members(c, type), nil, nil)
}

resolve_type_reference_members :: proc(c: ^Checker, type: ^Type) {
	source := resolve_declared_members(c, type_target(type))
	si := iface(source)
	type_parameters := concat(si.type_parameters, []^Type{si.this_type})
	type_arguments := get_type_arguments(c, type)
	padded_type_arguments := len(type_arguments) == len(type_parameters) ? type_arguments : concat(type_arguments, []^Type{type})
	resolve_object_type_members(c, type, source, type_parameters, padded_type_arguments)
}

// get_expanded_parameters: the parameter lists of a signature with a rest
// parameter of a tuple type (or a union of tuple types) expanded.
get_expanded_parameters :: proc(c: ^Checker, sig: ^Signature, skip_union_expanding := false) -> [][]^Symbol {
	if signature_has_rest_parameter(sig) {
		rest_index := len(sig.parameters) - 1
		rest_symbol := sig.parameters[rest_index]
		rest_type := get_type_of_symbol(c, rest_symbol)
		if is_tuple_type(rest_type) {
			r := make([][]^Symbol, 1, c.allocator)
			r[0] = expand_signature_parameters_with_tuple_members(c, sig, rest_type, rest_index, rest_symbol)
			return r
		} else if !skip_union_expanding && rest_type.flags & TF_Union != 0 {
			all_tuples := true
			for t in union_types(rest_type) { if !is_tuple_type(t) { all_tuples = false; break } }
			if all_tuples {
				ts := union_types(rest_type)
				r := make([][]^Symbol, len(ts), c.allocator)
				for t, i in ts { r[i] = expand_signature_parameters_with_tuple_members(c, sig, t, rest_index, rest_symbol) }
				return r
			}
		}
	}
	r := make([][]^Symbol, 1, c.allocator)
	r[0] = sig.parameters
	return r
}

@(private = "file")
expand_signature_parameters_with_tuple_members :: proc(c: ^Checker, sig: ^Signature, rest_type: ^Type, rest_index: int, rest_symbol: ^Symbol) -> []^Symbol {
	element_types := get_type_arguments(c, rest_type)
	associated_names := get_uniq_associated_names_from_tuple_type(c, rest_type, rest_symbol)
	tuple := iface(type_target(rest_type)).tuple
	result := make([dynamic]^Symbol, c.allocator)
	append(&result, ..sig.parameters[:rest_index])
	for t, i in element_types {
		name: string
		if associated_names != nil && associated_names[i] != "" {
			name = associated_names[i]
		} else {
			name = get_parameter_name_at_position(c, sig, rest_index + i, rest_type)
		}
		flags := tuple.element_flags[i]
		check_flags := flags & EF_Variable != 0 ? CF_Rest_Parameter : flags & EF_Optional != 0 ? CF_Optional_Parameter : 0
		symbol := create_symbol(c, {.Function_Scoped_Variable}, name, check_flags)
		get_symbol_links(c, symbol).type = flags & EF_Rest != 0 ? create_array_type(c, t) : t
		append(&result, symbol)
	}
	return result[:]
}

@(private = "file")
get_uniq_associated_names_from_tuple_type :: proc(c: ^Checker, type: ^Type, rest_symbol: ^Symbol) -> []string {
	tuple := iface(type_target(type)).tuple
	if tuple.labeled_element_declarations == nil { return nil }
	names := make([]string, len(tuple.labeled_element_declarations), c.allocator)
	for labeled_element, i in tuple.labeled_element_declarations {
		names[i] = get_tuple_element_label(c, labeled_element, i, tuple.element_flags[i], rest_symbol)
	}
	duplicates := make([dynamic]int, context.temp_allocator)
	unique_names := make(map[string]struct{}, context.temp_allocator)
	for name, i in names {
		if name in unique_names {
			append(&duplicates, i)
		} else {
			unique_names[name] = {}
		}
	}
	counters := make(map[string]int, context.temp_allocator)
	for i in duplicates {
		counter := counters[names[i]] or_else 1
		name: string
		for {
			name = fmt.aprintf("%s_%d", names[i], counter, allocator = c.allocator)
			if name not_in unique_names { unique_names[name] = {}; break }
			counter += 1
		}
		names[i] = name
		counters[names[i]] = counter + 1
	}
	return names
}

get_default_construct_signatures :: proc(c: ^Checker, class_type: ^Type) -> []^Signature {
	base_constructor_type := get_base_constructor_type_of_class(c, class_type)
	base_signatures := get_signatures_of_type(c, base_constructor_type, .Construct)
	declaration := get_class_like_declaration_of_symbol(class_type.symbol)
	is_abstract := declaration != nil && ast.has_syntactic_modifier(declaration, .Abstract)
	ct := iface(class_type)
	if len(base_signatures) == 0 {
		r := make([]^Signature, 1, c.allocator)
		r[0] = create_signature(c, nil, ct.local_type_parameters, nil, nil, class_type, nil, 0, is_abstract ? SIGF_Abstract : SIGF_None)
		return r
	}
	base_type_node := get_base_type_node_of_class(class_type)
	is_java_script := ast.is_in_js_file(base_type_node)
	type_arguments := type_arguments_from_type_reference_node(c, base_type_node)
	type_arg_count := len(type_arguments)
	result := make([dynamic]^Signature, c.allocator)
	for base_sig in base_signatures {
		min_type_argument_count := get_min_type_argument_count(c, base_sig.type_parameters)
		type_param_count := len(base_sig.type_parameters)
		if is_java_script || type_arg_count >= min_type_argument_count && type_arg_count <= type_param_count {
			sig := type_param_count > 0 ? create_signature_instantiation(c, base_sig, fill_missing_type_arguments(c, type_arguments, base_sig.type_parameters, min_type_argument_count, is_java_script)) : clone_signature(c, base_sig)
			sig.type_parameters = ct.local_type_parameters
			sig.resolved_return_type = class_type
			sig.flags = is_abstract ? sig.flags | SIGF_Abstract : sig.flags & ~SIGF_Abstract
			append(&result, sig)
		}
	}
	return result[:]
}

find_matching_signature :: proc(c: ^Checker, signature_list: []^Signature, signature: ^Signature, partial_match, ignore_this_types, ignore_return_types: bool) -> ^Signature {
	for s in signature_list {
		if compare_signatures_identical(c, s, signature, partial_match, ignore_this_types, ignore_return_types, partial_match ? compare_types_subtype_of_comparer : compare_types_identical_comparer) != T_False {
			return s
		}
	}
	return nil
}

find_matching_signatures :: proc(c: ^Checker, signature_lists: [][]^Signature, signature: ^Signature, list_index: int) -> []^Signature {
	if signature.type_parameters != nil {
		if list_index > 0 {
			return nil
		}
		for i in 1 ..< len(signature_lists) {
			if find_matching_signature(c, signature_lists[i], signature, false, false, false) == nil {
				return nil
			}
		}
		r := make([]^Signature, 1, c.allocator)
		r[0] = signature
		return r
	}
	result := make([dynamic]^Signature, c.allocator)
	for i in 0 ..< len(signature_lists) {
		match: ^Signature
		if i == list_index {
			match = signature
		} else {
			match = find_matching_signature(c, signature_lists[i], signature, false, false, true)
			if match == nil { match = find_matching_signature(c, signature_lists[i], signature, true, false, true) }
		}
		if match == nil {
			return nil
		}
		append_unique(&result, match)
	}
	return result[:]
}

get_union_signatures :: proc(c: ^Checker, signature_lists: [][]^Signature) -> []^Signature {
	result: [dynamic]^Signature
	index_with_length_over_one := -2 // -2: undefined
	for i in 0 ..< len(signature_lists) {
		if len(signature_lists[i]) == 0 { return nil }
		if len(signature_lists[i]) > 1 {
			index_with_length_over_one = index_with_length_over_one == -2 ? i : -1
		}
		for signature in signature_lists[i] {
			if result == nil || find_matching_signature(c, result[:], signature, false, false, true) == nil {
				union_signatures := find_matching_signatures(c, signature_lists, signature, i)
				if union_signatures != nil {
					s := signature
					if len(union_signatures) > 1 {
						this_parameter := signature.this_parameter
						first_this: ^Symbol
						for sig in union_signatures { if sig.this_parameter != nil { first_this = sig.this_parameter; break } }
						if first_this != nil {
							this_types := make([dynamic]^Type, c.allocator)
							for sig in union_signatures {
								if sig.this_parameter != nil { append(&this_types, get_type_of_symbol(c, sig.this_parameter)) }
							}
							this_parameter = create_symbol_with_type(c, first_this, get_intersection_type(c, this_types[:]))
						}
						s = create_union_signature(c, signature, union_signatures)
						s.this_parameter = this_parameter
					}
					if result == nil { result = make([dynamic]^Signature, c.allocator) }
					append(&result, s)
				}
			}
		}
	}
	if len(result) == 0 && index_with_length_over_one != -1 {
		master_list := signature_lists[index_with_length_over_one != -2 ? index_with_length_over_one : 0]
		results := make([dynamic]^Signature, c.allocator)
		append(&results, ..master_list)
		ok := true
		for signatures in signature_lists {
			if raw_data(signatures) != raw_data(master_list) {
				signature := signatures[0]
				if signature.type_parameters != nil {
					bad := false
					for s in results {
						if s.type_parameters != nil && !compare_type_parameters_identical(c, signature.type_parameters, s.type_parameters) { bad = true; break }
					}
					if bad { ok = false; break }
				}
				for &sig in results { sig = combine_signatures_of_union_members(c, sig, signature) }
			}
		}
		return ok ? results[:] : nil
	}
	return result[:]
}

compare_type_parameters_identical :: proc(c: ^Checker, source_params, target_params: []^Type) -> bool {
	if len(source_params) != len(target_params) {
		return false
	}
	if source_params == nil || target_params == nil {
		return true
	}
	mapper := create_type_mapper(c, target_params, source_params)
	for i in 0 ..< len(source_params) {
		source := source_params[i]
		target := target_params[i]
		if source == target { continue }
		sc := get_constraint_from_type_parameter(c, source)
		tc := get_constraint_from_type_parameter(c, target)
		if !is_type_identical_to(c, sc != nil ? sc : c.unknown_type, instantiate_type(c, tc != nil ? tc : c.unknown_type, mapper)) { return false }
	}
	return true
}

combine_union_this_param :: proc(c: ^Checker, left, right: ^Symbol, mapper: ^Type_Mapper) -> ^Symbol {
	if left == nil || right == nil {
		return left != nil ? left : right
	}
	this_type := get_intersection_type(c, {get_type_of_symbol(c, left), instantiate_type(c, get_type_of_symbol(c, right), mapper)})
	return create_symbol_with_type(c, left, this_type)
}

combine_union_parameters :: proc(c: ^Checker, left, right: ^Signature, mapper: ^Type_Mapper) -> []^Symbol {
	left_count := get_parameter_count(c, left)
	right_count := get_parameter_count(c, right)
	longest := left_count >= right_count ? left : right
	shorter := longest == left ? right : left
	longest_count := longest == left ? left_count : right_count
	either_has_effective_rest := has_effective_rest_parameter(c, left) || has_effective_rest_parameter(c, right)
	needs_extra_rest_element := either_has_effective_rest && !has_effective_rest_parameter(c, longest)
	params := make([]^Symbol, longest_count + (needs_extra_rest_element ? 1 : 0), c.allocator)
	for i in 0 ..< longest_count {
		longest_param_type := try_get_type_at_position(c, longest, i)
		if longest == right {
			longest_param_type = instantiate_type(c, longest_param_type, mapper)
		}
		shorter_param_type := try_get_type_at_position(c, shorter, i)
		if shorter_param_type == nil { shorter_param_type = c.unknown_type }
		if shorter == right {
			shorter_param_type = instantiate_type(c, shorter_param_type, mapper)
		}
		union_param_type := get_intersection_type(c, {longest_param_type, shorter_param_type})
		is_rest_param := either_has_effective_rest && !needs_extra_rest_element && i == longest_count - 1
		is_optional := i >= get_min_argument_count(c, longest) && i >= get_min_argument_count(c, shorter)
		left_name := i >= left_count ? "" : get_parameter_name_at_position(c, left, i)
		right_name := i >= right_count ? "" : get_parameter_name_at_position(c, right, i)
		param_name: string
		if left_name == right_name { param_name = left_name } else if left_name == "" { param_name = right_name } else if right_name == "" { param_name = left_name }
		if param_name == "" { param_name = fmt.aprintf("arg%d", i, allocator = c.allocator) }
		flags := Symbol_Flags{.Function_Scoped_Variable}
		if is_optional && !is_rest_param { flags += {.Optional} }
		param_symbol := create_symbol(c, flags, param_name, is_rest_param ? CF_Rest_Parameter : is_optional ? CF_Optional_Parameter : 0)
		get_symbol_links(c, param_symbol).type = is_rest_param ? create_array_type(c, union_param_type) : union_param_type
		params[i] = param_symbol
	}
	if needs_extra_rest_element {
		rest_param_symbol := create_symbol(c, {.Function_Scoped_Variable}, "args", CF_Rest_Parameter)
		t := create_array_type(c, get_type_at_position(c, shorter, longest_count))
		if shorter == right {
			t = instantiate_type(c, t, mapper)
		}
		get_symbol_links(c, rest_param_symbol).type = t
		params[longest_count] = rest_param_symbol
	}
	return params
}

combine_signatures_of_union_members :: proc(c: ^Checker, left, right: ^Signature) -> ^Signature {
	type_params := left.type_parameters != nil ? left.type_parameters : right.type_parameters
	param_mapper: ^Type_Mapper
	if left.type_parameters != nil && right.type_parameters != nil {
		param_mapper = create_type_mapper(c, right.type_parameters, left.type_parameters)
	}
	flags := (left.flags | right.flags) & (SIGF_Propagating_Flags & ~SIGF_Has_Rest_Parameter)
	declaration := left.declaration
	params := combine_union_parameters(c, left, right, param_mapper)
	if len(params) > 0 && get_check_flags(params[len(params) - 1]) & CF_Rest_Parameter != 0 {
		flags |= SIGF_Has_Rest_Parameter
	}
	this_param := combine_union_this_param(c, left.this_parameter, right.this_parameter, param_mapper)
	min_arg_count := max(left.min_argument_count, right.min_argument_count)
	result := create_signature(c, declaration, type_params, this_param, params, nil, nil, min_arg_count, flags)
	result.composite_kind = TF_Union
	left_composites := left.composite_kind != TF_Intersection && left.composite_signatures != nil ? left.composite_signatures : []^Signature{left}
	result.composite_signatures = concat(left_composites, []^Signature{right})
	if param_mapper != nil {
		result.mapper = left.composite_kind != TF_Intersection && left.mapper != nil && left.composite_signatures != nil ? combine_type_mappers(c, left.mapper, param_mapper) : param_mapper
	} else if left.composite_kind != TF_Intersection && left.mapper != nil && left.composite_signatures != nil {
		result.mapper = left.mapper
	}
	return result
}

get_union_index_infos :: proc(c: ^Checker, types: []^Type) -> []^Index_Info {
	source_infos := get_index_infos_of_type(c, types[0])
	if source_infos == nil { return nil }
	result := make([dynamic]^Index_Info, c.allocator)
	for info in source_infos {
		index_type := info.key_type
		all := true
		for t in types { if get_index_info_of_type(c, t, index_type) == nil { all = false; break } }
		if all {
			ts := make([]^Type, len(types), c.allocator)
			readonly := false
			for t, i in types {
				ii := get_index_info_of_type(c, t, index_type)
				ts[i] = ii.type
				if ii.is_readonly { readonly = true }
			}
			append(&result, create_index_info(c, index_type, get_union_type(c, ts), readonly))
		}
	}
	return result[:]
}

resolve_union_type_members :: proc(c: ^Checker, type: ^Type) {
	types := union_types(type)
	call_lists := make([][]^Signature, len(types), c.allocator)
	construct_lists := make([][]^Signature, len(types), c.allocator)
	for t, i in types {
		call_lists[i] = t == c.global_function_type ? []^Signature{c.unknown_signature} : get_signatures_of_type(c, t, .Call)
		construct_lists[i] = get_signatures_of_type(c, t, .Construct)
	}
	call_signatures := get_union_signatures(c, call_lists)
	construct_signatures := get_union_signatures(c, construct_lists)
	index_infos := get_union_index_infos(c, types)
	set_structured_type_members(c, type, c.empty_symbols, call_signatures, construct_signatures, index_infos)
}

intersect_types :: proc(c: ^Checker, type1, type2: ^Type) -> ^Type {
	if type1 == nil { return type2 }
	if type2 == nil { return type1 }
	return get_intersection_type(c, {type1, type2})
}

find_mixins :: proc(c: ^Checker, types: []^Type) -> []bool {
	constructor_type_count := 0
	for t in types { if len(get_signatures_of_type(c, t, .Construct)) > 0 { constructor_type_count += 1 } }
	mixin_flags := make([]bool, len(types), c.allocator)
	mixin_count := 0
	for t, i in types {
		mixin_flags[i] = is_mixin_constructor_type(c, t)
		if mixin_flags[i] { mixin_count += 1 }
	}
	if constructor_type_count > 0 && constructor_type_count == mixin_count {
		for &f in mixin_flags { if f { f = false; break } }
	}
	return mixin_flags
}

include_mixin_type :: proc(c: ^Checker, type: ^Type, types: []^Type, mixin_flags: []bool, index: int) -> ^Type {
	mixed_types := make([dynamic]^Type, c.allocator)
	for i in 0 ..< len(types) {
		if i == index {
			append(&mixed_types, type)
		} else if mixin_flags[i] {
			append(&mixed_types, get_return_type_of_signature(c, get_signatures_of_type(c, types[i], .Construct)[0]))
		}
	}
	return get_intersection_type(c, mixed_types[:])
}

resolve_intersection_type_members :: proc(c: ^Checker, type: ^Type) {
	call_signatures: [dynamic]^Signature
	construct_signatures: [dynamic]^Signature
	index_infos: [dynamic]^Index_Info
	types := union_types(type)
	mixin_flags := find_mixins(c, types)
	mixin_count := 0
	for f in mixin_flags { if f { mixin_count += 1 } }
	for t, i in types {
		if !mixin_flags[i] {
			signatures := get_signatures_of_type(c, t, .Construct)
			if len(signatures) > 0 && mixin_count > 0 {
				mapped := make([]^Signature, len(signatures), c.allocator)
				for s, j in signatures {
					clone := clone_signature(c, s)
					clone.resolved_return_type = include_mixin_type(c, get_return_type_of_signature(c, s), types, mixin_flags, i)
					mapped[j] = clone
				}
				signatures = mapped
			}
			append_signatures(c, &construct_signatures, signatures)
		}
		append_signatures(c, &call_signatures, get_signatures_of_type(c, t, .Call))
		for info in get_index_infos_of_type(c, t) {
			append_index_info(c, &index_infos, info, false)
		}
	}
	set_structured_type_members(c, type, c.empty_symbols, call_signatures[:], construct_signatures[:], index_infos[:])
}

append_signatures :: proc(c: ^Checker, signatures: ^[dynamic]^Signature, new_signatures: []^Signature) {
	for sig in new_signatures {
		dup := false
		for s in signatures^ {
			if compare_signatures_identical(c, s, sig, false, false, false, compare_types_identical_comparer) != T_False { dup = true; break }
		}
		if !dup {
			if signatures^ == nil { signatures^ = make([dynamic]^Signature, c.allocator) }
			append(signatures, sig)
		}
	}
}

append_index_info :: proc(c: ^Checker, index_infos: ^[dynamic]^Index_Info, new_info: ^Index_Info, is_union: bool) {
	for &info in index_infos^ {
		if info.key_type == new_info.key_type {
			if is_union {
				info = create_index_info(c, info.key_type, get_union_type(c, {info.type, new_info.type}), info.is_readonly || new_info.is_readonly)
			} else {
				info = create_index_info(c, info.key_type, get_intersection_type(c, {info.type, new_info.type}), info.is_readonly && new_info.is_readonly)
			}
			return
		}
	}
	if index_infos^ == nil { index_infos^ = make([dynamic]^Index_Info, c.allocator) }
	append(index_infos, new_info)
}

resolve_anonymous_type_members :: proc(c: ^Checker, type: ^Type) {
	ad := type.data.(Anonymous_Data)
	if ad.target != nil {
		set_structured_type_members(c, type, c.empty_symbols, nil, nil, nil)
		members := create_instantiated_symbol_table(c, get_properties_of_object_type(c, ad.target), ad.mapper, false)
		call_signatures := instantiate_signatures(c, get_signatures_of_type(c, ad.target, .Call), ad.mapper)
		construct_signatures := instantiate_signatures(c, get_signatures_of_type(c, ad.target, .Construct), ad.mapper)
		index_infos := instantiate_index_infos(c, get_index_infos_of_type(c, ad.target), ad.mapper)
		set_structured_type_members(c, type, members, call_signatures, construct_signatures, index_infos)
		return
	}
	symbol := get_merged_symbol(c, type.symbol)
	if .Type_Literal in symbol.flags {
		set_structured_type_members(c, type, c.empty_symbols, nil, nil, nil)
		members := get_members_of_symbol(c, symbol)
		call_signatures := get_signatures_of_symbol(c, ast.symbol_table_get(members, ast.NAME_CALL))
		construct_signatures := get_signatures_of_symbol(c, ast.symbol_table_get(members, ast.NAME_NEW))
		index_infos := get_index_infos_of_symbol(c, symbol)
		set_structured_type_members(c, type, members, call_signatures, construct_signatures, index_infos)
		return
	}
	members := get_exports_of_symbol(c, symbol)
	index_infos: [dynamic]^Index_Info
	if symbol == c.global_this_symbol {
		vars_only := ast.symbol_table_make(c.allocator)
		for p in members.symbols {
			if p.flags & ast.SYMBOL_BLOCK_SCOPED != {} { continue }
			if .Value_Module in p.flags && len(p.declarations) > 0 {
				all_ambient := true
				for d in p.declarations { if !ast.is_ambient_module(d) { all_ambient = false; break } }
				if all_ambient { continue }
			}
			ast.symbol_table_set(vars_only, p.escaped_name, p)
		}
		members = vars_only
	}
	base_constructor_index_info: ^Index_Info
	set_structured_type_members(c, type, members, nil, nil, nil)
	if .Class in symbol.flags {
		class_type := get_declared_type_of_class_or_interface(c, symbol)
		base_constructor_type := get_base_constructor_type_of_class(c, class_type)
		if base_constructor_type.flags & (TF_Object | TF_Intersection | TF_Type_Variable) != 0 {
			members = symbol_table_from(c, get_named_or_index_signature_members(c, members))
			add_inherited_members(c, members, get_properties_of_type(c, base_constructor_type))
		} else if base_constructor_type == c.any_type {
			base_constructor_index_info = c.any_base_type_index_info
		}
	}
	index_symbol := get_index_symbol_from_symbol_table(members)
	if index_symbol != nil {
		infos := get_index_infos_of_index_symbol(c, index_symbol, members.symbols[:])
		index_infos = make([dynamic]^Index_Info, c.allocator)
		append(&index_infos, ..infos)
	} else {
		if base_constructor_index_info != nil {
			if index_infos == nil { index_infos = make([dynamic]^Index_Info, c.allocator) }
			append(&index_infos, base_constructor_index_info)
		}
		if symbol.flags & ast.SYMBOL_ENUM != {} {
			add := get_declared_type_of_symbol(c, symbol).flags & TF_Enum != 0
			if !add {
				for prop in type.resolved.properties {
					if get_type_of_symbol(c, prop).flags & TF_Number_Like != 0 { add = true; break }
				}
			}
			if add {
				if index_infos == nil { index_infos = make([dynamic]^Index_Info, c.allocator) }
				append(&index_infos, c.enum_number_index_info)
			}
		}
	}
	set_structured_type_members(c, type, members, nil, nil, index_infos[:])
	if symbol.flags & {.Function, .Method} != {} {
		type.resolved.call_signatures = get_signatures_of_symbol(c, symbol)
	}
	if .Class in symbol.flags {
		class_type := get_declared_type_of_class_or_interface(c, symbol)
		construct_signatures := symbol.members != nil ? get_signatures_of_symbol(c, ast.symbol_table_get(symbol.members, ast.NAME_CONSTRUCTOR)) : nil
		if .Function in symbol.flags {
			extra := make([dynamic]^Signature, c.allocator)
			append(&extra, ..construct_signatures)
			for sig in type.resolved.call_signatures {
				if is_js_constructor(c, sig.declaration) {
					append(&extra, create_signature(c, sig.declaration, sig.type_parameters, sig.this_parameter, sig.parameters, class_type, nil, sig.min_argument_count, sig.flags & SIGF_Propagating_Flags))
				}
			}
			construct_signatures = extra[:]
		}
		if len(construct_signatures) == 0 {
			construct_signatures = get_default_construct_signatures(c, class_type)
		}
		type.resolved.construct_signatures = construct_signatures
	}
}
