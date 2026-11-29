package checker

// Conditional, infer, import and literal types, spreads, `this` types and
// getTypeFromTypeNode (checker.ts isSimpleTupleType .. getTypeFromTypeNodeWorker).

import "core:fmt"

import "../ast"
import "../jsnum"
import diag "../diagnostics"

skip_type_parentheses :: proc(node: ^Node) -> ^Node {
	n := node
	for n.kind == .Parenthesized_Type { n = n.data.(ast.Single).child }
	return n
}

is_simple_tuple_type :: proc(node: ^Node) -> bool {
	if node.kind != .Tuple_Type { return false }
	elements := node.data.(ast.List_Node).list
	if elements == nil || len(elements.nodes) == 0 { return false }
	for e in elements.nodes {
		if e.kind == .Optional_Type || e.kind == .Rest_Type { return false }
		if e.kind == .Named_Tuple_Member {
			vl := e.data.(ast.Variable_Like)
			if vl.question_token != nil || vl.dot_dot_dot_token != nil { return false }
		}
	}
	return true
}

is_deferred_type :: proc(c: ^Checker, type: ^Type, check_tuples: bool) -> bool {
	if is_generic_type(c, type) { return true }
	if check_tuples && is_tuple_type(type) {
		for t in get_element_types(c, type) { if is_generic_type(c, t) { return true } }
	}
	return false
}

@(private = "file")
Conditional_State :: struct {
	root:                 ^Conditional_Root,
	mapper:               ^Type_Mapper,
	alias_symbol:         ^Symbol,
	alias_type_arguments: []^Type,
	tail_count:           int,
}

@(private = "file")
can_tail_recurse :: proc(c: ^Checker, s: ^Conditional_State, new_type: ^Type, new_mapper: ^Type_Mapper) -> bool {
	if new_type.flags & TF_Conditional != 0 && new_mapper != nil {
		cd := conditional_data(new_type)
		new_root := cd.root
		if new_root.outer_type_parameters != nil {
			type_param_mapper := combine_type_mappers(c, cd.mapper, new_mapper)
			type_arguments := make([]^Type, len(new_root.outer_type_parameters), c.allocator)
			for t, i in new_root.outer_type_parameters { type_arguments[i] = get_mapped_type(c, t, type_param_mapper) }
			new_root_mapper := create_type_mapper(c, new_root.outer_type_parameters, type_arguments)
			new_check_type := new_root.is_distributive ? get_mapped_type(c, new_root.check_type, new_root_mapper) : nil
			if new_check_type == nil || new_check_type == new_root.check_type || new_check_type.flags & (TF_Union | TF_Never) == 0 {
				s.root = new_root
				s.mapper = new_root_mapper
				s.alias_symbol = nil
				s.alias_type_arguments = nil
				if new_root.alias_symbol != nil { s.tail_count += 1 }
				return true
			}
		}
	}
	return false
}

get_conditional_type :: proc(c: ^Checker, root_in: ^Conditional_Root, mapper_in: ^Type_Mapper, for_constraint: bool, alias_symbol_in: ^Symbol = nil, alias_type_arguments_in: []^Type = nil) -> ^Type {
	s := Conditional_State{root = root_in, mapper = mapper_in, alias_symbol = alias_symbol_in, alias_type_arguments = alias_type_arguments_in}
	result: ^Type
	extra_types: [dynamic]^Type
	for {
		if s.tail_count == 1000 {
			error(c, c.current_node, diag.Type_instantiation_is_excessively_deep_and_possibly_infinite)
			return c.error_type
		}
		root := s.root
		mapper := s.mapper
		check_type := instantiate_type(c, get_actual_type_variable(c, root.check_type), mapper)
		extends_type := instantiate_type(c, root.extends_type, mapper)
		if check_type == c.error_type || extends_type == c.error_type { return c.error_type }
		if check_type == c.wildcard_type || extends_type == c.wildcard_type { return c.wildcard_type }
		ct := root.node.data.(ast.Conditional_Type)
		check_type_node := skip_type_parentheses(ct.check_type)
		extends_type_node := skip_type_parentheses(ct.extends_type)
		check_tuples := is_simple_tuple_type(check_type_node) && is_simple_tuple_type(extends_type_node) &&
			ast.list_len(check_type_node.data.(ast.List_Node).list) == ast.list_len(extends_type_node.data.(ast.List_Node).list)
		check_type_deferred := is_deferred_type(c, check_type, check_tuples)
		combined_mapper: ^Type_Mapper
		if root.infer_type_parameters != nil {
			ctx := create_inference_context(c, root.infer_type_parameters, nil, IF_None)
			if mapper != nil {
				ctx.non_fixing_mapper = combine_type_mappers(c, ctx.non_fixing_mapper, mapper)
			}
			if !check_type_deferred {
				infer_types(c, ctx.inferences[:], check_type, extends_type, IP_No_Constraints | IP_Always_Strict)
			}
			combined_mapper = mapper != nil ? combine_type_mappers(c, ctx.mapper, mapper) : ctx.mapper
		}
		inferred_extends_type := combined_mapper != nil ? instantiate_type(c, root.extends_type, combined_mapper) : extends_type
		if !check_type_deferred && !is_deferred_type(c, inferred_extends_type, check_tuples) {
			if inferred_extends_type.flags & TF_Any_Or_Unknown == 0 && (check_type.flags & TF_Any != 0 || !is_type_assignable_to(c, get_permissive_instantiation(c, check_type), get_permissive_instantiation(c, inferred_extends_type))) {
				include_true := check_type.flags & TF_Any != 0
				if !include_true && for_constraint && inferred_extends_type.flags & TF_Never == 0 {
					pct := get_permissive_instantiation(c, check_type)
					include_true = some_type(c, get_permissive_instantiation(c, inferred_extends_type), proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
						return is_type_assignable_to(c, t, cast(^Type)data)
					}, pct)
				}
				if include_true {
					if extra_types == nil { extra_types = make([dynamic]^Type, c.allocator) }
					append(&extra_types, instantiate_type(c, get_type_from_type_node(c, ct.true_type), combined_mapper != nil ? combined_mapper : mapper))
				}
				false_type := get_type_from_type_node(c, ct.false_type)
				if false_type.flags & TF_Conditional != 0 {
					new_root := conditional_data(false_type).root
					if new_root.node.parent == root.node && (!new_root.is_distributive || new_root.check_type == root.check_type) {
						s.root = new_root
						continue
					}
					if can_tail_recurse(c, &s, false_type, mapper) { continue }
				}
				result = instantiate_type(c, false_type, mapper)
				break
			}
			if inferred_extends_type.flags & TF_Any_Or_Unknown != 0 || is_type_assignable_to(c, get_restrictive_instantiation(c, check_type), get_restrictive_instantiation(c, inferred_extends_type)) {
				true_type := get_type_from_type_node(c, ct.true_type)
				true_mapper := combined_mapper != nil ? combined_mapper : mapper
				if can_tail_recurse(c, &s, true_type, true_mapper) { continue }
				result = instantiate_type(c, true_type, true_mapper)
				break
			}
		}
		result = create_type(c, TF_Conditional)
		result.data = Conditional_Data{
			root = root,
			check_type = instantiate_type(c, root.check_type, mapper),
			extends_type = instantiate_type(c, root.extends_type, mapper),
			mapper = mapper,
			combined_mapper = combined_mapper,
		}
		result.alias_symbol = s.alias_symbol != nil ? s.alias_symbol : root.alias_symbol
		result.alias_type_arguments = s.alias_symbol != nil ? s.alias_type_arguments : instantiate_types(c, root.alias_type_arguments, mapper)
		break
	}
	if extra_types != nil {
		append(&extra_types, result)
		return get_union_type(c, extra_types[:])
	}
	return result
}

get_true_type_from_conditional_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	cd := conditional_data(type)
	if cd.resolved_true_type == nil {
		cd.resolved_true_type = instantiate_type(c, get_type_from_type_node(c, cd.root.node.data.(ast.Conditional_Type).true_type), cd.mapper)
	}
	return cd.resolved_true_type
}

get_false_type_from_conditional_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	cd := conditional_data(type)
	if cd.resolved_false_type == nil {
		cd.resolved_false_type = instantiate_type(c, get_type_from_type_node(c, cd.root.node.data.(ast.Conditional_Type).false_type), cd.mapper)
	}
	return cd.resolved_false_type
}

get_inferred_true_type_from_conditional_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	cd := conditional_data(type)
	if cd.resolved_inferred_true_type == nil {
		cd.resolved_inferred_true_type = cd.combined_mapper != nil ? instantiate_type(c, get_type_from_type_node(c, cd.root.node.data.(ast.Conditional_Type).true_type), cd.combined_mapper) : get_true_type_from_conditional_type(c, type)
	}
	return cd.resolved_inferred_true_type
}

get_infer_type_parameters :: proc(c: ^Checker, node: ^Node) -> []^Type {
	result: [dynamic]^Type
	if node.locals != nil {
		for symbol in node.locals.symbols {
			if .Type_Parameter in symbol.flags {
				if result == nil { result = make([dynamic]^Type, c.allocator) }
				append(&result, get_declared_type_of_symbol(c, symbol))
			}
		}
	}
	return result[:]
}

is_distribution_dependent :: proc(c: ^Checker, root: ^Conditional_Root) -> bool {
	ct := root.node.data.(ast.Conditional_Type)
	return root.is_distributive && (is_type_parameter_possibly_referenced(c, root.check_type, ct.true_type) || is_type_parameter_possibly_referenced(c, root.check_type, ct.false_type))
}

get_type_from_conditional_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		ct := node.data.(ast.Conditional_Type)
		check_type := get_type_from_type_node(c, ct.check_type)
		alias_symbol := get_alias_symbol_for_type_node(c, node)
		alias_type_arguments := get_type_arguments_for_alias_symbol(c, alias_symbol)
		all_outer_type_parameters := get_outer_type_parameters(c, node, true)
		outer_type_parameters: []^Type
		if alias_type_arguments != nil {
			outer_type_parameters = all_outer_type_parameters
		} else if all_outer_type_parameters != nil {
			filtered := make([dynamic]^Type, c.allocator)
			for tp in all_outer_type_parameters { if is_type_parameter_possibly_referenced(c, tp, node) { append(&filtered, tp) } }
			outer_type_parameters = filtered[:]
		}
		root := new(Conditional_Root, c.allocator)
		root.node = node
		root.check_type = check_type
		root.extends_type = get_type_from_type_node(c, ct.extends_type)
		root.is_distributive = check_type.flags & TF_Type_Parameter != 0
		root.infer_type_parameters = get_infer_type_parameters(c, node)
		root.outer_type_parameters = outer_type_parameters
		root.alias_symbol = alias_symbol
		root.alias_type_arguments = alias_type_arguments
		links.resolved_type = get_conditional_type(c, root, nil, false)
		if outer_type_parameters != nil {
			root.instantiations = new(map[string]^Type, c.allocator)
			root.instantiations[get_type_list_id(outer_type_parameters)] = links.resolved_type
		}
	}
	return links.resolved_type
}

get_type_from_infer_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		links.resolved_type = get_declared_type_of_type_parameter(c, get_symbol_of_declaration(c, node.data.(ast.Single).child))
	}
	return links.resolved_type
}

get_identifier_chain :: proc(c: ^Checker, node: ^Node, out: ^[dynamic]^Node) {
	if node.kind == .Identifier {
		append(out, node)
	} else {
		p := node.data.(ast.Pair)
		get_identifier_chain(c, p.first, out)
		append(out, p.second)
	}
}

is_literal_import_type_node :: proc(node: ^Node) -> bool {
	arg := node.data.(ast.Import_Type).argument
	return arg != nil && arg.kind == .Literal_Type && arg.data.(ast.Single).child.kind == .String_Literal
}

get_type_from_import_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		it := node.data.(ast.Import_Type)
		if !is_literal_import_type_node(node) {
			error(c, it.argument, diag.String_literal_expected)
			links.resolved_symbol = c.unknown_symbol
			links.resolved_type = c.error_type
			return links.resolved_type
		}
		target_meaning: Symbol_Flags = it.is_type_of ? ast.SYMBOL_VALUE : .JSDoc in node.flags ? ast.SYMBOL_VALUE + ast.SYMBOL_TYPE : ast.SYMBOL_TYPE
		literal := it.argument.data.(ast.Single).child
		inner_module_symbol := resolve_external_module_name(c, node, literal)
		if inner_module_symbol == nil {
			links.resolved_symbol = c.unknown_symbol
			links.resolved_type = c.error_type
			return links.resolved_type
		}
		is_export_equals := inner_module_symbol.exports != nil && ast.symbol_table_has(inner_module_symbol.exports, ast.NAME_EXPORT_EQUALS)
		module_symbol := resolve_external_module_symbol(c, inner_module_symbol, false)
		if !ast.node_is_missing(it.qualifier) {
			name_stack := make([dynamic]^Node, c.allocator)
			get_identifier_chain(c, it.qualifier, &name_stack)
			current_namespace := module_symbol
			for current, idx in name_stack {
				meaning := idx < len(name_stack) - 1 ? ast.SYMBOL_NAMESPACE : target_meaning
				merged_resolved_symbol := get_merged_symbol(c, resolve_symbol(c, current_namespace))
				name := escaped_text_of(current)
				symbol_from_variable: ^Symbol
				if it.is_type_of || ast.is_in_js_file(node) && is_export_equals {
					symbol_from_variable = get_property_of_type(c, get_type_of_symbol(c, merged_resolved_symbol), name, false, true)
				}
				symbol_from_module: ^Symbol
				if !it.is_type_of { symbol_from_module = get_symbol(c, get_exports_of_symbol(c, merged_resolved_symbol), name, meaning) }
				next := symbol_from_module != nil ? symbol_from_module : symbol_from_variable
				if next == nil {
					error(c, current, diag.Namespace_0_has_no_exported_member_1, get_fully_qualified_name(c, current_namespace, nil), declaration_name_to_string(current))
					links.resolved_type = c.error_type
					return links.resolved_type
				}
				get_node_links(c, current).resolved_symbol = next
				get_node_links(c, current.parent).resolved_symbol = next
				current_namespace = next
			}
			links.resolved_type = resolve_import_symbol_type(c, node, links, current_namespace, target_meaning)
		} else {
			if module_symbol.flags & target_meaning != {} {
				links.resolved_type = resolve_import_symbol_type(c, node, links, module_symbol, target_meaning)
			} else {
				error_message := target_meaning == ast.SYMBOL_VALUE ? diag.Module_0_does_not_refer_to_a_value_but_is_used_as_a_value_here : diag.Module_0_does_not_refer_to_a_type_but_is_used_as_a_type_here_Did_you_mean_typeof_import_0
				error(c, node, error_message, literal.data.(ast.Literal).text)
				links.resolved_symbol = c.unknown_symbol
				links.resolved_type = c.error_type
			}
		}
	}
	return links.resolved_type
}

resolve_import_symbol_type :: proc(c: ^Checker, node: ^Node, links: ^Node_Links, symbol: ^Symbol, meaning: Symbol_Flags) -> ^Type {
	resolved_symbol := resolve_symbol(c, symbol)
	links.resolved_symbol = resolved_symbol
	if meaning == ast.SYMBOL_VALUE {
		return get_instantiation_expression_type(c, get_type_of_symbol(c, symbol), node, node.data.(ast.Import_Type).type_arguments)
	}
	return get_type_reference_type(c, node, resolved_symbol)
}

get_type_from_type_literal_or_function_or_constructor_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		alias_symbol := get_alias_symbol_for_type_node(c, node)
		members := node.symbol != nil ? get_members_of_symbol(c, node.symbol) : nil
		if node.symbol == nil || (members == nil || len(members.names) == 0) && alias_symbol == nil {
			links.resolved_type = c.empty_type_literal_type
		} else {
			type := create_object_type(c, OF_Anonymous, node.symbol)
			type.alias_symbol = alias_symbol
			type.alias_type_arguments = get_type_arguments_for_alias_symbol(c, alias_symbol)
			if node.kind == .JSDoc_Type_Literal && node.data.(ast.JSDoc_Type_Literal_Data).is_array_type {
				type = create_array_type(c, type)
			}
			links.resolved_type = type
		}
	}
	return links.resolved_type
}

get_alias_symbol_for_type_node :: proc(c: ^Checker, node: ^Node) -> ^Symbol {
	host := node.parent
	for host.kind == .Parenthesized_Type || host.kind == .JSDoc_Type_Expression || host.kind == .Type_Operator && host.data.(ast.Single).op == .Readonly_Keyword {
		host = host.parent
	}
	return ast.is_type_alias(host) ? get_symbol_of_declaration(c, host) : nil
}

get_type_arguments_for_alias_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> []^Type {
	return symbol != nil ? get_local_type_parameters_of_class_or_interface_or_type_alias(c, symbol) : nil
}

is_non_generic_object_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return type.flags & TF_Object != 0 && !is_generic_mapped_type(c, type)
}

is_empty_object_type_or_spreads_into_empty_object :: proc(c: ^Checker, type: ^Type) -> bool {
	return is_empty_object_type(c, type) || type.flags & (TF_Null | TF_Undefined | TF_Boolean_Like | TF_Number_Like | TF_BigInt_Like | TF_String_Like | TF_Enum_Like | TF_Non_Primitive | TF_Index) != 0
}

try_merge_union_of_object_type_and_empty_object :: proc(c: ^Checker, type: ^Type, readonly: bool) -> ^Type {
	if type.flags & TF_Union == 0 { return type }
	types := union_types(type)
	all_empty := true
	for t in types { if !is_empty_object_type_or_spreads_into_empty_object(c, t) { all_empty = false; break } }
	if all_empty {
		for t in types { if is_empty_object_type(c, t) { return t } }
		return c.empty_object_type
	}
	first_type: ^Type
	for t in types { if !is_empty_object_type_or_spreads_into_empty_object(c, t) { first_type = t; break } }
	if first_type == nil { return type }
	for t in types { if t != first_type && !is_empty_object_type_or_spreads_into_empty_object(c, t) { return type } }
	// getAnonymousPartialType
	members := ast.symbol_table_make(c.allocator)
	for prop in get_properties_of_type(c, first_type) {
		if get_declaration_modifier_flags_from_symbol(c, prop) & {.Private, .Protected} != {} {
			// skip privates
		} else if is_spreadable_property(prop) {
			is_setonly_accessor := .Set_Accessor in prop.flags && .Get_Accessor not_in prop.flags
			result := create_symbol(c, {.Property, .Optional}, prop.escaped_name, get_is_late_check_flag(prop) | (readonly ? CF_Readonly : 0))
			rl := get_symbol_links(c, result)
			rl.type = is_setonly_accessor ? c.undefined_type : add_optionality(c, get_type_of_symbol(c, prop), true)
			result.declarations = prop.declarations
			rl.name_type = get_symbol_links(c, prop).name_type
			rl.synthetic_origin = prop
			ast.symbol_table_set(members, prop.escaped_name, result)
		}
	}
	spread := create_anonymous_type(c, first_type.symbol, members, nil, nil, get_index_infos_of_type(c, first_type))
	spread.object_flags |= OF_Object_Literal | OF_Contains_Object_Or_Array_Literal
	return spread
}

@(private = "file")
Spread_Ctx :: struct {
	other:        ^Type,
	symbol:       ^Symbol,
	object_flags: Object_Flags,
	readonly:     bool,
}

get_spread_type :: proc(c: ^Checker, left_in, right_in: ^Type, symbol: ^Symbol, object_flags: Object_Flags, readonly: bool) -> ^Type {
	left, right := left_in, right_in
	if left.flags & TF_Any != 0 || right.flags & TF_Any != 0 { return c.any_type }
	if left.flags & TF_Unknown != 0 || right.flags & TF_Unknown != 0 { return c.unknown_type }
	if left.flags & TF_Never != 0 { return right }
	if right.flags & TF_Never != 0 { return left }
	left = try_merge_union_of_object_type_and_empty_object(c, left, readonly)
	if left.flags & TF_Union != 0 {
		if !check_cross_product_union(c, {left, right}) { return c.error_type }
		ctx := Spread_Ctx{right, symbol, object_flags, readonly}
		return map_type(c, left, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
			x := cast(^Spread_Ctx)data
			return get_spread_type(c, t, x.other, x.symbol, x.object_flags, x.readonly)
		}, &ctx)
	}
	right = try_merge_union_of_object_type_and_empty_object(c, right, readonly)
	if right.flags & TF_Union != 0 {
		if !check_cross_product_union(c, {left, right}) { return c.error_type }
		ctx := Spread_Ctx{left, symbol, object_flags, readonly}
		return map_type(c, right, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
			x := cast(^Spread_Ctx)data
			return get_spread_type(c, x.other, t, x.symbol, x.object_flags, x.readonly)
		}, &ctx)
	}
	if right.flags & (TF_Boolean_Like | TF_Number_Like | TF_BigInt_Like | TF_String_Like | TF_Enum_Like | TF_Non_Primitive | TF_Index) != 0 {
		return left
	}
	if is_generic_object_type(c, left) || is_generic_object_type(c, right) {
		if is_empty_object_type(c, left) { return right }
		if left.flags & TF_Intersection != 0 {
			types := union_types(left)
			last_left := types[len(types) - 1]
			if is_non_generic_object_type(c, last_left) && is_non_generic_object_type(c, right) {
				new_types := make([]^Type, len(types), c.allocator)
				copy(new_types, types[:len(types) - 1])
				new_types[len(types) - 1] = get_spread_type(c, last_left, right, symbol, object_flags, readonly)
				return get_intersection_type(c, new_types)
			}
		}
		return get_intersection_type(c, {left, right})
	}
	members := ast.symbol_table_make(c.allocator)
	skipped_private_members := make(map[string]struct{}, context.temp_allocator)
	index_infos := left == c.empty_object_type ? get_index_infos_of_type(c, right) : get_union_index_infos(c, {left, right})
	for right_prop in get_properties_of_type(c, right) {
		if get_declaration_modifier_flags_from_symbol(c, right_prop) & {.Private, .Protected} != {} {
			skipped_private_members[right_prop.escaped_name] = {}
		} else if is_spreadable_property(right_prop) {
			ast.symbol_table_set(members, right_prop.escaped_name, get_spread_symbol(c, right_prop, readonly))
		}
	}
	for left_prop in get_properties_of_type(c, left) {
		if left_prop.escaped_name in skipped_private_members || !is_spreadable_property(left_prop) { continue }
		if ast.symbol_table_has(members, left_prop.escaped_name) {
			right_prop := ast.symbol_table_get(members, left_prop.escaped_name)
			right_type := get_type_of_symbol(c, right_prop)
			if .Optional in right_prop.flags {
				declarations := make([dynamic]^Node, c.allocator)
				append(&declarations, ..left_prop.declarations[:])
				append(&declarations, ..right_prop.declarations[:])
				flags := Symbol_Flags{.Property} + (left_prop.flags & {.Optional})
				result := create_symbol(c, flags, left_prop.escaped_name)
				left_type := get_type_of_symbol(c, left_prop)
				left_type_without_undefined := remove_missing_or_undefined_type(c, left_type)
				right_type_without_undefined := remove_missing_or_undefined_type(c, right_type)
				rl := get_symbol_links(c, result)
				rl.type = left_type_without_undefined == right_type_without_undefined ? left_type : get_union_type(c, {left_type, right_type_without_undefined}, .Subtype)
				rl.left_spread = left_prop
				rl.right_spread = right_prop
				result.declarations = declarations
				rl.name_type = get_symbol_links(c, left_prop).name_type
				ast.symbol_table_set(members, left_prop.escaped_name, result)
			}
		} else {
			ast.symbol_table_set(members, left_prop.escaped_name, get_spread_symbol(c, left_prop, readonly))
		}
	}
	infos := make([]^Index_Info, len(index_infos), c.allocator)
	for info, i in index_infos { infos[i] = get_index_info_with_readonly(c, info, readonly) }
	spread := create_anonymous_type(c, symbol, members, nil, nil, infos)
	spread.object_flags |= OF_Object_Literal | OF_Contains_Object_Or_Array_Literal | OF_Contains_Spread | object_flags
	return spread
}

is_spreadable_property :: proc(prop: ^Symbol) -> bool {
	for d in prop.declarations {
		if ast.is_private_identifier_class_element_declaration(d) { return false }
	}
	if prop.flags & {.Method, .Get_Accessor, .Set_Accessor} == {} { return true }
	for d in prop.declarations {
		if ast.is_class_like(d.parent) { return false }
	}
	return true
}

get_spread_symbol :: proc(c: ^Checker, prop: ^Symbol, readonly: bool) -> ^Symbol {
	is_setonly_accessor := .Set_Accessor in prop.flags && .Get_Accessor not_in prop.flags
	if !is_setonly_accessor && readonly == is_readonly_symbol(c, prop) { return prop }
	flags := Symbol_Flags{.Property} + (prop.flags & {.Optional})
	result := create_symbol(c, flags, prop.escaped_name, get_is_late_check_flag(prop) | (readonly ? CF_Readonly : 0))
	rl := get_symbol_links(c, result)
	rl.type = is_setonly_accessor ? c.undefined_type : get_type_of_symbol(c, prop)
	result.declarations = prop.declarations
	rl.name_type = get_symbol_links(c, prop).name_type
	rl.synthetic_origin = prop
	return result
}

get_index_info_with_readonly :: proc(c: ^Checker, info: ^Index_Info, readonly: bool) -> ^Index_Info {
	return info.is_readonly != readonly ? create_index_info(c, info.key_type, info.type, readonly, info.declaration, info.components) : info
}

create_literal_type :: proc(c: ^Checker, flags: Type_Flags, value: Literal_Value, symbol: ^Symbol = nil, regular_type: ^Type = nil) -> ^Type {
	type := create_type_with_symbol(c, flags, symbol)
	type.data = Literal_Data{value = value}
	type.regular_type = regular_type != nil ? regular_type : type
	return type
}

get_fresh_type_of_literal_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Freshable != 0 {
		if type.fresh_type == nil {
			fresh_type := create_literal_type(c, type.flags, type.data.(Literal_Data).value, type.symbol, type)
			fresh_type.fresh_type = fresh_type
			type.fresh_type = fresh_type
		}
		return type.fresh_type
	}
	return type
}

get_regular_type_of_literal_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Freshable != 0 { return type.regular_type }
	if type.flags & TF_Union != 0 {
		if type.regular_type == nil {
			type.regular_type = map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_regular_type_of_literal_type(c, t) }, nil)
		}
		return type.regular_type
	}
	return type
}

is_fresh_literal_type :: proc(type: ^Type) -> bool {
	return type.flags & TF_Freshable != 0 && type.fresh_type == type
}

get_string_literal_type :: proc(c: ^Checker, value: string) -> ^Type {
	if t, ok := c.string_literal_types[value]; ok { return t }
	type := create_literal_type(c, TF_String_Literal, value)
	c.string_literal_types[value] = type
	return type
}

get_number_literal_type :: proc(c: ^Checker, value: f64) -> ^Type {
	if t, ok := c.number_literal_types[value]; ok { return t }
	type := create_literal_type(c, TF_Number_Literal, value)
	c.number_literal_types[value] = type
	return type
}

get_big_int_literal_type :: proc(c: ^Checker, value: Pseudo_Big_Int) -> ^Type {
	key := pseudo_big_int_to_string(value)
	if t, ok := c.big_int_literal_types[key]; ok { return t }
	type := create_literal_type(c, TF_BigInt_Literal, value)
	c.big_int_literal_types[key] = type
	return type
}

get_enum_literal_type :: proc(c: ^Checker, value: Evaluated_Value, enum_id: u32, symbol: ^Symbol) -> ^Type {
	key: string
	flags := TF_Enum_Literal
	lv: Literal_Value
	switch v in value {
	case string:
		key = fmt.aprintf("%d@%s", enum_id, v, allocator = c.allocator)
		flags |= TF_String_Literal
		lv = v
	case f64:
		key = fmt.aprintf("%d#%s", enum_id, jsnum.to_string(v), allocator = c.allocator)
		flags |= TF_Number_Literal
		lv = v
	}
	if t, ok := c.enum_literal_types[key]; ok { return t }
	type := create_literal_type(c, flags, lv, symbol)
	c.enum_literal_types[key] = type
	return type
}

get_type_from_literal_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	literal := node.data.(ast.Single).child
	if literal.kind == .Null_Keyword { return c.null_type }
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		links.resolved_type = get_regular_type_of_literal_type(c, check_expression(c, literal))
	}
	return links.resolved_type
}

create_unique_es_symbol_type :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	type := create_type_with_symbol(c, TF_Unique_ES_Symbol, symbol)
	type.data = Unique_Symbol_Data{escaped_name = fmt.aprintf("__@%s@%d", symbol.escaped_name, symbol_id(symbol), allocator = c.allocator)}
	return type
}

is_valid_es_symbol_declaration :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Variable_Declaration:
		return .Const in ast.get_combined_node_flags(node) && node.data.(ast.Variable_Like).name.kind == .Identifier && is_variable_declaration_in_variable_statement(node)
	case .Property_Declaration:
		return ast.has_syntactic_modifier(node, .Readonly) && ast.has_syntactic_modifier(node, .Static)
	case .Property_Signature:
		return ast.has_syntactic_modifier(node, .Readonly)
	}
	return false
}

is_variable_declaration_in_variable_statement :: proc(node: ^Node) -> bool {
	return node.parent != nil && node.parent.kind == .Variable_Declaration_List && node.parent.parent != nil && node.parent.parent.kind == .Variable_Statement
}

get_es_symbol_like_type_for_node :: proc(c: ^Checker, node_in: ^Node) -> ^Type {
	node := node_in
	if ast.is_in_js_file(node) && node.kind == .JSDoc_Type_Expression {
		if host := ast.get_jsdoc_host(node); host != nil {
			v := ast.get_single_variable_of_variable_statement(host)
			node = v != nil ? v : host
		}
	}
	if is_valid_es_symbol_declaration(node) {
		symbol := get_symbol_of_node(c, node)
		if symbol != nil {
			links := get_symbol_links(c, symbol)
			if links.unique_es_symbol_type == nil { links.unique_es_symbol_type = create_unique_es_symbol_type(c, symbol) }
			return links.unique_es_symbol_type
		}
	}
	return c.es_symbol_type
}

is_node_descendant_of :: proc(node, ancestor: ^Node) -> bool {
	for n := node; n != nil; n = n.parent {
		if n == ancestor { return true }
	}
	return false
}

get_this_type :: proc(c: ^Checker, node: ^Node) -> ^Type {
	container := ast.get_this_container(node, false, false)
	parent := container != nil ? container.parent : nil
	if parent != nil && (ast.is_class_like(parent) || parent.kind == .Interface_Declaration) {
		if !ast.is_static(container) && (container.kind != .Constructor || is_node_descendant_of(node, container.data.(ast.Function_Like).body)) {
			return iface(get_declared_type_of_class_or_interface(c, get_symbol_of_declaration(c, parent))).this_type
		}
	}
	if parent != nil && parent.kind == .Object_Literal_Expression && parent.parent.kind == .Binary_Expression && ast.get_assignment_declaration_kind(parent.parent) == .Prototype {
		return iface(get_declared_type_of_class_or_interface(c, get_symbol_of_node(c, parent.parent.data.(ast.Binary).left).parent)).this_type
	}
	// /** @return {this} */ x.prototype.m = function() { ... }
	if .JSDoc in node.flags {
		host := ast.get_host_signature_from_jsdoc(node)
		if host != nil && host.kind == .Function_Expression && host.parent != nil && host.parent.kind == .Binary_Expression && ast.get_assignment_declaration_kind(host.parent) == .Prototype_Property {
			return iface(get_declared_type_of_class_or_interface(c, get_symbol_of_node(c, host.parent.data.(ast.Binary).left).parent)).this_type
		}
	}
	if container != nil && is_js_constructor(c, container) && is_node_descendant_of(node, container.data.(ast.Function_Like).body) {
		return iface(get_declared_type_of_class_or_interface(c, get_symbol_of_declaration(c, container))).this_type
	}
	error(c, node, diag.A_this_type_is_available_only_in_a_non_static_member_of_a_class_or_interface)
	return c.error_type
}

get_type_from_this_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil { links.resolved_type = get_this_type(c, node) }
	return links.resolved_type
}

get_type_from_rest_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	type := node.kind == .Rest_Type ? node.data.(ast.Single).child : node.data.(ast.Variable_Like).type
	element := get_array_element_type_node(type)
	return get_type_from_type_node(c, element != nil ? element : type)
}

get_type_from_named_tuple_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		vl := node.data.(ast.Variable_Like)
		links.resolved_type = vl.dot_dot_dot_token != nil ? get_type_from_rest_type_node(c, node) : add_optionality(c, get_type_from_type_node(c, vl.type), true, vl.question_token != nil)
	}
	return links.resolved_type
}

get_type_from_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	return get_conditional_flow_type_of_type(c, get_type_from_type_node_worker(c, node), node)
}

get_type_from_type_node_worker :: proc(c: ^Checker, node: ^Node) -> ^Type {
	#partial switch node.kind {
	case .Any_Keyword, .JSDoc_All_Type, .JSDoc_Unknown_Type:
		return c.any_type
	case .Unknown_Keyword:
		return c.unknown_type
	case .String_Keyword:
		return c.string_type
	case .Number_Keyword:
		return c.number_type
	case .Big_Int_Keyword:
		return c.bigint_type
	case .Boolean_Keyword:
		return c.boolean_type
	case .Symbol_Keyword:
		return c.es_symbol_type
	case .Void_Keyword:
		return c.void_type
	case .Undefined_Keyword:
		return c.undefined_type
	case .Null_Keyword:
		return c.null_type
	case .Never_Keyword:
		return c.never_type
	case .Object_Keyword:
		return .JavaScript_File in node.flags && !c.no_implicit_any ? c.any_type : c.non_primitive_type
	case .Intrinsic_Keyword:
		return c.intrinsic_marker_type
	case .This_Type, .This_Keyword:
		return get_type_from_this_type_node(c, node)
	case .Literal_Type:
		return get_type_from_literal_type_node(c, node)
	case .Type_Reference, .Expression_With_Type_Arguments:
		return get_type_from_type_reference(c, node)
	case .Type_Predicate:
		return node.data.(ast.Triple).first != nil ? c.void_type : c.boolean_type
	case .Type_Query:
		return get_type_from_type_query_node(c, node)
	case .Array_Type, .Tuple_Type:
		return get_type_from_array_or_tuple_type_node(c, node)
	case .Optional_Type:
		return get_type_from_optional_type_node(c, node)
	case .Union_Type:
		return get_type_from_union_type_node(c, node)
	case .Intersection_Type:
		return get_type_from_intersection_type_node(c, node)
	case .JSDoc_Nullable_Type:
		return get_type_from_jsdoc_nullable_type_node(c, node)
	case .JSDoc_Optional_Type:
		return add_optionality(c, get_type_from_type_node(c, node.data.(ast.Single).child))
	case .Named_Tuple_Member:
		return get_type_from_named_tuple_type_node(c, node)
	case .Parenthesized_Type, .JSDoc_Non_Nullable_Type, .JSDoc_Type_Expression:
		return get_type_from_type_node(c, node.data.(ast.Single).child)
	case .Rest_Type:
		return get_type_from_rest_type_node(c, node)
	case .JSDoc_Variadic_Type:
		return get_type_from_jsdoc_variadic_type(c, node)
	case .Function_Type, .Constructor_Type, .Type_Literal, .JSDoc_Function_Type, .JSDoc_Type_Literal, .JSDoc_Signature:
		return get_type_from_type_literal_or_function_or_constructor_type_node(c, node)
	case .Type_Operator:
		return get_type_from_type_operator_node(c, node)
	case .Indexed_Access_Type:
		return get_type_from_indexed_access_type_node(c, node)
	case .Mapped_Type:
		return get_type_from_mapped_type_node(c, node)
	case .Conditional_Type:
		return get_type_from_conditional_type_node(c, node)
	case .Infer_Type:
		return get_type_from_infer_type_node(c, node)
	case .Template_Literal_Type:
		return get_type_from_template_type_node(c, node)
	case .Import_Type:
		return get_type_from_import_type_node(c, node)
	case .Identifier, .Qualified_Name, .Property_Access_Expression:
		symbol := get_symbol_at_location(c, node)
		return symbol != nil ? get_declared_type_of_symbol(c, symbol) : c.error_type
	}
	return c.error_type
}

// JSDoc type nodes (simplified).
get_type_from_jsdoc_nullable_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	type := get_type_from_type_node(c, node.data.(ast.Single).child)
	return c.strict_null_checks ? get_nullable_type(c, type, TF_Null) : type
}

get_type_from_jsdoc_variadic_type :: proc(c: ^Checker, node: ^Node) -> ^Type {
	type := get_type_from_type_node(c, node.data.(ast.Single).child)
	parent := node.parent
	param_tag := parent != nil ? parent.parent : nil
	if parent != nil && parent.kind == .JSDoc_Type_Expression && param_tag != nil && param_tag.kind == .JSDoc_Parameter_Tag {
		// Else we will add a diagnostic, see check_jsdoc_variadic_type.
		host := ast.get_host_signature_from_jsdoc(param_tag)
		is_callback_tag := param_tag.parent != nil && param_tag.parent.parent != nil && param_tag.parent.parent.kind == .JSDoc_Callback_Tag
		if host != nil || is_callback_tag {
			// Only return an array type if the corresponding parameter is marked as a rest parameter, or if there are no parameters.
			params: []^Node
			if is_callback_tag {
				params = ast.nodes(ast.parameters_of(ast.jsdoc_tag(param_tag.parent.parent).type_expression))
			} else {
				params = ast.nodes(ast.parameters_of(host))
			}
			last_param: ^Node = len(params) > 0 ? params[len(params) - 1] : nil
			symbol := get_parameter_symbol_from_jsdoc(c, param_tag)
			if last_param == nil || symbol != nil && last_param.symbol == symbol && is_rest_parameter_node(last_param) {
				return create_array_type(c, type)
			}
		}
	}
	if parent != nil && parent.kind == .Parameter && parent.parent != nil && parent.parent.kind == .JSDoc_Function_Type {
		return create_array_type(c, type)
	}
	return add_optionality(c, type)
}
