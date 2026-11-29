package checker

// Type references, type alias instantiation, substitution types
// (checker.ts getTypeListId .. getTypeFromTypeQueryNode).

import "core:fmt"
import "core:strings"

import "../ast"
import "../binder"
import diag "../diagnostics"

get_type_list_id :: proc(types: []^Type) -> string {
	if len(types) == 0 { return "" }
	b := strings.builder_make(context.temp_allocator)
	i := 0
	for i < len(types) {
		start_id := types[i].id
		count := 1
		for i + count < len(types) && types[i + count].id == start_id + Type_Id(count) {
			count += 1
		}
		if strings.builder_len(b) > 0 {
			strings.write_byte(&b, ',')
		}
		strings.write_uint(&b, uint(start_id))
		if count > 1 {
			strings.write_byte(&b, ':')
			strings.write_int(&b, count)
		}
		i += count
	}
	return strings.clone(strings.to_string(b))
}

get_alias_id :: proc(alias_symbol: ^Symbol, alias_type_arguments: []^Type) -> string {
	if alias_symbol == nil { return "" }
	if alias_type_arguments != nil {
		return fmt.aprintf("@%d:%s", symbol_id(alias_symbol), get_type_list_id(alias_type_arguments))
	}
	return fmt.aprintf("@%d", symbol_id(alias_symbol))
}

get_propagating_flags_of_types :: proc(types: []^Type, exclude_kinds: Type_Flags = 0) -> Object_Flags {
	result: Object_Flags
	for type in types {
		if exclude_kinds == 0 || type.flags & exclude_kinds == 0 {
			result |= get_object_flags(type)
		}
	}
	return result & OF_Propagating_Flags
}

try_create_type_reference :: proc(c: ^Checker, target: ^Type, type_arguments: []^Type) -> ^Type {
	if len(type_arguments) > 0 && target == c.empty_generic_type {
		return c.unknown_type
	}
	return create_type_reference(c, target, type_arguments)
}

create_type_reference :: proc(c: ^Checker, target: ^Type, type_arguments: []^Type) -> ^Type {
	id := get_type_list_id(type_arguments)
	ti := iface(target)
	type, ok := ti.generic_instantiations[id]
	if !ok {
		type = create_object_type(c, OF_Reference, target.symbol)
		// type_arguments may be a stack slice literal; keep a heap copy
		args: []^Type
		if type_arguments != nil {
			args = make([]^Type, len(type_arguments), c.allocator)
			copy(args, type_arguments)
		}
		type.data = Reference_Data{target = target, resolved_type_arguments = args, resolved_type_arguments_set = true}
		ti.generic_instantiations[strings.clone(id, c.allocator)] = type
		type.object_flags |= args != nil ? get_propagating_flags_of_types(args) : 0
	}
	return type
}

clone_type_reference :: proc(c: ^Checker, source: ^Type) -> ^Type {
	type := create_type_with_symbol(c, source.flags, source.symbol)
	type.object_flags = source.object_flags
	sr := type_ref(source)
	type.data = Reference_Data{target = sr.target, resolved_type_arguments = sr.resolved_type_arguments, resolved_type_arguments_set = sr.resolved_type_arguments_set}
	return type
}

create_deferred_type_reference :: proc(c: ^Checker, target: ^Type, node: ^Node, mapper: ^Type_Mapper = nil, alias_symbol_in: ^Symbol = nil, alias_type_arguments_in: []^Type = nil) -> ^Type {
	alias_symbol := alias_symbol_in
	alias_type_arguments := alias_type_arguments_in
	if alias_symbol == nil {
		alias_symbol = get_alias_symbol_for_type_node(c, node)
		local_alias_type_arguments := get_type_arguments_for_alias_symbol(c, alias_symbol)
		alias_type_arguments = mapper != nil ? instantiate_types(c, local_alias_type_arguments, mapper) : local_alias_type_arguments
	}
	type := create_object_type(c, OF_Reference, target.symbol)
	type.data = Reference_Data{target = target, node = node, mapper = mapper}
	type.alias_symbol = alias_symbol
	type.alias_type_arguments = alias_type_arguments
	return type
}

get_type_arguments :: proc(c: ^Checker, type: ^Type) -> []^Type {
	r := type_ref(type)
	if !r.resolved_type_arguments_set {
		ti := iface(r.target)
		error_args :: proc(c: ^Checker, ti: ^Interface_Data) -> []^Type {
			errs := make([]^Type, len(ti.local_type_parameters), c.allocator)
			for &e in errs { e = c.error_type }
			return concat(ti.outer_type_parameters, errs)
		}
		if !push_type_resolution(c, type, .Resolved_Type_Arguments) {
			return error_args(c, ti)
		}
		node := r.node
		type_arguments: []^Type
		if node == nil {
			type_arguments = nil
		} else if node.kind == .Type_Reference {
			type_arguments = concat(ti.outer_type_parameters, get_effective_type_arguments(c, node, ti.local_type_parameters))
		} else if node.kind == .Array_Type {
			type_arguments = make([]^Type, 1, c.allocator)
			type_arguments[0] = get_type_from_type_node(c, node.data.(ast.Single).child)
		} else {
			elements := node.data.(ast.List_Node).list.nodes
			type_arguments = make([]^Type, len(elements), c.allocator)
			for e, i in elements { type_arguments[i] = get_type_from_type_node(c, e) }
		}
		r = type_ref(type)
		if pop_type_resolution(c) {
			if !r.resolved_type_arguments_set {
				r.resolved_type_arguments = r.mapper != nil ? instantiate_types(c, type_arguments, r.mapper) : type_arguments
				r.resolved_type_arguments_set = true
			}
		} else {
			if !r.resolved_type_arguments_set {
				r.resolved_type_arguments = error_args(c, ti)
				r.resolved_type_arguments_set = true
			}
			if r.target.symbol != nil {
				error(c, r.node != nil ? r.node : c.current_node, diag.Type_arguments_for_0_circularly_reference_themselves, symbol_to_string(c, r.target.symbol))
			} else {
				error(c, r.node != nil ? r.node : c.current_node, diag.Tuple_type_arguments_circularly_reference_themselves)
			}
		}
	}
	return r.resolved_type_arguments
}

get_type_reference_arity :: proc(type: ^Type) -> int {
	return len(iface(type_target(type)).type_parameters)
}

get_type_from_class_or_interface_reference :: proc(c: ^Checker, node: ^Node, symbol: ^Symbol) -> ^Type {
	type := get_declared_type_of_symbol(c, get_merged_symbol(c, symbol))
	ti, is_iface := type.data.(Interface_Data)
	type_parameters := is_iface ? ti.local_type_parameters : nil
	if type_parameters != nil {
		type_args := type_arguments_of(node)
		num_type_arguments := len(type_args)
		min_type_argument_count := get_min_type_argument_count(c, type_parameters)
		is_js := ast.is_in_js_file(node)
		is_js_implicit_any := !c.no_implicit_any && is_js
		if !is_js_implicit_any && (num_type_arguments < min_type_argument_count || num_type_arguments > len(type_parameters)) {
			type_str := type_to_string(c, type, nil, TFF_Write_Array_As_Generic_Type)
			missing_augments_tag := is_js && node.kind == .Expression_With_Type_Arguments && (node.parent == nil || node.parent.kind != .JSDoc_Augments_Tag)
			if min_type_argument_count == len(type_parameters) {
				error(c, node, missing_augments_tag ? diag.Expected_0_type_arguments_provide_these_with_an_extends_tag : diag.Generic_type_0_requires_1_type_argument_s, type_str, itoa(min_type_argument_count), itoa(len(type_parameters)))
			} else {
				error(c, node, missing_augments_tag ? diag.Expected_0_1_type_arguments_provide_these_with_an_extends_tag : diag.Generic_type_0_requires_between_1_and_2_type_arguments, type_str, itoa(min_type_argument_count), itoa(len(type_parameters)))
			}
			if !is_js {
				return c.error_type
			}
		}
		if node.kind == .Type_Reference && is_deferred_type_reference_node(c, node, num_type_arguments != len(type_parameters)) {
			return create_deferred_type_reference(c, type, node, nil)
		}
		type_arguments := concat(ti.outer_type_parameters, fill_missing_type_arguments(c, type_arguments_from_type_reference_node(c, node), type_parameters, min_type_argument_count, is_js))
		return create_type_reference(c, type, type_arguments)
	}
	return check_no_type_arguments(c, node, symbol) ? type : c.error_type
}

get_type_alias_instantiation :: proc(c: ^Checker, symbol: ^Symbol, type_arguments: []^Type, alias_symbol: ^Symbol = nil, alias_type_arguments: []^Type = nil) -> ^Type {
	type := get_declared_type_of_symbol(c, symbol)
	if type == c.intrinsic_marker_type {
		type_kind, ok := intrinsic_type_kind(symbol.escaped_name)
		if ok && len(type_arguments) == 1 {
			return type_kind == .No_Infer ? get_no_infer_type(c, type_arguments[0]) : get_string_mapping_type(c, symbol, type_arguments[0])
		}
	}
	links := get_symbol_links(c, symbol)
	type_parameters := links.type_parameters
	id := concat(get_type_list_id(type_arguments), get_alias_id(alias_symbol, alias_type_arguments))
	instantiation, found := links.instantiations[id]
	if !found {
		instantiation = instantiate_type_with_alias(c, type, create_type_mapper(c, type_parameters, fill_missing_type_arguments(c, type_arguments, type_parameters, get_min_type_argument_count(c, type_parameters), symbol.value_declaration != nil && ast.is_in_js_file(symbol.value_declaration))), alias_symbol, alias_type_arguments)
		links.instantiations[id] = instantiation
	}
	return instantiation
}

Intrinsic_Type_Kind :: enum u8 { Uppercase, Lowercase, Capitalize, Uncapitalize, No_Infer }

intrinsic_type_kind :: proc(name: string) -> (Intrinsic_Type_Kind, bool) {
	switch name {
	case "Uppercase": return .Uppercase, true
	case "Lowercase": return .Lowercase, true
	case "Capitalize": return .Capitalize, true
	case "Uncapitalize": return .Uncapitalize, true
	case "NoInfer": return .No_Infer, true
	}
	return .Uppercase, false
}

get_type_from_type_alias_reference :: proc(c: ^Checker, node: ^Node, symbol: ^Symbol) -> ^Type {
	if get_check_flags(symbol) & CF_Unresolved != 0 {
		type_arguments := type_arguments_from_type_reference_node(c, node)
		id := get_alias_id(symbol, type_arguments)
		et, ok := c.error_types[id]
		if !ok {
			et = create_intrinsic_type(c, TF_Any, "error", 0, concat("alias ", id))
			et.alias_symbol = symbol
			et.alias_type_arguments = type_arguments
			c.error_types[id] = et
		}
		return et
	}
	type := get_declared_type_of_symbol(c, symbol)
	type_parameters := get_symbol_links(c, symbol).type_parameters
	if type_parameters != nil {
		num_type_arguments := len(type_arguments_of(node))
		min_type_argument_count := get_min_type_argument_count(c, type_parameters)
		if num_type_arguments < min_type_argument_count || num_type_arguments > len(type_parameters) {
			if min_type_argument_count == len(type_parameters) {
				error(c, node, diag.Generic_type_0_requires_1_type_argument_s, symbol_to_string(c, symbol), itoa(min_type_argument_count), itoa(len(type_parameters)))
			} else {
				error(c, node, diag.Generic_type_0_requires_between_1_and_2_type_arguments, symbol_to_string(c, symbol), itoa(min_type_argument_count), itoa(len(type_parameters)))
			}
			return c.error_type
		}
		alias_symbol := get_alias_symbol_for_type_node(c, node)
		new_alias_symbol: ^Symbol
		if alias_symbol != nil && (is_local_type_alias(symbol) || !is_local_type_alias(alias_symbol)) { new_alias_symbol = alias_symbol }
		alias_type_arguments: []^Type
		if new_alias_symbol != nil {
			alias_type_arguments = get_type_arguments_for_alias_symbol(c, new_alias_symbol)
		} else if is_type_reference_type(node) {
			as := resolve_type_reference_name(c, node, {.Alias}, true)
			if as != nil && as != c.unknown_symbol {
				resolved := resolve_alias(c, as)
				if resolved != nil && .Type_Alias in resolved.flags {
					new_alias_symbol = resolved
					alias_type_arguments = type_arguments_from_type_reference_node(c, node)
					if alias_type_arguments == nil { alias_type_arguments = make([]^Type, 0, c.allocator) }
				}
			}
		}
		return get_type_alias_instantiation(c, symbol, type_arguments_from_type_reference_node(c, node), new_alias_symbol, alias_type_arguments)
	}
	return check_no_type_arguments(c, node, symbol) ? type : c.error_type
}

is_type_reference_type :: proc(node: ^Node) -> bool {
	return node.kind == .Type_Reference || node.kind == .Expression_With_Type_Arguments
}

is_local_type_alias :: proc(symbol: ^Symbol) -> bool {
	for d in symbol.declarations {
		if d.kind == .Type_Alias_Declaration {
			return get_containing_function(d) != nil
		}
	}
	return false
}

get_containing_function :: proc(node: ^Node) -> ^Node {
	for n := node.parent; n != nil; n = n.parent {
		if ast.is_function_like(n) { return n }
	}
	return nil
}

get_type_reference_name :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Type_Reference:
		return node.data.(ast.Type_Reference).name
	case .Expression_With_Type_Arguments:
		expr := node.data.(ast.Type_Reference).name
		if ast.is_entity_name_expression(expr) {
			return expr
		}
	}
	return nil
}

get_symbol_path :: proc(c: ^Checker, symbol: ^Symbol) -> string {
	return symbol.parent != nil ? concat(get_symbol_path(c, symbol.parent), ".", symbol.escaped_name) : symbol.escaped_name
}

get_unresolved_symbol_for_entity_name :: proc(c: ^Checker, name: ^Node) -> ^Symbol {
	identifier := name
	if name.kind == .Qualified_Name {
		identifier = name.data.(ast.Pair).second
	} else if name.kind == .Property_Access_Expression {
		identifier = name.data.(ast.Access).name
	}
	text := escaped_text_of(identifier)
	if text != "" {
		parent_symbol: ^Symbol
		if name.kind == .Qualified_Name {
			parent_symbol = get_unresolved_symbol_for_entity_name(c, name.data.(ast.Pair).first)
		} else if name.kind == .Property_Access_Expression {
			parent_symbol = get_unresolved_symbol_for_entity_name(c, name.data.(ast.Access).expression)
		}
		path := parent_symbol != nil ? concat(get_symbol_path(c, parent_symbol), ".", text) : text
		result, ok := c.unresolved_symbols[path]
		if !ok {
			result = create_symbol(c, {.Type_Alias}, text, CF_Unresolved)
			c.unresolved_symbols[path] = result
			result.parent = parent_symbol
			get_symbol_links(c, result).declared_type = c.unresolved_type
		}
		return result
	}
	return c.unknown_symbol
}

resolve_type_reference_name :: proc(c: ^Checker, type_reference: ^Node, meaning: Symbol_Flags, ignore_errors := false) -> ^Symbol {
	name := get_type_reference_name(type_reference)
	if name == nil {
		return c.unknown_symbol
	}
	symbol := resolve_entity_name(c, name, meaning, ignore_errors)
	if symbol != nil && symbol != c.unknown_symbol { return symbol }
	return ignore_errors ? c.unknown_symbol : get_unresolved_symbol_for_entity_name(c, name)
}

get_type_reference_type :: proc(c: ^Checker, node: ^Node, symbol_in: ^Symbol) -> ^Type {
	symbol := symbol_in
	if symbol == c.unknown_symbol {
		return c.error_type
	}
	if e := get_expando_symbol(c, symbol); e != nil { symbol = e }
	if symbol.flags & {.Class, .Interface} != {} {
		return get_type_from_class_or_interface_reference(c, node, symbol)
	}
	if .Type_Alias in symbol.flags {
		return get_type_from_type_alias_reference(c, node, symbol)
	}
	res := try_get_declared_type_of_symbol(c, symbol)
	if res != nil {
		return check_no_type_arguments(c, node, symbol) ? get_regular_type_of_literal_type(c, res) : c.error_type
	}
	if symbol.flags & ast.SYMBOL_VALUE != {} && is_jsdoc_type_reference(node) {
		if jsdoc_type := get_type_from_jsdoc_value_reference(c, node, symbol); jsdoc_type != nil {
			return jsdoc_type
		}
		// Resolve the type reference as a Type for the purpose of reporting errors.
		resolve_type_reference_name(c, node, ast.SYMBOL_TYPE)
		return get_type_of_symbol(c, symbol)
	}
	return c.error_type
}

is_jsdoc_type_reference :: proc(node: ^Node) -> bool {
	return .JSDoc in node.flags && (node.kind == .Type_Reference || node.kind == .Import_Type)
}

// get_type_from_jsdoc_value_reference: a JSDoc TypeReference may be to a
// value, but resolve it as a type anyway (e.g. import('./b').ConstructorFunction).
get_type_from_jsdoc_value_reference :: proc(c: ^Checker, node: ^Node, symbol: ^Symbol) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_jsdoc_type == nil {
		value_type := get_type_of_symbol(c, symbol)
		type_type := value_type
		if symbol.value_declaration != nil {
			is_import_type_with_qualifier := node.kind == .Import_Type && node.data.(ast.Import_Type).qualifier != nil
			if value_type.symbol != nil && value_type.symbol != symbol && is_import_type_with_qualifier {
				type_type = get_type_reference_type(c, node, value_type.symbol)
			}
		}
		links.resolved_jsdoc_type = type_type
	}
	return links.resolved_jsdoc_type
}

// get_expando_symbol: TS getExpandoSymbol.
get_expando_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol {
	decl := symbol.value_declaration
	if decl == nil || !ast.is_in_js_file(decl) || .Type_Alias in symbol.flags || get_expando_initializer(decl, false) != nil {
		return nil
	}
	init := decl.kind == .Variable_Declaration ? get_declared_expando_initializer(decl) : binder.get_assigned_expando_initializer(decl)
	if init != nil {
		if init_symbol := get_symbol_of_node(c, init); init_symbol != nil {
			return merge_js_symbols(c, init_symbol, symbol)
		}
	}
	return nil
}

is_jsdoc_index_signature :: proc(node: ^Node) -> bool {
	if node.kind != .Type_Reference { return false }
	d := node.data.(ast.Type_Reference)
	if d.name.kind != .Identifier || ast.identifier_text(d.name) != "Object" { return false }
	args := ast.nodes(d.type_arguments)
	return len(args) == 2 && (args[0].kind == .String_Keyword || args[0].kind == .Number_Keyword)
}

// get_intended_type_from_jsdoc_type_reference: TS getIntendedTypeFromJSDocTypeReference.
get_intended_type_from_jsdoc_type_reference :: proc(c: ^Checker, node: ^Node) -> ^Type {
	if node.kind != .Type_Reference { return nil }
	d := node.data.(ast.Type_Reference)
	if d.name.kind != .Identifier { return nil }
	type_args := ast.nodes(d.type_arguments)
	switch ast.identifier_text(d.name) {
	case "String": check_no_type_arguments(c, node); return c.string_type
	case "Number": check_no_type_arguments(c, node); return c.number_type
	case "BigInt": check_no_type_arguments(c, node); return c.bigint_type
	case "Boolean": check_no_type_arguments(c, node); return c.boolean_type
	case "Void": check_no_type_arguments(c, node); return c.void_type
	case "Undefined": check_no_type_arguments(c, node); return c.undefined_type
	case "Null": check_no_type_arguments(c, node); return c.null_type
	case "Function", "function": check_no_type_arguments(c, node); return c.global_function_type
	case "array": return len(type_args) == 0 && !c.no_implicit_any ? c.any_array_type : nil
	case "promise": return len(type_args) == 0 && !c.no_implicit_any ? create_promise_type(c, c.any_type) : nil
	case "Object":
		if len(type_args) == 2 {
			if is_jsdoc_index_signature(node) {
				indexed := get_type_from_type_node(c, type_args[0])
				target := get_type_from_type_node(c, type_args[1])
				index_infos: []^Index_Info
				if indexed == c.string_type || indexed == c.number_type {
					index_infos = make([]^Index_Info, 1, c.allocator)
					index_infos[0] = create_index_info(c, indexed, target, false)
				}
				return create_anonymous_type(c, nil, c.empty_symbols, nil, nil, index_infos)
			}
			return c.any_type
		}
		check_no_type_arguments(c, node)
		return !c.no_implicit_any ? c.any_type : nil
	}
	return nil
}

get_no_infer_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return is_no_infer_target_type(c, type) ? get_or_create_substitution_type(c, type, c.unknown_type) : type
}

is_no_infer_target_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Union_Or_Intersection != 0 {
		for t in union_types(type) { if is_no_infer_target_type(c, t) { return true } }
		return false
	}
	if type.flags & TF_Substitution != 0 {
		return !is_no_infer_type(type) && is_no_infer_target_type(c, type.data.(Substitution_Data).base_type)
	}
	if type.flags & TF_Object != 0 { return !is_empty_anonymous_object_type(c, type) }
	if type.flags & (TF_Instantiable & ~TF_Substitution) != 0 { return !is_pattern_literal_type(c, type) }
	return false
}

is_no_infer_type :: proc(type: ^Type) -> bool {
	return type.flags & TF_Substitution != 0 && type.data.(Substitution_Data).constraint.flags & TF_Unknown != 0
}

get_substitution_type :: proc(c: ^Checker, base_type: ^Type, constraint: ^Type) -> ^Type {
	if constraint.flags & TF_Any_Or_Unknown != 0 || constraint == base_type || base_type.flags & TF_Any != 0 {
		return base_type
	}
	return get_or_create_substitution_type(c, base_type, constraint)
}

get_or_create_substitution_type :: proc(c: ^Checker, base_type: ^Type, constraint: ^Type) -> ^Type {
	id := fmt.aprintf("%d>%d", base_type.id, constraint.id, allocator = c.allocator)
	if cached, ok := c.substitution_types[id]; ok {
		return cached
	}
	result := create_type(c, TF_Substitution)
	result.data = Substitution_Data{base_type = base_type, constraint = constraint}
	c.substitution_types[id] = result
	return result
}

get_substitution_intersection :: proc(c: ^Checker, substitution_type: ^Type) -> ^Type {
	sd := substitution_type.data.(Substitution_Data)
	return is_no_infer_type(substitution_type) ? sd.base_type : get_intersection_type(c, {sd.constraint, sd.base_type})
}

is_unary_tuple_type_node :: proc(node: ^Node) -> bool {
	return node.kind == .Tuple_Type && ast.list_len(node.data.(ast.List_Node).list) == 1
}

get_implied_constraint :: proc(c: ^Checker, type: ^Type, check_node, extends_node: ^Node) -> ^Type {
	if is_unary_tuple_type_node(check_node) && is_unary_tuple_type_node(extends_node) {
		return get_implied_constraint(c, type, check_node.data.(ast.List_Node).list.nodes[0], extends_node.data.(ast.List_Node).list.nodes[0])
	}
	if get_actual_type_variable(c, get_type_from_type_node(c, check_node)) == get_actual_type_variable(c, type) {
		return get_type_from_type_node(c, extends_node)
	}
	return nil
}

get_conditional_flow_type_of_type :: proc(c: ^Checker, type: ^Type, node_in: ^Node) -> ^Type {
	node := node_in
	constraints: [dynamic]^Type
	covariant := true
	for node != nil && !ast.is_statement(node) && node.kind != .JSDoc {
		parent := node.parent
		if parent == nil { break }
		if parent.kind == .Parameter {
			covariant = !covariant
		}
		if (covariant || type.flags & TF_Type_Variable != 0) && parent.kind == .Conditional_Type && node == parent.data.(ast.Conditional_Type).true_type {
			ct := parent.data.(ast.Conditional_Type)
			constraint := get_implied_constraint(c, type, ct.check_type, ct.extends_type)
			if constraint != nil {
				if constraints == nil { constraints = make([dynamic]^Type, c.allocator) }
				append(&constraints, constraint)
			}
		} else if type.flags & TF_Type_Parameter != 0 && parent.kind == .Mapped_Type && parent.data.(ast.Mapped_Type).name_type == nil && node == parent.data.(ast.Mapped_Type).type {
			mapped_type := get_type_from_type_node(c, parent)
			if get_type_parameter_from_mapped_type(c, mapped_type) == get_actual_type_variable(c, type) {
				type_parameter := get_homomorphic_type_variable(c, mapped_type)
				if type_parameter != nil {
					constraint := get_constraint_of_type_parameter(c, type_parameter)
					if constraint != nil && every_type(c, constraint, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_array_or_tuple_type(c, t) }) {
						if constraints == nil { constraints = make([dynamic]^Type, c.allocator) }
						append(&constraints, get_union_type(c, {c.number_type, c.numeric_string_type}))
					}
				}
			}
		}
		node = parent
	}
	return constraints != nil ? get_substitution_type(c, type, get_intersection_type(c, constraints[:])) : type
}

check_no_type_arguments :: proc(c: ^Checker, node: ^Node, symbol: ^Symbol = nil) -> bool {
	if len(type_arguments_of(node)) > 0 || node.kind == .Type_Reference && node.data.(ast.Type_Reference).type_arguments != nil {
		name: string
		if symbol != nil {
			name = symbol_to_string(c, symbol)
		} else if node.kind == .Type_Reference {
			name = declaration_name_to_string(node.data.(ast.Type_Reference).name)
		} else {
			name = "(anonymous)"
		}
		error(c, node, diag.Type_0_is_not_generic, name)
		return false
	}
	return true
}

get_type_from_type_reference :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		if is_const_type_reference(node) && is_assertion_expression(node.parent) {
			links.resolved_symbol = c.unknown_symbol
			links.resolved_type = check_expression_cached(c, assertion_expression_of(node.parent))
			return links.resolved_type
		}
		meaning := ast.SYMBOL_TYPE
		symbol: ^Symbol
		type: ^Type
		if is_jsdoc_type_reference(node) {
			type = get_intended_type_from_jsdoc_type_reference(c, node)
			if type == nil {
				symbol = resolve_type_reference_name(c, node, meaning, true)
				if symbol == c.unknown_symbol {
					symbol = resolve_type_reference_name(c, node, meaning + ast.SYMBOL_VALUE)
				} else {
					resolve_type_reference_name(c, node, meaning) // Resolve again to mark errors, if any
				}
				type = get_type_reference_type(c, node, symbol)
			}
		}
		if type == nil {
			symbol = resolve_type_reference_name(c, node, meaning)
			type = get_type_reference_type(c, node, symbol)
		}
		links.resolved_symbol = symbol
		links.resolved_type = type
	}
	return links.resolved_type
}

assertion_expression_of :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Type_Assertion_Expression:
		return node.data.(ast.Pair).second
	case .As_Expression, .Satisfies_Expression:
		return node.data.(ast.Pair).first
	}
	return nil
}

type_arguments_from_type_reference_node :: proc(c: ^Checker, node: ^Node) -> []^Type {
	args := type_arguments_of(node)
	if args == nil { return nil }
	result := make([]^Type, len(args), c.allocator)
	for a, i in args { result[i] = get_type_from_type_node(c, a) }
	return result
}

get_type_from_type_query_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		type := check_expression_with_type_arguments(c, node)
		links.resolved_type = get_regular_type_of_literal_type(c, get_widened_type(c, type))
	}
	return links.resolved_type
}
