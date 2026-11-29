package checker

// Types of declarations and symbols, part 1: checker.ts isLibType ..
// getTypeOfVariableOrParameterOrProperty (resolution stack, binding
// patterns, variable-like declarations, JS assignment declarations).

import "core:strings"

import "../ast"
import "../program"
import "../binder"
import diag "../diagnostics"

// ---------------------------------------------------------------------------
// Synthetic nodes (TS factory / parseNodeFactory nodes created by the checker)

new_synthetic_node :: proc(c: ^Checker, kind: ast.Kind, data: ast.Node_Data, pos := -1, end := -1, synthesized := true) -> ^Node {
	n := new(Node, c.allocator)
	n.kind = kind
	n.data = data
	n.pos = pos
	n.end = end
	if synthesized { n.flags += {.Synthesized} }
	return n
}

create_synthetic_identifier :: proc(c: ^Checker, text: string) -> ^Node {
	return new_synthetic_node(c, .Identifier, ast.Identifier{text = text})
}

create_synthetic_property_access :: proc(c: ^Checker, expression: ^Node, name: string) -> ^Node {
	is_private := strings.has_prefix(name, "#")
	name_node := is_private ? new_synthetic_node(c, .Private_Identifier, ast.Literal{text = name}) : create_synthetic_identifier(c, name)
	n := new_synthetic_node(c, .Property_Access_Expression, ast.Access{expression = expression, name = name_node})
	name_node.parent = n
	return n
}

// ---------------------------------------------------------------------------

is_lib_type :: proc(c: ^Checker, type: ^Type) -> bool {
	symbol := get_object_flags(type) & OF_Reference != 0 ? type_target(type).symbol : type.symbol
	if is_tuple_type(type) { return true }
	if symbol == nil { return false }
	for decl in symbol.declarations {
		if program.is_source_file_default_library(c.program, ast.get_source_file_of_node(decl)) { return true }
	}
	return false
}

format_union_types :: proc(c: ^Checker, types: []^Type, expanding_enum: bool) -> []^Type {
	result := make([dynamic]^Type, c.allocator)
	flags: Type_Flags
	for i := 0; i < len(types); i += 1 {
		t := types[i]
		flags |= t.flags
		if t.flags & TF_Nullable == 0 {
			// TS tests `t.flags | TypeFlags.EnumLike`, which is always truthy
			if t.flags & TF_Boolean_Literal != 0 || !expanding_enum {
				base_type := t.flags & TF_Boolean_Literal != 0 ? c.boolean_type : get_base_type_of_enum_like_type(c, t)
				if base_type.flags & TF_Union != 0 {
					btypes := base_type.data.(Union_Data).types
					count := len(btypes)
					if i + count <= len(types) && get_regular_type_of_literal_type(c, types[i + count - 1]) == get_regular_type_of_literal_type(c, btypes[count - 1]) {
						append(&result, base_type)
						i += count - 1
						continue
					}
				}
			}
			append(&result, t)
		}
	}
	if flags & TF_Null != 0 { append(&result, c.null_type) }
	if flags & TF_Undefined != 0 { append(&result, c.undefined_type) }
	return result[:]
}

visibility_to_string :: proc(flags: ast.Modifier_Flags) -> string {
	if flags == {.Private} { return "private" }
	if flags == {.Protected} { return "protected" }
	return "public"
}

get_type_alias_for_type_literal :: proc(c: ^Checker, type: ^Type) -> ^Symbol {
	if type.symbol != nil && .Type_Literal in type.symbol.flags && len(type.symbol.declarations) > 0 {
		node := walk_up_parenthesized_types(type.symbol.declarations[0].parent)
		if node.kind == .Type_Alias_Declaration {
			return get_symbol_of_declaration(c, node)
		}
	}
	return nil
}

walk_up_parenthesized_types :: proc(node: ^Node) -> ^Node {
	node := node
	for node != nil && node.kind == .Parenthesized_Type { node = node.parent }
	return node
}

is_top_level_in_external_module_augmentation :: proc(node: ^Node) -> bool {
	return node != nil && node.parent != nil && node.parent.kind == .Module_Block && is_external_module_augmentation(node.parent.parent)
}

is_external_module_augmentation :: proc(node: ^Node) -> bool {
	return ast.is_ambient_module(node) && ast.is_module_augmentation_external(ast.get_source_file_of_node(node), node)
}

is_default_binding_context :: proc(location: ^Node) -> bool {
	return location.kind == .Source_File || ast.is_ambient_module(location)
}

is_declaration_visible :: proc(c: ^Checker, node: ^Node) -> bool {
	if node == nil { return false }
	links := get_node_links(c, node)
	if v, ok := links.is_visible.?; ok { return v }
	v := determine_if_declaration_is_visible(c, node)
	links.is_visible = v
	return v
}

@(private = "file")
determine_if_declaration_is_visible :: proc(c: ^Checker, node: ^Node) -> bool {
	#partial switch node.kind {
	case .Binding_Element:
		return is_declaration_visible(c, node.parent.parent)
	case .Variable_Declaration, .Module_Declaration, .Class_Declaration, .Interface_Declaration, .Type_Alias_Declaration,
	     .Function_Declaration, .Enum_Declaration, .Import_Equals_Declaration:
		if node.kind == .Variable_Declaration {
			name := ast.node_name(node)
			if ast.is_binding_pattern(name) && ast.list_len(name.data.(ast.List_Node).list) == 0 { return false }
		}
		if is_external_module_augmentation(node) { return true }
		parent := get_declaration_container(node)
		if .Export not_in get_combined_modifier_flags_cached(c, node) &&
		   !(node.kind != .Import_Equals_Declaration && parent.kind != .Source_File && .Ambient in parent.flags) {
			return is_global_source_file(parent)
		}
		return is_declaration_visible(c, parent)
	case .Property_Declaration, .Property_Signature, .Get_Accessor, .Set_Accessor, .Method_Declaration, .Method_Signature,
	     .Constructor, .Construct_Signature, .Call_Signature, .Index_Signature, .Parameter, .Module_Block, .Function_Type,
	     .Constructor_Type, .Type_Literal, .Type_Reference, .Array_Type, .Tuple_Type, .Union_Type, .Intersection_Type,
	     .Parenthesized_Type, .Named_Tuple_Member:
		#partial switch node.kind {
		case .Property_Declaration, .Property_Signature, .Get_Accessor, .Set_Accessor, .Method_Declaration, .Method_Signature:
			if get_effective_modifier_flags(node) & {.Private, .Protected} != {} { return false }
		}
		return is_declaration_visible(c, node.parent)
	case .Import_Clause, .Namespace_Import, .Import_Specifier:
		return false
	case .Type_Parameter, .Source_File, .Namespace_Export_Declaration:
		return true
	case .Export_Assignment:
		return false
	}
	return false
}

collect_linked_aliases :: proc(c: ^Checker, node: ^Node, set_visibility := false) -> [dynamic]^Node {
	export_symbol: ^Symbol
	all := ast.SYMBOL_VALUE + ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE + {.Alias}
	if node.kind != .String_Literal && node.parent != nil && node.parent.kind == .Export_Assignment {
		export_symbol = resolve_name(c, node, escaped_text_of(node), all, nil, false, false, node)
	} else if node.parent.kind == .Export_Specifier {
		export_symbol = get_target_of_export_specifier(c, node.parent, all)
	}
	result: [dynamic]^Node
	if export_symbol != nil {
		visited := make(map[^Symbol]struct{}, context.temp_allocator)
		visited[export_symbol] = {}
		build_visible_node_list(c, export_symbol.declarations[:], set_visibility, &result, &visited)
	}
	return result
}

@(private = "file")
build_visible_node_list :: proc(c: ^Checker, declarations: []^Node, set_visibility: bool, result: ^[dynamic]^Node, visited: ^map[^Symbol]struct{}) {
	for declaration in declarations {
		result_node := get_any_import_syntax(declaration)
		if result_node == nil { result_node = declaration }
		if set_visibility {
			get_node_links(c, declaration).is_visible = true
		} else {
			if result^ == nil { result^ = make([dynamic]^Node, c.allocator) }
			append_unique(result, result_node)
		}
		if declaration.kind == .Import_Equals_Declaration && declaration.data.(ast.Declaration).body.kind != .External_Module_Reference {
			first_identifier := get_first_identifier(declaration.data.(ast.Declaration).body)
			import_symbol := resolve_name(c, declaration, escaped_text_of(first_identifier), ast.SYMBOL_VALUE + ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE, nil, false)
			if import_symbol != nil && import_symbol not_in visited^ {
				visited[import_symbol] = {}
				build_visible_node_list(c, import_symbol.declarations[:], set_visibility, result, visited)
			}
		}
	}
}

// ---------------------------------------------------------------------------
// The type resolution stack (cycle detection)

push_type_resolution :: proc(c: ^Checker, target: Type_System_Entity, property_name: Type_System_Property_Name) -> bool {
	start := find_resolution_cycle_start_index(c, target, property_name)
	if start >= 0 {
		for i in start ..< len(c.resolution_targets) {
			c.resolution_results[i] = false
		}
		return false
	}
	append(&c.resolution_targets, target)
	append(&c.resolution_results, true)
	append(&c.resolution_property_names, property_name)
	return true
}

find_resolution_cycle_start_index :: proc(c: ^Checker, target: Type_System_Entity, property_name: Type_System_Property_Name) -> int {
	for i := len(c.resolution_targets) - 1; i >= c.resolution_start; i -= 1 {
		if resolution_target_has_property(c, c.resolution_targets[i], c.resolution_property_names[i]) {
			return -1
		}
		if c.resolution_targets[i] == target && c.resolution_property_names[i] == property_name {
			return i
		}
	}
	return -1
}

resolution_target_has_property :: proc(c: ^Checker, target: Type_System_Entity, property_name: Type_System_Property_Name) -> bool {
	switch property_name {
	case .Type:
		return get_symbol_links(c, target.(^Symbol)).type != nil
	case .Declared_Type:
		return get_symbol_links(c, target.(^Symbol)).declared_type != nil
	case .Resolved_Base_Constructor_Type:
		return target.(^Type).data.(Interface_Data).resolved_base_constructor_type != nil
	case .Resolved_Return_Type:
		return target.(^Signature).resolved_return_type != nil
	case .Immediate_Base_Constraint:
		return target.(^Type).immediate_base_constraint != nil
	case .Resolved_Type_Arguments:
		return type_ref(target.(^Type)).resolved_type_arguments_set
	case .Resolved_Base_Types:
		return target.(^Type).data.(Interface_Data).base_types_resolved
	case .Write_Type:
		return get_symbol_links(c, target.(^Symbol)).write_type != nil
	case .Parameter_Initializer_Contains_Undefined:
		_, ok := get_node_links(c, target.(^Node)).parameter_initializer_contains_undefined.?
		return ok
	}
	return false
}

pop_type_resolution :: proc(c: ^Checker) -> bool {
	pop(&c.resolution_targets)
	pop(&c.resolution_property_names)
	return pop(&c.resolution_results)
}

get_declaration_container :: proc(node: ^Node) -> ^Node {
	for n := ast.get_root_declaration(node); n != nil; n = n.parent {
		#partial switch n.kind {
		case .Variable_Declaration, .Variable_Declaration_List, .Import_Specifier, .Named_Imports, .Namespace_Import, .Import_Clause:
			continue
		}
		return n.parent
	}
	return nil
}

get_type_of_prototype_property :: proc(c: ^Checker, prototype: ^Symbol) -> ^Type {
	class_type := get_declared_type_of_symbol(c, get_parent_of_symbol(c, prototype))
	tps := class_type.data.(Interface_Data).type_parameters
	if len(tps) > 0 {
		args := make([]^Type, len(tps), c.allocator)
		for &a in args { a = c.any_type }
		return create_type_reference(c, class_type, args)
	}
	return class_type
}

get_type_of_property_of_type :: proc(c: ^Checker, type: ^Type, name: string) -> ^Type {
	prop := get_property_of_type(c, type, name)
	return prop != nil ? get_type_of_symbol(c, prop) : nil
}

get_type_of_property_or_index_signature_of_type :: proc(c: ^Checker, type: ^Type, name: string) -> ^Type {
	if t := get_type_of_property_of_type(c, type, name); t != nil { return t }
	if info := get_applicable_index_info_for_name(c, type, name); info != nil && info.type != nil {
		return add_optionality(c, info.type, true, true)
	}
	return nil
}

is_type_any :: proc(type: ^Type) -> bool {
	return type != nil && type.flags & TF_Any != 0
}

is_error_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return type == c.error_type || type.flags & TF_Any != 0 && type.alias_symbol != nil
}

get_type_for_binding_element_parent :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	if check_mode != CM_Normal {
		return get_type_for_variable_like_declaration(c, node, false, check_mode)
	}
	symbol := get_symbol_of_declaration(c, node)
	if symbol != nil {
		if t := get_symbol_links(c, symbol).type; t != nil { return t }
	}
	return get_type_for_variable_like_declaration(c, node, false, check_mode)
}

get_rest_type :: proc(c: ^Checker, source_in: ^Type, properties: []^Node, symbol: ^Symbol) -> ^Type {
	source := filter_type(c, source_in, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return t.flags & TF_Nullable == 0 })
	if source.flags & TF_Never != 0 {
		return c.empty_object_type
	}
	if source.flags & TF_Union != 0 {
		Rest_Args :: struct { properties: []^Node, symbol: ^Symbol }
		args := Rest_Args{properties, symbol}
		return map_type(c, source, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
			a := cast(^Rest_Args)data
			return get_rest_type(c, t, a.properties, a.symbol)
		}, &args)
	}
	key_types := make([]^Type, len(properties), c.allocator)
	for p, i in properties { key_types[i] = get_literal_type_from_property_name(c, p) }
	omit_key_type := get_union_type(c, key_types)

	spreadable_properties := make([dynamic]^Symbol, c.allocator)
	unspreadable_to_rest_keys := make([dynamic]^Type, c.allocator)
	for prop in get_properties_of_type(c, source) {
		literal_type_from_property := get_literal_type_from_property(c, prop, TF_String_Or_Number_Literal_Or_Unique)
		if !is_type_assignable_to(c, literal_type_from_property, omit_key_type) &&
		   get_declaration_modifier_flags_from_symbol(c, prop) & {.Private, .Protected} == {} &&
		   is_spreadable_property(prop) {
			append(&spreadable_properties, prop)
		} else {
			append(&unspreadable_to_rest_keys, literal_type_from_property)
		}
	}
	if is_generic_object_type(c, source) || is_generic_index_type(c, omit_key_type) {
		if len(unspreadable_to_rest_keys) > 0 {
			all := make([dynamic]^Type, c.allocator)
			append(&all, omit_key_type)
			append(&all, ..unspreadable_to_rest_keys[:])
			omit_key_type = get_union_type(c, all[:])
		}
		if omit_key_type.flags & TF_Never != 0 {
			return source
		}
		omit_type_alias := get_global_omit_symbol(c)
		if omit_type_alias == nil {
			return c.error_type
		}
		return get_type_alias_instantiation(c, omit_type_alias, {source, omit_key_type})
	}
	members := ast.symbol_table_make(c.allocator)
	for prop in spreadable_properties {
		ast.symbol_table_set(members, prop.escaped_name, get_spread_symbol(c, prop, false))
	}
	result := create_anonymous_type(c, symbol, members, nil, nil, get_index_infos_of_type(c, source))
	result.object_flags |= OF_Object_Rest_Type
	return result
}

is_generic_type_with_undefined_constraint :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Instantiable == 0 { return false }
	bc := get_base_constraint_of_type(c, type)
	return maybe_type_of_kind(c, bc != nil ? bc : c.unknown_type, TF_Undefined)
}

get_non_undefined_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	type_or_constraint := type
	if some_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_generic_type_with_undefined_constraint(c, t) }) {
		type_or_constraint = map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type {
			return t.flags & TF_Instantiable != 0 ? get_base_constraint_or_type(c, t) : t
		})
	}
	return get_type_with_facts(c, type_or_constraint, TFA_NE_Undefined)
}

// get_flow_type_of_destructuring: the control flow type of a destructuring
// declaration or assignment, via a synthetic element access `obj["x"]`.
get_flow_type_of_destructuring :: proc(c: ^Checker, node: ^Node, declared_type: ^Type) -> ^Type {
	reference := get_synthetic_element_access(c, node)
	return reference != nil ? get_flow_type_of_reference(c, reference, declared_type) : declared_type
}

get_synthetic_element_access :: proc(c: ^Checker, node: ^Node) -> ^Node {
	parent_access := get_parent_element_access(c, node)
	if parent_access != nil && parent_access.flow_node != nil {
		prop_name, ok := get_destructuring_property_name(c, node)
		if ok {
			literal := new_synthetic_node(c, .String_Literal, ast.Literal{text = prop_name}, node.pos, node.end, false)
			lhs_expr := parent_access
			if !ast.is_left_hand_side_expression(parent_access) {
				lhs_expr = new_synthetic_node(c, .Parenthesized_Expression, ast.Single{child = parent_access}, -1, -1, false)
			}
			result := new_synthetic_node(c, .Element_Access_Expression, ast.Access{expression = lhs_expr, name = literal}, node.pos, node.end, false)
			literal.parent = result
			result.parent = node
			if lhs_expr != parent_access {
				lhs_expr.parent = result
			}
			result.flow_node = parent_access.flow_node
			return result
		}
	}
	return nil
}

get_parent_element_access :: proc(c: ^Checker, node: ^Node) -> ^Node {
	ancestor := node.parent.parent
	#partial switch ancestor.kind {
	case .Binding_Element, .Property_Assignment:
		return get_synthetic_element_access(c, ancestor)
	case .Array_Literal_Expression:
		return get_synthetic_element_access(c, node.parent)
	case .Variable_Declaration:
		return ast.initializer(ancestor)
	case .Binary_Expression:
		return ancestor.data.(ast.Binary).right
	}
	return nil
}

get_destructuring_property_name :: proc(c: ^Checker, node: ^Node) -> (string, bool) {
	parent := node.parent
	if node.kind == .Binding_Element && parent.kind == .Object_Binding_Pattern {
		return get_literal_property_name_text(c, specifier_property_name_or_name(node))
	}
	if node.kind == .Property_Assignment || node.kind == .Shorthand_Property_Assignment {
		return get_literal_property_name_text(c, ast.node_name(node))
	}
	return itoa(index_of(parent.data.(ast.List_Node).list.nodes, node)), true
}

get_literal_property_name_text :: proc(c: ^Checker, name: ^Node) -> (string, bool) {
	type := get_literal_type_from_property_name(c, name)
	if type.flags & (TF_String_Literal | TF_Number_Literal) != 0 {
		return literal_value_to_string(type.data.(Literal_Data).value), true
	}
	return "", false
}

get_type_for_binding_element :: proc(c: ^Checker, declaration: ^Node) -> ^Type {
	check_mode := declaration.data.(ast.Variable_Like).dot_dot_dot_token != nil ? CM_Rest_Binding_Element : CM_Normal
	parent_type := get_type_for_binding_element_parent(c, declaration.parent.parent, check_mode)
	return parent_type != nil ? get_binding_element_type_from_parent_type(c, declaration, parent_type, false) : nil
}

get_binding_element_type_from_parent_type :: proc(c: ^Checker, declaration: ^Node, parent_type_in: ^Type, no_tuple_bounds_check: bool) -> ^Type {
	parent_type := parent_type_in
	if is_type_any(parent_type) {
		return parent_type
	}
	pattern := declaration.parent
	decl := declaration.data.(ast.Variable_Like)
	if c.strict_null_checks && .Ambient in declaration.flags && ast.is_part_of_parameter_declaration(declaration) {
		parent_type = get_non_nullable_type(c, parent_type)
	} else if c.strict_null_checks && ast.initializer(pattern.parent) != nil && !has_type_facts(c, get_type_of_initializer(c, ast.initializer(pattern.parent)), TFA_EQ_Undefined) {
		parent_type = get_type_with_facts(c, parent_type, TFA_NE_Undefined)
	}
	access_flags := AF_Expression_Position | (no_tuple_bounds_check || has_default_value(declaration) ? AF_Allow_Missing : AF_None)
	type: ^Type
	elements := pattern.data.(ast.List_Node).list.nodes
	if pattern.kind == .Object_Binding_Pattern {
		if decl.dot_dot_dot_token != nil {
			parent_type = get_reduced_type(c, parent_type)
			if parent_type.flags & TF_Unknown != 0 || !is_valid_spread_type(c, parent_type) {
				error(c, declaration, diag.Rest_types_may_only_be_created_from_object_types)
				return c.error_type
			}
			literal_members := make([dynamic]^Node, c.allocator)
			for element in elements {
				if element.data.(ast.Variable_Like).dot_dot_dot_token == nil {
					append(&literal_members, specifier_property_name_or_name(element))
				}
			}
			type = get_rest_type(c, parent_type, literal_members[:], declaration.symbol)
		} else {
			name := specifier_property_name_or_name(declaration)
			index_type := get_literal_type_from_property_name(c, name)
			declared_type := get_indexed_access_type(c, parent_type, index_type, access_flags, name)
			type = get_flow_type_of_destructuring(c, declaration, declared_type)
		}
	} else {
		element_type := check_iterated_type_or_element_type(c, IU_Destructuring | (decl.dot_dot_dot_token != nil ? 0 : IU_Possibly_Out_Of_Bounds), parent_type, c.undefined_type, pattern)
		index := index_of(elements, declaration)
		if decl.dot_dot_dot_token != nil {
			base_constraint := map_type(c, parent_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type {
				return t.flags & TF_Instantiable_Non_Primitive != 0 ? get_base_constraint_or_type(c, t) : t
			})
			if every_type(c, base_constraint, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_tuple_type(t) }) {
				idx := index
				type = map_type(c, base_constraint, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
					return slice_tuple_type(c, t, (cast(^int)data)^)
				}, &idx)
			} else {
				type = create_array_type(c, element_type)
			}
		} else if is_array_like_type(c, parent_type) {
			index_type := get_number_literal_type(c, f64(index))
			declared_type := get_indexed_access_type_or_undefined(c, parent_type, index_type, access_flags, decl.name)
			if declared_type == nil { declared_type = c.error_type }
			type = get_flow_type_of_destructuring(c, declaration, declared_type)
		} else {
			type = element_type
		}
	}
	if decl.initializer == nil {
		return type
	}
	if get_effective_type_annotation_node(ast.walk_up_binding_elements_and_patterns(declaration)) != nil {
		return c.strict_null_checks && !has_type_facts(c, check_declaration_initializer(c, declaration, CM_Normal), TFA_Is_Undefined) ? get_non_undefined_type(c, type) : type
	}
	return widen_type_inferred_from_initializer(c, declaration, get_union_type(c, {get_non_undefined_type(c, type), check_declaration_initializer(c, declaration, CM_Normal)}, .Subtype))
}

is_null_or_undefined :: proc(c: ^Checker, node: ^Node) -> bool {
	expr := ast.skip_parentheses_excluding_jsdoc_assertions(node)
	return expr.kind == .Null_Keyword || expr.kind == .Identifier && get_resolved_symbol(c, expr) == c.undefined_symbol
}

is_empty_array_literal :: proc(node: ^Node) -> bool {
	expr := ast.skip_parentheses_excluding_jsdoc_assertions(node)
	return expr.kind == .Array_Literal_Expression && ast.list_len(expr.data.(ast.List_Node).list) == 0
}

add_optionality :: proc(c: ^Checker, type: ^Type, is_property := false, is_optional := true) -> ^Type {
	return c.strict_null_checks && is_optional ? get_optional_type(c, type, is_property) : type
}

// get_type_for_variable_like_declaration: the inferred type for a variable,
// parameter, or property declaration.
get_type_for_variable_like_declaration :: proc(c: ^Checker, declaration: ^Node, include_optionality: bool, check_mode: Check_Mode) -> ^Type {
	if declaration.kind == .Variable_Declaration && declaration.parent.parent.kind == .For_In_Statement {
		for_in := declaration.parent.parent
		index_type := get_index_type(c, get_non_nullable_type_if_needed(c, check_expression(c, for_in.data.(ast.For_Like).condition, check_mode)))
		return index_type.flags & (TF_Type_Parameter | TF_Index) != 0 ? get_extract_string_type(c, index_type) : c.string_type
	}
	if declaration.kind == .Variable_Declaration && declaration.parent.parent.kind == .For_Of_Statement {
		for_of_statement := declaration.parent.parent
		t := check_right_hand_side_of_for_of(c, for_of_statement)
		return t != nil ? t : c.any_type
	}
	if ast.is_binding_pattern(declaration.parent) {
		return get_type_for_binding_element(c, declaration)
	}
	is_property := declaration.kind == .Property_Declaration && !has_accessor_modifier(declaration) || declaration.kind == .Property_Signature || declaration.kind == .JSDoc_Property_Tag
	is_optional := include_optionality && is_optional_declaration(c, declaration)

	declared_type := try_get_type_from_effective_type_node(c, declaration)
	if ast.is_catch_clause_variable_declaration_or_binding_element(declaration) {
		if declared_type != nil {
			return is_type_any(declared_type) || declared_type == c.unknown_type ? declared_type : c.error_type
		}
		return c.use_unknown_in_catch_variables ? c.unknown_type : c.any_type
	}
	if declared_type != nil {
		return add_optionality(c, declared_type, is_property, is_optional)
	}

	if (c.no_implicit_any || ast.is_in_js_file(declaration)) && declaration.kind == .Variable_Declaration && !ast.is_binding_pattern(ast.node_name(declaration)) &&
	   .Export not_in get_combined_modifier_flags_cached(c, declaration) && .Ambient not_in declaration.flags {
		init := ast.initializer(declaration)
		if get_combined_node_flags_cached(c, declaration) & {.Const, .Using} == {} && (init == nil || is_null_or_undefined(c, init)) {
			return c.auto_type
		}
		if init != nil && is_empty_array_literal(init) {
			return c.auto_array_type
		}
	}

	if declaration.kind == .Parameter {
		if declaration.symbol == nil {
			return nil
		}
		func := declaration.parent
		if func.kind == .Set_Accessor && has_bindable_name(c, func) {
			getter := get_declaration_of_kind(get_symbol_of_declaration(c, declaration.parent), .Get_Accessor)
			if getter != nil {
				getter_signature := get_signature_from_declaration(c, getter)
				this_parameter := get_accessor_this_parameter(func)
				if this_parameter != nil && declaration == this_parameter {
					return get_type_of_symbol(c, getter_signature.this_parameter)
				}
				return get_return_type_of_signature(c, getter_signature)
			}
		}
		if t := get_parameter_type_of_type_tag(c, func, declaration); t != nil { return t }
		type: ^Type
		if declaration.symbol.escaped_name == ast.NAME_THIS {
			type = get_contextual_this_parameter_type(c, func)
		} else {
			type = get_contextually_typed_parameter_type(c, declaration)
		}
		if type != nil {
			return add_optionality(c, type, false, is_optional)
		}
	}

	if has_only_expression_initializer(declaration) && ast.initializer(declaration) != nil {
		if ast.is_in_js_file(declaration) && declaration.kind != .Parameter {
			container_object_type := get_js_container_object_type(c, declaration, get_symbol_of_declaration(c, declaration), get_declared_expando_initializer(declaration))
			if container_object_type != nil {
				return container_object_type
			}
		}
		type := widen_type_inferred_from_initializer(c, declaration, check_declaration_initializer(c, declaration, check_mode))
		return add_optionality(c, type, is_property, is_optional)
	}

	if declaration.kind == .Property_Declaration && (c.no_implicit_any || ast.is_in_js_file(declaration)) {
		type: ^Type
		is_ambient := .Ambient in get_effective_modifier_flags(declaration)
		if !ast.has_syntactic_modifier(declaration, .Static) {
			constructor := find_constructor_declaration(declaration.parent)
			if constructor != nil {
				type = get_flow_type_in_constructor(c, declaration.symbol, constructor)
			} else if is_ambient {
				type = get_type_of_property_in_base_class(c, declaration.symbol)
			}
		} else {
			static_blocks := make([dynamic]^Node, c.allocator)
			for m in declaration.parent.data.(ast.Class_Like).members.nodes {
				if m.kind == .Class_Static_Block_Declaration { append(&static_blocks, m) }
			}
			if len(static_blocks) > 0 {
				type = get_flow_type_in_static_blocks(c, declaration.symbol, static_blocks[:])
			} else if is_ambient {
				type = get_type_of_property_in_base_class(c, declaration.symbol)
			}
		}
		return type != nil ? add_optionality(c, type, true, is_optional) : nil
	}

	if declaration.kind == .Jsx_Attribute {
		return c.true_type
	}

	if name := ast.node_name(declaration); name != nil && ast.is_binding_pattern(name) {
		return get_type_from_binding_pattern(c, name, false, true)
	}
	return nil
}

is_auto_typed_property :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	declaration := symbol.value_declaration
	return declaration != nil && declaration.kind == .Property_Declaration && get_effective_type_annotation_node(declaration) == nil &&
		ast.initializer(declaration) == nil && (c.no_implicit_any || ast.is_in_js_file(declaration))
}

get_declaring_constructor :: proc(c: ^Checker, symbol: ^Symbol) -> ^Node {
	for declaration in symbol.declarations {
		container := ast.get_this_container(declaration, false, false)
		if container != nil && (container.kind == .Constructor || is_js_constructor(c, container)) {
			return container
		}
	}
	return nil
}

@(private = "file")
property_access_name_for_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> string {
	if strings.has_prefix(symbol.escaped_name, "__#") {
		at := strings.index_byte(symbol.escaped_name, '@')
		return at >= 0 ? symbol.escaped_name[at + 1:] : symbol.escaped_name
	}
	return ast.unescape_leading_underscores(symbol.escaped_name)
}

@(private = "file")
create_this_property_reference :: proc(c: ^Checker, symbol: ^Symbol, container: ^Node) -> ^Node {
	this_node := new_synthetic_node(c, .This_Keyword, ast.Literal{})
	reference := create_synthetic_property_access(c, this_node, property_access_name_for_symbol(c, symbol))
	this_node.parent = reference
	reference.parent = container
	return reference
}

get_flow_type_in_static_blocks :: proc(c: ^Checker, symbol: ^Symbol, static_blocks: []^Node) -> ^Type {
	for static_block in static_blocks {
		reference := create_this_property_reference(c, symbol, static_block)
		reference.flow_node = ast.return_flow_node(static_block)
		flow_type := get_flow_type_of_property(c, reference, symbol)
		if c.no_implicit_any && (flow_type == c.auto_type || flow_type == c.auto_array_type) {
			error(c, symbol.value_declaration, diag.Member_0_implicitly_has_an_1_type, symbol_to_string(c, symbol), type_to_string(c, flow_type))
		}
		if every_type(c, flow_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_nullable_type(c, t) }) {
			continue
		}
		return convert_auto_to_any(c, flow_type)
	}
	return nil
}

get_flow_type_in_constructor :: proc(c: ^Checker, symbol: ^Symbol, constructor: ^Node) -> ^Type {
	reference := create_this_property_reference(c, symbol, constructor)
	reference.flow_node = ast.return_flow_node(constructor)
	flow_type := get_flow_type_of_property(c, reference, symbol)
	if c.no_implicit_any && (flow_type == c.auto_type || flow_type == c.auto_array_type) {
		error(c, symbol.value_declaration, diag.Member_0_implicitly_has_an_1_type, symbol_to_string(c, symbol), type_to_string(c, flow_type))
	}
	if every_type(c, flow_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_nullable_type(c, t) }) {
		return nil
	}
	return convert_auto_to_any(c, flow_type)
}

get_flow_type_of_property :: proc(c: ^Checker, reference: ^Node, prop: ^Symbol) -> ^Type {
	initial_type: ^Type
	if prop != nil && prop.value_declaration != nil && (!is_auto_typed_property(c, prop) || .Ambient in get_effective_modifier_flags(prop.value_declaration)) {
		initial_type = get_type_of_property_in_base_class(c, prop)
	}
	if initial_type == nil { initial_type = c.undefined_type }
	return get_flow_type_of_reference(c, reference, c.auto_type, initial_type)
}

// JS assignment declarations (`this.x = ...`, `module.exports.x = ...`,
// `C.prototype.m = ...`). Simplified: no JSDoc annotations and no
// Object.defineProperty declarations yet.
get_widened_type_for_assignment_declaration :: proc(c: ^Checker, symbol: ^Symbol, resolved_symbol: ^Symbol = nil) -> ^Type {
	// function/class/{} initializers are themselves containers, so they won't merge in the same way as other initializers
	if container := binder.get_assigned_expando_initializer(symbol.value_declaration); container != nil && ast.is_in_js_file(container) {
		tag := ast.get_jsdoc_type_tag(container)
		if tag != nil && ast.jsdoc_tag(tag).type_expression != nil {
			return get_type_from_type_node(c, ast.jsdoc_tag(tag).type_expression)
		}
		if t := get_js_container_object_type(c, symbol.value_declaration, symbol, container); t != nil { return t }
		return get_widened_literal_type(c, check_expression_cached(c, container))
	}
	type: ^Type
	defined_in_constructor := false
	defined_in_method := false
	if is_constructor_declared_property(c, symbol) {
		type = get_flow_type_in_constructor(c, symbol, get_declaring_constructor(c, symbol))
	}
	if type == nil {
		types := make([dynamic]^Type, c.allocator)
		in_ctor := make([dynamic]bool, c.allocator)
		jsdoc_type: ^Type
		for declaration in symbol.declarations {
			expression: ^Node
			if declaration.kind == .Binary_Expression || declaration.kind == .Call_Expression {
				expression = declaration
			} else if ast.is_access_expression(declaration) {
				expression = declaration.parent.kind == .Binary_Expression ? declaration.parent : declaration
			}
			if expression == nil { continue }
			kind := ast.is_access_expression(expression) ? ast.get_assignment_declaration_property_access_kind(expression) : ast.get_assignment_declaration_kind(expression)
			ctor := false
			if kind == .This_Property || expression.kind == .Binary_Expression && is_possibly_aliased_this_property(c, expression, kind) {
				if is_declaration_in_constructor(expression) {
					defined_in_constructor = true
					ctor = true
				} else {
					defined_in_method = true
				}
			}
			if expression.kind != .Call_Expression {
				jsdoc_type = get_annotated_type_for_assignment_declaration(c, jsdoc_type, expression, symbol, declaration)
			}
			if jsdoc_type == nil {
				if expression.kind == .Binary_Expression {
					append(&types, get_initializer_type_from_assignment_declaration(c, symbol, resolved_symbol, expression))
				} else if expression.kind == .Call_Expression {
					append(&types, get_initializer_type_from_define_property_call(c, resolved_symbol, expression))
				} else {
					append(&types, c.never_type)
				}
				append(&in_ctor, ctor)
			}
		}
		type = jsdoc_type
		if type == nil {
			if len(types) == 0 {
				return c.error_type
			}
			constructor_types := make([dynamic]^Type, c.allocator)
			if defined_in_constructor {
				for t, i in types { if in_ctor[i] { append(&constructor_types, t) } }
			}
			if defined_in_method {
				if prop_type := get_type_of_property_in_base_class(c, symbol); prop_type != nil {
					append(&constructor_types, prop_type)
					defined_in_constructor = true
				}
			}
			source_types := types[:]
			for t in constructor_types {
				if t.flags & ~TF_Nullable != 0 { source_types = constructor_types[:]; break }
			}
			type = get_union_type(c, source_types)
		}
	}
	widened := get_widened_type(c, add_optionality(c, type, false, defined_in_method && !defined_in_constructor))
	if symbol.value_declaration != nil && ast.is_in_js_file(symbol.value_declaration) &&
	   filter_type(c, widened, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return t.flags & ~TF_Nullable != 0 }) == c.never_type {
		report_implicit_any(c, symbol.value_declaration, c.any_type)
		return c.any_type
	}
	return widened
}

is_constructor_declared_property :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	if symbol.value_declaration != nil && symbol.value_declaration.kind == .Binary_Expression {
		links := get_symbol_links(c, symbol)
		if v, ok := links.is_constructor_declared_property.?; ok { return v }
		links.is_constructor_declared_property = false
		result := get_declaring_constructor(c, symbol) != nil
		if result {
			for declaration in symbol.declarations {
				if declaration.kind != .Binary_Expression { result = false; break }
				left := declaration.data.(ast.Binary).left
				if !is_this_property(left) { result = false; break }
				if left.kind == .Element_Access_Expression && !ast.is_string_or_numeric_literal_like(left.data.(ast.Access).name) { result = false; break }
				if get_effective_type_annotation_node(declaration.parent) != nil { result = false; break }
			}
		}
		links.is_constructor_declared_property = result
		return result
	}
	return false
}

is_declaration_in_constructor :: proc(expression: ^Node) -> bool {
	this_container := ast.get_this_container(expression, false, false)
	return this_container.kind == .Constructor || this_container.kind == .Function_Declaration ||
		this_container.kind == .Function_Expression && !ast.is_prototype_property_assignment(this_container.parent)
}

// get_initializer_type_from_assignment_declaration: TS getInitializerTypeFromAssignmentDeclaration (binary form).
get_initializer_type_from_assignment_declaration :: proc(c: ^Checker, symbol: ^Symbol, resolved_symbol: ^Symbol, expression: ^Node) -> ^Type {
	bin := expression.data.(ast.Binary)
	if contains_same_named_this_property(c, bin.left, bin.right) { return c.any_type }
	kind := ast.get_assignment_declaration_kind(expression)
	is_direct_export := false
	if kind == .Exports_Property && ast.is_access_expression(bin.left) {
		target := ast.expression_of(bin.left)
		is_direct_export = ast.is_module_exports_access_expression(target) || target.kind == .Identifier && ast.is_exports_identifier(target)
	}
	type: ^Type
	if resolved_symbol != nil {
		type = get_type_of_symbol(c, resolved_symbol)
	} else if is_direct_export {
		type = get_regular_type_of_literal_type(c, check_expression_cached(c, bin.right))
	} else {
		type = get_widened_literal_type(c, check_expression_cached(c, bin.right))
	}
	if type.flags & TF_Object != 0 && kind == .Module_Exports && symbol.escaped_name == ast.NAME_EXPORT_EQUALS {
		exported_type := resolve_structured_type_members(c, type)
		members := ast.symbol_table_make(c.allocator)
		if exported_type.members != nil {
			for name, i in exported_type.members.names { ast.symbol_table_set(members, name, exported_type.members.symbols[i]) }
		}
		initial_size := ast.symbol_table_len(members)
		if resolved_symbol != nil && resolved_symbol.exports == nil { resolved_symbol.exports = ast.symbol_table_make(c.allocator) }
		source := resolved_symbol != nil ? resolved_symbol : symbol
		if source.exports != nil {
			for name, i in source.exports.names {
				sym := source.exports.symbols[i]
				exported_member := ast.symbol_table_get(members, name)
				if exported_member != nil && exported_member != sym && .Alias not_in sym.flags {
					if sym.flags & ast.SYMBOL_VALUE != {} && exported_member.flags & ast.SYMBOL_VALUE != {} {
						if sym.value_declaration != nil && exported_member.value_declaration != nil &&
						   ast.get_source_file_of_node(sym.value_declaration) != ast.get_source_file_of_node(exported_member.value_declaration) {
							unescaped := ast.symbol_name(sym)
							exported_member_name := ast.get_name_of_declaration(exported_member.value_declaration)
							if exported_member_name == nil { exported_member_name = exported_member.value_declaration }
							add_related_info(error(c, sym.value_declaration, diag.Duplicate_identifier_0, unescaped),
								create_diagnostic_for_node(c, exported_member_name, diag._0_was_also_declared_here, unescaped))
							add_related_info(error(c, exported_member_name, diag.Duplicate_identifier_0, unescaped),
								create_diagnostic_for_node(c, sym.value_declaration, diag._0_was_also_declared_here, unescaped))
						}
						union_sym := create_symbol(c, sym.flags | exported_member.flags, name)
						get_symbol_links(c, union_sym).type = get_union_type(c, {get_type_of_symbol(c, sym), get_type_of_symbol(c, exported_member)})
						union_sym.value_declaration = exported_member.value_declaration
						decls := make([dynamic]^Node, c.allocator)
						append(&decls, ..exported_member.declarations[:])
						append(&decls, ..sym.declarations[:])
						union_sym.declarations = decls
						ast.symbol_table_set(members, name, union_sym)
					} else {
						ast.symbol_table_set(members, name, merge_symbol(c, sym, exported_member))
					}
				} else {
					ast.symbol_table_set(members, name, sym)
				}
			}
		}
		same_size := initial_size == ast.symbol_table_len(members)
		result := create_anonymous_type(c, same_size ? type.symbol : nil, members, exported_type.call_signatures, exported_type.construct_signatures, exported_type.index_infos)
		if same_size {
			if type.alias_symbol != nil {
				result.alias_symbol = type.alias_symbol
				result.alias_type_arguments = type.alias_type_arguments
			}
			if get_object_flags(type) & OF_Reference != 0 {
				result.alias_symbol = type.symbol
				args := get_type_arguments(c, type)
				result.alias_type_arguments = len(args) > 0 ? args : nil
			}
		}
		result.object_flags |= get_propagating_flags_of_types({type}) | get_object_flags(type) & (OF_JS_Literal | OF_Array_Literal | OF_Object_Literal)
		if result.symbol != nil && .Class in result.symbol.flags && type == get_declared_type_of_class_or_interface(c, result.symbol) {
			result.object_flags |= OF_Is_Class_Instance_Clone
		}
		return result
	}
	if is_empty_array_literal_type(c, type) {
		report_implicit_any(c, expression, c.any_array_type)
		return c.any_array_type
	}
	return type
}

contains_same_named_this_property :: proc(c: ^Checker, this_property, expression: ^Node) -> bool {
	if this_property.kind != .Property_Access_Expression || ast.expression_of(this_property).kind != .This_Keyword { return false }
	Ctx :: struct { c: ^Checker, target: ^Node }
	ctx := Ctx{c, this_property}
	visit :: proc(n: ^Node, user: rawptr) -> bool {
		ctx := cast(^Ctx)user
		if is_matching_reference(ctx.c, ctx.target, n) { return true }
		return ast.for_each_child(n, visit, user)
	}
	return ast.for_each_child(expression, visit, &ctx)
}

get_js_container_object_type :: proc(c: ^Checker, decl_in: ^Node, symbol: ^Symbol, init: ^Node) -> ^Type {
	decl := decl_in
	if !ast.is_in_js_file(decl) || init == nil || init.kind != .Object_Literal_Expression || ast.list_len(init.data.(ast.List_Node).list) > 0 {
		return nil
	}
	exports := ast.symbol_table_make(c.allocator)
	for decl.kind == .Binary_Expression || decl.kind == .Property_Access_Expression {
		s := get_symbol_of_node(c, decl)
		if s != nil && s.exports != nil && ast.symbol_table_len(s.exports) > 0 {
			merge_symbol_table(c, exports, s.exports)
		}
		decl = decl.kind == .Binary_Expression ? decl.parent : decl.parent.parent
	}
	s := get_symbol_of_node(c, decl)
	if s != nil && s.exports != nil && ast.symbol_table_len(s.exports) > 0 {
		merge_symbol_table(c, exports, s.exports)
	}
	type := create_anonymous_type(c, symbol, exports, nil, nil, nil)
	type.object_flags |= OF_JS_Literal
	return type
}

// ---------------------------------------------------------------------------
// Binding patterns

get_type_from_binding_element :: proc(c: ^Checker, element: ^Node, include_pattern_in_type := false, report_errors := false) -> ^Type {
	el := element.data.(ast.Variable_Like)
	if el.initializer != nil {
		contextual_type := ast.is_binding_pattern(el.name) ? get_type_from_binding_pattern(c, el.name, true, false) : c.unknown_type
		return add_optionality(c, get_widened_literal_type_for_initializer(c, element, check_declaration_initializer(c, element, CM_Normal, contextual_type)))
	}
	if ast.is_binding_pattern(el.name) {
		return get_type_from_binding_pattern(c, el.name, include_pattern_in_type, report_errors)
	}
	if report_errors && !declaration_belongs_to_private_ambient_member(c, element) {
		report_implicit_any(c, element, c.any_type)
	}
	return include_pattern_in_type ? c.non_inferrable_any_type : c.any_type
}

get_type_from_object_binding_pattern :: proc(c: ^Checker, pattern: ^Node, include_pattern_in_type, report_errors: bool) -> ^Type {
	members := ast.symbol_table_make(c.allocator)
	string_index_info: ^Index_Info
	object_flags := OF_Object_Literal | OF_Contains_Object_Or_Array_Literal
	for e in pattern.data.(ast.List_Node).list.nodes {
		el := e.data.(ast.Variable_Like)
		name := el.property_name != nil ? el.property_name : el.name
		if el.dot_dot_dot_token != nil {
			string_index_info = create_index_info(c, c.string_type, c.any_type, false)
			continue
		}
		expr_type := get_literal_type_from_property_name(c, name)
		if !is_type_usable_as_property_name(expr_type) {
			object_flags |= OF_Object_Literal_Pattern_With_Computed_Properties
			continue
		}
		text := get_property_name_from_type(expr_type)
		flags := Symbol_Flags{.Property}
		if el.initializer != nil { flags += {.Optional} }
		symbol := create_symbol(c, flags, text)
		get_symbol_links(c, symbol).type = get_type_from_binding_element(c, e, include_pattern_in_type, report_errors)
		ast.symbol_table_set(members, symbol.escaped_name, symbol)
	}
	infos: []^Index_Info
	if string_index_info != nil {
		infos = make([]^Index_Info, 1, c.allocator)
		infos[0] = string_index_info
	}
	result := create_anonymous_type(c, nil, members, nil, nil, infos)
	result.object_flags |= object_flags
	if include_pattern_in_type {
		result.pattern = pattern
		result.object_flags |= OF_Contains_Object_Or_Array_Literal
	}
	return result
}

get_type_from_array_binding_pattern :: proc(c: ^Checker, pattern: ^Node, include_pattern_in_type, report_errors: bool) -> ^Type {
	elements := pattern.data.(ast.List_Node).list.nodes
	rest_element: ^Node
	if len(elements) > 0 {
		last := elements[len(elements) - 1]
		if last.kind == .Binding_Element && last.data.(ast.Variable_Like).dot_dot_dot_token != nil { rest_element = last }
	}
	if len(elements) == 0 || len(elements) == 1 && rest_element != nil {
		return c.language_version >= .ES2015 ? create_iterable_type(c, c.any_type) : c.any_array_type
	}
	element_types := make([]^Type, len(elements), c.allocator)
	for e, i in elements {
		element_types[i] = e.kind == .Omitted_Expression ? c.any_type : get_type_from_binding_element(c, e, include_pattern_in_type, report_errors)
	}
	min_length := 0
	for i := len(elements) - 1; i >= 0; i -= 1 {
		e := elements[i]
		if !(e == rest_element || e.kind == .Omitted_Expression || has_default_value(e)) { min_length = i + 1; break }
	}
	element_flags := make([]Element_Flags, len(elements), c.allocator)
	for e, i in elements {
		element_flags[i] = e == rest_element ? EF_Rest : i >= min_length ? EF_Optional : EF_Required
	}
	result := create_tuple_type(c, element_types, element_flags)
	if include_pattern_in_type {
		result = clone_type_reference(c, result)
		result.pattern = pattern
		result.object_flags |= OF_Contains_Object_Or_Array_Literal
	}
	return result
}

get_type_from_binding_pattern :: proc(c: ^Checker, pattern: ^Node, include_pattern_in_type := false, report_errors := false) -> ^Type {
	if include_pattern_in_type { append(&c.contextual_binding_patterns, pattern) }
	result := pattern.kind == .Object_Binding_Pattern ? get_type_from_object_binding_pattern(c, pattern, include_pattern_in_type, report_errors) : get_type_from_array_binding_pattern(c, pattern, include_pattern_in_type, report_errors)
	if include_pattern_in_type { pop(&c.contextual_binding_patterns) }
	return result
}

get_widened_type_for_variable_like_declaration :: proc(c: ^Checker, declaration: ^Node, report_errors := false) -> ^Type {
	return widen_type_for_variable_like_declaration(c, get_type_for_variable_like_declaration(c, declaration, true, CM_Normal), declaration, report_errors)
}

get_type_from_import_attributes :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		symbol := create_symbol(c, {.Object_Literal}, ast.NAME_IMPORT_ATTRIBUTES)
		members := ast.symbol_table_make(c.allocator)
		for attr in node.data.(ast.List_Node).list.nodes {
			member := create_symbol(c, {.Property}, get_name_from_import_attribute(attr))
			member.parent = symbol
			ml := get_symbol_links(c, member)
			ml.type = check_import_attribute(c, attr)
			ml.target = member
			ast.symbol_table_set(members, member.escaped_name, member)
		}
		type := create_anonymous_type(c, symbol, members, nil, nil, nil)
		type.object_flags |= OF_Object_Literal | OF_Non_Inferrable_Type
		links.resolved_type = type
	}
	return links.resolved_type
}

get_name_from_import_attribute :: proc(node: ^Node) -> string {
	name := node.data.(ast.Pair).first
	return name.kind == .Identifier ? escaped_text_of(name) : ast.escape_leading_underscores(text_of_node(name))
}

is_global_symbol_constructor :: proc(c: ^Checker, node: ^Node) -> bool {
	symbol := get_symbol_of_node(c, node)
	global_symbol := get_global_es_symbol_constructor_type_symbol(c, false)
	return global_symbol != nil && symbol != nil && symbol == global_symbol
}

widen_type_for_variable_like_declaration :: proc(c: ^Checker, type_in: ^Type, declaration: ^Node, report_errors := false) -> ^Type {
	type := type_in
	if type != nil {
		if type.flags & TF_ES_Symbol != 0 && is_global_symbol_constructor(c, declaration.parent) {
			type = get_es_symbol_like_type_for_node(c, declaration)
		}
		if report_errors {
			report_errors_from_widening(c, declaration, type)
		}
		if type.flags & TF_Unique_ES_Symbol != 0 && (declaration.kind == .Binding_Element || try_get_type_from_effective_type_node(c, declaration) == nil) && type.symbol != get_symbol_of_declaration(c, declaration) {
			type = c.es_symbol_type
		}
		return get_widened_type(c, type)
	}
	type = declaration.kind == .Parameter && declaration.data.(ast.Variable_Like).dot_dot_dot_token != nil ? c.any_array_type : c.any_type
	if report_errors {
		if !declaration_belongs_to_private_ambient_member(c, declaration) {
			report_implicit_any(c, declaration, type)
		}
	}
	return type
}

declaration_belongs_to_private_ambient_member :: proc(c: ^Checker, declaration: ^Node) -> bool {
	root := ast.get_root_declaration(declaration)
	member_declaration := root.kind == .Parameter ? root.parent : root
	return is_private_within_ambient(member_declaration)
}

try_get_type_from_effective_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	type_node := get_effective_type_annotation_node(node)
	return type_node != nil ? get_type_from_type_node(c, type_node) : nil
}

is_parameter_of_context_sensitive_signature :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	decl := symbol.value_declaration
	if decl == nil { return false }
	if decl.kind == .Binding_Element { decl = ast.walk_up_binding_elements_and_patterns(decl) }
	if decl.kind == .Parameter {
		return is_context_sensitive_function_or_object_literal_method(c, decl.parent)
	}
	return false
}

get_type_of_variable_or_parameter_or_property :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.type == nil {
		type := get_type_of_variable_or_parameter_or_property_worker(c, symbol)
		if links.type == nil && !is_parameter_of_context_sensitive_signature(c, symbol) {
			links.type = type
		}
		return type
	}
	return links.type
}

get_type_of_variable_or_parameter_or_property_worker :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	if .Prototype in symbol.flags {
		return get_type_of_prototype_property(c, symbol)
	}
	if symbol == c.require_symbol {
		return c.any_type
	}
	if .Module_Exports in symbol.flags && symbol.value_declaration != nil {
		file_symbol := get_symbol_of_declaration(c, ast.get_source_file_of_node(symbol.value_declaration).root)
		result := create_symbol(c, file_symbol.flags, "exports")
		result.declarations = make([dynamic]^Node, c.allocator)
		append(&result.declarations, ..file_symbol.declarations[:])
		result.parent = symbol
		get_symbol_links(c, result).target = file_symbol
		if file_symbol.value_declaration != nil { result.value_declaration = file_symbol.value_declaration }
		if file_symbol.members != nil { result.members = clone_symbol_table(c, file_symbol.members) }
		if file_symbol.exports != nil { result.exports = clone_symbol_table(c, file_symbol.exports) }
		members := ast.symbol_table_make(c.allocator)
		ast.symbol_table_set(members, "exports", result)
		return create_anonymous_type(c, symbol, members, nil, nil, nil)
	}
	declaration := symbol.value_declaration
	assert(declaration != nil)
	if declaration.kind == .Source_File && ast.is_json_source_file(declaration) {
		stmts := declaration.data.(ast.Source_File_Data).statements.nodes
		if len(stmts) == 0 {
			return c.empty_object_type
		}
		return get_widened_type(c, get_widened_literal_type(c, check_expression(c, stmts[0].data.(ast.Single).child)))
	}
	if ast.is_accessor(declaration) {
		return get_type_of_accessors(c, symbol)
	}
	if !push_type_resolution(c, symbol, .Type) {
		if .Value_Module in symbol.flags && .Assignment not_in symbol.flags {
			return get_type_of_func_class_enum_module(c, symbol)
		}
		return report_circularity_error(c, symbol)
	}
	type: ^Type
	is_js := ast.is_in_js_file(declaration)
	#partial switch declaration.kind {
	case .Export_Assignment:
		t := try_get_type_from_effective_type_node(c, declaration)
		if t == nil { t = check_expression_cached(c, declaration.data.(ast.Statement_Like).child) }
		type = widen_type_for_variable_like_declaration(c, t, declaration)
	case:
		if declaration.kind == .Binary_Expression ||
		   is_js && (declaration.kind == .Call_Expression || (declaration.kind == .Property_Access_Expression || ast.is_bindable_static_element_access_expression(declaration)) && declaration.parent.kind == .Binary_Expression) {
			type = get_widened_type_for_assignment_declaration(c, symbol)
		} else if declaration.kind == .Property_Access_Expression || declaration.kind == .Element_Access_Expression || declaration.kind == .Identifier ||
		          ast.is_string_literal_like(declaration) || declaration.kind == .Numeric_Literal || declaration.kind == .Class_Declaration ||
		          declaration.kind == .Function_Declaration || declaration.kind == .Method_Declaration && !ast.is_object_literal_method(declaration) ||
		          declaration.kind == .Method_Signature || declaration.kind == .Source_File {
			if symbol.flags & {.Function, .Method, .Class, .Regular_Enum, .Const_Enum, .Value_Module} != {} {
				return get_type_of_func_class_enum_module(c, symbol)
			}
			if declaration.parent.kind == .Binary_Expression {
				type = get_widened_type_for_assignment_declaration(c, symbol)
			} else {
				type = try_get_type_from_effective_type_node(c, declaration)
				if type == nil { type = c.any_type }
			}
		} else if declaration.kind == .Property_Assignment {
			type = try_get_type_from_effective_type_node(c, declaration)
			if type == nil { type = check_property_assignment(c, declaration) }
		} else if declaration.kind == .Jsx_Attribute {
			type = try_get_type_from_effective_type_node(c, declaration)
			if type == nil { type = check_jsx_attribute(c, declaration) }
		} else if declaration.kind == .Shorthand_Property_Assignment {
			type = try_get_type_from_effective_type_node(c, declaration)
			if type == nil { type = check_expression_for_mutable_location(c, ast.node_name(declaration), CM_Normal) }
		} else if ast.is_object_literal_method(declaration) {
			type = try_get_type_from_effective_type_node(c, declaration)
			if type == nil { type = check_object_literal_method(c, declaration, CM_Normal) }
		} else if declaration.kind == .Parameter || declaration.kind == .Property_Declaration || declaration.kind == .Property_Signature ||
		          declaration.kind == .Variable_Declaration || declaration.kind == .Binding_Element ||
		          declaration.kind == .JSDoc_Property_Tag || declaration.kind == .JSDoc_Parameter_Tag {
			type = get_widened_type_for_variable_like_declaration(c, declaration, true)
		} else if declaration.kind == .Enum_Declaration {
			type = get_type_of_func_class_enum_module(c, symbol)
		} else if declaration.kind == .Enum_Member {
			type = get_type_of_enum_member(c, symbol)
		} else {
			panic("Unhandled declaration kind")
		}
	}
	if !pop_type_resolution(c) {
		if .Value_Module in symbol.flags && .Assignment not_in symbol.flags {
			return get_type_of_func_class_enum_module(c, symbol)
		}
		return report_circularity_error(c, symbol)
	}
	return type
}

// ---------------------------------------------------------------------------
// Accessors

get_annotated_accessor_type_node :: proc(accessor: ^Node) -> ^Node {
	if accessor == nil { return nil }
	#partial switch accessor.kind {
	case .Get_Accessor:
		return get_effective_return_type_node(accessor)
	case .Set_Accessor:
		return get_effective_set_accessor_type_annotation_node(accessor)
	case .Property_Declaration:
		return get_effective_type_annotation_node(accessor)
	}
	return nil
}

get_annotated_accessor_type :: proc(c: ^Checker, accessor: ^Node) -> ^Type {
	node := get_annotated_accessor_type_node(accessor)
	return node != nil ? get_type_from_type_node(c, node) : nil
}

get_annotated_accessor_this_parameter :: proc(accessor: ^Node) -> ^Symbol {
	parameter := get_accessor_this_parameter(accessor)
	return parameter != nil ? parameter.symbol : nil
}

get_this_type_of_declaration :: proc(c: ^Checker, declaration: ^Node) -> ^Type {
	return get_this_type_of_signature(c, get_signature_from_declaration(c, declaration))
}

@(private = "file")
auto_accessor_of :: proc(symbol: ^Symbol) -> ^Node {
	d := get_declaration_of_kind(symbol, .Property_Declaration)
	return d != nil && has_accessor_modifier(d) ? d : nil
}

get_type_of_accessors :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.type == nil {
		if !push_type_resolution(c, symbol, .Type) {
			return c.error_type
		}
		getter := get_declaration_of_kind(symbol, .Get_Accessor)
		setter := get_declaration_of_kind(symbol, .Set_Accessor)
		accessor := auto_accessor_of(symbol)
		type := get_annotated_accessor_type(c, getter)
		if type == nil { type = get_annotated_accessor_type(c, setter) }
		if type == nil { type = get_annotated_accessor_type(c, accessor) }
		if type == nil && getter != nil && getter.data.(ast.Function_Like).body != nil { type = get_return_type_from_body(c, getter) }
		if type == nil && accessor != nil { type = get_widened_type_for_variable_like_declaration(c, accessor, true) }
		if type == nil {
			if setter != nil && !is_private_within_ambient(setter) {
				error_or_suggestion(c, c.no_implicit_any, setter, diag.Property_0_implicitly_has_type_any_because_its_set_accessor_lacks_a_parameter_type_annotation, symbol_to_string(c, symbol))
			} else if getter != nil && !is_private_within_ambient(getter) {
				error_or_suggestion(c, c.no_implicit_any, getter, diag.Property_0_implicitly_has_type_any_because_its_get_accessor_lacks_a_return_type_annotation, symbol_to_string(c, symbol))
			} else if accessor != nil && !is_private_within_ambient(accessor) {
				error_or_suggestion(c, c.no_implicit_any, accessor, diag.Member_0_implicitly_has_an_1_type, symbol_to_string(c, symbol), "any")
			}
			type = c.any_type
		}
		if !pop_type_resolution(c) {
			if get_annotated_accessor_type_node(getter) != nil {
				error(c, getter, diag._0_is_referenced_directly_or_indirectly_in_its_own_type_annotation, symbol_to_string(c, symbol))
			} else if get_annotated_accessor_type_node(setter) != nil {
				error(c, setter, diag._0_is_referenced_directly_or_indirectly_in_its_own_type_annotation, symbol_to_string(c, symbol))
			} else if get_annotated_accessor_type_node(accessor) != nil {
				error(c, setter, diag._0_is_referenced_directly_or_indirectly_in_its_own_type_annotation, symbol_to_string(c, symbol))
			} else if getter != nil && c.no_implicit_any {
				error(c, getter, diag._0_implicitly_has_return_type_any_because_it_does_not_have_a_return_type_annotation_and_is_referenced_directly_or_indirectly_in_one_of_its_return_expressions, symbol_to_string(c, symbol))
			}
			type = c.any_type
		}
		if links.type == nil { links.type = type }
	}
	return links.type
}

get_write_type_of_accessors :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.write_type == nil {
		if !push_type_resolution(c, symbol, .Write_Type) {
			return c.error_type
		}
		setter := get_declaration_of_kind(symbol, .Set_Accessor)
		if setter == nil { setter = auto_accessor_of(symbol) }
		write_type := get_annotated_accessor_type(c, setter)
		if !pop_type_resolution(c) {
			if get_annotated_accessor_type_node(setter) != nil {
				error(c, setter, diag._0_is_referenced_directly_or_indirectly_in_its_own_type_annotation, symbol_to_string(c, symbol))
			}
			write_type = c.any_type
		}
		if links.write_type == nil {
			links.write_type = write_type != nil ? write_type : get_type_of_accessors(c, symbol)
		}
	}
	return links.write_type
}

get_base_type_variable_of_class :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	base_constructor_type := get_base_constructor_type_of_class(c, get_declared_type_of_class_or_interface(c, symbol))
	if base_constructor_type.flags & TF_Type_Variable != 0 { return base_constructor_type }
	if base_constructor_type.flags & TF_Intersection != 0 {
		for t in base_constructor_type.data.(Union_Data).types {
			if t.flags & TF_Type_Variable != 0 { return t }
		}
	}
	return nil
}

get_type_of_func_class_enum_module :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	original := links
	if links.type == nil {
		sym := symbol
		if symbol.value_declaration != nil {
			if expando := get_symbol_of_expando(c, symbol.value_declaration, false); expando != nil {
				if merged := merge_js_symbols(c, symbol, expando); merged != nil {
					sym = merged
					links = get_symbol_links(c, merged)
				}
			}
		}
		t := get_type_of_func_class_enum_module_worker(c, sym)
		links.type = t
		original.type = t
	}
	return original.type
}

get_type_of_func_class_enum_module_worker :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	declaration := symbol.value_declaration
	if symbol.flags & ast.SYMBOL_MODULE != {} && is_shorthand_ambient_module_symbol(symbol) {
		return c.any_type
	} else if declaration != nil && (declaration.kind == .Binary_Expression || ast.is_access_expression(declaration) && declaration.parent.kind == .Binary_Expression) {
		return get_widened_type_for_assignment_declaration(c, symbol)
	} else if .Value_Module in symbol.flags && declaration != nil && declaration.kind == .Source_File && ast.source_file(declaration).common_js_module_indicator != nil {
		resolved_module := resolve_external_module_symbol(c, symbol)
		if resolved_module != symbol {
			if !push_type_resolution(c, symbol, .Type) {
				return c.error_type
			}
			export_equals := get_merged_symbol(c, ast.symbol_table_get(symbol.exports, ast.NAME_EXPORT_EQUALS))
			type := get_widened_type_for_assignment_declaration(c, export_equals, export_equals == resolved_module ? nil : resolved_module)
			if !pop_type_resolution(c) {
				return report_circularity_error(c, symbol)
			}
			return type
		}
	}
	type := create_object_type(c, OF_Anonymous, symbol)
	if .Class in symbol.flags {
		base_type_variable := get_base_type_variable_of_class(c, symbol)
		return base_type_variable != nil ? get_intersection_type(c, {type, base_type_variable}) : type
	}
	return c.strict_null_checks && .Optional in symbol.flags ? get_optional_type(c, type, true) : type
}

get_type_of_enum_member :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.type == nil { links.type = get_declared_type_of_enum_member(c, symbol) }
	return links.type
}

get_type_of_alias :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.type == nil {
		if !push_type_resolution(c, symbol, .Type) {
			return c.error_type
		}
		target_symbol := resolve_alias(c, symbol)
		export_symbol: ^Symbol
		if len(symbol.declarations) > 0 {
			export_symbol = get_target_of_alias_declaration(c, get_declaration_of_alias_symbol(c, symbol), true)
		}
		declared_type: ^Type
		if export_symbol != nil {
			for d in export_symbol.declarations {
				if d.kind == .Export_Assignment {
					if t := try_get_type_from_effective_type_node(c, d); t != nil { declared_type = t; break }
				}
			}
		}
		if links.type == nil {
			if export_symbol != nil && is_duplicated_common_js_export(export_symbol.declarations[:]) && len(symbol.declarations) > 0 {
				links.type = get_flow_type_from_common_js_export(c, export_symbol)
			} else if is_duplicated_common_js_export(symbol.declarations[:]) {
				links.type = c.auto_type
			} else if declared_type != nil {
				links.type = declared_type
			} else if get_symbol_flags(c, target_symbol) & ast.SYMBOL_VALUE != {} {
				links.type = get_type_of_symbol(c, target_symbol)
			} else {
				links.type = c.error_type
			}
		}
		if !pop_type_resolution(c) {
			report_circularity_error(c, export_symbol != nil ? export_symbol : symbol)
			if links.type == nil { links.type = c.error_type }
			return links.type
		}
	}
	return links.type
}

// get_flow_type_from_common_js_export: TS getFlowTypeFromCommonJSExport.
get_flow_type_from_common_js_export :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	root := symbol.declarations[0]
	for root.parent != nil { root = root.parent }
	access_name := ast.unescape_leading_underscores(symbol.escaped_name)
	all_module_exports := true
	for d in symbol.declarations {
		if !(ast.is_in_js_file(d) && ast.is_access_expression(d) && ast.is_module_exports_access_expression(ast.expression_of(d))) { all_module_exports = false; break }
	}
	reference: ^Node
	if all_module_exports {
		module_exports := create_synthetic_property_access(c, create_synthetic_identifier(c, "module"), "exports")
		module_exports.data.(ast.Access).expression.parent = module_exports
		reference = create_synthetic_property_access(c, module_exports, access_name)
		module_exports.parent = reference
	} else {
		exports := create_synthetic_identifier(c, "exports")
		reference = create_synthetic_property_access(c, exports, access_name)
		exports.parent = reference
	}
	reference.parent = root
	if root.kind == .Source_File { reference.flow_node = root.data.(ast.Source_File_Data).end_flow_node }
	return get_flow_type_of_reference(c, reference, c.auto_type, c.undefined_type)
}

get_type_of_instantiated_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.type == nil { links.type = instantiate_type(c, get_type_of_symbol(c, links.target), links.mapper) }
	return links.type
}

get_write_type_of_instantiated_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.write_type == nil { links.write_type = instantiate_type(c, get_write_type_of_symbol(c, links.target), links.mapper) }
	return links.write_type
}

report_circularity_error :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	declaration := symbol.value_declaration
	if declaration != nil {
		if get_effective_type_annotation_node(declaration) != nil {
			error(c, symbol.value_declaration, diag._0_is_referenced_directly_or_indirectly_in_its_own_type_annotation, symbol_to_string(c, symbol))
			return c.error_type
		}
		if c.no_implicit_any && (declaration.kind != .Parameter || ast.initializer(declaration) != nil) {
			error(c, symbol.value_declaration, diag._0_implicitly_has_type_any_because_it_does_not_have_a_type_annotation_and_is_referenced_directly_or_indirectly_in_its_own_initializer, symbol_to_string(c, symbol))
		}
	} else if .Alias in symbol.flags {
		node := get_declaration_of_alias_symbol(c, symbol)
		if node != nil {
			error(c, node, diag.Circular_definition_of_import_alias_0, symbol_to_string(c, symbol))
		}
	}
	return c.any_type
}

get_type_of_symbol_with_deferred_type :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.type == nil {
		links.type = links.deferral_parent.flags & TF_Union != 0 ? get_union_type(c, links.deferral_constituents) : get_intersection_type(c, links.deferral_constituents)
	}
	return links.type
}

get_write_type_of_symbol_with_deferred_type :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.write_type == nil && links.deferral_write_constituents != nil {
		links.write_type = links.deferral_parent.flags & TF_Union != 0 ? get_union_type(c, links.deferral_write_constituents) : get_intersection_type(c, links.deferral_write_constituents)
	}
	return links.write_type
}

get_write_type_of_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	check_flags := get_check_flags(symbol)
	if check_flags & CF_Synthetic_Property != 0 {
		if check_flags & CF_Deferred_Type != 0 {
			w := get_write_type_of_symbol_with_deferred_type(c, symbol)
			return w != nil ? w : get_type_of_symbol_with_deferred_type(c, symbol)
		}
		links := get_symbol_links(c, symbol)
		return links.write_type != nil ? links.write_type : links.type
	}
	if .Property in symbol.flags {
		return remove_missing_type(c, get_type_of_symbol(c, symbol), .Optional in symbol.flags)
	}
	if symbol.flags & ast.SYMBOL_ACCESSOR != {} {
		return check_flags & CF_Instantiated != 0 ? get_write_type_of_instantiated_symbol(c, symbol) : get_write_type_of_accessors(c, symbol)
	}
	return get_type_of_symbol(c, symbol)
}

get_type_of_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	check_flags := get_check_flags(symbol)
	if check_flags & CF_Deferred_Type != 0 {
		return get_type_of_symbol_with_deferred_type(c, symbol)
	}
	if check_flags & CF_Instantiated != 0 {
		return get_type_of_instantiated_symbol(c, symbol)
	}
	if check_flags & CF_Mapped != 0 {
		return get_type_of_mapped_symbol(c, symbol)
	}
	if check_flags & CF_Reverse_Mapped != 0 {
		return get_type_of_reverse_mapped_symbol(c, symbol)
	}
	if symbol.flags & {.Function_Scoped_Variable, .Block_Scoped_Variable, .Property} != {} {
		return get_type_of_variable_or_parameter_or_property(c, symbol)
	}
	if symbol.flags & {.Function, .Method, .Class, .Regular_Enum, .Const_Enum, .Value_Module} != {} {
		return get_type_of_func_class_enum_module(c, symbol)
	}
	if .Enum_Member in symbol.flags {
		return get_type_of_enum_member(c, symbol)
	}
	if symbol.flags & ast.SYMBOL_ACCESSOR != {} {
		return get_type_of_accessors(c, symbol)
	}
	if .Alias in symbol.flags {
		return get_type_of_alias(c, symbol)
	}
	return c.error_type
}

get_non_missing_type_of_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	return remove_missing_type(c, get_type_of_symbol(c, symbol), .Optional in symbol.flags)
}

get_check_flags :: proc(symbol: ^Symbol) -> u32 {
	return symbol.check_flags
}

get_annotated_type_for_assignment_declaration :: proc(c: ^Checker, declared_type: ^Type, expression: ^Node, symbol: ^Symbol, declaration: ^Node) -> ^Type {
	if type_node := get_effective_type_annotation_node(expression.parent); type_node != nil {
		type := get_widened_type(c, get_type_from_type_node(c, type_node))
		if declared_type == nil {
			return type
		} else if !is_error_type(c, declared_type) && !is_error_type(c, type) && !is_type_identical_to(c, declared_type, type) {
			error_next_variable_or_property_declaration_must_have_same_type(c, nil, declared_type, declaration, type)
		}
	}
	if symbol.parent != nil && symbol.parent.value_declaration != nil {
		possibly_annotated := get_function_expression_parent_symbol_or_symbol(c, symbol.parent)
		if possibly_annotated.value_declaration != nil {
			if type_node := get_effective_type_annotation_node(possibly_annotated.value_declaration); type_node != nil {
				if annotation_symbol := get_property_of_type(c, get_type_from_type_node(c, type_node), symbol.escaped_name); annotation_symbol != nil {
					return get_non_missing_type_of_symbol(c, annotation_symbol)
				}
			}
		}
	}
	return declared_type
}

// get_initializer_type_from_define_property_call: the call branch of TS
// getInitializerTypeFromAssignmentDeclaration (Object.defineProperty).
get_initializer_type_from_define_property_call :: proc(c: ^Checker, resolved_symbol: ^Symbol, expression: ^Node) -> ^Type {
	if resolved_symbol != nil { return get_type_of_symbol(c, resolved_symbol) }
	args := ast.nodes(expression.data.(ast.Call).arguments)
	if len(args) < 3 { return c.any_type }
	object_lit_type := check_expression_cached(c, args[2])
	if value_type := get_type_of_property_of_type(c, object_lit_type, "value"); value_type != nil { return value_type }
	if get_func := get_type_of_property_of_type(c, object_lit_type, "get"); get_func != nil {
		if get_sig := get_single_call_signature(c, get_func); get_sig != nil { return get_return_type_of_signature(c, get_sig) }
	}
	if set_func := get_type_of_property_of_type(c, object_lit_type, "set"); set_func != nil {
		if set_sig := get_single_call_signature(c, set_func); set_sig != nil { return get_type_of_first_parameter_of_signature(c, set_sig) }
	}
	return c.any_type
}
