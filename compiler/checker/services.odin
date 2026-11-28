package checker

// Checker queries used both internally and by language-service style callers
// (getTypeOfNode, getSymbolAtLocation), plus small helpers from utilities.ts
// that the checker needs.

import "../ast"
import "../core"
import "../scanner"

// ---------------------------------------------------------------------------
// Small utilities

has_accessor_modifier :: proc(node: ^Node) -> bool {
	return ast.has_syntactic_modifier(node, .Accessor)
}

is_private_within_ambient :: proc(node: ^Node) -> bool {
	return (ast.has_syntactic_modifier(node, .Private) || ast.is_private_identifier_class_element_declaration(node)) && .Ambient in node.flags
}

get_target_symbol :: proc(c: ^Checker, s: ^Symbol) -> ^Symbol {
	if get_check_flags(s) & CF_Instantiated != 0 {
		if t := get_symbol_links(c, s).target; t != nil { return t }
	}
	return s
}

get_set_accessor_value_parameter :: proc(accessor: ^Node) -> ^Node {
	params := ast.parameters_of(accessor)
	if accessor != nil && params != nil && len(params.nodes) > 0 {
		has_this := len(params.nodes) == 2 && ast.parameter_is_this_keyword(params.nodes[0])
		return params.nodes[has_this ? 1 : 0]
	}
	return nil
}

get_effective_set_accessor_type_annotation_node :: proc(node: ^Node) -> ^Node {
	parameter := get_set_accessor_value_parameter(node)
	return parameter != nil ? ast.get_effective_type_annotation_node(parameter) : nil
}

get_accessor_this_parameter :: proc(accessor: ^Node) -> ^Node {
	params := ast.parameters_of(accessor)
	n := params != nil ? len(params.nodes) : 0
	if n == (accessor.kind == .Get_Accessor ? 1 : 2) {
		return get_this_parameter(accessor)
	}
	return nil
}

is_type_declaration :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Type_Parameter, .Class_Declaration, .Interface_Declaration, .Type_Alias_Declaration, .Enum_Declaration:
		return true
	case .Import_Clause:
		return node.data.(ast.Pair).is_type_only
	case .Import_Specifier:
		if node.parent != nil && node.parent.parent != nil && node.parent.parent.kind == .Import_Clause {
			return node.parent.parent.data.(ast.Pair).is_type_only
		}
		return false
	case .Export_Specifier:
		if node.parent != nil && node.parent.parent != nil && node.parent.parent.kind == .Export_Declaration {
			#partial switch d in node.parent.parent.data {
			case ast.Pair: return d.is_type_only
			}
		}
		return false
	}
	return false
}

is_identifier_text_for_target :: proc(name: string, target: core.Script_Target) -> bool {
	return scanner.is_identifier_text(name)
}

// getNameOfExpando
get_name_of_expando :: proc(node: ^Node) -> ^Node {
	parent := node.parent
	if parent == nil { return nil }
	if parent.kind == .Binary_Expression {
		p := parent
		op := parent.data.(ast.Binary).operator_token.kind
		if (op == .Bar_Bar_Token || op == .Question_Question_Token) && parent.parent != nil && parent.parent.kind == .Binary_Expression {
			p = parent.parent
		}
		b := p.data.(ast.Binary)
		if b.operator_token.kind == .Equals_Token && b.left.kind == .Identifier {
			return b.left
		}
	} else if parent.kind == .Variable_Declaration {
		return parent.data.(ast.Variable_Like).name
	}
	return nil
}

get_referenced_value_symbol :: proc(c: ^Checker, reference: ^Node, start_in_declaration_container := false) -> ^Symbol {
	if resolved := get_node_links(c, reference).resolved_symbol; resolved != nil {
		return resolved
	}
	location := reference
	if start_in_declaration_container {
		parent := reference.parent
		if parent != nil && ast.is_declaration(parent) && ast.node_name(parent) == reference {
			location = get_declaration_container(parent)
		}
	}
	return resolve_name(c, location, escaped_text_of(reference), ast.SYMBOL_VALUE + {.Export_Value, .Alias}, nil, true)
}

filter_primitives_if_contains_non_primitive :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if maybe_type_of_kind(c, type, TF_Non_Primitive) {
		result := filter_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return t.flags & TF_Primitive == 0 })
		if result.flags & TF_Never == 0 {
			return result
		}
	}
	return type
}

for_each_mapped_type_property_key_type_and_index_signature_key_type :: proc(c: ^Checker, type: ^Type, include: Type_Flags, strings_only: bool, cb: proc(c: ^Checker, key_type: ^Type, data: rawptr), data: rawptr) {
	for prop in get_properties_of_type(c, type) {
		cb(c, get_literal_type_from_property(c, prop, include), data)
	}
	if type.flags & TF_Any != 0 {
		cb(c, c.string_type, data)
	} else {
		for info in get_index_infos_of_type(c, type) {
			if !strings_only || info.key_type.flags & (TF_String | TF_Template_Literal) != 0 {
				cb(c, info.key_type, data)
			}
		}
	}
}

get_augmented_properties_of_type :: proc(c: ^Checker, type_in: ^Type) -> []^Symbol {
	type := get_apparent_type(c, type_in)
	props_by_name := ast.symbol_table_make(c.allocator)
	for p in get_properties_of_type(c, type) {
		ast.symbol_table_set(props_by_name, p.escaped_name, p)
	}
	function_type: ^Type
	if len(get_signatures_of_type(c, type, .Call)) > 0 {
		function_type = c.global_callable_function_type
	} else if len(get_signatures_of_type(c, type, .Construct)) > 0 {
		function_type = c.global_newable_function_type
	}
	if function_type != nil {
		for p in get_properties_of_type(c, function_type) {
			if !ast.symbol_table_has(props_by_name, p.escaped_name) {
				ast.symbol_table_set(props_by_name, p.escaped_name, p)
			}
		}
	}
	return get_named_members(c, props_by_name)
}

// ---------------------------------------------------------------------------
// Type arguments of type references

get_type_parameters_for_type_and_symbol :: proc(c: ^Checker, type: ^Type, symbol: ^Symbol) -> []^Type {
	if !is_error_type(c, type) {
		if .Type_Alias in symbol.flags {
			if tps := get_symbol_links(c, symbol).type_parameters; tps != nil { return tps }
		}
		if get_object_flags(type) & OF_Reference != 0 {
			return iface(type_target(type)).local_type_parameters
		}
	}
	return nil
}

get_type_parameters_for_type_reference_or_import :: proc(c: ^Checker, node: ^Node) -> []^Type {
	type := get_type_from_type_node(c, node)
	if !is_error_type(c, type) {
		if symbol := get_node_links(c, node).resolved_symbol; symbol != nil {
			return get_type_parameters_for_type_and_symbol(c, type, symbol)
		}
	}
	return nil
}

get_effective_type_arguments :: proc(c: ^Checker, node: ^Node, type_parameters: []^Type) -> []^Type {
	args := type_arguments_of(node)
	types := make([]^Type, len(args), c.allocator)
	for a, i in args { types[i] = get_type_from_type_node(c, a) }
	return fill_missing_type_arguments(c, types, type_parameters, get_min_type_argument_count(c, type_parameters), ast.is_in_js_file(node))
}

get_effective_type_argument_at_index :: proc(c: ^Checker, node: ^Node, type_parameters: []^Type, index: int) -> ^Type {
	args := type_arguments_of(node)
	if index < len(args) {
		return get_type_from_type_node(c, args[index])
	}
	effective := get_effective_type_arguments(c, node, type_parameters)
	return index < len(effective) ? effective[index] : c.unknown_type
}

// ---------------------------------------------------------------------------
// Static block initialization (isPropertyInitializedInStaticBlocks)

is_property_initialized_in_static_blocks :: proc(c: ^Checker, prop_name: ^Node, prop_type: ^Type, static_blocks: []^Node, start_pos, end_pos: int) -> bool {
	for static_block in static_blocks {
		if static_block.pos >= start_pos && static_block.pos <= end_pos {
			this_node := new_synthetic_node(c, .This_Keyword, ast.Literal{})
			reference := new_synthetic_node(c, .Property_Access_Expression, ast.Access{expression = this_node, name = prop_name})
			this_node.parent = reference
			reference.parent = static_block
			flow_node := static_block.data.(ast.Function_Like).return_flow_node
			reference.flow_node = flow_node
			flow_type := get_flow_type_of_reference(c, reference, prop_type, get_optional_type(c, prop_type), nil, flow_node)
			if !contains_undefined_type(flow_type) {
				return true
			}
		}
	}
	return false
}

// ---------------------------------------------------------------------------
// getTypeOfNode / getSymbolAtLocation

get_regular_type_of_expression :: proc(c: ^Checker, expr_in: ^Node) -> ^Type {
	expr := expr_in
	if is_right_side_of_qualified_name_or_property_access(expr) {
		expr = expr.parent
	}
	return get_regular_type_of_literal_type(c, get_type_of_expression(c, expr))
}

get_type_of_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	if node.kind == .Source_File && !ast.is_external_module(ast.get_source_file_of_node(node)) {
		return c.error_type
	}
	if .In_With_Statement in node.flags {
		return c.error_type
	}
	if ast.is_part_of_type_node(node) {
		return get_type_from_type_node(c, node)
	}
	if ast.is_expression_node(node) {
		return get_regular_type_of_expression(c, node)
	}
	if is_type_declaration(node) {
		symbol := get_symbol_of_declaration(c, node)
		return symbol != nil ? get_declared_type_of_symbol(c, symbol) : c.error_type
	}
	if node.kind == .Binding_Element {
		t := get_type_for_variable_like_declaration(c, node, true, CM_Normal)
		return t != nil ? t : c.error_type
	}
	if ast.is_declaration(node) {
		symbol := get_symbol_of_declaration(c, node)
		return symbol != nil ? get_type_of_symbol(c, symbol) : c.error_type
	}
	if is_declaration_name(node) {
		symbol := get_symbol_at_location(c, node)
		if symbol != nil {
			if node.parent != nil && is_type_declaration(node.parent) {
				return get_declared_type_of_symbol(c, symbol)
			}
			return get_type_of_symbol(c, symbol)
		}
		return c.error_type
	}
	if ast.is_binding_pattern(node) {
		t := get_type_for_variable_like_declaration(c, node.parent, true, CM_Normal)
		return t != nil ? t : c.error_type
	}
	if is_in_right_side_of_import_or_export_assignment(node) {
		if symbol := get_symbol_at_location(c, node); symbol != nil {
			declared := get_declared_type_of_symbol(c, symbol)
			return !is_error_type(c, declared) ? declared : get_type_of_symbol(c, symbol)
		}
	}
	return c.error_type
}

// getSymbolOfNameOrPropertyAccessExpression (simplified)
get_symbol_of_name_or_property_access_expression :: proc(c: ^Checker, name_in: ^Node) -> ^Symbol {
	name := name_in
	if is_declaration_name(name) {
		return get_symbol_of_node(c, name.parent)
	}
	if name.parent.kind == .Export_Assignment && ast.is_entity_name_expression(name) {
		success := resolve_entity_name(c, name, ast.SYMBOL_VALUE + ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE + {.Alias}, true)
		if success != nil && success != c.unknown_symbol { return success }
	} else if is_entity_name(name) && is_in_right_side_of_import_or_export_assignment(name) {
		return get_symbol_of_part_of_right_hand_side_of_import_equals(c, name, true)
	}
	if is_entity_name(name) {
		if import_node := is_import_type_qualifier_part(name); import_node != nil {
			get_type_from_type_node(c, import_node)
			sym := get_node_links(c, name).resolved_symbol
			return sym == c.unknown_symbol ? nil : sym
		}
	}
	for is_right_side_of_qualified_name_or_property_access(name) {
		name = name.parent
	}
	if is_in_name_of_expression_with_type_arguments(name) {
		meaning: Symbol_Flags
		if name.parent.kind == .Expression_With_Type_Arguments {
			meaning = ast.is_part_of_type_node(name) ? ast.SYMBOL_TYPE : ast.SYMBOL_VALUE
			if is_expression_with_type_arguments_in_class_extends_clause(name.parent) { meaning += ast.SYMBOL_VALUE }
		} else {
			meaning = ast.SYMBOL_NAMESPACE
		}
		meaning += {.Alias}
		if ast.is_entity_name_expression(name) {
			if s := resolve_entity_name(c, name, meaning, true); s != nil { return s }
		}
	}
	if ast.is_expression_node(name) {
		if ast.node_is_missing(name) { return nil }
		#partial switch name.kind {
		case .Identifier:
			return resolve_entity_name(c, name, ast.SYMBOL_VALUE, true, true)
		case .Private_Identifier:
			return get_symbol_for_private_identifier_expression(c, name)
		case .Property_Access_Expression, .Qualified_Name:
			links := get_node_links(c, name)
			if links.resolved_symbol != nil { return links.resolved_symbol }
			if name.kind == .Property_Access_Expression {
				check_property_access_expression(c, name, CM_Normal)
				if links.resolved_symbol == nil {
					links.resolved_symbol = get_applicable_index_symbol(c, check_expression_cached(c, ast.expression_of(name)), get_literal_type_from_property_name(c, name.data.(ast.Access).name))
				}
			} else {
				check_qualified_name(c, name, CM_Normal)
			}
			return links.resolved_symbol
		}
	} else if is_entity_name(name) && is_type_reference_identifier(name) {
		meaning := name.parent.kind == .Type_Reference ? ast.SYMBOL_TYPE : ast.SYMBOL_NAMESPACE
		symbol := resolve_entity_name(c, name, meaning, true, true)
		return symbol != nil && symbol != c.unknown_symbol ? symbol : get_unresolved_symbol_for_entity_name(c, name)
	}
	if name.parent.kind == .Type_Predicate {
		return resolve_entity_name(c, name, {.Function_Scoped_Variable}, true)
	}
	return nil
}

// isImportTypeQualifierPart
is_import_type_qualifier_part :: proc(node_in: ^Node) -> ^Node {
	node := node_in
	parent := node.parent
	for parent != nil && parent.kind == .Qualified_Name {
		node = parent
		parent = parent.parent
	}
	if parent != nil && parent.kind == .Import_Type && parent.data.(ast.Import_Type).qualifier == node { return parent }
	return nil
}

is_in_name_of_expression_with_type_arguments :: proc(node_in: ^Node) -> bool {
	node := node_in
	for node.parent != nil && node.parent.kind == .Property_Access_Expression { node = node.parent }
	return node.parent != nil && node.parent.kind == .Expression_With_Type_Arguments
}

is_expression_with_type_arguments_in_class_extends_clause :: proc(node: ^Node) -> bool {
	if node.kind != .Expression_With_Type_Arguments { return false }
	p := node.parent
	if p == nil || p.kind != .Heritage_Clause || p.data.(ast.List_Node).op != .Extends_Keyword { return false }
	return p.parent != nil && ast.is_class_like(p.parent)
}

// getApplicableIndexSymbol
get_applicable_index_symbol :: proc(c: ^Checker, type: ^Type, key_type: ^Type) -> ^Symbol {
	infos := get_applicable_index_infos(c, type, key_type)
	if len(infos) == 0 || type.flags & TF_Object == 0 { return nil }
	members := resolve_structured_type_members(c, type).members
	symbol := members != nil ? ast.symbol_table_get(members, ast.NAME_INDEX) : nil
	all := get_index_infos_of_type(c, type)
	if len(infos) == len(all) { return symbol }
	if symbol != nil {
		links := get_symbol_links(c, symbol)
		decls := make([dynamic]^Node, c.allocator)
		for info in infos {
			if info.declaration != nil { append(&decls, info.declaration) }
		}
		key := ""
		for d in decls { key = concat(key, itoa(int(node_id(d))), ",") }
		if links.filtered_index_symbol_cache == nil { links.filtered_index_symbol_cache = new(map[string]^Symbol, c.allocator) }
		if s, ok := links.filtered_index_symbol_cache[key]; ok { return s }
		copy := create_symbol(c, {.Signature}, ast.NAME_INDEX)
		copy.declarations = decls
		if len(decls) > 0 { copy.parent = type.alias_symbol != nil ? type.alias_symbol : (type.symbol != nil ? type.symbol : get_symbol_at_location(c, decls[0].parent)) }
		links.filtered_index_symbol_cache[key] = copy
		return copy
	}
	return nil
}

get_symbol_at_location :: proc(c: ^Checker, node: ^Node, ignore_errors := false) -> ^Symbol {
	if node.kind == .Source_File {
		return ast.is_external_module(ast.get_source_file_of_node(node)) ? get_merged_symbol(c, node.symbol) : nil
	}
	parent := node.parent
	if parent == nil { return nil }
	if .In_With_Statement in node.flags { return nil }

	if is_declaration_name(node) {
		parent_symbol := get_symbol_of_declaration(c, parent)
		if (parent.kind == .Import_Specifier || parent.kind == .Export_Specifier) && parent.data.(ast.Pair).first == node {
			return get_immediate_aliased_symbol(c, parent_symbol)
		}
		return parent_symbol
	}

	if node.kind == .Identifier {
		if is_in_right_side_of_import_or_export_assignment(node) {
			return get_symbol_of_name_or_property_access_expression(c, node)
		}
		if parent.kind == .Binding_Element && parent.parent != nil && parent.parent.kind == .Object_Binding_Pattern && parent.data.(ast.Variable_Like).property_name == node {
			type_of_pattern := get_type_of_node(c, parent.parent)
			if prop := get_property_of_type(c, type_of_pattern, escaped_text_of(node)); prop != nil {
				return prop
			}
		}
	}

	#partial switch node.kind {
	case .Identifier, .Private_Identifier, .Property_Access_Expression, .Qualified_Name:
		return get_symbol_of_name_or_property_access_expression(c, node)
	case .This_Keyword:
		container := ast.get_this_container(node, false, false)
		if container != nil && ast.is_function_like(container) {
			sig := get_signature_from_declaration(c, container)
			if sig.this_parameter != nil { return sig.this_parameter }
		}
		if ast.is_in_expression_context(node) {
			return check_expression(c, node).symbol
		}
		return get_type_from_this_type_node(c, node).symbol
	case .This_Type:
		return get_type_from_this_type_node(c, node).symbol
	case .Super_Keyword:
		return check_expression(c, node).symbol
	case .Constructor_Keyword:
		if parent.kind == .Constructor && parent.parent != nil {
			return parent.parent.symbol
		}
		return nil
	case .String_Literal, .No_Substitution_Template_Literal:
		if (parent.kind == .Import_Declaration || parent.kind == .Export_Declaration || parent.kind == .External_Module_Reference) ||
		   ast.is_import_call(parent) || ast.is_in_js_file(node) && ast.is_require_call(parent, false) {
			return resolve_external_module_name(c, node, node, ignore_errors)
		}
		fallthrough
	case .Numeric_Literal:
		object_type: ^Type
		if parent.kind == .Element_Access_Expression {
			a := parent.data.(ast.Access)
			if a.name == node { object_type = get_type_of_expression(c, a.expression) }
		}
		if object_type != nil {
			return get_property_of_type(c, object_type, ast.escape_leading_underscores(ast.identifier_text(node)))
		}
		return nil
	case .Default_Keyword, .Function_Keyword, .Equals_Greater_Than_Token, .Class_Keyword:
		return get_symbol_of_node(c, parent)
	case .Meta_Property:
		return check_expression(c, node).symbol
	}
	return nil
}
