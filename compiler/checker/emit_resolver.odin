package checker

// Emit resolver: the checker queries the transformers use (TS createResolver).
// Each resolver_* entry point takes a possibly synthesized node and maps it
// back to the parse tree first.

import "../ast"

// prepare_for_emit: TS getEmitResolver — fully checks the file so alias
// reference marks are complete.
prepare_for_emit :: proc(c: ^Checker, sf: ^ast.Source_File) {
	_ = get_diagnostics(c, sf)
}

is_alias_resolved_to_value :: proc(c: ^Checker, symbol: ^Symbol, exclude_type_only_values := false) -> bool {
	if symbol == nil { return false }
	if symbol.value_declaration != nil {
		if container := ast.get_source_file_of_node(symbol.value_declaration); container != nil {
			if file_symbol := get_symbol_of_declaration(c, container.root); file_symbol != nil {
				_ = resolve_external_module_symbol(c, file_symbol)
			}
		}
	}
	target := get_export_symbol_of_value_symbol_if_exported(c, resolve_alias(c, symbol))
	if target == c.unknown_symbol {
		return !exclude_type_only_values || get_type_only_alias_declaration(c, symbol) == nil
	}
	return get_symbol_flags(c, symbol, exclude_type_only_values, true) & ast.SYMBOL_VALUE != {} &&
		(should_preserve_const_enums(c) || !is_const_enum_or_const_enum_only_module(target))
}

is_value_alias_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	#partial switch node.kind {
	case .Import_Equals_Declaration:
		return is_alias_resolved_to_value(c, get_symbol_of_declaration(c, node))
	case .Import_Clause, .Namespace_Import, .Import_Specifier, .Export_Specifier:
		symbol := get_symbol_of_declaration(c, node)
		return symbol != nil && is_alias_resolved_to_value(c, symbol, true)
	case .Export_Declaration:
		clause := node.data.(ast.Module_Import_Export).clause
		if clause == nil { return false }
		if clause.kind == .Namespace_Export { return true }
		for e in ast.nodes(clause.data.(ast.List_Node).list) {
			if is_value_alias_declaration(c, e) { return true }
		}
		return false
	case .Export_Assignment:
		e := node.data.(ast.Statement_Like).child
		if e != nil && e.kind == .Identifier {
			return is_alias_resolved_to_value(c, get_symbol_of_declaration(c, node), true)
		}
		return true
	}
	return false
}

is_referenced_alias_declaration :: proc(c: ^Checker, node: ^Node, check_children := false) -> bool {
	if is_alias_symbol_declaration(node) {
		symbol := get_symbol_of_declaration(c, node)
		if symbol != nil {
			links := get_symbol_links(c, symbol)
			if links.referenced { return true }
			target := links.alias_target
			if target != nil && .Export in get_effective_modifier_flags(node) &&
			   get_symbol_flags(c, target) & ast.SYMBOL_VALUE != {} &&
			   (should_preserve_const_enums(c) || !is_const_enum_or_const_enum_only_module(target)) {
				return true
			}
		}
	}
	if check_children {
		Ctx :: struct { c: ^Checker }
		ctx := Ctx{c}
		return ast.for_each_child(node, proc(n: ^Node, user: rawptr) -> bool {
			return is_referenced_alias_declaration((cast(^Ctx)user).c, n, true)
		}, &ctx)
	}
	return false
}

resolver_is_value_alias_declaration :: proc(c: ^Checker, node_in: ^Node) -> bool {
	node := ast.get_parse_tree_node(node_in)
	return node != nil && c.can_collect_symbol_alias_accessability_data ? is_value_alias_declaration(c, node) : true
}

resolver_is_referenced_alias_declaration :: proc(c: ^Checker, node_in: ^Node, check_children := false) -> bool {
	node := ast.get_parse_tree_node(node_in)
	return node != nil && c.can_collect_symbol_alias_accessability_data ? is_referenced_alias_declaration(c, node, check_children) : true
}

resolver_is_top_level_value_import_equals_with_entity_name :: proc(c: ^Checker, node_in: ^Node) -> bool {
	node := ast.get_parse_tree_node(node_in)
	if node == nil || node.kind != .Import_Equals_Declaration || node.parent == nil || node.parent.kind != .Source_File ||
	   !is_internal_module_import_equals_declaration(node) {
		return false
	}
	ref := node.data.(ast.Declaration).body
	return is_alias_resolved_to_value(c, get_symbol_of_declaration(c, node)) && ref != nil && !ast.node_is_missing(ref)
}

resolver_has_node_check_flag :: proc(c: ^Checker, node_in: ^Node, flag: Node_Check_Flags) -> bool {
	node := ast.get_parse_tree_node(node_in)
	if node == nil { return false }
	return has_node_check_flag(c, node, flag)
}

// get_constant_value: TS getConstantValue (enum members and const enum accesses).
get_constant_value :: proc(c: ^Checker, node: ^Node) -> Evaluated_Value {
	if node.kind == .Enum_Member { return get_enum_member_value(c, node).value }
	links := get_node_links(c, node)
	if links.resolved_symbol == nil { _ = check_expression_cached(c, node) }
	symbol := links.resolved_symbol
	if symbol == nil && ast.is_entity_name_expression(node) {
		symbol = resolve_entity_name(c, node, ast.SYMBOL_VALUE, true)
	}
	if symbol != nil && .Enum_Member in symbol.flags {
		member := symbol.value_declaration
		if member != nil && ast.is_enum_const(member.parent) {
			return get_enum_member_value(c, member).value
		}
	}
	return nil
}

resolver_get_constant_value :: proc(c: ^Checker, node_in: ^Node) -> Evaluated_Value {
	node := ast.get_parse_tree_node(node_in)
	if node == nil { return nil }
	#partial switch node.kind {
	case .Enum_Member, .Property_Access_Expression, .Element_Access_Expression:
		return get_constant_value(c, node)
	}
	return nil
}

resolver_get_enum_member_value :: proc(c: ^Checker, node_in: ^Node) -> Evaluator_Result {
	node := ast.get_parse_tree_node(node_in)
	if node == nil || node.kind != .Enum_Member { return {} }
	return get_enum_member_value(c, node)
}

is_implementation_of_overload :: proc(c: ^Checker, node: ^Node) -> bool {
	fl, ok := node.data.(ast.Function_Like)
	if !ok || fl.body == nil || ast.node_is_missing(fl.body) { return false }
	if node.kind == .Get_Accessor || node.kind == .Set_Accessor { return false }
	symbol := get_symbol_of_declaration(c, node)
	sigs := get_signatures_of_symbol(c, symbol)
	return len(sigs) > 1 || len(sigs) == 1 && sigs[0].declaration != node
}

// has_node_check_flag: TS hasNodeCheckFlag. Flags are computed eagerly by the
// full check that prepare_for_emit runs (the lazy noCheck path is not ported).
has_node_check_flag :: proc(c: ^Checker, node: ^Node, flag: Node_Check_Flags) -> bool {
	return get_node_links(c, node).flags & flag != 0
}

// resolver_get_referenced_export_container: TS getReferencedExportContainer.
resolver_get_referenced_export_container :: proc(c: ^Checker, node_in: ^Node, prefix_locals := false) -> ^Node {
	node := ast.get_parse_tree_node(node_in)
	if node == nil || node.kind != .Identifier { return nil }
	start_in_container := node.parent != nil && is_module_or_enum_declaration(node.parent) && ast.node_name(node.parent) == node
	symbol := get_referenced_value_symbol(c, node, start_in_container)
	if symbol == nil { return nil }
	if .Export_Value in symbol.flags {
		export_symbol := get_merged_symbol(c, symbol.export_symbol)
		EXPORT_HAS_LOCAL :: ast.Symbol_Flags{.Function, .Class, .Regular_Enum, .Const_Enum, .Value_Module}
		if !prefix_locals && export_symbol.flags & EXPORT_HAS_LOCAL != {} && export_symbol.flags & ast.SYMBOL_VARIABLE == {} {
			return nil
		}
		symbol = export_symbol
	}
	parent_symbol := get_parent_of_symbol(c, symbol)
	if parent_symbol == nil { return nil }
	if .Value_Module in parent_symbol.flags && parent_symbol.value_declaration != nil && parent_symbol.value_declaration.kind == .Source_File {
		symbol_file := parent_symbol.value_declaration
		reference_file := node
		for reference_file != nil && reference_file.kind != .Source_File { reference_file = reference_file.parent }
		return symbol_file != reference_file ? nil : symbol_file
	}
	for n := node.parent; n != nil; n = n.parent {
		if is_module_or_enum_declaration(n) && get_symbol_of_declaration(c, n) == parent_symbol { return n }
	}
	return nil
}

@(private = "file")
get_referenced_value_or_alias_symbol :: proc(c: ^Checker, reference: ^Node) -> ^Symbol {
	resolved := get_node_links(c, reference).resolved_symbol
	if resolved != nil && resolved != c.unknown_symbol { return resolved }
	return resolve_name(c, reference, escaped_text_of(reference), ast.SYMBOL_VALUE + {.Export_Value, .Alias}, nil, true)
}

// resolver_get_referenced_import_declaration: TS getReferencedImportDeclaration.
resolver_get_referenced_import_declaration :: proc(c: ^Checker, node_in: ^Node) -> ^Node {
	if node_in.emit_node != nil && node_in.emit_node.generated_import_reference != nil {
		return node_in.emit_node.generated_import_reference
	}
	node := ast.get_parse_tree_node(node_in)
	if node == nil || node.kind != .Identifier { return nil }
	symbol := get_referenced_value_or_alias_symbol(c, node)
	if symbol != nil && is_non_local_alias(symbol, ast.SYMBOL_VALUE) && get_type_only_alias_declaration(c, symbol, ast.SYMBOL_VALUE) == nil {
		return get_declaration_of_alias_symbol(c, symbol)
	}
	return nil
}

resolver_get_referenced_value_declaration :: proc(c: ^Checker, reference_in: ^Node) -> ^Node {
	if ast.is_generated_identifier(reference_in) { return nil }
	reference := ast.get_parse_tree_node(reference_in)
	if reference == nil || reference.kind != .Identifier { return nil }
	symbol := get_referenced_value_symbol(c, reference)
	if symbol == nil { return nil }
	return get_export_symbol_of_value_symbol_if_exported(c, symbol).value_declaration
}

resolver_get_referenced_value_declarations :: proc(c: ^Checker, reference_in: ^Node) -> [dynamic]^Node {
	if ast.is_generated_identifier(reference_in) { return nil }
	reference := ast.get_parse_tree_node(reference_in)
	if reference == nil || reference.kind != .Identifier { return nil }
	symbol := get_referenced_value_symbol(c, reference)
	if symbol == nil { return nil }
	r := make([dynamic]^Node)
	for d in get_export_symbol_of_value_symbol_if_exported(c, symbol).declarations {
		#partial switch d.kind {
		case .Variable_Declaration, .Parameter, .Binding_Element, .Property_Declaration, .Property_Assignment,
		     .Shorthand_Property_Assignment, .Enum_Member, .Object_Literal_Expression, .Function_Declaration,
		     .Function_Expression, .Arrow_Function, .Class_Declaration, .Class_Expression, .Enum_Declaration,
		     .Method_Declaration, .Get_Accessor, .Set_Accessor, .Module_Declaration:
			append(&r, d)
		}
	}
	return r
}
