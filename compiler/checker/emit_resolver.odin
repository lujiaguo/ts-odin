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
