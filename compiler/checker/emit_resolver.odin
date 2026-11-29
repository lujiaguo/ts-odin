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
	if is_alias_symbol_declaration(c, node) {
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

// resolver_is_arguments_local_binding: TS isArgumentsLocalBinding.
resolver_is_arguments_local_binding :: proc(c: ^Checker, node_in: ^Node) -> bool {
	if ast.is_generated_identifier(node_in) { return false }
	node := ast.get_parse_tree_node(node_in)
	if node == nil || node.kind != .Identifier { return false }
	parent := node.parent
	if parent == nil { return false }
	is_property_name := false
	#partial switch parent.kind {
	case .Property_Access_Expression: is_property_name = parent.data.(ast.Access).name == node
	case .Property_Assignment:        is_property_name = parent.data.(ast.Variable_Like).name == node
	}
	return !is_property_name && get_referenced_value_symbol(c, node) == c.arguments_symbol
}

Type_Reference_Serialization_Kind :: enum u8 {
	Unknown,
	Type_With_Construct_Signature_And_Value,
	Void_Nullable_Or_Never_Type,
	Number_Like_Type,
	Big_Int_Like_Type,
	String_Like_Type,
	Boolean_Type,
	Array_Like_Type,
	ES_Symbol_Type,
	Promise,
	Type_With_Call_Signature,
	Object_Type,
}

// resolver_get_type_reference_serialization_kind: TS getTypeReferenceSerializationKind.
resolver_get_type_reference_serialization_kind :: proc(c: ^Checker, type_name_in: ^Node, location_in: ^Node = nil) -> Type_Reference_Serialization_Kind {
	type_name := ast.get_parse_tree_node(type_name_in)
	if type_name == nil || !(type_name.kind == .Identifier || type_name.kind == .Qualified_Name) { return .Unknown }
	location := location_in
	if location != nil {
		location = ast.get_parse_tree_node(location)
		if location == nil { return .Unknown }
	}
	is_type_only := false
	if type_name.kind == .Qualified_Name {
		root_value_symbol := resolve_entity_name(c, get_first_identifier(type_name), ast.SYMBOL_VALUE, true, true, location)
		if root_value_symbol != nil && len(root_value_symbol.declarations) > 0 {
			all := true
			for d in root_value_symbol.declarations { if !is_type_only_import_or_export_declaration(d) { all = false; break } }
			is_type_only = all
		}
	}
	value_symbol := resolve_entity_name(c, type_name, ast.SYMBOL_VALUE, true, true, location)
	resolved_value_symbol := value_symbol
	if value_symbol != nil && .Alias in value_symbol.flags { resolved_value_symbol = resolve_alias(c, value_symbol) }
	is_type_only ||= value_symbol != nil && get_type_only_alias_declaration(c, value_symbol, ast.SYMBOL_VALUE) != nil
	type_symbol := resolve_entity_name(c, type_name, ast.SYMBOL_TYPE, true, true, location)
	resolved_type_symbol := type_symbol
	if type_symbol != nil && .Alias in type_symbol.flags { resolved_type_symbol = resolve_alias(c, type_symbol) }
	if value_symbol == nil {
		is_type_only ||= type_symbol != nil && get_type_only_alias_declaration(c, type_symbol, ast.SYMBOL_TYPE) != nil
	}
	if resolved_value_symbol != nil && resolved_value_symbol == resolved_type_symbol {
		global_promise_symbol := get_global_promise_constructor_symbol(c, false)
		if global_promise_symbol != nil && resolved_value_symbol == global_promise_symbol { return .Promise }
		constructor_type := get_type_of_symbol(c, resolved_value_symbol)
		if constructor_type != nil && is_constructor_type(c, constructor_type) {
			return is_type_only ? .Type_With_Call_Signature : .Type_With_Construct_Signature_And_Value
		}
	}
	if resolved_type_symbol == nil { return is_type_only ? .Object_Type : .Unknown }
	type := get_declared_type_of_symbol(c, resolved_type_symbol)
	if is_error_type(c, type) { return is_type_only ? .Object_Type : .Unknown }
	if type.flags & TF_Any_Or_Unknown != {} { return .Object_Type }
	if is_type_assignable_to_kind(c, type, TF_Void | TF_Nullable | TF_Never) { return .Void_Nullable_Or_Never_Type }
	if is_type_assignable_to_kind(c, type, TF_Boolean_Like) { return .Boolean_Type }
	if is_type_assignable_to_kind(c, type, TF_Number_Like) { return .Number_Like_Type }
	if is_type_assignable_to_kind(c, type, TF_BigInt_Like) { return .Big_Int_Like_Type }
	if is_type_assignable_to_kind(c, type, TF_String_Like) { return .String_Like_Type }
	if is_tuple_type(type) { return .Array_Like_Type }
	if is_type_assignable_to_kind(c, type, TF_ES_Symbol_Like) { return .ES_Symbol_Type }
	if is_function_type(c, type) { return .Type_With_Call_Signature }
	if is_array_type(c, type) { return .Array_Like_Type }
	return .Object_Type
}

@(private = "file")
is_statement_with_locals :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Block, .Case_Block, .For_Statement, .For_In_Statement, .For_Of_Statement: return true
	}
	return false
}

// is_symbol_of_declaration_with_colliding_name: TS checker.ts.
is_symbol_of_declaration_with_colliding_name :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	if symbol.flags & ast.SYMBOL_BLOCK_SCOPED == {} || symbol.value_declaration == nil || symbol.value_declaration.kind == .Source_File { return false }
	links := get_symbol_links(c, symbol)
	if links.is_declaration_with_colliding_name == nil {
		vd := symbol.value_declaration
		container := get_enclosing_block_scope_container(vd)
		catch_binding := vd.kind == .Binding_Element && ast.walk_up_binding_elements_and_patterns(vd).parent.kind == .Catch_Clause
		if container != nil && (is_statement_with_locals(container) || catch_binding) {
			if resolve_name(c, container.parent, symbol.escaped_name, ast.SYMBOL_VALUE, nil, false) != nil {
				links.is_declaration_with_colliding_name = true
			} else if has_node_check_flag(c, vd, NCF_Captured_Block_Scoped_Binding) {
				in_loop := has_node_check_flag(c, vd, NCF_Block_Scoped_Binding_In_Loop)
				in_loop_initializer := is_iteration_statement(container, false)
				in_loop_body_block := container.kind == .Block && container.parent != nil && is_iteration_statement(container.parent, false)
				top := container.kind == .Source_File || container.kind == .Module_Declaration || ast.is_function_like_or_class_static_block_declaration(container)
				links.is_declaration_with_colliding_name = !top && (!in_loop || (!in_loop_initializer && !in_loop_body_block))
			} else {
				links.is_declaration_with_colliding_name = false
			}
		}
	}
	return links.is_declaration_with_colliding_name.? or_else false
}

resolver_get_referenced_declaration_with_colliding_name :: proc(c: ^Checker, node_in: ^Node) -> ^Node {
	if ast.is_generated_identifier(node_in) { return nil }
	node := ast.get_parse_tree_node(node_in)
	if node == nil || node.kind != .Identifier { return nil }
	symbol := get_referenced_value_symbol(c, node)
	if symbol != nil && is_symbol_of_declaration_with_colliding_name(c, symbol) { return symbol.value_declaration }
	return nil
}

resolver_is_declaration_with_colliding_name :: proc(c: ^Checker, node_in: ^Node) -> bool {
	node := ast.get_parse_tree_node(node_in)
	if node == nil { return false }
	symbol := get_symbol_of_declaration(c, node)
	return symbol != nil && is_symbol_of_declaration_with_colliding_name(c, symbol)
}

resolver_is_binding_captured_by_node :: proc(c: ^Checker, node_in, decl_in: ^Node) -> bool {
	node := ast.get_parse_tree_node(node_in)
	decl := ast.get_parse_tree_node(decl_in)
	return node != nil && decl != nil && (decl.kind == .Variable_Declaration || decl.kind == .Binding_Element) && is_binding_captured_by_node(c, node, decl)
}

// resolver_get_external_module_file_from_declaration: TS getExternalModuleFileFromDeclaration.
resolver_get_external_module_file_from_declaration :: proc(c: ^Checker, declaration: ^Node) -> ^ast.Source_File {
	if c == nil || declaration == nil || ast.get_source_file_of_node(declaration) == nil { return nil }
	specifier := declaration.kind == .Module_Declaration ? ast.node_name(declaration) : get_external_module_name(declaration)
	if specifier == nil { return nil }
	module_symbol := resolve_external_module_name_worker(c, specifier, specifier, nil, true)
	if module_symbol == nil { return nil }
	for d in module_symbol.declarations {
		if d.kind == .Source_File { return d.data.(ast.Source_File_Data).file }
	}
	return nil
}
