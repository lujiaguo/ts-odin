package checker

// Emit resolver services for declaration (.d.ts) emit (checker.ts
// createResolver: isEntityNameVisible, hasVisibleDeclarations,
// createTypeOfDeclaration, createReturnTypeOfSignatureDeclaration,
// createTypeOfExpression, isLiteralConstDeclaration,
// requiresAddingImplicitUndefined, isExpandoFunctionDeclaration ...).
// Types are produced as text (the type printer with the declaration emit
// flags); the declaration transformer parses the text back into type nodes.

import "../ast"
import "../jsnum"

DECLARATION_EMIT_TFF :: TFF_No_Truncation | TFF_Multiline_Object_Literals | TFF_Write_Class_Expression_As_Type_Literal |
	TFF_Use_Type_Of_Function | TFF_Use_Structural_Fallback | TFF_Generate_Names_For_Shadowed_Type_Params | TFF_Declaration_Emit

Symbol_Visibility :: enum u8 { Accessible, Not_Accessible, Not_Resolved }

is_late_visibility_painted_statement :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Import_Declaration, .Import_Equals_Declaration, .Variable_Statement, .Class_Declaration, .Function_Declaration,
	     .Module_Declaration, .Type_Alias_Declaration, .Interface_Declaration, .Enum_Declaration:
		return true
	}
	return false
}

// hasVisibleDeclarations: ok=false when some declaration is not visible.
// Aliases (unexported imports and statements) that have to be emitted for
// the symbol to be nameable are marked visible and appended to `aliases`.
has_visible_declarations :: proc(c: ^Checker, symbol: ^Symbol, compute_aliases: bool, aliases: ^[dynamic]^Node) -> bool {
	add_visible_alias :: proc(c: ^Checker, declaration, aliasing: ^Node, compute_aliases: bool, aliases: ^[dynamic]^Node) -> bool {
		if compute_aliases {
			get_node_links(c, declaration).is_visible = true
			append_unique(aliases, aliasing)
		}
		return true
	}
	for declaration in symbol.declarations {
		if declaration.kind == .Identifier { continue }
		if is_declaration_visible(c, declaration) { continue }
		any_import := get_any_import_syntax(declaration)
		if any_import != nil && !ast.has_syntactic_modifier(any_import, .Export) && is_declaration_visible(c, any_import.parent) {
			add_visible_alias(c, declaration, any_import, compute_aliases, aliases)
			continue
		}
		if declaration.kind == .Variable_Declaration && declaration.parent != nil && declaration.parent.parent != nil &&
		   declaration.parent.parent.kind == .Variable_Statement &&
		   !ast.has_syntactic_modifier(declaration.parent.parent, .Export) &&
		   is_declaration_visible(c, declaration.parent.parent.parent) {
			add_visible_alias(c, declaration, declaration.parent.parent, compute_aliases, aliases)
			continue
		}
		if is_late_visibility_painted_statement(declaration) && !ast.has_syntactic_modifier(declaration, .Export) &&
		   is_declaration_visible(c, declaration.parent) {
			add_visible_alias(c, declaration, declaration, compute_aliases, aliases)
			continue
		}
		if declaration.kind == .Binding_Element && .Block_Scoped_Variable in symbol.flags {
			root := declaration
			for root.kind == .Binding_Element || ast.is_binding_pattern(root) { root = root.parent }
			if root.kind == .Parameter { return false }
			stmt := root.parent.parent
			if stmt == nil || stmt.kind != .Variable_Statement { return false }
			if ast.has_syntactic_modifier(stmt, .Export) { continue }
			if !is_declaration_visible(c, stmt.parent) { return false }
			add_visible_alias(c, declaration, stmt, compute_aliases, aliases)
			continue
		}
		return false
	}
	return true
}

// isEntityNameVisible for an entity whose leftmost identifier is `first`
// and whose meaning is given (the transformer works out the meaning, since
// reparsed type nodes have no parents).
entity_name_visibility :: proc(c: ^Checker, first: string, meaning: Symbol_Flags, enclosing: ^Node, aliases: ^[dynamic]^Node) -> Symbol_Visibility {
	symbol := resolve_name(c, enclosing, first, meaning, nil, false)
	if symbol != nil && .Type_Parameter in symbol.flags && meaning & ast.SYMBOL_TYPE != {} { return .Accessible }
	if symbol == nil {
		if first == "this" { return .Accessible }
		return .Not_Resolved
	}
	if has_visible_declarations(c, symbol, aliases != nil, aliases) { return .Accessible }
	return .Not_Accessible
}

// getMeaningOfEntityNameReference for a parse tree entity name.
meaning_of_entity_name_reference :: proc(entity: ^Node) -> Symbol_Flags {
	parent := entity.parent
	if parent.kind == .Type_Query ||
	   parent.kind == .Expression_With_Type_Arguments && !ast.is_part_of_type_node(parent) ||
	   parent.kind == .Computed_Property_Name ||
	   parent.kind == .Type_Predicate && parent.data.(ast.Triple).second == entity {
		return ast.SYMBOL_VALUE + {.Export_Value}
	}
	if entity.kind == .Qualified_Name || entity.kind == .Property_Access_Expression || parent.kind == .Import_Equals_Declaration ||
	   parent.kind == .Qualified_Name && parent.data.(ast.Pair).first == entity ||
	   parent.kind == .Property_Access_Expression && parent.data.(ast.Access).expression == entity ||
	   parent.kind == .Element_Access_Expression && parent.data.(ast.Access).expression == entity {
		return ast.SYMBOL_NAMESPACE
	}
	return ast.SYMBOL_TYPE
}

is_entity_name_visible :: proc(c: ^Checker, entity: ^Node, enclosing: ^Node, aliases: ^[dynamic]^Node) -> Symbol_Visibility {
	first := get_first_identifier(entity)
	return entity_name_visibility(c, escaped_text_of(first), meaning_of_entity_name_reference(entity), enclosing, aliases)
}

requires_adding_implicit_undefined :: proc(c: ^Checker, parameter: ^Node, enclosing: ^Node) -> bool {
	if parameter.kind != .Parameter { return false }
	vl := parameter.data.(ast.Variable_Like)
	required_initialized := false
	if c.strict_null_checks && !is_optional_parameter(c, parameter) && vl.initializer != nil {
		if ast.get_syntactic_modifier_flags(parameter) & ast.MODIFIER_PARAMETER_PROPERTY != {} {
			required_initialized = enclosing != nil && ast.is_function_like_declaration(enclosing)
		} else {
			required_initialized = true
		}
	}
	optional_uninitialized_property := c.strict_null_checks && is_optional_parameter(c, parameter) && vl.initializer == nil &&
		ast.get_syntactic_modifier_flags(parameter) & ast.MODIFIER_PARAMETER_PROPERTY != {}
	if !(required_initialized || optional_uninitialized_property) { return false }
	// declaredParameterTypeContainsUndefined
	if vl.type == nil { return true }
	type := get_type_from_type_node(c, vl.type)
	if type.flags & TF_Undefined != 0 { return false }
	if type.flags & TF_Union != 0 {
		for u in union_types(type) { if u.flags & TF_Undefined != 0 { return false } }
	}
	return true
}

is_literal_const_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	if is_declaration_readonly(c, node) || node.kind == .Variable_Declaration && is_var_const_like(c, node) {
		symbol := get_symbol_of_declaration(c, node)
		if symbol == nil { return false }
		return is_fresh_literal_type(get_type_of_symbol(c, symbol))
	}
	return false
}

// Literal_Const_Value: what literalTypeToNode builds.
Literal_Const_Value :: struct {
	kind:   enum u8 { String, Number, Big_Int, True, False, Enum },
	text:   string, // string value, number/bigint text, enum entity text
	negative: bool,
}

literal_const_value :: proc(c: ^Checker, node: ^Node) -> Literal_Const_Value {
	type := get_type_of_symbol(c, get_symbol_of_declaration(c, node))
	if type.flags & TF_Enum_Like != 0 {
		return {kind = .Enum, text = symbol_to_declaration_expression_text(c, type.symbol, node, ast.SYMBOL_VALUE)}
	}
	if type == c.true_type || type == c.regular_true_type { return {kind = .True} }
	if type == c.false_type || type == c.regular_false_type { return {kind = .False} }
	lit, is_lit := type.data.(Literal_Data)
	if !is_lit { return {kind = .Number, text = "0"} }
	switch v in lit.value {
	case string: return {kind = .String, text = v}
	case f64:
		if v < 0 { return {kind = .Number, text = jsnum.to_string(-v), negative = true} }
		return {kind = .Number, text = jsnum.to_string(v)}
	case Pseudo_Big_Int:
		return {kind = .Big_Int, text = concat(v.base10_value, "n"), negative = v.negative && v.base10_value != "0"}
	}
	return {kind = .Number, text = "0"}
}

@(private = "file")
declaration_flags_for :: proc(c: ^Checker, type: ^Type, symbol: ^Symbol, enclosing: ^Node) -> Type_Format_Flags {
	flags := DECLARATION_EMIT_TFF
	if type.flags & TF_Unique_ES_Symbol != 0 && type.symbol == symbol {
		file := enclosing != nil ? ast.get_source_file_of_node(enclosing) : nil
		for d in symbol.declarations {
			if file == nil || ast.get_source_file_of_node(d) == file { flags |= TFF_Allow_Unique_ES_Symbol_Type; break }
		}
	}
	return flags
}

// createTypeOfDeclaration (the checker-type part of serializeTypeForDeclaration).
type_of_declaration_text :: proc(c: ^Checker, declaration: ^Node, enclosing: ^Node) -> string {
	symbol := get_symbol_of_declaration(c, declaration)
	if symbol == nil { return "any" }
	type: ^Type
	if declaration.kind == .Export_Assignment {
		type = get_widened_type(c, check_expression_cached(c, declaration.data.(ast.Statement_Like).child))
		if .Alias in symbol.flags {
			target := resolve_alias(c, symbol)
			if target != c.unknown_symbol && target.flags & ast.SYMBOL_VALUE != {} { type = get_type_of_symbol(c, target) }
		}
	} else if declaration.kind == .Get_Accessor || declaration.kind == .Set_Accessor {
		type = get_type_of_symbol(c, symbol)
		if declaration.kind == .Set_Accessor { type = get_write_type_of_symbol(c, symbol) }
	} else {
		type = get_widened_literal_type(c, get_type_of_symbol(c, symbol))
	}
	if declaration.kind == .Parameter && requires_adding_implicit_undefined(c, declaration, enclosing) {
		type = get_optional_type(c, type)
	}
	// optional properties and parameters: the question token carries `undefined`
	if (declaration.kind == .Property_Declaration || declaration.kind == .Property_Signature || declaration.kind == .Parameter) &&
	   declaration.data.(ast.Variable_Like).question_token != nil {
		type = remove_missing_type(c, type, true)
	}
	return type_to_string(c, type, enclosing, declaration_flags_for(c, type, symbol, enclosing))
}

// createReturnTypeOfSignatureDeclaration
return_type_of_signature_text :: proc(c: ^Checker, declaration: ^Node, enclosing: ^Node) -> string {
	signature := get_signature_from_declaration(c, declaration)
	if signature == nil { return "any" }
	predicate := get_type_predicate_of_signature(c, signature)
	if predicate != nil {
		return type_predicate_to_string(c, predicate, enclosing, DECLARATION_EMIT_TFF)
	}
	return type_to_string(c, get_return_type_of_signature(c, signature), enclosing, DECLARATION_EMIT_TFF)
}

// createTypeOfExpression
type_of_expression_text :: proc(c: ^Checker, expr: ^Node, enclosing: ^Node) -> string {
	type := get_widened_type(c, get_regular_type_of_expression(c, expr))
	return type_to_string(c, type, enclosing, DECLARATION_EMIT_TFF)
}

is_expando_function_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	symbol: ^Symbol
	if node.kind == .Variable_Declaration {
		vl := node.data.(ast.Variable_Like)
		if vl.type != nil || !is_var_const_like(c, node) { return false }
		init := vl.initializer
		if init == nil || !(init.kind == .Function_Expression || init.kind == .Arrow_Function || init.kind == .Class_Expression) { return false }
		if init.symbol == nil { return false }
		symbol = get_symbol_of_declaration(c, init)
	} else if node.kind == .Function_Declaration {
		symbol = get_symbol_of_declaration(c, node)
	} else {
		return false
	}
	if symbol == nil || symbol.flags & ({.Function} + ast.SYMBOL_VARIABLE) == {} { return false }
	exports := get_exports_of_symbol(c, symbol)
	if exports == nil { return false }
	for p in exports.symbols {
		if p.flags & ast.SYMBOL_VALUE != {} && p.value_declaration != nil && is_expando_property_declaration(p.value_declaration) { return true }
	}
	return false
}

is_expando_property_declaration :: proc(d: ^Node) -> bool {
	if d == nil { return false }
	#partial switch d.kind {
	case .Property_Access_Expression, .Element_Access_Expression: return true
	case .Binary_Expression: return true
	}
	return false
}

get_properties_of_container_function :: proc(c: ^Checker, node: ^Node) -> []^Symbol {
	symbol := get_symbol_of_declaration(c, node)
	if symbol == nil { return nil }
	return get_properties_of_type(c, get_type_of_symbol(c, symbol))
}

is_late_bound_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	symbol := get_symbol_of_declaration(c, node)
	return symbol != nil && get_check_flags(symbol) & CF_Late != 0
}

accessor_type_text :: proc(c: ^Checker, accessor: ^Node, enclosing: ^Node) -> string {
	symbol := get_symbol_of_declaration(c, accessor)
	if symbol == nil { return "any" }
	type := accessor.kind == .Set_Accessor ? get_write_type_of_symbol(c, symbol) : get_type_of_symbol(c, symbol)
	return type_to_string(c, type, enclosing, DECLARATION_EMIT_TFF)
}

type_of_expando_property_text :: proc(c: ^Checker, prop: ^Symbol, enclosing: ^Node) -> string {
	type := get_widened_type(c, get_type_of_symbol(c, prop))
	return type_to_string(c, type, enclosing, DECLARATION_EMIT_TFF)
}

// isImportRequiredByAugmentation
is_import_required_by_augmentation :: proc(c: ^Checker, node: ^Node) -> bool {
	file := ast.get_source_file_of_node(node)
	if file == nil || file.root == nil || file.root.symbol == nil { return false }
	spec := node.data.(ast.Module_Import_Export).module_specifier
	if spec == nil { return false }
	msym := resolve_external_module_name(c, node, spec, true)
	if msym == nil { return false }
	importTarget: ^ast.Source_File
	for d in msym.declarations {
		if d.kind == .Source_File { importTarget = d.data.(ast.Source_File_Data).file }
	}
	if importTarget == nil { return false }
	if importTarget == file { return false }
	exports := get_exports_of_module(c, file.root.symbol)
	for s in exports.symbols {
		merged := get_merged_symbol(c, s)
		if merged == nil { continue }
		for d in merged.declarations {
			if ast.get_source_file_of_node(d) == importTarget { return true }
		}
	}
	return false
}

// resolver.serializeExistingTypeNode with addUndefined
type_node_contains_undefined :: proc(c: ^Checker, type_node: ^Node) -> bool {
	type := get_type_from_type_node(c, type_node)
	if type.flags & TF_Undefined != 0 { return true }
	if type.flags & TF_Union != 0 {
		for m in union_types(type) { if m.flags & TF_Undefined != 0 { return true } }
	}
	return false
}

type_node_text :: proc(c: ^Checker, type_node: ^Node, add_undefined: bool, enclosing: ^Node) -> string {
	type := get_type_from_type_node(c, type_node)
	if add_undefined { type = get_optional_type(c, type) }
	return type_to_string(c, type, enclosing, DECLARATION_EMIT_TFF)
}
