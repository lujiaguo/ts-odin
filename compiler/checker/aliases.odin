package checker

// Alias and module resolution: checker.ts getAnyImportSyntax ..
// symbolIsValue (imports, exports, `export =`, entity names, external
// module lookup).

import "core:strings"

import "../ast"
import "../core"
import "../program"
import "../binder"
import diag "../diagnostics"

get_any_import_syntax :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Import_Equals_Declaration: return node
	case .Import_Clause:             return node.parent
	case .Namespace_Import:          return node.parent.parent
	case .Import_Specifier:          return node.parent.parent.parent
	}
	return nil
}

get_declaration_of_alias_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Node {
	#reverse for d in symbol.declarations {
		if is_alias_symbol_declaration(c, d) { return d }
	}
	return nil
}

// is_alias_symbol_declaration: TS isAliasSymbolDeclaration.
is_alias_symbol_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	#partial switch node.kind {
	case .Import_Equals_Declaration, .Namespace_Export_Declaration, .Namespace_Import, .Namespace_Export,
	     .Import_Specifier, .Export_Specifier, .Shorthand_Property_Assignment:
		return true
	case .Import_Clause:
		return node.data.(ast.Pair).first != nil
	case .Export_Assignment:
		return ast.export_assignment_is_alias(node)
	case .Binary_Expression:
		if ast.get_assignment_declaration_kind(node) == .Module_Exports && ast.export_assignment_is_alias(node) { return true }
	case .Property_Assignment:
		return is_aliasable_or_js_expression(c, ast.initializer(node))
	case .Variable_Declaration:
		return ast.is_variable_declaration_initialized_to_bare_or_accessed_require(node)
	case .Binding_Element:
		return ast.is_variable_declaration_initialized_to_bare_or_accessed_require(node.parent.parent)
	}
	if ast.is_access_expression(node) && node.parent.kind == .Binary_Expression {
		b := node.parent.data.(ast.Binary)
		return b.left == node && b.operator_token.kind == .Equals_Token && is_aliasable_or_js_expression(c, b.right)
	}
	return false
}

is_aliasable_or_js_expression :: proc(c: ^Checker, e: ^Node) -> bool {
	return ast.is_aliasable_expression(e) || e.kind == .Function_Expression && is_js_constructor(c, e)
}

get_target_of_import_equals_declaration :: proc(c: ^Checker, node: ^Node, dont_resolve_alias: bool) -> ^Symbol {
	common_js_property_access := get_common_js_property_access(node)
	if common_js_property_access != nil {
		call := ast.get_leftmost_access_expression(ast.expression_of(common_js_property_access))
		name := call.data.(ast.Call).arguments.nodes[0]
		pname := common_js_property_access.data.(ast.Access).name
		return pname.kind == .Identifier ? resolve_symbol(c, get_property_of_type(c, resolve_external_module_type_by_literal(c, name), escaped_text_of(pname))) : nil
	}
	if node.kind == .Variable_Declaration || node.data.(ast.Declaration).body.kind == .External_Module_Reference {
		arg := get_external_module_require_argument(node)
		if arg == nil { arg = get_external_module_import_equals_declaration_expression(node) }
		immediate := resolve_external_module_name(c, node, arg)
		resolved := resolve_external_module_symbol(c, immediate)
		if resolved != nil && .Node20 <= c.module_kind && c.module_kind <= .NodeNext {
			module_exports := get_export_of_module(c, resolved, "module.exports", node, dont_resolve_alias)
			if module_exports != nil { return module_exports }
		}
		mark_symbol_of_alias_declaration_if_type_only(c, node, immediate, resolved, false)
		return resolved
	}
	resolved := get_symbol_of_part_of_right_hand_side_of_import_equals(c, node.data.(ast.Declaration).body, dont_resolve_alias)
	check_and_report_error_for_resolving_import_alias_to_type_only_symbol(c, node, resolved)
	return resolved
}

check_and_report_error_for_resolving_import_alias_to_type_only_symbol :: proc(c: ^Checker, node: ^Node, resolved: ^Symbol) {
	if mark_symbol_of_alias_declaration_if_type_only(c, node, nil, resolved, false) && !node.data.(ast.Declaration).is_type_only {
		type_only_declaration := get_type_only_alias_declaration(c, get_symbol_of_declaration(c, node))
		is_export := type_only_declaration.kind == .Export_Specifier || type_only_declaration.kind == .Export_Declaration
		message := is_export ? diag.An_import_alias_cannot_reference_a_declaration_that_was_exported_using_export_type : diag.An_import_alias_cannot_reference_a_declaration_that_was_imported_using_import_type
		related := is_export ? diag._0_was_exported_here : diag._0_was_imported_here
		name := type_only_declaration.kind == .Export_Declaration ? "*" : module_export_name_text_unescaped(ast.node_name(type_only_declaration))
		add_related_info(error(c, node.data.(ast.Declaration).body, message), create_diagnostic_for_node(c, type_only_declaration, related, name))
	}
}

resolve_export_by_name :: proc(c: ^Checker, module_symbol: ^Symbol, name: string, source_node: ^Node, dont_resolve_alias: bool) -> ^Symbol {
	export_value := ast.symbol_table_get(module_symbol.exports, ast.NAME_EXPORT_EQUALS)
	export_symbol := export_value != nil ? get_property_of_type(c, get_type_of_symbol(c, export_value), name, true) : ast.symbol_table_get(module_symbol.exports, name)
	resolved := resolve_symbol(c, export_symbol, dont_resolve_alias)
	mark_symbol_of_alias_declaration_if_type_only(c, source_node, export_symbol, resolved, false)
	return resolved
}

is_syntactic_default :: proc(node: ^Node) -> bool {
	return node.kind == .Export_Assignment && !node.data.(ast.Statement_Like).is_export_equals ||
		ast.has_syntactic_modifier(node, .Default) || node.kind == .Export_Specifier || node.kind == .Namespace_Export
}

// Emit syntax of a module specifier (TS host.getEmitSyntaxForUsageLocation).
// Only meaningful for node16+ module kinds, where it depends on the
// importing file's format; files are treated as their declared syntax.
Emit_Syntax :: ast.Resolution_Mode

get_emit_syntax_for_module_specifier_expression :: proc(c: ^Checker, usage: ^Node) -> Emit_Syntax {
	if !ast.is_string_literal_like(usage) { return .None }
	return get_emit_syntax_for_usage_location(c, ast.get_source_file_of_node(usage), usage)
}

get_emit_syntax_for_usage_location :: proc(c: ^Checker, file: ^ast.Source_File, usage: ^Node) -> Emit_Syntax {
	return program.get_emit_syntax_for_usage_location(file, usage, c.options)
}

// implied_node_format: TS host.getImpliedNodeFormatForEmit.
implied_node_format :: proc(c: ^Checker, file: ^ast.Source_File) -> Emit_Syntax {
	return program.get_implied_node_format_for_emit(file, c.options)
}

is_esm_format_import_importing_commonjs_format_file :: proc(usage_mode, target_mode: Emit_Syntax) -> bool {
	return usage_mode == .ES_Next && target_mode == .Common_JS
}

is_only_importable_as_default :: proc(c: ^Checker, usage: ^Node, resolved_module: ^Symbol = nil) -> bool {
	if .Node16 <= c.module_kind && c.module_kind <= .NodeNext {
		usage_mode := get_emit_syntax_for_module_specifier_expression(c, usage)
		if usage_mode == .ES_Next {
			m := resolved_module
			if m == nil { m = resolve_external_module_name(c, usage, usage, true) }
			target_file := m != nil ? get_source_file_of_module(m) : nil
			return target_file != nil && (target_file.is_json || strings.has_suffix(target_file.file_name, ".d.json.ts"))
		}
	}
	return false
}

can_have_synthetic_default :: proc(c: ^Checker, file: ^ast.Source_File, module_symbol: ^Symbol, dont_resolve_alias: bool, usage: ^Node) -> bool {
	usage_mode := file != nil ? get_emit_syntax_for_module_specifier_expression(c, usage) : .None
	if file != nil && usage_mode != .None {
		target_mode := implied_node_format(c, file)
		if usage_mode == .ES_Next && target_mode == .Common_JS && .Node16 <= c.module_kind && c.module_kind <= .NodeNext {
			return true
		}
		if usage_mode == .ES_Next && target_mode == .ES_Next {
			return false
		}
	}
	if !c.allow_synthetic_default_imports {
		return false
	}
	if file == nil || file.is_declaration_file {
		default_export_symbol := resolve_export_by_name(c, module_symbol, ast.NAME_DEFAULT, nil, true)
		if default_export_symbol != nil {
			for d in default_export_symbol.declarations {
				if is_syntactic_default(d) { return false }
			}
		}
		if resolve_export_by_name(c, module_symbol, "___esModule", nil, dont_resolve_alias) != nil {
			return false
		}
		return true
	}
	if !file.is_js {
		return has_export_assignment_symbol(module_symbol)
	}
	// TS checks `typeof file.externalModuleIndicator !== "object"`, i.e. no ES module syntax
	return !has_es_module_syntax(file) && resolve_export_by_name(c, module_symbol, "___esModule", nil, dont_resolve_alias) == nil
}

// has_es_module_syntax: the external module indicator is an import/export
// statement or import.meta, not just a `--moduleDetection force` marker.
has_es_module_syntax :: proc(file: ^ast.Source_File) -> bool {
	return file.external_module_indicator != nil && file.external_module_indicator != file.root
}

get_target_of_import_clause :: proc(c: ^Checker, node: ^Node, dont_resolve_alias: bool) -> ^Symbol {
	module_symbol := resolve_external_module_name(c, node, ast.module_specifier_of(node.parent))
	if module_symbol != nil {
		return get_targetof_module_default(c, module_symbol, node, dont_resolve_alias)
	}
	return nil
}

get_targetof_module_default :: proc(c: ^Checker, module_symbol: ^Symbol, node: ^Node, dont_resolve_alias: bool) -> ^Symbol {
	file: ^ast.Source_File
	for d in module_symbol.declarations {
		if d.kind == .Source_File { file = source_file_of(d); break }
	}
	specifier := get_module_specifier_for_import_or_export(node)
	export_default_symbol: ^Symbol
	if is_shorthand_ambient_module_symbol(module_symbol) {
		export_default_symbol = module_symbol
	} else if file != nil && specifier != nil && .Node20 <= c.module_kind && c.module_kind <= .NodeNext &&
	   get_emit_syntax_for_module_specifier_expression(c, specifier) == .Common_JS && implied_node_format(c, file) == .ES_Next {
		export_module_dot_exports_symbol := resolve_export_by_name(c, module_symbol, "module.exports", node, dont_resolve_alias)
		if export_module_dot_exports_symbol != nil {
			if !core.get_es_module_interop(c.options) {
				error(c, ast.node_name(node), diag.Module_0_can_only_be_default_imported_using_the_1_flag, symbol_to_string(c, module_symbol), "esModuleInterop")
				return nil
			}
			mark_symbol_of_alias_declaration_if_type_only(c, node, export_module_dot_exports_symbol, nil, false)
			return export_module_dot_exports_symbol
		}
		export_default_symbol = resolve_export_by_name(c, module_symbol, ast.NAME_DEFAULT, node, dont_resolve_alias)
	} else {
		export_default_symbol = resolve_export_by_name(c, module_symbol, ast.NAME_DEFAULT, node, dont_resolve_alias)
	}

	if specifier == nil {
		return export_default_symbol
	}
	has_default_only := is_only_importable_as_default(c, specifier, module_symbol)
	has_synthetic_default := can_have_synthetic_default(c, file, module_symbol, dont_resolve_alias, specifier)
	if export_default_symbol == nil && !has_synthetic_default && !has_default_only {
		if has_export_assignment_symbol(module_symbol) && !c.allow_synthetic_default_imports {
			compiler_option_name := c.module_kind >= .ES2015 ? "allowSyntheticDefaultImports" : "esModuleInterop"
			export_equals_symbol := ast.symbol_table_get(module_symbol.exports, ast.NAME_EXPORT_EQUALS)
			export_assignment := export_equals_symbol.value_declaration
			err := error(c, ast.node_name(node), diag.Module_0_can_only_be_default_imported_using_the_1_flag, symbol_to_string(c, module_symbol), compiler_option_name)
			if export_assignment != nil {
				add_related_info(err, create_diagnostic_for_node(c, export_assignment, diag.This_module_is_declared_with_export_and_can_only_be_used_with_a_default_import_when_using_the_0_flag, compiler_option_name))
			}
		} else if node.kind == .Import_Clause {
			report_non_default_export(c, module_symbol, node)
		} else {
			name := ast.node_name(node)
			if node.kind == .Import_Specifier || node.kind == .Export_Specifier {
				if pn := node.data.(ast.Pair).first; pn != nil { name = pn }
			}
			error_no_module_member_symbol(c, module_symbol, module_symbol, node, name)
		}
	} else if has_synthetic_default || has_default_only {
		resolved := resolve_external_module_symbol(c, module_symbol, dont_resolve_alias)
		if resolved == nil { resolved = resolve_symbol(c, module_symbol, dont_resolve_alias) }
		mark_symbol_of_alias_declaration_if_type_only(c, node, module_symbol, resolved, false)
		return resolved
	}
	mark_symbol_of_alias_declaration_if_type_only(c, node, export_default_symbol, nil, false)
	return export_default_symbol
}

get_module_specifier_for_import_or_export :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Import_Clause:
		return ast.module_specifier_of(node.parent)
	case .Import_Equals_Declaration:
		ref := node.data.(ast.Declaration).body
		return ref.kind == .External_Module_Reference ? ref.data.(ast.Single).child : nil
	case .Namespace_Import:
		return ast.module_specifier_of(node.parent.parent)
	case .Import_Specifier:
		return ast.module_specifier_of(node.parent.parent.parent)
	case .Export_Specifier:
		return ast.module_specifier_of(node.parent.parent)
	}
	panic("unexpected node kind")
}

report_non_default_export :: proc(c: ^Checker, module_symbol: ^Symbol, node: ^Node) {
	if ast.symbol_table_has(module_symbol.exports, node.symbol.escaped_name) {
		error(c, ast.node_name(node), diag.Module_0_has_no_default_export_Did_you_mean_to_use_import_1_from_0_instead, symbol_to_string(c, module_symbol), symbol_to_string(c, node.symbol))
	} else {
		diagnostic := error(c, ast.node_name(node), diag.Module_0_has_no_default_export, symbol_to_string(c, module_symbol))
		export_star := ast.symbol_table_get(module_symbol.exports, ast.NAME_EXPORT_STAR)
		if export_star != nil {
			for decl in export_star.declarations {
				if decl.kind == .Export_Declaration && ast.module_specifier_of(decl) != nil {
					m := resolve_external_module_name(c, decl, ast.module_specifier_of(decl))
					if m != nil && ast.symbol_table_has(m.exports, ast.NAME_DEFAULT) {
						add_related_info(diagnostic, create_diagnostic_for_node(c, decl, diag.export_Asterisk_does_not_re_export_a_default))
						break
					}
				}
			}
		}
	}
}

get_target_of_namespace_import :: proc(c: ^Checker, node: ^Node, dont_resolve_alias: bool) -> ^Symbol {
	module_specifier := ast.module_specifier_of(node.parent.parent)
	immediate := resolve_external_module_name(c, node, module_specifier)
	resolved := resolve_es_module_symbol(c, immediate, module_specifier, dont_resolve_alias, false)
	mark_symbol_of_alias_declaration_if_type_only(c, node, immediate, resolved, false)
	return resolved
}

get_target_of_namespace_export :: proc(c: ^Checker, node: ^Node, dont_resolve_alias: bool) -> ^Symbol {
	module_specifier := ast.module_specifier_of(node.parent)
	immediate: ^Symbol
	resolved: ^Symbol
	if module_specifier != nil {
		immediate = resolve_external_module_name(c, node, module_specifier)
		resolved = resolve_es_module_symbol(c, immediate, module_specifier, dont_resolve_alias, false)
	}
	mark_symbol_of_alias_declaration_if_type_only(c, node, immediate, resolved, false)
	return resolved
}

// combine_value_and_type_symbols: a synthetic symbol combining the value side
// of one symbol with the type/namespace side of another.
combine_value_and_type_symbols :: proc(c: ^Checker, value_symbol, type_symbol: ^Symbol) -> ^Symbol {
	if value_symbol == c.unknown_symbol && type_symbol == c.unknown_symbol {
		return c.unknown_symbol
	}
	if value_symbol.flags & (ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE) != {} {
		return value_symbol
	}
	result := create_symbol(c, value_symbol.flags + type_symbol.flags, value_symbol.escaped_name)
	result.declarations = make([dynamic]^Node, c.allocator)
	for d in value_symbol.declarations { append_unique(&result.declarations, d) }
	for d in type_symbol.declarations { append_unique(&result.declarations, d) }
	result.parent = value_symbol.parent != nil ? value_symbol.parent : type_symbol.parent
	if value_symbol.value_declaration != nil { result.value_declaration = value_symbol.value_declaration }
	if type_symbol.members != nil { result.members = clone_symbol_table(c, type_symbol.members) }
	if value_symbol.exports != nil { result.exports = clone_symbol_table(c, value_symbol.exports) }
	return result
}

get_export_of_module :: proc(c: ^Checker, symbol: ^Symbol, name_text: string, specifier: ^Node, dont_resolve_alias: bool) -> ^Symbol {
	if symbol.flags & ast.SYMBOL_MODULE != {} {
		export_symbol := ast.symbol_table_get(get_exports_of_symbol(c, symbol), name_text)
		resolved := resolve_symbol(c, export_symbol, dont_resolve_alias)
		links := get_symbol_links(c, symbol)
		export_star_declaration: ^Node
		if links.type_only_export_star_map != nil {
			export_star_declaration = links.type_only_export_star_map[name_text] or_else nil
		}
		mark_symbol_of_alias_declaration_if_type_only(c, specifier, export_symbol, resolved, false, export_star_declaration, name_text)
		return resolved
	}
	return nil
}

get_property_of_variable :: proc(c: ^Checker, symbol: ^Symbol, name: string) -> ^Symbol {
	if symbol.flags & ast.SYMBOL_VARIABLE != {} {
		if v, ok := symbol.value_declaration.data.(ast.Variable_Like); ok && v.type != nil {
			return resolve_symbol(c, get_property_of_type(c, get_type_from_type_node(c, v.type), name))
		}
	}
	return nil
}

get_external_module_member :: proc(c: ^Checker, node, specifier: ^Node, dont_resolve_alias := false) -> ^Symbol {
	module_specifier := get_external_module_require_argument(node)
	if module_specifier == nil { module_specifier = ast.module_specifier_of(node) }
	module_symbol := resolve_external_module_name(c, node, module_specifier)
	name := specifier.kind != .Property_Access_Expression ? specifier_property_name_or_name(specifier) : ast.node_name(specifier)
	if name.kind != .Identifier && name.kind != .String_Literal {
		return nil
	}
	name_text := module_export_name_text_escaped(c, name)
	suppress_interop_error := name_text == ast.NAME_DEFAULT && c.allow_synthetic_default_imports
	target_symbol := resolve_es_module_symbol(c, module_symbol, module_specifier, false, suppress_interop_error)
	if target_symbol != nil {
		if name_text != "" || name.kind == .String_Literal {
			if is_shorthand_ambient_module_symbol(module_symbol) {
				return module_symbol
			}
			symbol_from_variable: ^Symbol
			if module_symbol != nil && module_symbol.exports != nil && ast.symbol_table_get(module_symbol.exports, ast.NAME_EXPORT_EQUALS) != nil {
				symbol_from_variable = get_property_of_type(c, get_type_of_symbol(c, target_symbol), name_text, true)
			} else {
				symbol_from_variable = get_property_of_variable(c, target_symbol, name_text)
			}
			symbol_from_variable = resolve_symbol(c, symbol_from_variable, dont_resolve_alias)
			symbol_from_module := get_export_of_module(c, target_symbol, name_text, specifier, dont_resolve_alias)
			if symbol_from_module == nil && name_text == ast.NAME_DEFAULT {
				file: ^ast.Source_File
				for d in module_symbol.declarations {
					if d.kind == .Source_File { file = source_file_of(d); break }
				}
				if is_only_importable_as_default(c, module_specifier, module_symbol) || can_have_synthetic_default(c, file, module_symbol, dont_resolve_alias, module_specifier) {
					symbol_from_module = resolve_external_module_symbol(c, module_symbol, dont_resolve_alias)
					if symbol_from_module == nil { symbol_from_module = resolve_symbol(c, module_symbol, dont_resolve_alias) }
				}
			}
			symbol := symbol_from_module != nil && symbol_from_variable != nil && symbol_from_module != symbol_from_variable ? combine_value_and_type_symbols(c, symbol_from_variable, symbol_from_module) : (symbol_from_module != nil ? symbol_from_module : symbol_from_variable)
			if (specifier.kind == .Import_Specifier || specifier.kind == .Export_Specifier) && is_only_importable_as_default(c, module_specifier, module_symbol) && name_text != ast.NAME_DEFAULT {
				error(c, name, diag.Named_imports_from_a_JSON_file_into_an_ECMAScript_module_are_not_allowed_when_module_is_set_to_0, module_kind_name(c.module_kind))
			} else if symbol == nil {
				error_no_module_member_symbol(c, module_symbol, target_symbol, node, name)
			}
			return symbol
		}
	}
	return nil
}

// specifier_property_name_or_name: `propertyName || name` of an import or
// export specifier or binding element.
specifier_property_name_or_name :: proc(n: ^Node) -> ^Node {
	#partial switch d in n.data {
	case ast.Pair:
		return d.first != nil ? d.first : d.second
	case ast.Variable_Like:
		return d.property_name != nil ? d.property_name : d.name
	}
	return ast.node_name(n)
}

module_kind_name :: proc(k: core.Module_Kind) -> string {
	switch k {
	case .None:     return "None"
	case .CommonJS: return "CommonJS"
	case .AMD:      return "AMD"
	case .UMD:      return "UMD"
	case .System:   return "System"
	case .ES2015:   return "ES2015"
	case .ES2020:   return "ES2020"
	case .ES2022:   return "ES2022"
	case .ESNext:   return "ESNext"
	case .Node16:   return "Node16"
	case .Node18:   return "Node18"
	case .Node20:   return "Node20"
	case .NodeNext: return "NodeNext"
	case .Preserve: return "Preserve"
	}
	return ""
}

error_no_module_member_symbol :: proc(c: ^Checker, module_symbol, target_symbol: ^Symbol, node, name: ^Node) {
	module_name := get_fully_qualified_name(c, module_symbol, node)
	declaration_name := declaration_name_to_string(name)
	suggestion := name.kind == .Identifier ? get_suggested_symbol_for_nonexistent_module(c, name, target_symbol) : nil
	if suggestion != nil {
		suggestion_name := symbol_to_string(c, suggestion)
		diagnostic := error(c, name, diag._0_has_no_exported_member_named_1_Did_you_mean_2, module_name, declaration_name, suggestion_name)
		if suggestion.value_declaration != nil {
			add_related_info(diagnostic, create_diagnostic_for_node(c, suggestion.value_declaration, diag._0_is_declared_here, suggestion_name))
		}
	} else {
		if ast.symbol_table_has(module_symbol.exports, ast.NAME_DEFAULT) {
			error(c, name, diag.Module_0_has_no_exported_member_1_Did_you_mean_to_use_import_1_from_0_instead, module_name, declaration_name)
		} else {
			report_non_exported_member(c, node, name, declaration_name, module_symbol, module_name)
		}
	}
}

report_non_exported_member :: proc(c: ^Checker, node, name: ^Node, declaration_name: string, module_symbol: ^Symbol, module_name: string) {
	local_symbol: ^Symbol
	if vd := module_symbol.value_declaration; vd != nil && vd.locals != nil {
		local_symbol = ast.symbol_table_get(vd.locals, module_export_name_text_escaped(c, name))
	}
	exports := module_symbol.exports
	if local_symbol != nil {
		exported_equals_symbol := ast.symbol_table_get(exports, ast.NAME_EXPORT_EQUALS)
		if exported_equals_symbol != nil {
			if get_symbol_if_same_reference(c, exported_equals_symbol, local_symbol) != nil {
				report_invalid_import_equals_export_member(c, node, name, declaration_name, module_name)
			} else {
				error(c, name, diag.Module_0_has_no_exported_member_1, module_name, declaration_name)
			}
		} else {
			exported_symbol: ^Symbol
			if exports != nil {
				for s in exports.symbols {
					if get_symbol_if_same_reference(c, s, local_symbol) != nil { exported_symbol = s; break }
				}
			}
			diagnostic := exported_symbol != nil ? error(c, name, diag.Module_0_declares_1_locally_but_it_is_exported_as_2, module_name, declaration_name, symbol_to_string(c, exported_symbol)) : error(c, name, diag.Module_0_declares_1_locally_but_it_is_not_exported, module_name, declaration_name)
			for decl, index in local_symbol.declarations {
				add_related_info(diagnostic, create_diagnostic_for_node(c, decl, index == 0 ? diag._0_is_declared_here : diag.and_here, declaration_name))
			}
		}
	} else {
		error(c, name, diag.Module_0_has_no_exported_member_1, module_name, declaration_name)
	}
}

report_invalid_import_equals_export_member :: proc(c: ^Checker, node, name: ^Node, declaration_name, module_name: string) {
	interop := core.get_es_module_interop(c.options)
	if c.module_kind >= .ES2015 {
		message := interop ? diag._0_can_only_be_imported_by_using_a_default_import : diag._0_can_only_be_imported_by_turning_on_the_esModuleInterop_flag_and_using_a_default_import
		error(c, name, message, declaration_name)
	} else if ast.is_in_js_file(node) {
		message := interop ? diag._0_can_only_be_imported_by_using_a_require_call_or_by_using_a_default_import : diag._0_can_only_be_imported_by_using_a_require_call_or_by_turning_on_the_esModuleInterop_flag_and_using_a_default_import
		error(c, name, message, declaration_name)
	} else {
		message := interop ? diag._0_can_only_be_imported_by_using_import_1_require_2_or_a_default_import : diag._0_can_only_be_imported_by_using_import_1_require_2_or_by_turning_on_the_esModuleInterop_flag_and_using_a_default_import
		error(c, name, message, declaration_name, declaration_name, module_name)
	}
}

get_target_of_import_specifier :: proc(c: ^Checker, node: ^Node, dont_resolve_alias: bool) -> ^Symbol {
	if node.kind == .Import_Specifier && module_export_name_is_default(specifier_property_name_or_name(node)) {
		specifier := get_module_specifier_for_import_or_export(node)
		module_symbol := specifier != nil ? resolve_external_module_name(c, node, specifier) : nil
		if module_symbol != nil {
			return get_targetof_module_default(c, module_symbol, node, dont_resolve_alias)
		}
	}
	root := node.kind == .Binding_Element ? ast.get_root_declaration(node) : node.parent.parent.parent
	common_js_property_access := get_common_js_property_access(root)
	resolved := get_external_module_member(c, root, common_js_property_access != nil ? common_js_property_access : node, dont_resolve_alias)
	name := specifier_property_name_or_name(node)
	if common_js_property_access != nil && resolved != nil && name.kind == .Identifier {
		return resolve_symbol(c, get_property_of_type(c, get_type_of_symbol(c, resolved), escaped_text_of(name)), dont_resolve_alias)
	}
	mark_symbol_of_alias_declaration_if_type_only(c, node, nil, resolved, false)
	return resolved
}

get_common_js_property_access :: proc(node: ^Node) -> ^Node {
	if node.kind == .Variable_Declaration {
		init := ast.initializer(node)
		if init != nil && init.kind == .Property_Access_Expression { return init }
	}
	return nil
}

get_target_of_namespace_export_declaration :: proc(c: ^Checker, node: ^Node, dont_resolve_alias: bool) -> ^Symbol {
	if node.parent.symbol != nil || node.parent.kind == .Source_File {
		resolved := resolve_external_module_symbol(c, node.parent.symbol, dont_resolve_alias)
		mark_symbol_of_alias_declaration_if_type_only(c, node, nil, resolved, false)
		return resolved
	}
	return nil
}

get_target_of_export_specifier :: proc(c: ^Checker, node: ^Node, meaning: Symbol_Flags, dont_resolve_alias := false) -> ^Symbol {
	name := specifier_property_name_or_name(node)
	if module_export_name_is_default(name) {
		specifier := get_module_specifier_for_import_or_export(node)
		module_symbol := specifier != nil ? resolve_external_module_name(c, node, specifier) : nil
		if module_symbol != nil {
			return get_targetof_module_default(c, module_symbol, node, dont_resolve_alias)
		}
	}
	resolved: ^Symbol
	if ast.module_specifier_of(node.parent.parent) != nil {
		resolved = get_external_module_member(c, node.parent.parent, node, dont_resolve_alias)
	} else if name.kind != .String_Literal {
		resolved = resolve_entity_name(c, name, meaning, false, dont_resolve_alias)
	}
	mark_symbol_of_alias_declaration_if_type_only(c, node, nil, resolved, false)
	return resolved
}

get_target_of_export_assignment :: proc(c: ^Checker, node: ^Node, dont_resolve_alias: bool) -> ^Symbol {
	expression := node.kind == .Export_Assignment ? node.data.(ast.Statement_Like).child : node.data.(ast.Binary).right
	resolved := get_target_of_alias_like_expression(c, expression, dont_resolve_alias)
	mark_symbol_of_alias_declaration_if_type_only(c, node, nil, resolved, false)
	return resolved
}

get_target_of_alias_like_expression :: proc(c: ^Checker, expression: ^Node, dont_resolve_alias: bool) -> ^Symbol {
	if expression.kind == .Class_Expression {
		return check_expression_cached(c, expression).symbol
	}
	if !is_entity_name(expression) && !ast.is_entity_name_expression(expression) {
		return nil
	}
	alias_like := resolve_entity_name(c, expression, ast.SYMBOL_VALUE + ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE, true, dont_resolve_alias)
	if alias_like != nil {
		return alias_like
	}
	check_expression_cached(c, expression)
	return get_node_links(c, expression).resolved_symbol
}

get_target_of_access_expression :: proc(c: ^Checker, node: ^Node, dont_recursively_resolve: bool) -> ^Symbol {
	if !(node.parent.kind == .Binary_Expression && node.parent.data.(ast.Binary).left == node && node.parent.data.(ast.Binary).operator_token.kind == .Equals_Token) {
		return nil
	}
	return get_target_of_alias_like_expression(c, node.parent.data.(ast.Binary).right, dont_recursively_resolve)
}

get_target_of_alias_declaration :: proc(c: ^Checker, node: ^Node, dont_recursively_resolve := false) -> ^Symbol {
	#partial switch node.kind {
	case .Import_Equals_Declaration, .Variable_Declaration:
		return get_target_of_import_equals_declaration(c, node, dont_recursively_resolve)
	case .Import_Clause:
		return get_target_of_import_clause(c, node, dont_recursively_resolve)
	case .Namespace_Import:
		return get_target_of_namespace_import(c, node, dont_recursively_resolve)
	case .Namespace_Export:
		return get_target_of_namespace_export(c, node, dont_recursively_resolve)
	case .Import_Specifier, .Binding_Element:
		return get_target_of_import_specifier(c, node, dont_recursively_resolve)
	case .Export_Specifier:
		return get_target_of_export_specifier(c, node, ast.SYMBOL_VALUE + ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE, dont_recursively_resolve)
	case .Export_Assignment, .Binary_Expression:
		return get_target_of_export_assignment(c, node, dont_recursively_resolve)
	case .Namespace_Export_Declaration:
		return get_target_of_namespace_export_declaration(c, node, dont_recursively_resolve)
	case .Shorthand_Property_Assignment:
		return resolve_entity_name(c, ast.node_name(node), ast.SYMBOL_VALUE + ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE, true, dont_recursively_resolve)
	case .Property_Assignment:
		return get_target_of_alias_like_expression(c, ast.initializer(node), dont_recursively_resolve)
	case .Element_Access_Expression, .Property_Access_Expression:
		return get_target_of_access_expression(c, node, dont_recursively_resolve)
	}
	panic("unexpected alias declaration")
}

// is_non_local_alias: an alias that does not merge with a local declaration,
// or a JS container which may merge an alias with a local declaration.
is_non_local_alias :: proc(symbol: ^Symbol, excludes := ast.SYMBOL_VALUE + ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE) -> bool {
	if symbol == nil { return false }
	return symbol.flags & (excludes + {.Alias}) == {.Alias} || .Alias in symbol.flags && .Assignment in symbol.flags
}

resolve_symbol :: proc(c: ^Checker, symbol: ^Symbol, dont_resolve_alias := false) -> ^Symbol {
	return !dont_resolve_alias && is_non_local_alias(symbol) ? resolve_alias(c, symbol) : symbol
}

resolve_alias :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol {
	assert(.Alias in symbol.flags, "Should only get Alias here.")
	links := get_symbol_links(c, symbol)
	if links.alias_target == nil {
		links.alias_target = c.resolving_symbol
		node := get_declaration_of_alias_symbol(c, symbol)
		if node == nil { panic("alias without declaration") }
		target := get_target_of_alias_declaration(c, node)
		if links.alias_target == c.resolving_symbol {
			links.alias_target = target != nil ? target : c.unknown_symbol
		} else {
			error(c, node, diag.Circular_definition_of_import_alias_0, symbol_to_string(c, symbol))
		}
	} else if links.alias_target == c.resolving_symbol {
		links.alias_target = c.unknown_symbol
	}
	return links.alias_target
}

try_resolve_alias :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol {
	links := get_symbol_links(c, symbol)
	if links.alias_target != c.resolving_symbol {
		return resolve_alias(c, symbol)
	}
	return nil
}

// get_symbol_flags: combined flags of a symbol and all alias targets it
// resolves to; SYMBOL_ALL if an alias resolves to unknown.
get_symbol_flags :: proc(c: ^Checker, symbol_in: ^Symbol, exclude_type_only_meanings := false, exclude_local_meanings := false) -> Symbol_Flags {
	symbol := symbol_in
	type_only_declaration := exclude_type_only_meanings ? get_type_only_alias_declaration(c, symbol) : nil
	type_only_declaration_is_export_star := type_only_declaration != nil && type_only_declaration.kind == .Export_Declaration
	type_only_resolution: ^Symbol
	if type_only_declaration != nil {
		if type_only_declaration_is_export_star {
			ms := ast.module_specifier_of(type_only_declaration)
			type_only_resolution = resolve_external_module_name(c, ms, ms, true)
		} else {
			type_only_resolution = resolve_alias(c, type_only_declaration.symbol)
		}
	}
	type_only_export_star_targets: ^Symbol_Table
	if type_only_declaration_is_export_star && type_only_resolution != nil {
		type_only_export_star_targets = get_exports_of_module(c, type_only_resolution)
	}
	flags := exclude_local_meanings ? Symbol_Flags{} : symbol.flags
	seen_symbols: map[^Symbol]struct{}
	seen_symbols.allocator = context.temp_allocator
	for (.Alias in symbol.flags) {
		target := get_export_symbol_of_value_symbol_if_exported(c, resolve_alias(c, symbol))
		if !type_only_declaration_is_export_star && target == type_only_resolution ||
		   type_only_export_star_targets != nil && ast.symbol_table_get(type_only_export_star_targets, target.escaped_name) == target {
			break
		}
		if target == c.unknown_symbol {
			return ast.SYMBOL_ALL
		}
		if target == symbol || target in seen_symbols {
			break
		}
		if .Alias in target.flags {
			if len(seen_symbols) == 0 { seen_symbols[symbol] = {} }
			seen_symbols[target] = {}
		}
		flags += target.flags
		symbol = target
	}
	return flags
}

// mark_symbol_of_alias_declaration_if_type_only: TS
// markSymbolOfAliasDeclarationIfTypeOnly.
mark_symbol_of_alias_declaration_if_type_only :: proc(c: ^Checker, alias_declaration: ^Node, immediate_target, final_target: ^Symbol, overwrite_empty: bool, export_star_declaration: ^Node = nil, export_star_name := "") -> bool {
	if alias_declaration == nil || alias_declaration.kind == .Property_Access_Expression { return false }
	source_symbol := get_symbol_of_declaration(c, alias_declaration)
	if is_type_only_import_or_export_declaration(alias_declaration) {
		links := get_symbol_links(c, source_symbol)
		links.type_only_declaration = alias_declaration
		links.type_only_declaration_set = true
		return true
	}
	if export_star_declaration != nil {
		links := get_symbol_links(c, source_symbol)
		links.type_only_declaration = export_star_declaration
		links.type_only_declaration_set = true
		if source_symbol.escaped_name != export_star_name {
			links.type_only_export_star_name = export_star_name
		}
		return true
	}
	links := get_symbol_links(c, source_symbol)
	return mark_symbol_of_alias_declaration_if_type_only_worker(c, links, immediate_target, overwrite_empty) ||
		mark_symbol_of_alias_declaration_if_type_only_worker(c, links, final_target, overwrite_empty)
}

mark_symbol_of_alias_declaration_if_type_only_worker :: proc(c: ^Checker, links: ^Symbol_Links, target: ^Symbol, overwrite_empty: bool) -> bool {
	if target != nil && (!links.type_only_declaration_set || overwrite_empty && links.type_only_declaration == nil) {
		export_symbol := ast.symbol_table_get(target.exports, ast.NAME_EXPORT_EQUALS)
		if export_symbol == nil { export_symbol = target }
		type_only: ^Node
		for d in export_symbol.declarations {
			if is_type_only_import_or_export_declaration(d) { type_only = d; break }
		}
		if type_only == nil {
			type_only = get_symbol_links(c, export_symbol).type_only_declaration
		}
		links.type_only_declaration = type_only
		links.type_only_declaration_set = true
	}
	return links.type_only_declaration != nil
}

// get_type_only_alias_declaration: the type-only import or export a symbol
// directly or indirectly resolves to. `include` restricts it to aliases whose
// target has one of those meanings.
get_type_only_alias_declaration :: proc(c: ^Checker, symbol: ^Symbol, include: Maybe(Symbol_Flags) = nil) -> ^Node {
	if .Alias not_in symbol.flags {
		return nil
	}
	links := get_symbol_links(c, symbol)
	if !links.type_only_declaration_set {
		links.type_only_declaration_set = true
		links.type_only_declaration = nil
		resolved := resolve_symbol(c, symbol)
		first := len(symbol.declarations) > 0 ? symbol.declarations[0] : nil
		immediate := get_declaration_of_alias_symbol(c, symbol) != nil ? get_immediate_aliased_symbol(c, symbol) : nil
		mark_symbol_of_alias_declaration_if_type_only(c, first, immediate, resolved, true)
	}
	inc, has_include := include.?
	if !has_include {
		return links.type_only_declaration
	}
	if links.type_only_declaration != nil {
		resolved: ^Symbol
		if links.type_only_declaration.kind == .Export_Declaration {
			name := links.type_only_export_star_name != "" ? links.type_only_export_star_name : symbol.escaped_name
			resolved = resolve_symbol(c, ast.symbol_table_get(get_exports_of_module(c, links.type_only_declaration.symbol.parent), name))
		} else {
			resolved = resolve_alias(c, links.type_only_declaration.symbol)
		}
		return get_symbol_flags(c, resolved) & inc != {} ? links.type_only_declaration : nil
	}
	return nil
}

get_immediate_aliased_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol {
	assert(.Alias in symbol.flags, "Should only get Alias here.")
	links := get_symbol_links(c, symbol)
	if links.immediate_target == nil {
		node := get_declaration_of_alias_symbol(c, symbol)
		if node == nil { panic("alias without declaration") }
		links.immediate_target = get_target_of_alias_declaration(c, node, true)
	}
	return links.immediate_target
}

get_symbol_of_part_of_right_hand_side_of_import_equals :: proc(c: ^Checker, entity_name_in: ^Node, dont_resolve_alias := false) -> ^Symbol {
	entity_name := entity_name_in
	if entity_name.kind == .Identifier && is_right_side_of_qualified_name_or_property_access(entity_name) {
		entity_name = entity_name.parent
	}
	if entity_name.kind == .Identifier || entity_name.parent.kind == .Qualified_Name {
		return resolve_entity_name(c, entity_name, ast.SYMBOL_NAMESPACE, false, dont_resolve_alias)
	}
	assert(entity_name.parent.kind == .Import_Equals_Declaration)
	return resolve_entity_name(c, entity_name, ast.SYMBOL_VALUE + ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE, false, dont_resolve_alias)
}

get_fully_qualified_name :: proc(c: ^Checker, symbol: ^Symbol, containing_location: ^Node = nil) -> string {
	if symbol.parent != nil {
		return concat(get_fully_qualified_name(c, symbol.parent, containing_location), ".", symbol_to_string(c, symbol))
	}
	return symbol_to_string(c, symbol, containing_location, nil, SFF_Do_Not_Include_Symbol_Chain | SFF_Allow_Any_Node_Kind)
}

get_containing_qualified_name_node :: proc(node: ^Node) -> ^Node {
	node := node
	for node.parent.kind == .Qualified_Name { node = node.parent }
	return node
}

try_get_qualified_name_as_value :: proc(c: ^Checker, node: ^Node) -> ^Symbol {
	left := get_first_identifier(node)
	symbol := resolve_name(c, left, escaped_text_of(left), ast.SYMBOL_VALUE, nil, true, false, left)
	if symbol == nil { return nil }
	for left.parent.kind == .Qualified_Name {
		type := get_type_of_symbol(c, symbol)
		symbol = get_property_of_type(c, type, escaped_text_of(left.parent.data.(ast.Pair).second))
		if symbol == nil { return nil }
		left = left.parent
	}
	return symbol
}

// resolve_entity_name resolves a qualified name and any involved aliases.
resolve_entity_name :: proc(c: ^Checker, name: ^Node, meaning: Symbol_Flags, ignore_errors := false, dont_resolve_alias := false, location: ^Node = nil) -> ^Symbol {
	if ast.node_is_missing(name) {
		return nil
	}
	namespace_meaning := ast.SYMBOL_NAMESPACE + (ast.is_in_js_file(name) ? meaning & ast.SYMBOL_VALUE : {})
	symbol: ^Symbol
	if name.kind == .Identifier {
		message := meaning == namespace_meaning || .Synthesized in name.flags ? diag.Cannot_find_namespace_0 : get_cannot_find_name_diagnostic_for_name(c, get_first_identifier(name))
		loc := location != nil ? location : name
		symbol_from_js_prototype: ^Symbol
		if ast.is_in_js_file(name) && .Synthesized not_in name.flags {
			symbol_from_js_prototype = resolve_entity_name_from_assignment_declaration(c, name, meaning)
		}
		symbol = get_merged_symbol(c, resolve_name(c, loc, escaped_text_of(name), meaning, ignore_errors || symbol_from_js_prototype != nil ? nil : message, true, false, name))
		if symbol == nil {
			return get_merged_symbol(c, symbol_from_js_prototype)
		}
	} else if name.kind == .Qualified_Name || name.kind == .Property_Access_Expression {
		left, right: ^Node
		if name.kind == .Qualified_Name {
			left, right = name.data.(ast.Pair).first, name.data.(ast.Pair).second
		} else {
			left, right = name.data.(ast.Access).expression, name.data.(ast.Access).name
		}
		namespace := resolve_entity_name(c, left, namespace_meaning, ignore_errors, false, location)
		if namespace == nil || ast.node_is_missing(right) {
			return nil
		} else if namespace == c.unknown_symbol {
			return namespace
		}
		if vd := namespace.value_declaration; vd != nil && ast.is_in_js_file(vd) && core.get_emit_module_resolution_kind(c.options) != .Bundler &&
		   vd.kind == .Variable_Declaration && ast.initializer(vd) != nil && is_common_js_require(c, ast.initializer(vd)) {
			module_name := ast.initializer(vd).data.(ast.Call).arguments.nodes[0]
			module_sym := resolve_external_module_name(c, module_name, module_name)
			if module_sym != nil {
				resolved_module_symbol := resolve_external_module_symbol(c, module_sym)
				if resolved_module_symbol != nil {
					namespace = resolved_module_symbol
				}
			}
		}
		right_name := escaped_text_of(right)
		symbol = get_merged_symbol(c, get_symbol(c, get_exports_of_symbol(c, namespace), right_name, meaning))
		if symbol == nil && .Alias in namespace.flags {
			symbol = get_merged_symbol(c, get_symbol(c, get_exports_of_symbol(c, resolve_alias(c, namespace)), right_name, meaning))
		}
		if symbol == nil {
			if !ignore_errors {
				namespace_name := get_fully_qualified_name(c, namespace)
				declaration_name := declaration_name_to_string(right)
				suggestion_for_nonexistent_module := get_suggested_symbol_for_nonexistent_module(c, right, namespace)
				if suggestion_for_nonexistent_module != nil {
					error(c, right, diag._0_has_no_exported_member_named_1_Did_you_mean_2, namespace_name, declaration_name, symbol_to_string(c, suggestion_for_nonexistent_module))
					return nil
				}
				containing_qualified_name := name.kind == .Qualified_Name ? get_containing_qualified_name_node(name) : nil
				can_suggest_typeof := c.global_object_type != nil && meaning & ast.SYMBOL_TYPE != {} && containing_qualified_name != nil &&
					containing_qualified_name.parent.kind != .Type_Of_Expression && try_get_qualified_name_as_value(c, containing_qualified_name) != nil
				if can_suggest_typeof {
					error(c, containing_qualified_name, diag._0_refers_to_a_value_but_is_being_used_as_a_type_here_Did_you_mean_typeof_0, entity_name_to_string(containing_qualified_name))
					return nil
				}
				if meaning & ast.SYMBOL_NAMESPACE != {} && name.parent.kind == .Qualified_Name {
					parent_right := name.parent.data.(ast.Pair).second
					exported_type_symbol := get_merged_symbol(c, get_symbol(c, get_exports_of_symbol(c, namespace), escaped_text_of(parent_right), ast.SYMBOL_TYPE))
					if exported_type_symbol != nil {
						error(c, parent_right, diag.Cannot_access_0_1_because_0_is_a_type_but_not_a_namespace_Did_you_mean_to_retrieve_the_type_of_the_property_1_in_0_with_0_1,
							symbol_to_string(c, exported_type_symbol), ast.identifier_text(parent_right))
						return nil
					}
				}
				error(c, right, diag.Namespace_0_has_no_exported_member_1, namespace_name, declaration_name)
			}
			return nil
		}
	} else {
		panic("Unknown entity name kind.")
	}
	if .Synthesized not_in name.flags && is_entity_name(name) && (.Alias in symbol.flags || name.parent.kind == .Export_Assignment) {
		mark_symbol_of_alias_declaration_if_type_only(c, get_alias_declaration_from_name(name), symbol, nil, true)
	}
	return symbol.flags & meaning != {} || dont_resolve_alias ? symbol : resolve_alias(c, symbol)
}

get_alias_declaration_from_name :: proc(node: ^Node) -> ^Node {
	node := node
	#partial switch node.parent.kind {
	case .Import_Clause, .Import_Specifier, .Namespace_Import, .Export_Specifier, .Export_Assignment, .Import_Equals_Declaration, .Namespace_Export:
		return node.parent
	case .Qualified_Name:
		for {
			node = node.parent
			if node.parent.kind != .Qualified_Name { break }
		}
		return get_alias_declaration_from_name(node)
	}
	return nil
}

resolve_external_module_name :: proc(c: ^Checker, location, module_reference_expression: ^Node, ignore_errors := false) -> ^Symbol {
	is_classic := core.get_emit_module_resolution_kind(c.options) == .Classic
	error_message := is_classic ? diag.Cannot_find_module_0_Did_you_mean_to_set_the_moduleResolution_option_to_nodenext_or_to_add_aliases_to_the_paths_option : diag.Cannot_find_module_0_or_its_corresponding_type_declarations
	return resolve_external_module_name_worker(c, location, module_reference_expression, ignore_errors ? nil : error_message, ignore_errors)
}

resolve_external_module_name_worker :: proc(c: ^Checker, location, module_reference_expression: ^Node, module_not_found_error: Maybe(Message), ignore_errors := false, is_for_augmentation := false) -> ^Symbol {
	if module_reference_expression == nil || !ast.is_string_literal_like(module_reference_expression) { return nil }
	return resolve_external_module(c, location, ast.identifier_text(module_reference_expression), module_not_found_error, !ignore_errors ? module_reference_expression : nil, is_for_augmentation)
}

resolve_external_module :: proc(c: ^Checker, location: ^Node, module_reference: string, module_not_found_error: Maybe(Message), error_node: ^Node, is_for_augmentation := false) -> ^Symbol {
	if error_node != nil && strings.has_prefix(module_reference, "@types/") {
		without := module_reference[len("@types/"):]
		error(c, error_node, diag.Cannot_import_type_declaration_files_Consider_importing_0_instead_of_1, without, module_reference)
	}
	ambient_module := try_find_ambient_module(c, module_reference, true)
	if ambient_module != nil {
		return ambient_module
	}
	current_source_file := ast.get_source_file_of_node(location)
	context_specifier := get_context_specifier_for_resolution(location)
	mode: ast.Resolution_Mode
	if context_specifier != nil && ast.is_string_literal_like(context_specifier) {
		mode = program.get_mode_for_usage_location(current_source_file, context_specifier, c.options)
	} else {
		mode = program.get_default_resolution_mode_for_file(current_source_file, c.options)
	}
	resolved_module := program.get_resolved_module(c.program, current_source_file, module_reference, mode)
	resolution_mode := mode
	resolution_diagnostic: Maybe(Message)
	if error_node != nil && resolved_module != nil {
		resolution_diagnostic = get_resolution_diagnostic(c, resolved_module, current_source_file)
	}
	source_file: ^ast.Source_File
	if resolved_module != nil {
		rd, has_rd := resolution_diagnostic.?
		if !has_rd || rd.code == diag.Module_0_was_resolved_to_1_but_jsx_is_not_set.code {
			source_file = resolved_module.file
			// host.getSourceFile: the file may be in the program for another reason (e.g. as a root)
			if source_file == nil { source_file = program.get_source_file(c.program, resolved_module.resolved_file_name) }
		}
	}
	if source_file != nil {
		if rd, ok := resolution_diagnostic.?; ok {
			error(c, error_node, rd, module_reference, resolved_module.resolved_file_name)
		}
		resolved_using_ts_extension := resolved_using_ts_extension(module_reference)
		if resolved_using_ts_extension && is_declaration_file_name(module_reference) {
			import_or_export := find_import_or_export_for_ts_extension_check(location)
			if error_node != nil && import_or_export != nil && !is_type_only_node(import_or_export) || find_ancestor_pred(location, ast.is_import_call) != nil {
				error(c, error_node, diag.A_declaration_file_cannot_be_imported_without_import_type_Did_you_mean_to_import_an_implementation_file_0_instead,
					get_suggested_import_source(c, module_reference, try_extract_ts_extension(module_reference)))
			}
		} else if resolved_using_ts_extension && !should_allow_importing_ts_extension(c, current_source_file.file_name) {
			import_or_export := find_import_or_export_for_ts_extension_check(location)
			if error_node != nil && !(import_or_export != nil && is_type_only_node(import_or_export) || find_ancestor_kind(location, .Import_Type) != nil) {
				ts_extension := try_extract_ts_extension(module_reference)
				error(c, error_node, diag.An_import_path_can_only_end_with_a_0_extension_when_allowImportingTsExtensions_is_enabled, ts_extension)
			}
		} else if core.is_true(c.options.rewrite_relative_import_extensions) && .Ambient not_in location.flags && !is_declaration_file_name(module_reference) &&
		   !(location.kind == .Import_Type && is_literal_import_type_node(location)) && !is_part_of_type_only_import_or_export_declaration(location) {
			should_rewrite := checker_should_rewrite_module_specifier(module_reference, c.options)
			// resolvedUsingTsExtension: the specifier names the resolved file itself
			used_ts_ext := resolved_using_ts_extension && strings.has_suffix(resolved_module.resolved_file_name, module_reference[strings.last_index_byte(module_reference, '/') + 1:])
			if !used_ts_ext && should_rewrite {
				error(c, error_node, diag.This_relative_import_path_is_unsafe_to_rewrite_because_it_looks_like_a_file_name_but_actually_resolves_to_0,
					get_relative_path_from_file(program.get_normalized_absolute_path(current_source_file.file_name, c.program.host.current_directory, context.temp_allocator), resolved_module.resolved_file_name))
			} else if used_ts_ext && !should_rewrite && program.source_file_may_be_emitted(c.program, source_file) {
				ext := module_reference[strings.last_index_byte(module_reference, '.'):]
				error(c, error_node, diag.This_import_uses_a_0_extension_to_resolve_to_an_input_TypeScript_file_but_will_not_be_rewritten_during_emit_because_it_is_not_a_relative_path, ext)
			}
		}

		if source_file.root.symbol != nil {
			if error_node != nil && resolved_module.is_external_library_import && !resolution_extension_is_ts_or_json(resolved_module.extension) {
				error_on_implicit_any_module(c, false, error_node, current_source_file, resolved_module, module_reference)
			}
			if error_node != nil && (c.module_kind == .Node16 || c.module_kind == .Node18) {
				check_sync_import_of_es_module(c, location, error_node, current_source_file, source_file, module_reference)
			}
			return get_merged_symbol(c, source_file.root.symbol)
		}
		if error_node != nil && module_not_found_error != nil && !is_side_effect_import(error_node) {
			error(c, error_node, diag.File_0_is_not_a_module, source_file.file_name)
		}
		return nil
	}

	if len(c.pattern_ambient_modules) > 0 {
		pattern := find_best_pattern_match(c.pattern_ambient_modules[:], module_reference)
		if pattern != nil {
			augmentation := c.pattern_ambient_module_augmentations[module_reference] or_else nil
			if augmentation != nil {
				return get_merged_symbol(c, augmentation)
			}
			return get_merged_symbol(c, pattern.symbol)
		}
	}

	if error_node == nil {
		return nil
	}

	rd, has_rd := resolution_diagnostic.?
	if resolved_module != nil && !resolution_extension_is_ts_or_json(resolved_module.extension) && !has_rd ||
	   has_rd && rd.code == diag.Could_not_find_a_declaration_file_for_module_0_1_implicitly_has_an_any_type.code {
		if is_for_augmentation {
			error(c, error_node, diag.Invalid_module_name_in_augmentation_Module_0_resolves_to_an_untyped_module_at_1_which_cannot_be_augmented, module_reference, resolved_module.resolved_file_name)
		} else {
			error_on_implicit_any_module(c, c.no_implicit_any && module_not_found_error != nil, error_node, current_source_file, resolved_module, module_reference)
		}
		return nil
	}

	if msg, ok := module_not_found_error.?; ok {
		if has_rd {
			error(c, error_node, rd, module_reference, resolved_module.resolved_file_name)
		} else {
			is_extensionless_relative_path_import := program.path_is_relative(module_reference) && !program.has_extension(module_reference)
			resolution_kind := core.get_emit_module_resolution_kind(c.options)
			resolution_is_node16_or_next := resolution_kind == .Node16 || resolution_kind == .NodeNext
			mode := get_emit_syntax_for_usage_location(c, current_source_file, error_node)
			if !core.get_resolve_json_module(c.options) && strings.has_suffix(module_reference, ".json") && resolution_kind != .Classic && has_json_module_emit_enabled(c) {
				error(c, error_node, diag.Cannot_find_module_0_Consider_using_resolveJsonModule_to_import_module_with_json_extension, module_reference)
			} else if mode == .ES_Next && resolution_is_node16_or_next && is_extensionless_relative_path_import {
				absolute_ref := program.get_normalized_absolute_path(module_reference, program.get_directory_path(current_source_file.file_name), context.temp_allocator)
				tsx_ext := (c.options.jsx.? or_else .None) == .Preserve ? ".jsx" : ".js"
				suggested_extensions := [][2]string{{".mts", ".mjs"}, {".ts", ".js"}, {".cts", ".cjs"}, {".mjs", ".mjs"}, {".js", ".js"}, {".cjs", ".cjs"}, {".tsx", tsx_ext}, {".jsx", ".jsx"}, {".json", ".json"}}
				suggested_ext := ""
				for se in suggested_extensions {
					if program.file_exists(c.program, strings.concatenate({absolute_ref, se[0]}, context.temp_allocator)) { suggested_ext = se[1]; break }
				}
				if suggested_ext != "" {
					error(c, error_node, diag.Relative_import_paths_need_explicit_file_extensions_in_ECMAScript_imports_when_moduleResolution_is_node16_or_nodenext_Did_you_mean_0, strings.concatenate({module_reference, suggested_ext}))
				} else {
					error(c, error_node, diag.Relative_import_paths_need_explicit_file_extensions_in_ECMAScript_imports_when_moduleResolution_is_node16_or_nodenext_Consider_adding_an_extension_to_the_import_path)
				}
			} else if alt := program.get_unresolved_alternate_result(c.program, current_source_file, module_reference, resolution_mode); alt != "" {
				tmp := program.Resolved_Module{alternate_result = alt}
				error_info := create_module_not_found_chain(c, &tmp, module_reference, module_reference)
				error_or_suggestion_chain(c, true, error_node, chain_diagnostic_messages(c, error_info, msg, module_reference))
			} else {
				error(c, error_node, msg, module_reference)
			}
		}
	}
	return nil
}

@(private = "file")
find_import_or_export_for_ts_extension_check :: proc(location: ^Node) -> ^Node {
	if imp := find_ancestor_kind(location, .Import_Declaration); imp != nil {
		return imp.data.(ast.Module_Import_Export).clause
	}
	for n := location; n != nil; n = n.parent {
		if n.kind == .Import_Equals_Declaration || n.kind == .Export_Declaration { return n }
	}
	return nil
}

@(private = "file")
is_type_only_node :: proc(n: ^Node) -> bool {
	#partial switch d in n.data {
	case ast.Pair:                 return d.is_type_only
	case ast.Declaration:          return d.is_type_only
	case ast.Module_Import_Export: return d.is_type_only
	}
	return false
}

@(private = "file")
get_suggested_import_source :: proc(c: ^Checker, module_reference, ts_extension: string) -> string {
	without := strings.has_suffix(module_reference, ts_extension) ? module_reference[:len(module_reference) - len(ts_extension)] : module_reference
	if c.module_kind >= .ES2015 && c.module_kind <= .ESNext {
		prefer_ts := is_declaration_file_name(module_reference) && should_allow_importing_ts_extension(c, "")
		ext: string
		if ts_extension == ".mts" || ts_extension == ".d.mts" {
			ext = prefer_ts ? ".mts" : ".mjs"
		} else if ts_extension == ".cts" || ts_extension == ".d.mts" {
			ext = prefer_ts ? ".cts" : ".cjs"
		} else {
			ext = prefer_ts ? ".ts" : ".js"
		}
		return concat(without, ext)
	}
	return without
}

error_on_implicit_any_module :: proc(c: ^Checker, is_error: bool, error_node: ^Node, source_file: ^ast.Source_File, resolved: ^program.Resolved_Module, module_reference: string) {
	if is_side_effect_import(error_node) {
		return
	}
	error_info: ^Message_Chain
	if !program.is_external_module_name_relative(module_reference) && resolved.package_name != "" {
		error_info = create_module_not_found_chain(c, resolved, module_reference, resolved.package_name)
	}
	chain := chain_diagnostic_messages(c, error_info, diag.Could_not_find_a_declaration_file_for_module_0_1_implicitly_has_an_any_type, module_reference, resolved.resolved_file_name)
	error_or_suggestion_chain(c, is_error, error_node, chain)
}

// create_module_not_found_chain: TS createModuleNotFoundChain.
create_module_not_found_chain :: proc(c: ^Checker, resolved: ^program.Resolved_Module, module_reference, package_name: string) -> ^Message_Chain {
	p := c.program
	mangled := program.mangle_scoped_package_name(package_name)
	if alt := resolved.alternate_result; alt != "" {
		if core.get_emit_module_resolution_kind(c.options) == .Node10 {
			return chain_diagnostic_messages(c, nil, diag.There_are_types_at_0_but_this_result_could_not_be_resolved_under_your_current_moduleResolution_setting_Consider_updating_to_node16_nodenext_or_bundler, alt)
		}
		lib := strings.contains(alt, "/node_modules/@types/") ? strings.concatenate({"@types/", mangled}) : package_name
		return chain_diagnostic_messages(c, nil, diag.There_are_types_at_0_but_this_result_could_not_be_resolved_when_respecting_package_json_exports_The_1_library_may_need_to_update_its_package_json_or_typings, alt, lib)
	}
	if program.types_package_exists(p, package_name) {
		return chain_diagnostic_messages(c, nil, diag.If_the_0_package_actually_exposes_this_module_consider_sending_a_pull_request_to_amend_https_Colon_Slash_Slashgithub_com_SlashDefinitelyTyped_SlashDefinitelyTyped_Slashtree_Slashmaster_Slashtypes_Slash_1, package_name, mangled)
	}
	if program.package_bundles_types(p, package_name) {
		return chain_diagnostic_messages(c, nil, diag.If_the_0_package_actually_exposes_this_module_try_adding_a_new_declaration_d_ts_file_containing_declare_module_1, package_name, module_reference)
	}
	return chain_diagnostic_messages(c, nil, diag.Try_npm_i_save_dev_types_Slash_1_if_it_exists_or_add_a_new_declaration_d_ts_file_containing_declare_module_0, module_reference, mangled)
}

// get_resolution_diagnostic: TS getResolutionDiagnostic (program.ts).
get_resolution_diagnostic :: proc(c: ^Checker, resolved: ^program.Resolved_Module, file: ^ast.Source_File) -> Maybe(Message) {
	o := c.options
	need_jsx :: proc(o: ^core.Compiler_Options) -> Maybe(Message) {
		if _, ok := o.jsx.?; ok { return nil }
		return diag.Module_0_was_resolved_to_1_but_jsx_is_not_set
	}
	need_allow_js :: proc(o: ^core.Compiler_Options) -> Maybe(Message) {
		if core.get_allow_js(o) || !core.get_strict_option_value(o, o.no_implicit_any) { return nil }
		return diag.Could_not_find_a_declaration_file_for_module_0_1_implicitly_has_an_any_type
	}
	switch resolved.extension {
	case ".ts", ".d.ts", ".mts", ".d.mts", ".cts", ".d.cts":
		return nil
	case ".tsx":
		return need_jsx(o)
	case ".jsx":
		if m, ok := need_jsx(o).?; ok { return m }
		return need_allow_js(o)
	case ".js", ".mjs", ".cjs":
		return need_allow_js(o)
	case ".json":
		if core.get_resolve_json_module(o) { return nil }
		return diag.Module_0_was_resolved_to_1_but_resolveJsonModule_is_not_used
	}
	if file.is_declaration_file || core.is_true(o.allow_arbitrary_extensions) { return nil }
	return diag.Module_0_was_resolved_to_1_but_allowArbitraryExtensions_is_not_set
}

resolve_external_module_symbol :: proc(c: ^Checker, module_symbol: ^Symbol, dont_resolve_alias := false) -> ^Symbol {
	if module_symbol != nil && module_symbol.exports != nil {
		export_equals := resolve_symbol(c, ast.symbol_table_get(module_symbol.exports, ast.NAME_EXPORT_EQUALS), dont_resolve_alias)
		exported := get_common_js_export_equals(c, get_merged_symbol(c, export_equals), get_merged_symbol(c, module_symbol))
		m := get_merged_symbol(c, exported)
		return m != nil ? m : module_symbol
	}
	return nil
}

get_common_js_export_equals :: proc(c: ^Checker, exported, module_symbol: ^Symbol) -> ^Symbol {
	if exported == nil || exported == c.unknown_symbol || exported == module_symbol || ast.symbol_table_len(module_symbol.exports) == 1 || .Alias in exported.flags {
		return exported
	}
	links := get_symbol_links(c, exported)
	if links.cjs_export_merged != nil {
		return links.cjs_export_merged
	}
	merged := .Transient in exported.flags ? exported : clone_symbol(c, exported)
	merged.flags += {.Value_Module}
	if merged.exports == nil {
		merged.exports = ast.symbol_table_make(c.allocator)
	}
	for name, i in module_symbol.exports.names {
		if name == ast.NAME_EXPORT_EQUALS { continue }
		s := module_symbol.exports.symbols[i]
		existing := ast.symbol_table_get(merged.exports, name)
		ast.symbol_table_set(merged.exports, name, existing != nil ? merge_symbol(c, existing, s) : s)
	}
	if merged == exported {
		get_symbol_links(c, merged).resolved_exports = nil
		get_symbol_links(c, merged).resolved_members = nil
	}
	get_symbol_links(c, merged).cjs_export_merged = merged
	links.cjs_export_merged = merged
	return merged
}

// resolve_es_module_symbol: an external module with an `export =` may be
// referenced as an ES module if the target is a module or variable.
resolve_es_module_symbol :: proc(c: ^Checker, module_symbol: ^Symbol, referencing_location: ^Node, dont_resolve_alias, suppress_interop_error: bool) -> ^Symbol {
	symbol := resolve_external_module_symbol(c, module_symbol, dont_resolve_alias)
	if !dont_resolve_alias && symbol != nil {
		if !suppress_interop_error && symbol.flags & (ast.SYMBOL_MODULE + ast.SYMBOL_VARIABLE) == {} && get_declaration_of_kind(symbol, .Source_File) == nil {
			compiler_option_name := c.module_kind >= .ES2015 ? "allowSyntheticDefaultImports" : "esModuleInterop"
			error(c, referencing_location, diag.This_module_can_only_be_referenced_with_ECMAScript_imports_Slashexports_by_turning_on_the_0_flag_and_referencing_its_default_export, compiler_option_name)
			return symbol
		}
		reference_parent := referencing_location.parent
		namespace_import := reference_parent.kind == .Import_Declaration ? get_namespace_declaration_node(reference_parent) : nil
		if namespace_import != nil || ast.is_import_call(reference_parent) {
			reference := ast.is_import_call(reference_parent) ? reference_parent.data.(ast.Call).arguments.nodes[0] : ast.module_specifier_of(reference_parent)
			type := get_type_of_symbol(c, symbol)
			default_only_type := get_type_with_synthetic_default_only(c, type, symbol, module_symbol, reference)
			if default_only_type != nil {
				return clone_type_as_module_type(c, symbol, default_only_type, reference_parent)
			}
			target_file: ^ast.Source_File
			if module_symbol != nil {
				for d in module_symbol.declarations {
					if d.kind == .Source_File { target_file = source_file_of(d); break }
				}
			}
			usage_mode := get_emit_syntax_for_module_specifier_expression(c, reference)
			if namespace_import != nil && target_file != nil && .Node20 <= c.module_kind && c.module_kind <= .NodeNext &&
			   usage_mode == .Common_JS && implied_node_format(c, target_file) == .ES_Next {
				export_module_dot_exports_symbol := resolve_export_by_name(c, symbol, "module.exports", namespace_import, dont_resolve_alias)
				if export_module_dot_exports_symbol != nil {
					if !suppress_interop_error && symbol.flags & (ast.SYMBOL_MODULE + ast.SYMBOL_VARIABLE) == {} {
						error(c, referencing_location, diag.This_module_can_only_be_referenced_with_ECMAScript_imports_Slashexports_by_turning_on_the_0_flag_and_referencing_its_default_export, "esModuleInterop")
					}
					if core.get_es_module_interop(c.options) && has_signatures(c, type) {
						return clone_type_as_module_type(c, export_module_dot_exports_symbol, type, reference_parent)
					}
					return export_module_dot_exports_symbol
				}
			}
			is_esm_cjs_ref := target_file != nil && is_esm_format_import_importing_commonjs_format_file(usage_mode, implied_node_format(c, target_file))
			if core.get_es_module_interop(c.options) || is_esm_cjs_ref {
				if has_signatures(c, type) || get_property_of_type(c, type, ast.NAME_DEFAULT, true) != nil || is_esm_cjs_ref {
					module_type := type.flags & TF_Structured_Type != 0 ? get_type_with_synthetic_default_import_type(c, type, symbol, module_symbol, reference) : create_default_property_wrapper_for_module(c, symbol, symbol.parent)
					return clone_type_as_module_type(c, symbol, module_type, reference_parent)
				}
			}
		}
	}
	return symbol
}

has_signatures :: proc(c: ^Checker, type: ^Type) -> bool {
	return len(get_signatures_of_structured_type(c, type, .Call)) > 0 || len(get_signatures_of_structured_type(c, type, .Construct)) > 0
}

// clone_type_as_module_type: a symbol with the module's type less its call
// and construct signatures.
clone_type_as_module_type :: proc(c: ^Checker, symbol: ^Symbol, module_type: ^Type, reference_parent: ^Node) -> ^Symbol {
	result := create_symbol(c, symbol.flags, symbol.escaped_name)
	result.declarations = make([dynamic]^Node, c.allocator)
	for d in symbol.declarations { append(&result.declarations, d) }
	result.parent = symbol.parent
	links := get_symbol_links(c, result)
	links.target = symbol
	links.originating_import = reference_parent
	if symbol.value_declaration != nil { result.value_declaration = symbol.value_declaration }
	if b, ok := symbol.const_enum_only_module.?; ok && b { result.const_enum_only_module = true }
	if symbol.members != nil { result.members = clone_symbol_table(c, symbol.members) }
	if symbol.exports != nil { result.exports = clone_symbol_table(c, symbol.exports) }
	resolved_module_type := resolve_structured_type_members(c, module_type)
	links.type = create_anonymous_type(c, result, resolved_module_type.members, nil, nil, resolved_module_type.index_infos)
	return result
}

has_export_assignment_symbol :: proc(module_symbol: ^Symbol) -> bool {
	return ast.symbol_table_get(module_symbol.exports, ast.NAME_EXPORT_EQUALS) != nil
}

get_exports_of_module_as_array :: proc(c: ^Checker, module_symbol: ^Symbol) -> []^Symbol {
	return get_exports_of_module(c, module_symbol).symbols[:]
}

get_exports_and_properties_of_module :: proc(c: ^Checker, module_symbol: ^Symbol) -> [dynamic]^Symbol {
	exports := make([dynamic]^Symbol, c.allocator)
	append(&exports, ..get_exports_of_module_as_array(c, module_symbol))
	export_equals := resolve_external_module_symbol(c, module_symbol)
	if export_equals != module_symbol {
		type := get_type_of_symbol(c, export_equals)
		if should_treat_properties_of_external_module_as_exports(c, type) {
			append(&exports, ..get_properties_of_type(c, type))
		}
	}
	return exports
}

try_get_member_in_module_exports :: proc(c: ^Checker, member_name: string, module_symbol: ^Symbol) -> ^Symbol {
	return ast.symbol_table_get(get_exports_of_module(c, module_symbol), member_name)
}

try_get_member_in_module_exports_and_properties :: proc(c: ^Checker, member_name: string, module_symbol: ^Symbol) -> ^Symbol {
	symbol := try_get_member_in_module_exports(c, member_name, module_symbol)
	if symbol != nil { return symbol }
	export_equals := resolve_external_module_symbol(c, module_symbol)
	if export_equals == module_symbol { return nil }
	type := get_type_of_symbol(c, export_equals)
	return should_treat_properties_of_external_module_as_exports(c, type) ? get_property_of_type(c, type, member_name) : nil
}

should_treat_properties_of_external_module_as_exports :: proc(c: ^Checker, resolved_external_module_type: ^Type) -> bool {
	return !(resolved_external_module_type.flags & TF_Primitive != 0 ||
		get_object_flags(resolved_external_module_type) & OF_Class != 0 ||
		is_array_type(c, resolved_external_module_type) ||
		is_tuple_type(resolved_external_module_type))
}

get_exports_of_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol_Table {
	if symbol.flags & ast.SYMBOL_LATE_BINDING_CONTAINER != {} {
		return get_resolved_members_or_exports_of_symbol(c, symbol, .Resolved_Exports)
	}
	if symbol.flags & ast.SYMBOL_MODULE != {} {
		return get_exports_of_module(c, symbol)
	}
	return symbol.exports != nil ? symbol.exports : c.empty_symbols
}

get_exports_of_module :: proc(c: ^Checker, module_symbol: ^Symbol) -> ^Symbol_Table {
	links := get_symbol_links(c, module_symbol)
	if links.resolved_exports == nil {
		exports, type_only_export_star_map := get_exports_of_module_worker(c, module_symbol)
		links.resolved_exports = exports
		links.type_only_export_star_map = type_only_export_star_map
	}
	return links.resolved_exports
}

@(private = "file")
Export_Collision_Tracker :: struct {
	specifier_text:         string,
	exports_with_duplicate: [dynamic]^Node,
}

// extend_export_symbols extends `target` with `source`, collecting name
// collisions into `lookup_table` when given.
extend_export_symbols :: proc(c: ^Checker, target, source: ^Symbol_Table, lookup_table: ^Ordered_Map(Export_Collision_Tracker) = nil, export_node: ^Node = nil) {
	if source == nil { return }
	for id, i in source.names {
		if id == ast.NAME_DEFAULT { continue }
		source_symbol := source.symbols[i]
		target_symbol := ast.symbol_table_get(target, id)
		if target_symbol == nil {
			ast.symbol_table_set(target, id, source_symbol)
			if lookup_table != nil && export_node != nil {
				t := ordered_map_get_or_add(lookup_table, id)
				t.specifier_text = text_of_node(ast.module_specifier_of(export_node))
			}
		} else if lookup_table != nil && export_node != nil && resolve_symbol(c, target_symbol) != resolve_symbol(c, source_symbol) {
			t := ordered_map_get_or_add(lookup_table, id)
			append(&t.exports_with_duplicate, export_node)
		}
	}
}

@(private = "file")
Exports_Worker :: struct {
	visited_symbols:          [dynamic]^Symbol,
	type_only_export_star_map: ^map[string]^Node,
	non_type_only_names:      map[string]struct{},
}

get_exports_of_module_worker :: proc(c: ^Checker, module_symbol_in: ^Symbol) -> (^Symbol_Table, ^map[string]^Node) {
	w: Exports_Worker
	w.visited_symbols = make([dynamic]^Symbol, context.temp_allocator)
	w.non_type_only_names = make(map[string]struct{}, context.temp_allocator)
	module_symbol := resolve_external_module_symbol(c, module_symbol_in)
	exports := exports_visit(c, &w, module_symbol, nil, false)
	if exports == nil { exports = c.empty_symbols }
	if w.type_only_export_star_map != nil {
		for name in w.non_type_only_names { delete_key(w.type_only_export_star_map, name) }
	}
	return exports, w.type_only_export_star_map
}

@(private = "file")
exports_visit :: proc(c: ^Checker, w: ^Exports_Worker, symbol: ^Symbol, export_star: ^Node, is_type_only: bool) -> ^Symbol_Table {
	if !is_type_only && symbol != nil && symbol.exports != nil {
		for name in symbol.exports.names { w.non_type_only_names[name] = {} }
	}
	if symbol == nil || symbol.exports == nil { return nil }
	for s in w.visited_symbols { if s == symbol { return nil } }
	append(&w.visited_symbols, symbol)
	symbols := clone_symbol_table(c, symbol.exports)
	export_stars := ast.symbol_table_get(symbol.exports, ast.NAME_EXPORT_STAR)
	if export_stars != nil {
		nested_symbols := ast.symbol_table_make(c.allocator)
		lookup_table: Ordered_Map(Export_Collision_Tracker)
		lookup_table.index.allocator = context.temp_allocator
		for node in export_stars.declarations {
			resolved_module := resolve_external_module_name(c, node, ast.module_specifier_of(node))
			exported_symbols := exports_visit(c, w, resolved_module, node, is_type_only || node.data.(ast.Module_Import_Export).is_type_only)
			extend_export_symbols(c, nested_symbols, exported_symbols, &lookup_table, node)
		}
		for id, i in lookup_table.keys {
			t := &lookup_table.values[i]
			if id == "export=" || len(t.exports_with_duplicate) == 0 || ast.symbol_table_has(symbols, id) { continue }
			for node in t.exports_with_duplicate {
				diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node(c, node, diag.Module_0_has_already_exported_a_member_named_1_Consider_explicitly_re_exporting_to_resolve_the_ambiguity,
					t.specifier_text, ast.unescape_leading_underscores(id)))
			}
		}
		extend_export_symbols(c, symbols, nested_symbols)
	}
	if export_star != nil && export_star.data.(ast.Module_Import_Export).is_type_only {
		if w.type_only_export_star_map == nil {
			w.type_only_export_star_map = new(map[string]^Node, c.allocator)
			w.type_only_export_star_map^ = make(map[string]^Node, c.allocator)
		}
		for name in symbols.names { w.type_only_export_star_map[name] = export_star }
	}
	return symbols
}

get_merged_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol {
	if symbol != nil && symbol.merge_id != 0 {
		if merged, ok := c.merged_symbols[symbol.merge_id]; ok && merged != nil { return merged }
	}
	return symbol
}

get_symbol_of_declaration :: proc(c: ^Checker, node: ^Node) -> ^Symbol {
	if node.symbol == nil { return nil }
	return get_merged_symbol(c, get_late_bound_symbol(c, node.symbol))
}

// get_symbol_of_node: get_symbol_of_declaration for nodes that can have a symbol.
get_symbol_of_node :: proc(c: ^Checker, node: ^Node) -> ^Symbol {
	return get_symbol_of_declaration(c, node)
}

get_parent_of_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol {
	if symbol.parent == nil { return nil }
	return get_merged_symbol(c, get_late_bound_symbol(c, symbol.parent))
}

get_function_expression_parent_symbol_or_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol {
	vd := symbol.value_declaration
	if vd != nil && (vd.kind == .Arrow_Function || vd.kind == .Function_Expression) {
		s := get_symbol_of_node(c, vd.parent)
		return s != nil ? s : symbol
	}
	return symbol
}

// get_symbol_if_same_reference: s1 if both symbols refer to the same thing
// through aliasing and merging.
get_symbol_if_same_reference :: proc(c: ^Checker, s1, s2: ^Symbol) -> ^Symbol {
	if get_merged_symbol(c, resolve_symbol(c, get_merged_symbol(c, s1))) == get_merged_symbol(c, resolve_symbol(c, get_merged_symbol(c, s2))) {
		return s1
	}
	return nil
}

get_export_symbol_of_value_symbol_if_exported :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol {
	if symbol != nil && .Export_Value in symbol.flags && symbol.export_symbol != nil {
		return get_merged_symbol(c, symbol.export_symbol)
	}
	return get_merged_symbol(c, symbol)
}

symbol_is_value :: proc(c: ^Checker, symbol: ^Symbol, include_type_only_members := false) -> bool {
	return symbol.flags & ast.SYMBOL_VALUE != {} ||
		.Alias in symbol.flags && get_symbol_flags(c, symbol, !include_type_only_members) & ast.SYMBOL_VALUE != {}
}

try_find_ambient_module :: proc(c: ^Checker, module_name: string, with_augmentations: bool) -> ^Symbol {
	if program.is_external_module_name_relative(module_name) {
		return nil
	}
	symbol := get_symbol(c, c.globals, concat("\"", module_name, "\""), {.Value_Module})
	return symbol != nil && with_augmentations ? get_merged_symbol(c, symbol) : symbol
}

resolve_external_module_type_by_literal :: proc(c: ^Checker, name: ^Node) -> ^Type {
	module_sym := resolve_external_module_name(c, name, name)
	if module_sym != nil {
		resolved_module_symbol := resolve_external_module_symbol(c, module_sym)
		if resolved_module_symbol != nil {
			return get_type_of_symbol(c, resolved_module_symbol)
		}
	}
	return c.any_type
}

// resolve_entity_name_from_assignment_declaration: TS
// resolveEntityNameFromAssignmentDeclaration. For prototype-property methods
// like `A.prototype.m = function () ...`, names also resolve in the scope of `A`.
resolve_entity_name_from_assignment_declaration :: proc(c: ^Checker, name: ^Node, meaning: Symbol_Flags) -> ^Symbol {
	if name.parent != nil && name.parent.kind == .Type_Reference && .JSDoc in name.parent.flags {
		if secondary := get_assignment_declaration_location(c, name.parent); secondary != nil {
			return resolve_name(c, secondary, escaped_text_of(name), meaning, nil, true, false, name)
		}
	}
	return nil
}

get_assignment_declaration_location :: proc(c: ^Checker, node: ^Node) -> ^Node {
	for n := node; n != nil; n = n.parent {
		if !(ast.is_jsdoc_kind(n.kind) || .JSDoc in n.flags) { break }
		if ast.is_jsdoc_type_alias(n) { return nil }
	}
	host := ast.get_jsdoc_host(node)
	if host != nil && host.kind == .Expression_Statement {
		expr := host.data.(ast.Single).child
		if ast.is_prototype_property_assignment(expr) {
			if symbol := get_symbol_of_declaration(c, expr.data.(ast.Binary).left); symbol != nil {
				return get_declaration_of_js_prototype_container(symbol)
			}
		}
	}
	if host != nil && host.kind == .Function_Expression && host.parent != nil && ast.is_prototype_property_assignment(host.parent) &&
	   host.parent.parent != nil && host.parent.parent.kind == .Expression_Statement {
		if symbol := get_symbol_of_declaration(c, host.parent.data.(ast.Binary).left); symbol != nil {
			return get_declaration_of_js_prototype_container(symbol)
		}
	}
	if host != nil && (ast.is_object_literal_method(host) || host.kind == .Property_Assignment) && host.parent != nil &&
	   host.parent.parent != nil && host.parent.parent.kind == .Binary_Expression &&
	   ast.get_assignment_declaration_kind(host.parent.parent) == .Prototype {
		if symbol := get_symbol_of_declaration(c, host.parent.parent.data.(ast.Binary).left); symbol != nil {
			return get_declaration_of_js_prototype_container(symbol)
		}
	}
	sig := ast.get_effective_jsdoc_host(node)
	if sig != nil && ast.is_function_like(sig) {
		symbol := get_symbol_of_declaration(c, sig)
		return symbol != nil ? symbol.value_declaration : nil
	}
	return nil
}

get_declaration_of_js_prototype_container :: proc(symbol: ^Symbol) -> ^Node {
	if symbol.parent == nil { return nil }
	decl := symbol.parent.value_declaration
	if decl == nil { return nil }
	initializer: ^Node
	if ast.is_assignment_declaration(decl) {
		initializer = binder.get_assigned_expando_initializer(decl)
	} else if has_only_expression_initializer(decl) {
		initializer = get_declared_expando_initializer(decl)
	}
	return initializer != nil ? initializer : decl
}

// get_context_specifier_for_resolution: the contextSpecifier of TS resolveExternalModule.
get_context_specifier_for_resolution :: proc(location: ^Node) -> ^Node {
	if ast.is_string_literal_like(location) { return location }
	if location.kind == .Module_Declaration { return location.data.(ast.Declaration).name }
	if location.parent != nil && location.parent.kind == .Module_Declaration && location.parent.data.(ast.Declaration).name == location {
		return location
	}
	if location.kind == .Import_Type {
		arg := location.data.(ast.Import_Type).argument
		if arg != nil && arg.kind == .Literal_Type { return arg.data.(ast.Single).child }
	}
	if location.kind == .Variable_Declaration {
		init := location.data.(ast.Variable_Like).initializer
		if init != nil && ast.is_require_call(init, true) {
			args := ast.nodes(init.data.(ast.Call).arguments)
			if len(args) > 0 { return args[0] }
		}
	}
	for n := location; n != nil; n = n.parent {
		if ast.is_import_call(n) {
			args := ast.nodes(n.data.(ast.Call).arguments)
			return len(args) > 0 ? args[0] : nil
		}
	}
	for n := location; n != nil; n = n.parent {
		if n.kind == .Import_Declaration || n.kind == .JSDoc_Import_Tag || n.kind == .Export_Declaration {
			return ast.module_specifier_of(n)
		}
	}
	for n := location; n != nil; n = n.parent {
		if n.kind == .Import_Equals_Declaration {
			ref := n.data.(ast.Declaration).body
			if ref != nil && ref.kind == .External_Module_Reference { return ref.data.(ast.Single).child }
		}
	}
	return nil
}

// check_sync_import_of_es_module: the node16/node18 part of TS
// resolveExternalModule that reports a `require` of an ES module.
check_sync_import_of_es_module :: proc(c: ^Checker, location, error_node: ^Node, current_source_file, source_file: ^ast.Source_File, module_reference: string) {
	in_import_call := false
	for n := location; n != nil; n = n.parent { if ast.is_import_call(n) { in_import_call = true; break } }
	in_import_equals := find_ancestor_kind(location, .Import_Equals_Declaration) != nil
	is_sync_import := current_source_file.implied_node_format == .Common_JS && !in_import_call || in_import_equals
	override_host: ^Node
	for n := location; n != nil; n = n.parent {
		if n.kind == .Import_Type || n.kind == .Export_Declaration || n.kind == .Import_Declaration || n.kind == .JSDoc_Import_Tag { override_host = n; break }
	}
	if !is_sync_import || source_file.implied_node_format != .ES_Next || has_resolution_mode_override(override_host) { return }
	if in_import_equals {
		error(c, error_node, diag.Module_0_cannot_be_imported_using_this_construct_The_specifier_only_resolves_to_an_ES_module_which_cannot_be_imported_with_require_Use_an_ECMAScript_import_instead, module_reference)
		return
	}
	details: ^Message_Chain
	name := current_source_file.file_name
	is_ts := strings.has_suffix(name, ".ts") && !strings.has_suffix(name, ".d.ts")
	is_js := strings.has_suffix(name, ".js")
	if is_ts || is_js || strings.has_suffix(name, ".tsx") || strings.has_suffix(name, ".jsx") {
		details = create_mode_mismatch_details(c, current_source_file, is_ts ? ".mts" : is_js ? ".mjs" : "")
	}
	message := diag.The_current_file_is_a_CommonJS_module_whose_imports_will_produce_require_calls_however_the_referenced_file_is_an_ECMAScript_module_and_cannot_be_imported_with_require_Consider_writing_a_dynamic_import_0_call_instead
	if override_host != nil && override_host.kind == .Import_Declaration {
		clause := override_host.data.(ast.Module_Import_Export).clause
		if clause != nil && clause.data.(ast.Pair).is_type_only {
			message = diag.Type_only_import_of_an_ECMAScript_module_from_a_CommonJS_module_must_have_a_resolution_mode_attribute
		}
	} else if override_host != nil && override_host.kind == .Import_Type {
		message = diag.Type_import_of_an_ECMAScript_module_from_a_CommonJS_module_must_have_a_resolution_mode_attribute
	}
	diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node_from_message_chain(c, ast.get_source_file_of_node(error_node), error_node,
		chain_diagnostic_messages(c, details, message, module_reference)))
}

@(private = "file")
has_resolution_mode_override :: proc(node: ^Node) -> bool {
	if node == nil { return false }
	attributes: ^Node
	if node.kind == .Import_Type { attributes = node.data.(ast.Import_Type).attributes } else { attributes = ast.import_attributes_of(node) }
	return program.get_resolution_mode_override(attributes) != .None
}

// create_mode_mismatch_details: TS createModeMismatchDetails.
@(private = "file")
create_mode_mismatch_details :: proc(c: ^Checker, file: ^ast.Source_File, target_ext: string) -> ^Message_Chain {
	if file.package_json_directory != "" && file.package_json_type == "" {
		pj := strings.concatenate({file.package_json_directory, file.package_json_directory == "/" ? "" : "/", "package.json"}, c.allocator)
		if target_ext != "" {
			return chain_diagnostic_messages(c, nil, diag.To_convert_this_file_to_an_ECMAScript_module_change_its_file_extension_to_0_or_add_the_field_type_Colon_module_to_1, target_ext, pj)
		}
		return chain_diagnostic_messages(c, nil, diag.To_convert_this_file_to_an_ECMAScript_module_add_the_field_type_Colon_module_to_0, pj)
	}
	if target_ext != "" {
		return chain_diagnostic_messages(c, nil, diag.To_convert_this_file_to_an_ECMAScript_module_change_its_file_extension_to_0_or_create_a_local_package_json_file_with_type_Colon_module, target_ext)
	}
	return chain_diagnostic_messages(c, nil, diag.To_convert_this_file_to_an_ECMAScript_module_create_a_local_package_json_file_with_type_Colon_module)
}

// checker_should_rewrite_module_specifier: TS shouldRewriteModuleSpecifier.
checker_should_rewrite_module_specifier :: proc(specifier: string, options: ^core.Compiler_Options) -> bool {
	if !core.is_true(options.rewrite_relative_import_extensions) { return false }
	if !program.path_is_relative(specifier) || is_declaration_file_name(specifier) { return false }
	for e in ([]string{".ts", ".tsx", ".mts", ".cts"}) { if strings.has_suffix(specifier, e) { return true } }
	return false
}

// get_relative_path_from_file: TS getRelativePathFromFile (with the
// leading "./" of ensurePathIsNonModuleName).
get_relative_path_from_file :: proc(from_file, to_file: string) -> string {
	from_dir := from_file[:max(strings.last_index_byte(from_file, '/'), 0)]
	from_parts := strings.split(from_dir, "/", context.temp_allocator)
	to_parts := strings.split(to_file, "/", context.temp_allocator)
	common := 0
	for common < len(from_parts) && common < len(to_parts) - 1 && from_parts[common] == to_parts[common] { common += 1 }
	b := strings.builder_make()
	ups := len(from_parts) - common
	if ups == 0 { strings.write_string(&b, "./") } else { for _ in 0 ..< ups { strings.write_string(&b, "../") } }
	for part, i in to_parts[common:] {
		if i > 0 { strings.write_byte(&b, '/') }
		strings.write_string(&b, part)
	}
	return strings.to_string(b)
}
