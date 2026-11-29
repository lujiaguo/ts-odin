package checker

import "core:fmt"
import "../ast"
import "../binder"
import "../core"
import "../program"
import "../scanner"
import diag "../diagnostics"

// Namespaces, module augmentations, imports and exports (checker.ts
// checkModuleDeclaration .. checkExternalModuleExports).

is_instantiated_module :: proc(node: ^Node, preserve_const_enums: bool) -> bool {
	state := binder.get_module_instance_state(node)
	return state == .Instantiated || preserve_const_enums && state == .Const_Enum_Only
}

get_external_module_name :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Import_Declaration, .Export_Declaration:
		return node.data.(ast.Module_Import_Export).module_specifier
	case .Import_Equals_Declaration:
		ref := node.data.(ast.Declaration).body
		if ref != nil && ref.kind == .External_Module_Reference { return ref.data.(ast.Single).child }
	case .Import_Type:
		arg := node.data.(ast.Import_Type).argument
		if arg != nil && arg.kind == .Literal_Type { return arg.data.(ast.Single).child }
	}
	return nil
}

is_exclusively_type_only_import_or_export :: ast.is_exclusively_type_only_import_or_export

module_supports_import_attributes :: proc(kind: Module_Kind_Alias) -> bool {
	#partial switch kind {
	case .Node18, .Node20, .NodeNext, .Preserve, .ESNext: return true
	}
	return false
}

Module_Kind_Alias :: type_of(Checker{}.module_kind)

check_module_declaration :: proc(c: ^Checker, node: ^Node) {
	d := node.data.(ast.Declaration)
	if d.body != nil {
		check_source_element(c, d.body)
		if !ast.is_global_scope_augmentation(node) {
			register_for_unused_identifiers_check(c, node)
		}
	}
	add_lazy_diagnostic(c, check_module_declaration_diagnostics, node)
}

@(private = "file")
check_module_declaration_diagnostics :: proc(c: ^Checker, data: rawptr) {
	node := cast(^Node)data
	d := node.data.(ast.Declaration)
	is_global_augmentation := ast.is_global_scope_augmentation(node)
	in_ambient_context := .Ambient in node.flags
	if is_global_augmentation && !in_ambient_context {
		error(c, d.name, diag.Augmentations_for_the_global_scope_should_have_declare_modifier_unless_they_appear_in_already_ambient_context)
	}
	is_ambient_external_module := ast.is_ambient_module(node)
	context_error_message := is_ambient_external_module ? diag.An_ambient_module_declaration_is_only_allowed_at_the_top_level_in_a_file : diag.A_namespace_declaration_is_only_allowed_at_the_top_level_of_a_namespace_or_module
	if check_grammar_module_element_context(c, node, context_error_message) { return }
	if !check_grammar_modifiers(c, node) {
		if !in_ambient_context && d.name.kind == .String_Literal {
			grammar_error_on_node(c, d.name, diag.Only_ambient_modules_can_use_quoted_names)
		}
	}
	if d.name.kind == .Identifier {
		check_collisions_for_declaration_name(c, node, d.name)
		if node.flags & {.Namespace, .Global_Augmentation} == {} {
			sf := ast.get_source_file_of_node(node)
			pos := get_non_modifier_token_pos_of_node(node)
			end := pos
			for end < len(sf.text) && (sf.text[end] >= 'a' && sf.text[end] <= 'z') { end += 1 }
			diagnostic_collection_add(&c.suggestion_diagnostics, create_file_diagnostic(c, sf, pos, end - pos, diag.A_namespace_declaration_should_not_be_declared_using_the_module_keyword_Please_use_the_namespace_keyword_instead))
		}
	}
	check_exports_on_merged_declarations(c, node)
	symbol := get_symbol_of_declaration(c, node)
	if .Value_Module in symbol.flags && !in_ambient_context && is_instantiated_module(node, should_preserve_const_enums(c)) {
		if c.options.erasable_syntax_only.? or_else false {
			error(c, d.name, diag.This_syntax_is_not_allowed_when_erasableSyntaxOnly_is_enabled)
		}
		if get_isolated_modules(c) && ast.get_source_file_of_node(node).external_module_indicator == nil {
			error(c, d.name, diag.Namespaces_are_not_allowed_in_global_script_files_when_0_is_enabled_If_this_file_is_not_intended_to_be_a_global_script_set_moduleDetection_to_force_or_add_an_empty_export_statement, c.isolated_modules_like_flag_name)
		}
		if len(symbol.declarations) > 1 {
			first_non_ambient_class_or_func := get_first_non_ambient_class_or_function_declaration(symbol)
			if first_non_ambient_class_or_func != nil {
				if ast.get_source_file_of_node(node) != ast.get_source_file_of_node(first_non_ambient_class_or_func) {
					error(c, d.name, diag.A_namespace_declaration_cannot_be_in_a_different_file_from_a_class_or_function_with_which_it_is_merged)
				} else if node.pos < first_non_ambient_class_or_func.pos {
					error(c, d.name, diag.A_namespace_declaration_cannot_be_located_prior_to_a_class_or_function_with_which_it_is_merged)
				}
			}
			merged_class := get_declaration_of_kind(symbol, .Class_Declaration)
			if merged_class != nil && in_same_lexical_scope(node, merged_class) {
				get_node_links(c, node).flags |= NCF_Lexical_Module_Merges_With_Class
			}
		}
		if (c.options.verbatim_module_syntax.? or_else false) && node.parent.kind == .Source_File && get_emit_module_format_of_file(c, node.parent.data.(ast.Source_File_Data).file) == .CommonJS {
			for m in ast.nodes(d.modifiers) {
				if m.kind == .Export_Keyword {
					error(c, m, diag.A_top_level_export_modifier_cannot_be_used_on_value_declarations_in_a_CommonJS_module_when_verbatimModuleSyntax_is_enabled)
					break
				}
			}
		}
	}
	if is_ambient_external_module {
		if is_external_module_augmentation(node) {
			check_body := is_global_augmentation || .Transient in get_symbol_of_declaration(c, node).flags
			if check_body && d.body != nil {
				for statement in ast.nodes(d.body.data.(ast.List_Node).list) {
					check_module_augmentation_element(c, statement, is_global_augmentation)
				}
			}
		} else if is_global_source_file(node.parent) {
			if is_global_augmentation {
				error(c, d.name, diag.Augmentations_for_the_global_scope_can_only_be_directly_nested_in_external_modules_or_ambient_module_declarations)
			} else if program.is_external_module_name_relative(ast.get_text_of_identifier_or_literal(d.name)) {
				error(c, d.name, diag.Ambient_module_declaration_cannot_specify_relative_module_name)
			}
		} else {
			if is_global_augmentation {
				error(c, d.name, diag.Augmentations_for_the_global_scope_can_only_be_directly_nested_in_external_modules_or_ambient_module_declarations)
			} else {
				error(c, d.name, diag.Ambient_modules_cannot_be_nested_in_other_modules_or_namespaces)
			}
		}
	}
}

get_non_modifier_token_pos_of_node :: proc(node: ^Node) -> int {
	sf := ast.get_source_file_of_node(node)
	last_modifier: ^Node
	for m in ast.nodes(ast.node_modifiers(node)) {
		if m.kind != .Decorator { last_modifier = m }
	}
	if last_modifier == nil {
		mods := ast.node_modifiers(node)
		if mods != nil && len(mods.nodes) > 0 { return scanner.skip_trivia(sf.text, mods.end) }
		return scanner.skip_trivia(sf.text, node.pos)
	}
	return scanner.skip_trivia(sf.text, last_modifier.end)
}

check_module_augmentation_element :: proc(c: ^Checker, node: ^Node, is_global_augmentation: bool) {
	#partial switch node.kind {
	case .Variable_Statement:
		for decl in ast.nodes(node.data.(ast.Statement_Like).child.data.(ast.List_Node).list) {
			check_module_augmentation_element(c, decl, is_global_augmentation)
		}
	case .Export_Assignment, .Export_Declaration:
		grammar_error_on_first_token(c, node, diag.Exports_and_export_assignments_are_not_permitted_in_module_augmentations)
	case .Import_Equals_Declaration:
		if is_internal_module_import_equals_declaration(node) { break }
		grammar_error_on_first_token(c, node, diag.Imports_are_not_permitted_in_module_augmentations_Consider_moving_them_to_the_enclosing_external_module)
	case .Import_Declaration:
		grammar_error_on_first_token(c, node, diag.Imports_are_not_permitted_in_module_augmentations_Consider_moving_them_to_the_enclosing_external_module)
	case .Binding_Element, .Variable_Declaration:
		name := node.data.(ast.Variable_Like).name
		if ast.is_binding_pattern(name) {
			for el in ast.nodes(name.data.(ast.List_Node).list) {
				if el.kind != .Omitted_Expression { check_module_augmentation_element(c, el, is_global_augmentation) }
			}
		}
	}
}

check_external_import_or_export_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	module_name := get_external_module_name(node)
	if module_name == nil || module_name.pos == module_name.end { return false }
	if module_name.kind != .String_Literal {
		error(c, module_name, diag.String_literal_expected)
		return false
	}
	in_ambient_external_module := node.parent.kind == .Module_Block && ast.is_ambient_module(node.parent.parent)
	if node.parent.kind != .Source_File && !in_ambient_external_module {
		error(c, module_name, node.kind == .Export_Declaration ? diag.Export_declarations_are_not_permitted_in_a_namespace : diag.Import_declarations_in_a_namespace_cannot_reference_a_module)
		return false
	}
	if in_ambient_external_module && program.is_external_module_name_relative(module_name.data.(ast.Literal).text) {
		if !is_top_level_in_external_module_augmentation(node) {
			error(c, node, diag.Import_or_export_declaration_in_an_ambient_module_declaration_cannot_reference_module_through_relative_module_name)
			return false
		}
	}
	if node.kind != .Import_Equals_Declaration {
		attributes := node.data.(ast.Module_Import_Export).attributes
		if attributes != nil {
			al := attributes.data.(ast.List_Node)
			message := al.op == .With_Keyword ? diag.Import_attribute_values_must_be_string_literal_expressions : diag.Import_assertion_values_must_be_string_literal_expressions
			has_error := false
			for attr in ast.nodes(al.list) {
				value := attr.data.(ast.Pair).second
				if value.kind != .String_Literal {
					has_error = true
					error(c, value, message)
				}
			}
			return !has_error
		}
	}
	return true
}

check_module_export_name :: proc(c: ^Checker, name: ^Node, allow_string_literal := true) {
	if name == nil || name.kind != .String_Literal { return }
	if !allow_string_literal {
		grammar_error_on_node(c, name, diag.Identifier_expected)
	} else if c.module_kind == .ES2015 || c.module_kind == .ES2020 {
		grammar_error_on_node(c, name, diag.String_literal_import_and_export_names_are_not_supported_when_the_module_flag_is_set_to_es2015_or_es2020)
	}
}

@(private = "file")
type_only_ancestor :: proc(n: ^Node) -> bool { return is_type_only_import_or_export_declaration(n) }

check_alias_symbol :: proc(c: ^Checker, node: ^Node) {
	symbol := get_symbol_of_declaration(c, node)
	target := resolve_alias(c, symbol)
	if target == c.unknown_symbol { return }
	symbol = get_merged_symbol(c, symbol.export_symbol != nil ? symbol.export_symbol : symbol)
	if ast.is_in_js_file(node) && target.flags & ast.SYMBOL_VALUE == {} && !is_type_only_import_or_export_declaration(node) {
		error_node := node
		if node.kind == .Import_Specifier || node.kind == .Export_Specifier {
			p := node.data.(ast.Pair)
			error_node = p.first != nil ? p.first : p.second
		} else if n := ast.node_name(node); n != nil {
			error_node = n
		}
		if node.kind == .Export_Specifier {
			error(c, error_node, diag.Types_cannot_appear_in_export_declarations_in_JavaScript_files)
		} else {
			import_declaration := ast.find_ancestor(node, proc(n: ^Node) -> bool { return n.kind == .Import_Declaration || n.kind == .Import_Equals_Declaration })
			module_specifier := "..."
			if import_declaration != nil {
				ms := get_external_module_name(import_declaration)
				if ms != nil && ast.is_string_literal_like(ms) { module_specifier = ms.data.(ast.Literal).text }
			}
			imported_identifier := ast.unescape_leading_underscores(error_node.kind == .Identifier ? ast.identifier_text(error_node) : symbol.escaped_name)
			error(c, error_node, diag._0_is_a_type_and_cannot_be_imported_in_JavaScript_files_Use_1_in_a_JSDoc_type_annotation, imported_identifier, fmt.tprintf("import(\"%s\").%s", module_specifier, imported_identifier))
		}
		return
	}
	target_flags := get_symbol_flags(c, target)
	excluded_meanings: ast.Symbol_Flags
	if symbol.flags & (ast.SYMBOL_VALUE + {.Export_Value}) != {} { excluded_meanings += ast.SYMBOL_VALUE }
	if symbol.flags & ast.SYMBOL_TYPE != {} { excluded_meanings += ast.SYMBOL_TYPE }
	if symbol.flags & ast.SYMBOL_NAMESPACE != {} { excluded_meanings += ast.SYMBOL_NAMESPACE }
	if target_flags & excluded_meanings != {} {
		message := node.kind == .Export_Specifier ? diag.Export_declaration_conflicts_with_exported_declaration_of_0 : diag.Import_declaration_conflicts_with_local_declaration_of_0
		error(c, node, message, symbol_to_string(c, symbol))
	} else if node.kind != .Export_Specifier {
		appears_valuey := (c.options.isolated_modules.? or_else false) && ast.find_ancestor(node, type_only_ancestor) == nil
		if appears_valuey && symbol.flags & (ast.SYMBOL_VALUE + {.Export_Value}) != {} {
			error(c, node, diag.Import_0_conflicts_with_local_value_so_must_be_declared_with_a_type_only_import_when_isolatedModules_is_enabled, symbol_to_string(c, symbol), c.isolated_modules_like_flag_name)
		}
	}
	verbatim := c.options.verbatim_module_syntax.? or_else false
	if get_isolated_modules(c) && !is_type_only_import_or_export_declaration(node) && .Ambient not_in node.flags {
		type_only_alias := get_type_only_alias_declaration(c, symbol)
		is_type := target_flags & ast.SYMBOL_VALUE == {}
		if is_type || type_only_alias != nil {
			#partial switch node.kind {
			case .Import_Clause, .Import_Specifier, .Import_Equals_Declaration:
				if verbatim {
					message: Message
					if is_internal_module_import_equals_declaration(node) {
						message = diag.An_import_alias_cannot_resolve_to_a_type_or_type_only_declaration_when_verbatimModuleSyntax_is_enabled
					} else if is_type {
						message = diag._0_is_a_type_and_must_be_imported_using_a_type_only_import_when_verbatimModuleSyntax_is_enabled
					} else {
						message = diag._0_resolves_to_a_type_only_declaration_and_must_be_imported_using_a_type_only_import_when_verbatimModuleSyntax_is_enabled
					}
					name_node := ast.node_name(node)
					if node.kind == .Import_Specifier {
						p := node.data.(ast.Pair)
						name_node = p.first != nil ? p.first : p.second
					}
					name := module_export_name_text_unescaped(name_node)
					add_type_only_declaration_related_info(c, error(c, node, message, name), is_type ? nil : type_only_alias, name)
				}
				if is_type && node.kind == .Import_Equals_Declaration && .Export in ast.get_effective_modifier_flags(node) {
					error(c, node, diag.Cannot_use_export_import_on_a_type_or_type_only_namespace_when_0_is_enabled, c.isolated_modules_like_flag_name)
				}
			case .Export_Specifier:
				if verbatim || type_only_alias == nil || ast.get_source_file_of_node(type_only_alias) != ast.get_source_file_of_node(node) {
					p := node.data.(ast.Pair)
					name := module_export_name_text_unescaped(p.first != nil ? p.first : p.second)
					d: ^Diagnostic
					if is_type {
						d = error(c, node, diag.Re_exporting_a_type_when_0_is_enabled_requires_using_export_type, c.isolated_modules_like_flag_name)
					} else {
						d = error(c, node, diag._0_resolves_to_a_type_only_declaration_and_must_be_re_exported_using_a_type_only_re_export_when_1_is_enabled, name, c.isolated_modules_like_flag_name)
					}
					add_type_only_declaration_related_info(c, d, is_type ? nil : type_only_alias, name)
				}
			}
		}
		sf := ast.get_source_file_of_node(node)
		if verbatim && node.kind != .Import_Equals_Declaration && !ast.is_in_js_file(node) && get_emit_module_format_of_file(c, sf) == .CommonJS {
			error(c, node, get_verbatim_module_syntax_error_message(node))
		} else if c.module_kind == .Preserve && node.kind != .Import_Equals_Declaration && node.kind != .Variable_Declaration && get_emit_module_format_of_file(c, sf) == .CommonJS {
			error(c, node, diag.ECMAScript_module_syntax_is_not_allowed_in_a_CommonJS_module_when_module_is_set_to_preserve)
		}
		if verbatim && !is_type_only_import_or_export_declaration(node) && .Ambient not_in node.flags && .Const_Enum in target_flags {
			const_enum_declaration := target.value_declaration
			if const_enum_declaration != nil && .Ambient in const_enum_declaration.flags && !should_preserve_const_enums(c) {
				error(c, node, diag.Cannot_access_ambient_const_enums_when_0_is_enabled, c.isolated_modules_like_flag_name)
			}
		}
	}
	if node.kind == .Import_Specifier {
		target_symbol := resolve_alias_with_deprecation_check(c, symbol, node)
		if is_deprecated_symbol(target_symbol) && len(target_symbol.declarations) > 0 {
			add_deprecated_suggestion(c, node, target_symbol.declarations[:], target_symbol.escaped_name)
		}
	}
}

check_import_binding :: proc(c: ^Checker, node: ^Node) {
	name: ^Node
	if node.kind == .Import_Specifier || node.kind == .Import_Clause {
		p := node.data.(ast.Pair)
		name = node.kind == .Import_Clause ? p.first : p.second
	} else {
		name = ast.node_name(node)
	}
	check_collisions_for_declaration_name(c, node, name)
	check_alias_symbol(c, node)
	if node.kind == .Import_Specifier {
		pr := node.data.(ast.Pair)
		check_module_export_name(c, pr.first)
		if module_export_name_is_default(pr.first != nil ? pr.first : pr.second) && core.get_es_module_interop(c.options) &&
		   program.get_emit_module_format_of_file(ast.get_source_file_of_node(node), c.options) < .System {
			check_external_emit_helpers(c, node, EEH_Import_Default)
		}
	}
}


check_import_attributes :: proc(c: ^Checker, declaration: ^Node) {
	node, module_specifier: ^Node
	is_type_only: bool
	if declaration.kind == .JSDoc_Import_Tag {
		jd := declaration.data.(ast.JSDoc_Tag)
		node, module_specifier = jd.attributes, jd.module_specifier
		is_type_only = jd.import_clause != nil && jd.import_clause.data.(ast.Pair).is_type_only
	} else {
		d := declaration.data.(ast.Module_Import_Export)
		node, module_specifier = d.attributes, d.module_specifier
		is_type_only = declaration.kind == .Import_Declaration ? d.clause != nil && d.clause.data.(ast.Pair).is_type_only : d.is_type_only
	}
	if node == nil { return }
	import_attributes_type := get_global_import_attributes_type(c, true)
	if import_attributes_type != c.empty_object_type {
		check_type_assignable_to(c, get_type_from_import_attributes(c, node), get_nullable_type(c, import_attributes_type, TF_Undefined), node)
	}
	valid_for_type_attributes := is_exclusively_type_only_import_or_export(declaration)
	override := get_resolution_mode_override(c, node, valid_for_type_attributes)
	is_import_attributes := node.data.(ast.List_Node).op == .With_Keyword
	if valid_for_type_attributes && override != .None { return }
	if !module_supports_import_attributes(c.module_kind) {
		grammar_error_on_node(c, node, is_import_attributes ? diag.Import_attributes_are_only_supported_when_the_module_option_is_set_to_esnext_node18_node20_nodenext_or_preserve : diag.Import_assertions_are_only_supported_when_the_module_option_is_set_to_esnext_node18_node20_nodenext_or_preserve)
		return
	}
	if .Node20 <= c.module_kind && c.module_kind <= .NodeNext && !is_import_attributes {
		grammar_error_on_first_token(c, node, diag.Import_assertions_have_been_replaced_by_import_attributes_Use_with_instead_of_assert)
		return
	}
	if module_specifier != nil && get_emit_syntax_for_module_specifier_expression(c, module_specifier) == .Common_JS {
		grammar_error_on_node(c, node, is_import_attributes ? diag.Import_attributes_are_not_allowed_on_statements_that_compile_to_CommonJS_require_calls : diag.Import_assertions_are_not_allowed_on_statements_that_compile_to_CommonJS_require_calls)
		return
	}
	if is_type_only {
		grammar_error_on_node(c, node, is_import_attributes ? diag.Import_attributes_cannot_be_used_with_type_only_imports_or_exports : diag.Import_assertions_cannot_be_used_with_type_only_imports_or_exports)
		return
	}
	if override != .None {
		grammar_error_on_node(c, node, diag.resolution_mode_can_only_be_set_for_type_only_imports)
	}
}

check_import_attribute :: proc(c: ^Checker, node: ^Node) -> ^Type {
	return get_regular_type_of_literal_type(c, check_expression_cached(c, node.data.(ast.Pair).second))
}

check_import_declaration :: proc(c: ^Checker, node: ^Node) {
	message := ast.is_in_js_file(node) ? diag.An_import_declaration_can_only_be_used_at_the_top_level_of_a_module : diag.An_import_declaration_can_only_be_used_at_the_top_level_of_a_namespace_or_module
	if check_grammar_module_element_context(c, node, message) { return }
	d := node.data.(ast.Module_Import_Export)
	if !check_grammar_modifiers(c, node) && d.modifiers != nil && len(d.modifiers.nodes) > 0 {
		grammar_error_on_first_token(c, node, diag.An_import_declaration_cannot_have_modifiers)
	}
	if check_external_import_or_export_declaration(c, node) {
		resolved_module: ^Symbol
		import_clause := d.clause
		if import_clause != nil && !check_grammar_import_clause(c, import_clause) {
			ic := import_clause.data.(ast.Pair)
			if ic.first != nil { check_import_binding(c, import_clause) }
			if ic.second != nil {
				if ic.second.kind == .Namespace_Import {
					check_import_binding(c, ic.second)
					if program.get_emit_module_format_of_file(ast.get_source_file_of_node(node), c.options) < .System && core.get_es_module_interop(c.options) {
						check_external_emit_helpers(c, node, EEH_Import_Star)
					}
				} else {
					resolved_module = resolve_external_module_name(c, node, d.module_specifier)
					if resolved_module != nil {
						for e in ast.nodes(ic.second.data.(ast.List_Node).list) { check_import_binding(c, e) }
					}
				}
			}
			if !ic.is_type_only && .Node18 <= c.module_kind && c.module_kind <= .NodeNext && is_only_importable_as_default(c, d.module_specifier, resolved_module) && !has_type_json_import_attribute(node) {
				error(c, d.module_specifier, diag.Importing_a_JSON_file_into_an_ECMAScript_module_requires_a_type_Colon_json_import_attribute_when_module_is_set_to_0, fmt.tprint(c.module_kind))
			}
		} else if c.no_unchecked_side_effect_imports && import_clause == nil {
			resolve_external_module_name(c, node, d.module_specifier)
		}
	}
	check_import_attributes(c, node)
}

has_type_json_import_attribute :: proc(node: ^Node) -> bool {
	attrs := node.data.(ast.Module_Import_Export).attributes
	if attrs == nil { return false }
	for attr in ast.nodes(attrs.data.(ast.List_Node).list) {
		p := attr.data.(ast.Pair)
		if ast.get_text_of_identifier_or_literal(p.first) == "type" && ast.is_string_literal_like(p.second) && p.second.data.(ast.Literal).text == "json" {
			return true
		}
	}
	return false
}

check_import_equals_declaration :: proc(c: ^Checker, node: ^Node) {
	message := ast.is_in_js_file(node) ? diag.An_import_declaration_can_only_be_used_at_the_top_level_of_a_module : diag.An_import_declaration_can_only_be_used_at_the_top_level_of_a_namespace_or_module
	if check_grammar_module_element_context(c, node, message) { return }
	check_grammar_modifiers(c, node)
	if (c.options.erasable_syntax_only.? or_else false) && .Ambient not_in node.flags {
		error(c, node, diag.This_syntax_is_not_allowed_when_erasableSyntaxOnly_is_enabled)
	}
	d := node.data.(ast.Declaration)
	if is_internal_module_import_equals_declaration(node) || check_external_import_or_export_declaration(c, node) {
		check_import_binding(c, node)
		mark_linked_references(c, node, .Export_Import_Equals)
		if d.body.kind != .External_Module_Reference {
			target := resolve_alias(c, get_symbol_of_declaration(c, node))
			if target != c.unknown_symbol {
				target_flags := get_symbol_flags(c, target)
				if target_flags & ast.SYMBOL_VALUE != {} {
					module_name := get_first_identifier(d.body)
					resolved := resolve_entity_name(c, module_name, ast.SYMBOL_VALUE + ast.SYMBOL_NAMESPACE)
					if resolved != nil && resolved.flags & ast.SYMBOL_NAMESPACE == {} {
						error(c, module_name, diag.Module_0_is_hidden_by_a_local_declaration_with_the_same_name, declaration_name_to_string(module_name))
					}
				}
				if target_flags & ast.SYMBOL_TYPE != {} {
					check_type_name_is_reserved(c, d.name, diag.Import_name_cannot_be_0)
				}
			}
			if d.is_type_only {
				grammar_error_on_node(c, node, diag.An_import_alias_cannot_use_import_type)
			}
		} else {
			if .ES2015 <= c.module_kind && c.module_kind <= .ESNext && !d.is_type_only && .Ambient not_in node.flags {
				grammar_error_on_node(c, node, diag.Import_assignment_cannot_be_used_when_targeting_ECMAScript_modules_Consider_using_import_Asterisk_as_ns_from_mod_import_a_from_mod_import_d_from_mod_or_another_module_format_instead)
			}
		}
	}
}

check_export_declaration :: proc(c: ^Checker, node: ^Node) {
	message := ast.is_in_js_file(node) ? diag.An_export_declaration_can_only_be_used_at_the_top_level_of_a_module : diag.An_export_declaration_can_only_be_used_at_the_top_level_of_a_namespace_or_module
	if check_grammar_module_element_context(c, node, message) { return }
	d := node.data.(ast.Module_Import_Export)
	if !check_grammar_modifiers(c, node) && d.modifiers != nil && len(d.modifiers.nodes) > 0 {
		grammar_error_on_first_token(c, node, diag.An_export_declaration_cannot_have_modifiers)
	}
	check_grammar_export_declaration(c, node)
	if d.module_specifier == nil || check_external_import_or_export_declaration(c, node) {
		if d.clause != nil && d.clause.kind != .Namespace_Export {
			for e in ast.nodes(d.clause.data.(ast.List_Node).list) { check_export_specifier(c, e) }
			in_ambient_external_module := node.parent.kind == .Module_Block && ast.is_ambient_module(node.parent.parent)
			in_ambient_namespace_declaration := !in_ambient_external_module && node.parent.kind == .Module_Block && d.module_specifier == nil && .Ambient in node.flags
			if node.parent.kind != .Source_File && !in_ambient_external_module && !in_ambient_namespace_declaration {
				error(c, node, diag.Export_declarations_are_not_permitted_in_a_namespace)
			}
		} else {
			module_symbol := resolve_external_module_name(c, node, d.module_specifier)
			if module_symbol != nil && has_export_assignment_symbol(module_symbol) {
				error(c, d.module_specifier, diag.Module_0_uses_export_and_cannot_be_used_with_export_Asterisk, symbol_to_string(c, module_symbol))
			} else if d.clause != nil {
				check_alias_symbol(c, d.clause)
				check_module_export_name(c, d.clause.data.(ast.Single).child)
			}
			if program.get_emit_module_format_of_file(ast.get_source_file_of_node(node), c.options) < .System {
				if d.clause != nil {
					if core.get_es_module_interop(c.options) { check_external_emit_helpers(c, node, EEH_Import_Star) }
				} else {
					check_external_emit_helpers(c, node, EEH_Export_Star)
				}
			}
		}
	}
	check_import_attributes(c, node)
}

check_grammar_module_element_context :: proc(c: ^Checker, node: ^Node, error_message: Message) -> bool {
	ok := node.parent.kind == .Source_File || node.parent.kind == .Module_Block || node.parent.kind == .Module_Declaration
	if !ok { grammar_error_on_first_token(c, node, error_message) }
	return !ok
}

check_export_specifier :: proc(c: ^Checker, node: ^Node) {
	check_alias_symbol(c, node)
	p := node.data.(ast.Pair)
	has_module_specifier := node.parent.parent.data.(ast.Module_Import_Export).module_specifier != nil
	check_module_export_name(c, p.first, has_module_specifier)
	check_module_export_name(c, p.second)
	if core_emit_declarations(c) {
		collect_linked_aliases(c, p.first != nil ? p.first : p.second, true)
	}
	if !has_module_specifier {
		exported_name := p.first != nil ? p.first : p.second
		if exported_name.kind == .String_Literal { return }
		symbol := resolve_name(c, exported_name, escaped_text_of(exported_name), ast.SYMBOL_VALUE + ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE + {.Alias}, nil, true)
		if symbol != nil && (symbol == c.undefined_symbol || symbol == c.global_this_symbol || len(symbol.declarations) > 0 && is_global_source_file(get_declaration_container(symbol.declarations[0]))) {
			error(c, exported_name, diag.Cannot_export_0_Only_local_declarations_can_be_exported_from_a_module, ast.identifier_text(exported_name))
		} else {
			mark_linked_references(c, node, .Export_Specifier)
		}
	} else if core.get_es_module_interop(c.options) && program.get_emit_module_format_of_file(ast.get_source_file_of_node(node), c.options) < .System &&
	          module_export_name_is_default(p.first != nil ? p.first : p.second) {
		check_external_emit_helpers(c, node, EEH_Import_Default)
	}
}

check_export_assignment :: proc(c: ^Checker, node: ^Node) {
	s := node.data.(ast.Statement_Like)
	illegal_context_message := s.is_export_equals ? diag.An_export_assignment_must_be_at_the_top_level_of_a_file_or_module_declaration : diag.A_default_export_must_be_at_the_top_level_of_a_file_or_module_declaration
	if check_grammar_module_element_context(c, node, illegal_context_message) { return }
	if (c.options.erasable_syntax_only.? or_else false) && s.is_export_equals && .Ambient not_in node.flags {
		error(c, node, diag.This_syntax_is_not_allowed_when_erasableSyntaxOnly_is_enabled)
	}
	container := node.parent.kind == .Source_File ? node.parent : node.parent.parent
	if container.kind == .Module_Declaration && !ast.is_ambient_module(container) {
		error(c, node, s.is_export_equals ? diag.An_export_assignment_cannot_be_used_in_a_namespace : diag.A_default_export_can_only_be_used_in_an_ECMAScript_style_module)
		return
	}
	if !check_grammar_modifiers(c, node) && ast.get_effective_modifier_flags(node) != {} {
		grammar_error_on_first_token(c, node, diag.An_export_assignment_cannot_have_modifiers)
	}
	if type_annotation_node := ast.get_effective_type_annotation_node(node); type_annotation_node != nil {
		check_type_assignable_to(c, check_expression_cached(c, s.child), get_type_from_type_node(c, type_annotation_node), s.child)
	}
	verbatim := c.options.verbatim_module_syntax.? or_else false
	sf := ast.get_source_file_of_node(node)
	is_illegal_export_default_in_cjs := !s.is_export_equals && .Ambient not_in node.flags && verbatim && get_emit_module_format_of_file(c, sf) == .CommonJS
	expr := s.child
	if expr.kind == .Identifier {
		id := expr
		sym := get_export_symbol_of_value_symbol_if_exported(c, resolve_entity_name(c, id, ast.SYMBOL_ALL, true, true, node))
		if sym != nil {
			mark_linked_references(c, node, .Export_Assignment)
			type_only_declaration := get_type_only_alias_declaration(c, sym, ast.SYMBOL_VALUE)
			ambient := .Ambient in node.flags
			if get_symbol_flags(c, sym) & ast.SYMBOL_VALUE != {} {
				check_expression_cached(c, id)
				if !is_illegal_export_default_in_cjs && !ambient && verbatim && type_only_declaration != nil {
					error(c, id, s.is_export_equals ? diag.An_export_declaration_must_reference_a_real_value_when_verbatimModuleSyntax_is_enabled_but_0_resolves_to_a_type_only_declaration : diag.An_export_default_must_reference_a_real_value_when_verbatimModuleSyntax_is_enabled_but_0_resolves_to_a_type_only_declaration, ast.identifier_text(id))
				}
			} else if !is_illegal_export_default_in_cjs && !ambient && verbatim {
				error(c, id, s.is_export_equals ? diag.An_export_declaration_must_reference_a_value_when_verbatimModuleSyntax_is_enabled_but_0_only_refers_to_a_type : diag.An_export_default_must_reference_a_value_when_verbatimModuleSyntax_is_enabled_but_0_only_refers_to_a_type, ast.identifier_text(id))
			}
			if !is_illegal_export_default_in_cjs && !ambient && get_isolated_modules(c) && sym.flags & ast.SYMBOL_VALUE == {} {
				non_local_meanings := get_symbol_flags(c, sym, false, true)
				if .Alias in sym.flags && non_local_meanings & ast.SYMBOL_TYPE != {} && non_local_meanings & ast.SYMBOL_VALUE == {} &&
				   (type_only_declaration == nil || ast.get_source_file_of_node(type_only_declaration) != sf) {
					error(c, id, s.is_export_equals ? diag._0_resolves_to_a_type_and_must_be_marked_type_only_in_this_file_before_re_exporting_when_1_is_enabled_Consider_using_import_type_where_0_is_imported : diag._0_resolves_to_a_type_and_must_be_marked_type_only_in_this_file_before_re_exporting_when_1_is_enabled_Consider_using_export_type_0_as_default, ast.identifier_text(id), c.isolated_modules_like_flag_name)
				} else if type_only_declaration != nil && ast.get_source_file_of_node(type_only_declaration) != sf {
					add_type_only_declaration_related_info(c, error(c, id, s.is_export_equals ? diag._0_resolves_to_a_type_only_declaration_and_must_be_marked_type_only_in_this_file_before_re_exporting_when_1_is_enabled_Consider_using_import_type_where_0_is_imported : diag._0_resolves_to_a_type_only_declaration_and_must_be_marked_type_only_in_this_file_before_re_exporting_when_1_is_enabled_Consider_using_export_type_0_as_default, ast.identifier_text(id), c.isolated_modules_like_flag_name), type_only_declaration, ast.identifier_text(id))
				}
			}
		} else {
			check_expression_cached(c, id)
		}
		if core_emit_declarations(c) {
			collect_linked_aliases(c, id, true)
		}
	} else {
		check_expression_cached(c, expr)
	}
	if is_illegal_export_default_in_cjs {
		error(c, node, get_verbatim_module_syntax_error_message(node))
	}
	check_external_module_exports(c, container)
	if .Ambient in node.flags && !ast.is_entity_name_expression(expr) {
		grammar_error_on_node(c, expr, diag.The_expression_of_an_export_assignment_must_be_an_identifier_or_qualified_name_in_an_ambient_context)
	}
	if s.is_export_equals {
		implied := implied_node_format(c, sf)
		if c.module_kind >= .ES2015 && c.module_kind != .Preserve &&
		   (.Ambient in node.flags && implied == .ES_Next || .Ambient not_in node.flags && implied != .Common_JS) {
			grammar_error_on_node(c, node, diag.Export_assignment_cannot_be_used_when_targeting_ECMAScript_modules_Consider_using_export_default_or_another_module_format_instead)
		} else if c.module_kind == .System && .Ambient not_in node.flags {
			grammar_error_on_node(c, node, diag.Export_assignment_is_not_supported_when_module_flag_is_system)
		}
	}
}

@(private = "file")
core_emit_declarations :: proc(c: ^Checker) -> bool {
	return (c.options.declaration.? or_else false) || (c.options.composite.? or_else false)
}

has_exported_members :: proc(module_symbol: ^Symbol) -> bool {
	if module_symbol.exports == nil { return false }
	for name in module_symbol.exports.names {
		if name != "export=" { return true }
	}
	return false
}

@(private = "file")
is_not_overload :: proc(d: ^Node) -> bool {
	return d.kind != .Function_Declaration && d.kind != .Method_Declaration || ast.body_of(d) != nil
}

check_external_module_exports :: proc(c: ^Checker, node: ^Node) {
	module_symbol := get_symbol_of_declaration(c, node)
	links := get_symbol_links(c, module_symbol)
	if links.exports_checked { return }
	export_equals_symbol := module_symbol.exports != nil ? ast.symbol_table_get(module_symbol.exports, "export=") : nil
	if export_equals_symbol != nil && has_exported_members(module_symbol) {
		declaration := get_declaration_of_alias_symbol(c, export_equals_symbol)
		if declaration == nil { declaration = export_equals_symbol.value_declaration }
		if declaration != nil && !is_top_level_in_external_module_augmentation(declaration) && !ast.is_in_js_file(declaration) {
			error(c, declaration, diag.An_export_assignment_cannot_be_used_in_a_module_with_other_exported_elements)
		}
	}
	exports := get_exports_of_module(c, module_symbol)
	if exports != nil {
		for id, i in exports.names {
			sym := exports.symbols[i]
			if id == "__export" { continue }
			if sym.flags & (ast.SYMBOL_NAMESPACE + ast.SYMBOL_ENUM) != {} { continue }
			count := 0
			for d in sym.declarations {
				if is_not_overload(d) && !ast.is_accessor(d) && d.kind != .Interface_Declaration { count += 1 }
			}
			if .Type_Alias in sym.flags && count <= 2 { continue }
			if count > 1 && !is_duplicated_common_js_export(sym.declarations[:]) {
				for d in sym.declarations {
					if is_not_overload(d) {
						diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node(c, d, diag.Cannot_redeclare_exported_variable_0, ast.unescape_leading_underscores(id)))
					}
				}
			}
		}
	}
	links.exports_checked = true
}
