package binder

import "core:strings"

import "../ast"
import "../core"
import "../utils"
import diag "../diagnostics"

// bind_worker creates the symbol for one node (TypeScript's bindWorker).
@(private)
bind_worker :: proc(b: ^Binder, node: ^Node) {
	if node.kind >= .JSDoc_All_Type && node.kind <= .JSDoc_Import_Tag && bind_jsdoc_worker(b, node) { return }
	#partial switch node.kind {
	// Strict mode checks
	case .Identifier, .This_Keyword:
		if node.kind == .Identifier && .Has_Async_Functions in node.flags && .JSDoc in node.flags {
			// a typedef name inside a JSDoc namespace (IdentifierIsInJSDocNamespace)
			parent_node := node.parent
			for parent_node != nil && !ast.is_jsdoc_type_alias(parent_node) { parent_node = parent_node.parent }
			if parent_node != nil { bind_block_scoped_declaration(b, parent_node, {.Type_Alias}, ast.TYPE_ALIAS_EXCLUDES) }
			break
		}
		if b.current_flow != nil { node.flow_node = b.current_flow }
		if node.kind == .Identifier { check_contextual_identifier(b, node) }
	case .Qualified_Name:
		if b.current_flow != nil && ast.is_part_of_type_query(node) { node.flow_node = b.current_flow }
	case .Meta_Property, .Super_Keyword:
		node.flow_node = b.current_flow
	case .Private_Identifier:
		check_private_identifier(b, node)
	case .Property_Access_Expression, .Element_Access_Expression:
		if b.current_flow != nil && is_narrowable_reference(node) { node.flow_node = b.current_flow }
		if is_special_property_declaration(node) {
			// TS bindSpecialPropertyDeclaration
			expr := node.data.(ast.Access).expression
			if expr.kind == .This_Keyword {
				bind_this_property_assignment(b, node)
			} else if ast.is_bindable_static_access_expression(node) && node.parent.parent.kind == .Source_File {
				if ast.is_prototype_access(expr) {
					bind_prototype_property_assignment(b, node, node.parent)
				} else {
					bind_static_property_assignment(b, node)
				}
			}
		}
		if ast.is_in_js_file(node) && b.file.common_js_module_indicator != nil &&
		   ast.is_module_exports_access_expression(node) &&
		   lookup_symbol_for_name(b.file, b.block_scope_container, "module") == nil {
			declare_symbol(b, b.file.root.locals, nil, node.data.(ast.Access).expression,
				{.Function_Scoped_Variable, .Module_Exports}, ast.FUNCTION_SCOPED_VARIABLE_EXCLUDES)
		}
	case .Binary_Expression:
		special_kind := ast.get_assignment_declaration_kind(node)
		#partial switch special_kind {
		case .Exports_Property:
			bind_exports_property_assignment(b, node)
		case .Module_Exports:
			bind_module_exports_assignment(b, node)
		case .Prototype_Property:
			bind_prototype_property_assignment(b, node.data.(ast.Binary).left, node)
		case .Prototype:
			bind_prototype_assignment(b, node)
		case .This_Property:
			bind_this_property_assignment(b, node)
		case .Property:
			expression := node.data.(ast.Binary).left.data.(ast.Access).expression
			if ast.is_in_js_file(node) && expression.kind == .Identifier {
				symbol := lookup_symbol_for_name(b.file, b.block_scope_container, escaped_text(b, expression))
				if symbol != nil && ast.is_this_initialized_declaration(symbol.value_declaration) {
					bind_this_property_assignment(b, node)
					break
				}
			}
			bind_special_property_assignment(b, node)
		}
		check_strict_mode_binary_expression(b, node)
	case .Catch_Clause:
		check_strict_mode_catch_clause(b, node)
	case .Delete_Expression:
		check_strict_mode_delete_expression(b, node)
	case .Postfix_Unary_Expression:
		if b.in_strict_mode { check_strict_mode_eval_or_arguments(b, node, node.data.(ast.Single).child) }
	case .Prefix_Unary_Expression:
		if b.in_strict_mode {
			d := node.data.(ast.Single)
			if d.op == .Plus_Plus_Token || d.op == .Minus_Minus_Token { check_strict_mode_eval_or_arguments(b, node, d.child) }
		}
	case .With_Statement:
		if b.in_strict_mode { error_on_first_token(b, node, diag.with_statements_are_not_allowed_in_strict_mode) }
	case .Labeled_Statement:
		check_strict_mode_labeled_statement(b, node)
	case .This_Type:
		b.seen_this_keyword = true
	case .Type_Parameter:
		bind_type_parameter(b, node)
	case .Parameter:
		bind_parameter(b, node)
	case .Variable_Declaration:
		bind_variable_declaration_or_binding_element(b, node)
	case .Binding_Element:
		node.flow_node = b.current_flow
		bind_variable_declaration_or_binding_element(b, node)
	case .Property_Declaration, .Property_Signature:
		bind_property_worker(b, node)
	case .Property_Assignment, .Shorthand_Property_Assignment:
		bind_property_or_method_or_accessor(b, node, {.Property}, ast.PROPERTY_EXCLUDES)
	case .Enum_Member:
		bind_property_or_method_or_accessor(b, node, {.Enum_Member}, ast.ENUM_MEMBER_EXCLUDES)
	case .Call_Signature, .Construct_Signature, .Index_Signature:
		declare_symbol_and_add_to_symbol_table(b, node, {.Signature}, {})
	case .Method_Declaration, .Method_Signature:
		// An object literal method sits in the same space as other properties.
		flags := Symbol_Flags{.Method}
		if ast.question_token(node) != nil { flags += {.Optional} }
		bind_property_or_method_or_accessor(b, node, flags, ast.is_object_literal_method(node) ? ast.PROPERTY_EXCLUDES : ast.METHOD_EXCLUDES)
	case .Function_Declaration:
		bind_function_declaration(b, node)
	case .Constructor:
		declare_symbol_and_add_to_symbol_table(b, node, {.Constructor}, {})
	case .Get_Accessor:
		bind_property_or_method_or_accessor(b, node, {.Get_Accessor}, ast.GET_ACCESSOR_EXCLUDES)
	case .Set_Accessor:
		bind_property_or_method_or_accessor(b, node, {.Set_Accessor}, ast.SET_ACCESSOR_EXCLUDES)
	case .Function_Type, .JSDoc_Function_Type, .Constructor_Type:
		bind_function_or_constructor_type(b, node)
	case .Type_Literal, .Mapped_Type:
		bind_anonymous_declaration(b, node, {.Type_Literal}, ast.NAME_TYPE)
	case .Object_Literal_Expression:
		bind_anonymous_declaration(b, node, {.Object_Literal}, ast.NAME_OBJECT)
	case .Function_Expression, .Arrow_Function:
		bind_function_expression(b, node)
	case .Call_Expression:
		#partial switch ast.get_assignment_declaration_kind(node) {
		case .Object_Define_Property_Value:
			bind_object_define_property_assignment(b, node)
			return
		case .Object_Define_Property_Exports:
			bind_object_define_property_export(b, node)
			return
		case .Object_Define_Prototype_Property:
			bind_object_define_prototype_property(b, node)
			return
		}
		if ast.is_in_js_file(node) { bind_call_expression(b, node) }
	// Members of classes, interfaces, and modules
	case .Class_Expression, .Class_Declaration:
		// All classes are automatically in strict mode in ES6.
		b.in_strict_mode = true
		bind_class_like_declaration(b, node)
	case .Interface_Declaration:
		bind_block_scoped_declaration(b, node, {.Interface}, ast.INTERFACE_EXCLUDES)
	case .Type_Alias_Declaration:
		bind_block_scoped_declaration(b, node, {.Type_Alias}, ast.TYPE_ALIAS_EXCLUDES)
	case .Enum_Declaration:
		if ast.is_enum_const(node) {
			bind_block_scoped_declaration(b, node, {.Const_Enum}, ast.CONST_ENUM_EXCLUDES)
		} else {
			bind_block_scoped_declaration(b, node, {.Regular_Enum}, ast.REGULAR_ENUM_EXCLUDES)
		}
	case .Module_Declaration:
		bind_module_declaration(b, node)
	// Jsx-attributes
	case .Jsx_Attributes:
		bind_anonymous_declaration(b, node, {.Object_Literal}, ast.NAME_JSX_ATTRIBUTES)
	case .Jsx_Attribute:
		declare_symbol_and_add_to_symbol_table(b, node, {.Property}, ast.PROPERTY_EXCLUDES)
	// Imports and exports
	case .Import_Equals_Declaration, .Namespace_Import, .Import_Specifier, .Export_Specifier:
		declare_symbol_and_add_to_symbol_table(b, node, {.Alias}, ast.ALIAS_EXCLUDES)
	case .Namespace_Export_Declaration:
		bind_namespace_export_declaration(b, node)
	case .Import_Clause:
		if node.data.(ast.Pair).first != nil {
			declare_symbol_and_add_to_symbol_table(b, node, {.Alias}, ast.ALIAS_EXCLUDES)
		}
	case .Export_Declaration:
		bind_export_declaration(b, node)
	case .Export_Assignment:
		bind_export_assignment(b, node)
	case .Source_File:
		update_strict_mode_statement_list(b, node.data.(ast.Source_File_Data).statements)
		bind_source_file_if_external_module(b)
	case .Block:
		if !ast.is_function_like_or_class_static_block_declaration(node.parent) { return }
		update_strict_mode_statement_list(b, ast.list_of(node))
	case .Module_Block:
		update_strict_mode_statement_list(b, ast.list_of(node))
	}
}

// ---------------------------------------------------------------------------
// Strict mode and contextual identifier checks

@(private)
check_contextual_identifier :: proc(b: ^Binder, node: ^Node) {
	// Report error only if there are no parse errors in file
	if len(b.file.diagnostics) != 0 || .Ambient in node.flags || .JSDoc in node.flags || ast.is_identifier_name(node) {
		return
	}
	kw, is_kw := ast.keyword_from_text(ast.identifier_text(node))
	if !is_kw { return }
	if b.in_strict_mode && kw >= ast.FIRST_FUTURE_RESERVED_WORD && kw <= ast.LAST_FUTURE_RESERVED_WORD {
		diagnostic_for_node(b, node, get_strict_mode_identifier_message(b, node), utils.declaration_name_to_string(b.file, node))
	} else if kw == .Await_Keyword {
		if ast.is_external_module(b.file) && ast.is_in_top_level_context(node) {
			diagnostic_for_node(b, node, diag.Identifier_expected_0_is_a_reserved_word_at_the_top_level_of_a_module, utils.declaration_name_to_string(b.file, node))
		} else if .Await_Context in node.flags {
			diagnostic_for_node(b, node, diag.Identifier_expected_0_is_a_reserved_word_that_cannot_be_used_here, utils.declaration_name_to_string(b.file, node))
		}
	} else if kw == .Yield_Keyword && .Yield_Context in node.flags {
		diagnostic_for_node(b, node, diag.Identifier_expected_0_is_a_reserved_word_that_cannot_be_used_here, utils.declaration_name_to_string(b.file, node))
	}
}

@(private)
get_strict_mode_identifier_message :: proc(b: ^Binder, node: ^Node) -> diag.Message {
	if ast.get_containing_class(node) != nil {
		return diag.Identifier_expected_0_is_a_reserved_word_in_strict_mode_Class_definitions_are_automatically_in_strict_mode
	}
	if b.file.external_module_indicator != nil {
		return diag.Identifier_expected_0_is_a_reserved_word_in_strict_mode_Modules_are_automatically_in_strict_mode
	}
	return diag.Identifier_expected_0_is_a_reserved_word_in_strict_mode
}

@(private)
check_private_identifier :: proc(b: ^Binder, node: ^Node) {
	if ast.identifier_text(node) == "#constructor" && len(b.file.diagnostics) == 0 {
		diagnostic_for_node(b, node, diag.constructor_is_a_reserved_word, utils.declaration_name_to_string(b.file, node))
	}
}

@(private)
check_strict_mode_binary_expression :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Binary)
	if b.in_strict_mode && ast.is_left_hand_side_expression(d.left) && ast.is_assignment_operator(d.operator_token.kind) {
		check_strict_mode_eval_or_arguments(b, node, d.left)
	}
}

@(private)
check_strict_mode_catch_clause :: proc(b: ^Binder, node: ^Node) {
	v := node.data.(ast.Pair).first
	if b.in_strict_mode && v != nil {
		check_strict_mode_eval_or_arguments(b, node, v.data.(ast.Variable_Like).name)
	}
}

@(private)
check_strict_mode_delete_expression :: proc(b: ^Binder, node: ^Node) {
	e := node.data.(ast.Single).child
	if b.in_strict_mode && e.kind == .Identifier {
		span := utils.get_error_span_for_node(b.file, e)
		append(&b.file.bind_diagnostics, utils.create_file_diagnostic(span.start, span.length, diag.delete_cannot_be_called_on_an_identifier_in_strict_mode))
	}
}

@(private)
check_strict_mode_eval_or_arguments :: proc(b: ^Binder, context_node: ^Node, name: ^Node) {
	if name == nil || name.kind != .Identifier { return }
	text := ast.identifier_text(name)
	if text != "eval" && text != "arguments" { return }
	span := utils.get_error_span_for_node(b.file, name)
	msg: diag.Message
	if ast.get_containing_class(context_node) != nil {
		msg = diag.Code_contained_in_a_class_is_evaluated_in_JavaScript_s_strict_mode_which_does_not_allow_this_use_of_0_For_more_information_see_https_Colon_Slash_Slashdeveloper_mozilla_org_Slashen_US_Slashdocs_SlashWeb_SlashJavaScript_SlashReference_SlashStrict_mode
	} else if b.file.external_module_indicator != nil {
		msg = diag.Invalid_use_of_0_Modules_are_automatically_in_strict_mode
	} else {
		msg = diag.Invalid_use_of_0_in_strict_mode
	}
	append(&b.file.bind_diagnostics, utils.create_file_diagnostic(span.start, span.length, msg, text))
}

@(private)
check_strict_mode_function_name :: proc(b: ^Binder, node: ^Node) {
	if b.in_strict_mode && !(.Ambient in node.flags) {
		check_strict_mode_eval_or_arguments(b, node, node.data.(ast.Function_Like).name)
	}
}

@(private)
check_strict_mode_function_declaration :: proc(b: ^Binder, node: ^Node) {
	if b.language_version >= .ES2015 { return }
	bsc := b.block_scope_container
	if bsc.kind != .Source_File && bsc.kind != .Module_Declaration && !ast.is_function_like_or_class_static_block_declaration(bsc) {
		span := utils.get_error_span_for_node(b.file, node)
		msg: diag.Message
		if ast.get_containing_class(node) != nil {
			msg = diag.Function_declarations_are_not_allowed_inside_blocks_in_strict_mode_when_targeting_ES5_Class_definitions_are_automatically_in_strict_mode
		} else if b.file.external_module_indicator != nil {
			msg = diag.Function_declarations_are_not_allowed_inside_blocks_in_strict_mode_when_targeting_ES5_Modules_are_automatically_in_strict_mode
		} else {
			msg = diag.Function_declarations_are_not_allowed_inside_blocks_in_strict_mode_when_targeting_ES5
		}
		append(&b.file.bind_diagnostics, utils.create_file_diagnostic(span.start, span.length, msg))
	}
}

@(private)
check_strict_mode_labeled_statement :: proc(b: ^Binder, node: ^Node) {
	if b.in_strict_mode && core.get_emit_script_target(b.options) >= .ES2015 {
		d := node.data.(ast.Pair)
		if ast.is_declaration_statement(d.second) || d.second.kind == .Variable_Statement {
			error_on_first_token(b, d.first, diag.A_label_is_not_allowed_here)
		}
	}
}

// ---------------------------------------------------------------------------
// Declarations

@(private)
set_export_context_flag :: proc(node: ^Node) {
	// A declaration source file or ambient module declaration that contains no export declarations (but possibly regular
	// declarations with export modifiers) is an export context in which declarations are implicitly exported.
	if .Ambient in node.flags && !has_export_declarations(node) {
		node.flags += {.Export_Context}
	} else {
		node.flags -= {.Export_Context}
	}
}

@(private)
has_export_declarations :: proc(node: ^Node) -> bool {
	body := node
	if node.kind == .Module_Declaration {
		body = node.data.(ast.Declaration).body
		if body == nil || body.kind != .Module_Block { return false }
	}
	for s in ast.statements_of(body).nodes {
		if s.kind == .Export_Declaration || s.kind == .Export_Assignment { return true }
	}
	return false
}

@(private)
bind_module_declaration :: proc(b: ^Binder, node: ^Node) {
	set_export_context_flag(node)
	if ast.is_ambient_module(node) {
		if ast.has_syntactic_modifier(node, .Export) {
			error_on_first_token(b, node, diag.export_modifier_cannot_be_applied_to_ambient_modules_and_module_augmentations_since_they_are_always_visible)
		}
		if ast.is_module_augmentation_external(b.file, node) {
			declare_module_symbol(b, node)
		} else {
			name := node.data.(ast.Declaration).name
			prefix, suffix: string
			is_pattern := false
			if name.kind == .String_Literal {
				text := ast.identifier_text(name)
				star := strings.index_byte(text, '*')
				if star >= 0 {
					if strings.index_byte(text[star + 1:], '*') >= 0 {
						error_on_first_token(b, name, diag.Pattern_0_can_have_at_most_one_Asterisk_character, text)
					} else {
						prefix, suffix, is_pattern = text[:star], text[star + 1:], true
					}
				}
			}
			symbol := declare_symbol_and_add_to_symbol_table(b, node, {.Value_Module}, ast.VALUE_MODULE_EXCLUDES)
			if is_pattern {
				append(&b.file.pattern_ambient_modules, ast.Pattern_Ambient_Module{prefix, suffix, symbol})
			}
		}
	} else {
		state := declare_module_symbol(b, node)
		if state != .Non_Instantiated {
			symbol := node.symbol
			// if module was already merged with some function, class or non-const enum, treat it as non-const-enum-only
			prev, has_prev := symbol.const_enum_only_module.?
			symbol.const_enum_only_module = symbol.flags & {.Function, .Class, .Regular_Enum} == {} &&
				state == .Const_Enum_Only && !(has_prev && !prev)
		}
	}
}

@(private)
declare_module_symbol :: proc(b: ^Binder, node: ^Node) -> Module_Instance_State {
	state := get_module_instance_state(node)
	instantiated := state != .Non_Instantiated
	declare_symbol_and_add_to_symbol_table(b, node,
		instantiated ? {.Value_Module} : {.Namespace_Module},
		instantiated ? ast.VALUE_MODULE_EXCLUDES : ast.NAMESPACE_MODULE_EXCLUDES)
	return state
}

@(private)
bind_function_or_constructor_type :: proc(b: ^Binder, node: ^Node) {
	// For a given function symbol "<...>(...) => T" we want to generate a symbol identical
	// to the one we would get for: { <...>(...): T }
	name, _ := get_declaration_name(b, node)
	symbol := create_symbol(b, {.Signature}, name)
	add_declaration_to_symbol(b, symbol, node, {.Signature})
	type_literal_symbol := create_symbol(b, {.Type_Literal}, ast.NAME_TYPE)
	add_declaration_to_symbol(b, type_literal_symbol, node, {.Type_Literal})
	type_literal_symbol.members = table(b)
	ast.symbol_table_set(type_literal_symbol.members, symbol.escaped_name, symbol)
}

@(private)
bind_property_worker :: proc(b: ^Binder, node: ^Node) {
	is_auto_accessor := ast.is_auto_accessor_property_declaration(node)
	includes := is_auto_accessor ? ast.SYMBOL_ACCESSOR : Symbol_Flags{.Property}
	excludes := is_auto_accessor ? ast.ACCESSOR_EXCLUDES : ast.PROPERTY_EXCLUDES
	if ast.question_token(node) != nil { includes += {.Optional} }
	bind_property_or_method_or_accessor(b, node, includes, excludes)
}

@(private)
bind_property_or_method_or_accessor :: proc(b: ^Binder, node: ^Node, symbol_flags, symbol_excludes: Symbol_Flags) {
	if !b.file.is_declaration_file && !(.Ambient in node.flags) && ast.is_async_function(node) {
		b.emit_flags += {.Has_Async_Functions}
	}
	if b.current_flow != nil && ast.is_object_literal_or_class_expression_method_or_accessor(node) {
		node.flow_node = b.current_flow
	}
	if ast.has_dynamic_name(node) {
		bind_anonymous_declaration(b, node, symbol_flags, ast.NAME_COMPUTED)
	} else {
		declare_symbol_and_add_to_symbol_table(b, node, symbol_flags, symbol_excludes)
	}
}

@(private)
bind_source_file_if_external_module :: proc(b: ^Binder) {
	set_export_context_flag(b.file.root)
	if ast.is_external_module(b.file) {
		bind_source_file_as_external_module(b)
	} else if b.file.is_json {
		bind_source_file_as_external_module(b)
		original_symbol := b.file.root.symbol
		declare_symbol(b, b.file.root.symbol.exports, b.file.root.symbol, b.file.root, {.Property}, ast.SYMBOL_ALL)
		b.file.root.symbol = original_symbol
	}
}

@(private)
remove_file_extension :: proc(path: string) -> string {
	EXTENSIONS :: [?]string{".d.ts", ".d.mts", ".d.cts", ".mjs", ".mts", ".cjs", ".cts", ".ts", ".js", ".tsx", ".jsx", ".json"}
	for ext in EXTENSIONS {
		if len(path) > len(ext) && strings.has_suffix(path, ext) { return path[:len(path) - len(ext)] }
	}
	return path
}

@(private)
bind_source_file_as_external_module :: proc(b: ^Binder) {
	name := strings.concatenate({"\"", remove_file_extension(b.file.file_name), "\""}, b.allocator)
	bind_anonymous_declaration(b, b.file.root, {.Value_Module}, name)
}

@(private)
bind_export_assignment :: proc(b: ^Binder, node: ^Node) {
	c := b.container
	if c.symbol == nil || c.symbol.exports == nil {
		// Incorrect export assignment in some sort of block construct
		name, _ := get_declaration_name(b, node)
		bind_anonymous_declaration(b, node, ast.SYMBOL_VALUE, name)
	} else {
		// An export default clause with an EntityNameExpression or a class expression exports all meanings of that identifier or expression;
		flags := ast.export_assignment_is_alias(node) ? Symbol_Flags{.Alias} : Symbol_Flags{.Property}
		// If there is an `export default x;` alias declaration, can't `export default` anything else.
		symbol := declare_symbol(b, c.symbol.exports, c.symbol, node, flags, ast.SYMBOL_ALL)
		if node.data.(ast.Statement_Like).is_export_equals {
			// Will be an error later, since the module already has other exports. Just make sure this has a valueDeclaration set.
			ast.set_value_declaration(symbol, node)
		}
	}
}

@(private)
bind_namespace_export_declaration :: proc(b: ^Binder, node: ^Node) {
	if ast.list_len(node.data.(ast.Declaration).modifiers) > 0 {
		diagnostic_for_node(b, node, diag.Modifiers_cannot_appear_here)
	}
	msg: diag.Message
	has_diag := true
	if node.parent.kind != .Source_File {
		msg = diag.Global_module_exports_may_only_appear_at_top_level
	} else if !ast.is_external_module(b.file) {
		msg = diag.Global_module_exports_may_only_appear_in_module_files
	} else if !b.file.is_declaration_file {
		msg = diag.Global_module_exports_may_only_appear_in_declaration_files
	} else {
		has_diag = false
	}
	if has_diag {
		diagnostic_for_node(b, node, msg)
	} else {
		fs := b.file.root.symbol
		if fs.global_exports == nil { fs.global_exports = table(b) }
		declare_symbol(b, fs.global_exports, fs, node, {.Alias}, ast.ALIAS_EXCLUDES)
	}
}

@(private)
bind_export_declaration :: proc(b: ^Binder, node: ^Node) {
	c := b.container
	clause := node.data.(ast.Module_Import_Export).clause
	if c.symbol == nil || c.symbol.exports == nil {
		// Export * in some sort of block construct
		name, _ := get_declaration_name(b, node)
		bind_anonymous_declaration(b, node, {.Export_Star}, name)
	} else if clause == nil {
		// All export * declarations are collected in an __export symbol
		declare_symbol(b, c.symbol.exports, c.symbol, node, {.Export_Star}, {})
	} else if clause.kind == .Namespace_Export {
		clause.parent = node
		declare_symbol(b, c.symbol.exports, c.symbol, clause, {.Alias}, ast.ALIAS_EXCLUDES)
	}
}

@(private)
bind_class_like_declaration :: proc(b: ^Binder, node: ^Node) {
	name := node.data.(ast.Class_Like).name
	if node.kind == .Class_Declaration {
		bind_block_scoped_declaration(b, node, {.Class}, ast.CLASS_EXCLUDES)
	} else {
		binding_name := name != nil ? escaped_text(b, name) : ast.NAME_CLASS
		bind_anonymous_declaration(b, node, {.Class}, binding_name)
		// Add name of class expression into the map for semantic classifier
		if name != nil { b.file.classifiable_names[binding_name] = {} }
	}
	symbol := node.symbol
	// Every class automatically contains a static property member named 'prototype'.
	prototype_symbol := create_symbol(b, {.Property, .Prototype}, "prototype")
	if symbol_export := ast.symbol_table_get(symbol.exports, "prototype"); symbol_export != nil {
		diagnostic_for_node(b, symbol_export.declarations[0], diag.Duplicate_identifier_0, ast.symbol_name(prototype_symbol))
	}
	ast.symbol_table_set(symbol.exports, "prototype", prototype_symbol)
	prototype_symbol.parent = symbol
}

@(private)
bind_variable_declaration_or_binding_element :: proc(b: ^Binder, node: ^Node) {
	name := node.data.(ast.Variable_Like).name
	if b.in_strict_mode { check_strict_mode_eval_or_arguments(b, node, name) }
	if ast.is_binding_pattern(name) { return }
	possible_variable_decl := node.kind == .Variable_Declaration ? node : node.parent.parent
	if ast.is_in_js_file(node) && ast.is_variable_declaration_initialized_to_bare_or_accessed_require(possible_variable_decl) &&
	   ast.get_jsdoc_type_tag(node) == nil && !(.Export in ast.get_combined_modifier_flags(node)) {
		declare_symbol_and_add_to_symbol_table(b, node, {.Alias}, ast.ALIAS_EXCLUDES)
	} else if ast.is_block_or_catch_scoped(node) {
		bind_block_scoped_declaration(b, node, {.Block_Scoped_Variable}, ast.BLOCK_SCOPED_VARIABLE_EXCLUDES)
	} else if ast.is_part_of_parameter_declaration(node) {
		// A binding element in a parameter declaration uses ParameterExcludes, so that
		// `function foo([a, a]) {}` reports a duplicate identifier.
		declare_symbol_and_add_to_symbol_table(b, node, {.Function_Scoped_Variable}, ast.PARAMETER_EXCLUDES)
	} else {
		declare_symbol_and_add_to_symbol_table(b, node, {.Function_Scoped_Variable}, ast.FUNCTION_SCOPED_VARIABLE_EXCLUDES)
	}
}

@(private)
bind_parameter :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Variable_Like)
	if b.in_strict_mode && !(.Ambient in node.flags) {
		// It is a SyntaxError if the identifier eval or arguments appears within a FormalParameterList of a
		// strict mode FunctionLikeDeclaration or FunctionExpression(13.1)
		check_strict_mode_eval_or_arguments(b, node, d.name)
	}
	if ast.is_binding_pattern(d.name) {
		index := 0
		for p, i in ast.parameters_of(node.parent).nodes { if p == node { index = i; break } }
		bind_anonymous_declaration(b, node, {.Function_Scoped_Variable}, strings.concatenate({"__", int_to_string(index, b.allocator)}, b.allocator))
	} else {
		declare_symbol_and_add_to_symbol_table(b, node, {.Function_Scoped_Variable}, ast.PARAMETER_EXCLUDES)
	}
	// If this is a property-parameter, then also declare the property symbol into the containing class.
	if ast.is_parameter_property_declaration(node, node.parent) {
		class_declaration := node.parent.parent
		flags := Symbol_Flags{.Property}
		if d.question_token != nil { flags += {.Optional} }
		declare_symbol(b, class_declaration.symbol.members, class_declaration.symbol, node, flags, ast.PROPERTY_EXCLUDES)
	}
}

@(private)
bind_function_declaration :: proc(b: ^Binder, node: ^Node) {
	if !b.file.is_declaration_file && !(.Ambient in node.flags) && ast.is_async_function(node) {
		b.emit_flags += {.Has_Async_Functions}
	}
	check_strict_mode_function_name(b, node)
	if b.in_strict_mode {
		check_strict_mode_function_declaration(b, node)
		bind_block_scoped_declaration(b, node, {.Function}, ast.FUNCTION_EXCLUDES)
	} else {
		declare_symbol_and_add_to_symbol_table(b, node, {.Function}, ast.FUNCTION_EXCLUDES)
	}
}

@(private)
bind_function_expression :: proc(b: ^Binder, node: ^Node) {
	if !b.file.is_declaration_file && !(.Ambient in node.flags) && ast.is_async_function(node) {
		b.emit_flags += {.Has_Async_Functions}
	}
	if b.current_flow != nil { node.flow_node = b.current_flow }
	check_strict_mode_function_name(b, node)
	name := node.data.(ast.Function_Like).name
	binding_name := name != nil ? escaped_text(b, name) : ast.NAME_FUNCTION
	bind_anonymous_declaration(b, node, {.Function}, binding_name)
}

@(private)
get_infer_type_container :: proc(node: ^Node) -> ^Node {
	for n := node; n != nil; n = n.parent {
		if n.parent != nil && n.parent.kind == .Conditional_Type && n.parent.data.(ast.Conditional_Type).extends_type == n {
			return n.parent
		}
	}
	return nil
}

@(private)
bind_type_parameter :: proc(b: ^Binder, node: ^Node) {
	if node.parent.kind == .JSDoc_Template_Tag {
		bind_jsdoc_template_type_parameter(b, node)
	} else if node.parent.kind == .Infer_Type {
		if c := get_infer_type_container(node.parent); c != nil {
			if c.locals == nil { c.locals = table(b) }
			declare_symbol(b, c.locals, nil, node, {.Type_Parameter}, ast.TYPE_PARAMETER_EXCLUDES)
		} else {
			name, _ := get_declaration_name(b, node)
			bind_anonymous_declaration(b, node, {.Type_Parameter}, name)
		}
	} else {
		declare_symbol_and_add_to_symbol_table(b, node, {.Type_Parameter}, ast.TYPE_PARAMETER_EXCLUDES)
	}
}

// is_special_property_declaration: TS isSpecialPropertyDeclaration, a
// `/** @type {T} */ this.x;` expression statement in a JS file.
@(private)
is_special_property_declaration :: proc(expr: ^Node) -> bool {
	return ast.is_in_js_file(expr) && expr.parent != nil && expr.parent.kind == .Expression_Statement &&
		(expr.kind != .Element_Access_Expression || ast.is_literal_like_element_access(expr)) &&
		ast.get_jsdoc_type_tag(expr.parent) != nil
}
