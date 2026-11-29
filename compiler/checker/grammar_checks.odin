package checker

// Grammar checks (TS checkGrammar*): modifiers, parameter lists, type
// argument lists, heritage clauses, object literals, accessors, methods,
// variable declarations, numeric literals and so on.

import "core:strings"
import "../ast"
import "../core"
import "../scanner"
import diag "../diagnostics"

type_parameter_list_of :: proc(n: ^Node) -> ^ast.Node_List {
	if n == nil { return nil }
	#partial switch d in n.data {
	case ast.Function_Like: return d.type_parameters
	case ast.Class_Like:    return d.type_parameters
	case ast.Declaration:   return d.type_parameters
	}
	return nil
}

@(private = "file")
first_modifier_that_is_not_decorator :: proc(mods: ^ast.Node_List) -> ^Node {
	for m in ast.nodes(mods) {
		if m.kind != .Decorator { return m }
	}
	return nil
}

@(private = "file")
first_decorator :: proc(mods: ^ast.Node_List) -> ^Node {
	for m in ast.nodes(mods) {
		if m.kind == .Decorator { return m }
	}
	return nil
}

@(private = "file")
find_first_modifier_except :: proc(node: ^Node, allowed: ast.Kind) -> ^Node {
	m := first_modifier_that_is_not_decorator(ast.node_modifiers(node))
	return m != nil && m.kind != allowed ? m : nil
}

@(private = "file")
variable_statement_declaration_list :: proc(node: ^Node) -> ^Node {
	return node.data.(ast.Statement_Like).child
}

@(private = "file")
block_scope_kind_of :: proc(node: ^Node) -> ast.Node_Flags {
	if node.kind == .Variable_Statement {
		return variable_statement_declaration_list(node).flags & ast.BLOCK_SCOPED_FLAGS
	}
	return {}
}

@(private = "file")
find_first_illegal_modifier :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Get_Accessor, .Set_Accessor, .Constructor, .Property_Declaration, .Property_Signature, .Method_Declaration,
	     .Method_Signature, .Index_Signature, .Module_Declaration, .Import_Declaration, .Import_Equals_Declaration,
	     .Export_Declaration, .Export_Assignment, .Function_Expression, .Arrow_Function, .Parameter, .Type_Parameter:
		return nil
	case .Class_Static_Block_Declaration, .Property_Assignment, .Shorthand_Property_Assignment, .Namespace_Export_Declaration, .Missing_Declaration:
		return first_modifier_that_is_not_decorator(ast.node_modifiers(node))
	}
	if node.parent != nil && (node.parent.kind == .Module_Block || node.parent.kind == .Source_File) {
		return nil
	}
	#partial switch node.kind {
	case .Function_Declaration:
		return find_first_modifier_except(node, .Async_Keyword)
	case .Class_Declaration, .Constructor_Type:
		return find_first_modifier_except(node, .Abstract_Keyword)
	case .Class_Expression, .Interface_Declaration, .Type_Alias_Declaration:
		return first_modifier_that_is_not_decorator(ast.node_modifiers(node))
	case .Variable_Statement:
		if .Using in variable_statement_declaration_list(node).flags {
			return find_first_modifier_except(node, .Await_Keyword)
		}
		return first_modifier_that_is_not_decorator(ast.node_modifiers(node))
	case .Enum_Declaration:
		return find_first_modifier_except(node, .Const_Keyword)
	}
	return nil
}

@(private = "file")
can_have_illegal_decorators :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Property_Assignment, .Shorthand_Property_Assignment, .Function_Declaration, .Constructor, .Index_Signature,
	     .Class_Static_Block_Declaration, .Missing_Declaration, .Variable_Statement, .Interface_Declaration,
	     .Type_Alias_Declaration, .Enum_Declaration, .Module_Declaration, .Import_Equals_Declaration,
	     .Import_Declaration, .Namespace_Export_Declaration, .Export_Declaration, .Export_Assignment:
		return true
	}
	return false
}

// reportObviousDecoratorErrors || reportObviousModifierErrors; the second
// result is false when full checking is needed.
@(private = "file")
report_obvious_modifier_errors :: proc(c: ^Checker, node: ^Node) -> (bool, bool) {
	if can_have_illegal_decorators(node) {
		if d := first_decorator(ast.node_modifiers(node)); d != nil {
			return grammar_error_on_first_token(c, d, diag.Decorators_are_not_valid_here), true
		}
	}
	if ast.node_modifiers(node) == nil { return false, true }
	if m := find_first_illegal_modifier(node); m != nil {
		return grammar_error_on_first_token(c, m, diag.Modifiers_cannot_appear_here), true
	}
	return false, false
}

// getAllAccessorDeclarationsForDeclaration
Accessor_Declarations :: struct {
	first_accessor, second_accessor, get_accessor, set_accessor: ^Node,
}

get_all_accessor_declarations_for_declaration :: proc(c: ^Checker, accessor: ^Node) -> Accessor_Declarations {
	other_kind: ast.Kind = accessor.kind == .Get_Accessor ? .Set_Accessor : .Get_Accessor
	symbol := get_symbol_of_declaration(c, accessor)
	other: ^Node
	if symbol != nil { other = get_declaration_of_kind(symbol, other_kind) }
	r: Accessor_Declarations
	if other != nil && other.pos < accessor.pos {
		r.first_accessor = other
		r.second_accessor = accessor
	} else {
		r.first_accessor = accessor
		r.second_accessor = other
	}
	r.set_accessor = accessor.kind == .Set_Accessor ? accessor : other
	r.get_accessor = accessor.kind == .Get_Accessor ? accessor : other
	return r
}

check_grammar_modifiers :: proc(c: ^Checker, node: ^Node) -> bool {
	if quick, done := report_obvious_modifier_errors(c, node); done {
		return quick
	}
	if node.kind == .Parameter && ast.parameter_is_this_keyword(node) {
		return grammar_error_on_first_token(c, node, diag.Neither_decorators_nor_modifiers_may_be_applied_to_this_parameters)
	}
	legacy_decorators := c.options.experimental_decorators.? or_else false
	block_scope_kind := block_scope_kind_of(node)
	last_static, last_declare, last_async, last_override, first_decorator_node: ^Node
	flags: ast.Modifier_Flags
	saw_export_before_decorators := false
	has_leading_decorators := false
	MODIFIER_ALL :: ast.Modifier_Flags{.Public, .Private, .Protected, .Readonly, .Override, .Export, .Abstract, .Ambient, .Static, .Accessor, .Async, .Default, .Const, .In, .Out}
	for modifier in ast.nodes(ast.node_modifiers(node)) {
		if modifier.kind == .Decorator {
			if !node_can_be_decorated(legacy_decorators, node, node.parent, node.parent != nil ? node.parent.parent : nil) {
				if node.kind == .Method_Declaration && ast.body_of(node) == nil {
					return grammar_error_on_first_token(c, node, diag.A_decorator_can_only_decorate_a_method_implementation_not_an_overload)
				}
				return grammar_error_on_first_token(c, node, diag.Decorators_are_not_valid_here)
			} else if legacy_decorators && (node.kind == .Get_Accessor || node.kind == .Set_Accessor) {
				accessors := get_all_accessor_declarations_for_declaration(c, node)
				if has_decorators(accessors.first_accessor) && node == accessors.second_accessor {
					return grammar_error_on_first_token(c, node, diag.Decorators_cannot_be_applied_to_multiple_get_Slashset_accessors_of_the_same_name)
				}
			}
			if flags - {.Export, .Default, .Decorator} != {} {
				return grammar_error_on_node(c, modifier, diag.Decorators_are_not_valid_here)
			}
			if has_leading_decorators && flags & MODIFIER_ALL != {} {
				sf := ast.get_source_file_of_node(modifier)
				if !has_parse_diagnostics(sf) {
					add_related_info(error(c, modifier, diag.Decorators_may_not_appear_after_export_or_export_default_if_they_also_appear_before_export),
						create_diagnostic_for_node(c, first_decorator_node, diag.Decorator_used_before_export_here))
					return true
				}
				return false
			}
			flags += {.Decorator}
			if flags & MODIFIER_ALL == {} {
				has_leading_decorators = true
			} else if .Export in flags {
				saw_export_before_decorators = true
			}
			if first_decorator_node == nil { first_decorator_node = modifier }
			continue
		}
		if modifier.kind != .Readonly_Keyword {
			if node.kind == .Property_Signature || node.kind == .Method_Signature {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_a_type_member, ast.token_text(modifier.kind))
			}
			if node.kind == .Index_Signature && (modifier.kind != .Static_Keyword || !ast.is_class_like(node.parent)) {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_an_index_signature, ast.token_text(modifier.kind))
			}
		}
		if modifier.kind != .In_Keyword && modifier.kind != .Out_Keyword && modifier.kind != .Const_Keyword {
			if node.kind == .Type_Parameter {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_a_type_parameter, ast.token_text(modifier.kind))
			}
		}
		#partial switch modifier.kind {
		case .Const_Keyword:
			if node.kind != .Enum_Declaration && node.kind != .Type_Parameter {
				return grammar_error_on_node(c, node, diag.A_class_member_cannot_have_the_0_keyword, ast.token_text(.Const_Keyword))
			}
			parent := node.parent
			if parent != nil && parent.kind == .JSDoc_Template_Tag {
				if h := ast.get_effective_jsdoc_host(parent); h != nil { parent = h }
			}
			if node.kind == .Type_Parameter {
				#partial switch parent.kind {
				case .Function_Declaration, .Function_Expression, .Arrow_Function, .Method_Declaration, .Constructor, .Get_Accessor, .Set_Accessor,
				     .Class_Declaration, .Class_Expression, .Function_Type, .Constructor_Type, .Call_Signature, .Construct_Signature, .Method_Signature:
				case:
					return grammar_error_on_node(c, modifier, diag._0_modifier_can_only_appear_on_a_type_parameter_of_a_function_method_or_class, ast.token_text(modifier.kind))
				}
			}
		case .Override_Keyword:
			if .Override in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_already_seen, "override")
			} else if .Ambient in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_1_modifier, "override", "declare")
			} else if .Readonly in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "override", "readonly")
			} else if .Accessor in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "override", "accessor")
			} else if .Async in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "override", "async")
			}
			flags += {.Override}
			last_override = modifier
		case .Public_Keyword, .Protected_Keyword, .Private_Keyword:
			text := visibility_to_string(ast.modifier_to_flag(modifier.kind))
			if flags & ast.MODIFIER_ACCESSIBILITY != {} {
				return grammar_error_on_node(c, modifier, diag.Accessibility_modifier_already_seen)
			} else if .Override in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, text, "override")
			} else if .Static in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, text, "static")
			} else if .Accessor in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, text, "accessor")
			} else if .Readonly in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, text, "readonly")
			} else if .Async in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, text, "async")
			} else if node.parent.kind == .Module_Block || node.parent.kind == .Source_File {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_a_module_or_namespace_element, text)
			} else if .Abstract in flags {
				if modifier.kind == .Private_Keyword {
					return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_1_modifier, text, "abstract")
				}
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, text, "abstract")
			} else if ast.is_private_identifier_class_element_declaration(node) {
				return grammar_error_on_node(c, modifier, diag.An_accessibility_modifier_cannot_be_used_with_a_private_identifier)
			}
			flags += ast.modifier_to_flag(modifier.kind)
		case .Static_Keyword:
			if .Static in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_already_seen, "static")
			} else if .Readonly in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "static", "readonly")
			} else if .Async in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "static", "async")
			} else if .Accessor in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "static", "accessor")
			} else if node.parent.kind == .Module_Block || node.parent.kind == .Source_File {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_a_module_or_namespace_element, "static")
			} else if node.kind == .Parameter {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_a_parameter, "static")
			} else if .Abstract in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_1_modifier, "static", "abstract")
			} else if .Override in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "static", "override")
			}
			flags += {.Static}
			last_static = modifier
		case .Accessor_Keyword:
			if .Accessor in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_already_seen, "accessor")
			} else if .Readonly in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_1_modifier, "accessor", "readonly")
			} else if .Ambient in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_1_modifier, "accessor", "declare")
			} else if node.kind != .Property_Declaration {
				return grammar_error_on_node(c, modifier, diag.accessor_modifier_can_only_appear_on_a_property_declaration)
			}
			flags += {.Accessor}
		case .Readonly_Keyword:
			if .Readonly in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_already_seen, "readonly")
			} else if node.kind != .Property_Declaration && node.kind != .Property_Signature && node.kind != .Index_Signature && node.kind != .Parameter {
				return grammar_error_on_node(c, modifier, diag.readonly_modifier_can_only_appear_on_a_property_declaration_or_index_signature)
			} else if .Accessor in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_1_modifier, "readonly", "accessor")
			}
			flags += {.Readonly}
		case .Export_Keyword:
			if (c.options.verbatim_module_syntax.? or_else false) && .Ambient not_in node.flags &&
			   node.kind != .Type_Alias_Declaration && node.kind != .Interface_Declaration && node.kind != .Module_Declaration &&
			   node.parent.kind == .Source_File && get_emit_module_format_of_file(c, ast.get_source_file_of_node(node)) == .CommonJS {
				return grammar_error_on_node(c, modifier, diag.A_top_level_export_modifier_cannot_be_used_on_value_declarations_in_a_CommonJS_module_when_verbatimModuleSyntax_is_enabled)
			}
			if .Export in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_already_seen, "export")
			} else if .Ambient in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "export", "declare")
			} else if .Abstract in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "export", "abstract")
			} else if .Async in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "export", "async")
			} else if ast.is_class_like(node.parent) {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_class_elements_of_this_kind, "export")
			} else if node.kind == .Parameter {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_a_parameter, "export")
			} else if block_scope_kind == {.Using} {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_a_using_declaration, "export")
			} else if block_scope_kind == ast.AWAIT_USING_FLAGS {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_an_await_using_declaration, "export")
			}
			flags += {.Export}
		case .Default_Keyword:
			container := node.parent.kind == .Source_File ? node.parent : node.parent.parent
			if container.kind == .Module_Declaration && !ast.is_ambient_module(container) {
				return grammar_error_on_node(c, modifier, diag.A_default_export_can_only_be_used_in_an_ECMAScript_style_module)
			} else if block_scope_kind == {.Using} {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_a_using_declaration, "default")
			} else if block_scope_kind == ast.AWAIT_USING_FLAGS {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_an_await_using_declaration, "default")
			} else if .Export not_in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "export", "default")
			} else if saw_export_before_decorators {
				return grammar_error_on_node(c, first_decorator_node, diag.Decorators_are_not_valid_here)
			}
			flags += {.Default}
		case .Declare_Keyword:
			if .Ambient in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_already_seen, "declare")
			} else if .Async in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_in_an_ambient_context, "async")
			} else if .Override in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_in_an_ambient_context, "override")
			} else if ast.is_class_like(node.parent) && node.kind != .Property_Declaration {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_class_elements_of_this_kind, "declare")
			} else if node.kind == .Parameter {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_a_parameter, "declare")
			} else if block_scope_kind == {.Using} {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_a_using_declaration, "declare")
			} else if block_scope_kind == ast.AWAIT_USING_FLAGS {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_an_await_using_declaration, "declare")
			} else if .Ambient in node.parent.flags && node.parent.kind == .Module_Block {
				return grammar_error_on_node(c, modifier, diag.A_declare_modifier_cannot_be_used_in_an_already_ambient_context)
			} else if ast.is_private_identifier_class_element_declaration(node) {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_a_private_identifier, "declare")
			} else if .Accessor in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_1_modifier, "declare", "accessor")
			}
			flags += {.Ambient}
			last_declare = modifier
		case .Abstract_Keyword:
			if .Abstract in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_already_seen, "abstract")
			}
			if node.kind != .Class_Declaration && node.kind != .Constructor_Type {
				if node.kind != .Method_Declaration && node.kind != .Property_Declaration && node.kind != .Get_Accessor && node.kind != .Set_Accessor {
					return grammar_error_on_node(c, modifier, diag.abstract_modifier_can_only_appear_on_a_class_method_or_property_declaration)
				}
				if !(node.parent.kind == .Class_Declaration && ast.has_syntactic_modifier(node.parent, .Abstract)) {
					message := node.kind == .Property_Declaration ? diag.Abstract_properties_can_only_appear_within_an_abstract_class : diag.Abstract_methods_can_only_appear_within_an_abstract_class
					return grammar_error_on_node(c, modifier, message)
				}
				if .Static in flags {
					return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_1_modifier, "static", "abstract")
				}
				if .Private in flags {
					return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_1_modifier, "private", "abstract")
				}
				if .Async in flags && last_async != nil {
					return grammar_error_on_node(c, last_async, diag._0_modifier_cannot_be_used_with_1_modifier, "async", "abstract")
				}
				if .Override in flags {
					return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "abstract", "override")
				}
				if .Accessor in flags {
					return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "abstract", "accessor")
				}
			}
			if name := ast.node_name(node); name != nil && name.kind == .Private_Identifier {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_a_private_identifier, "abstract")
			}
			flags += {.Abstract}
		case .Async_Keyword:
			if .Async in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_already_seen, "async")
			} else if .Ambient in flags || .Ambient in node.parent.flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_in_an_ambient_context, "async")
			} else if node.kind == .Parameter {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_appear_on_a_parameter, "async")
			}
			if .Abstract in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_cannot_be_used_with_1_modifier, "async", "abstract")
			}
			flags += {.Async}
			last_async = modifier
		case .In_Keyword, .Out_Keyword:
			in_out_flag: ast.Modifier_Flag = modifier.kind == .In_Keyword ? .In : .Out
			in_out_text := modifier.kind == .In_Keyword ? "in" : "out"
			parent := node.parent
			if parent != nil && parent.kind == .JSDoc_Template_Tag {
				if h := ast.get_effective_jsdoc_host(parent); h != nil {
					parent = h
				} else if root := ast.get_jsdoc_root(parent); root != nil {
					for t in ast.jsdoc_tags_of(root) { if t.kind == .JSDoc_Typedef_Tag { parent = t; break } }
				}
			}
			if node.kind != .Type_Parameter || parent != nil && !(parent.kind == .Interface_Declaration || ast.is_class_like(parent) || parent.kind == .Type_Alias_Declaration || parent.kind == .JSDoc_Typedef_Tag) {
				return grammar_error_on_node(c, modifier, diag._0_modifier_can_only_appear_on_a_type_parameter_of_a_class_interface_or_type_alias, in_out_text)
			}
			if in_out_flag in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_already_seen, in_out_text)
			}
			if in_out_flag == .In && .Out in flags {
				return grammar_error_on_node(c, modifier, diag._0_modifier_must_precede_1_modifier, "in", "out")
			}
			flags += {in_out_flag}
		}
	}
	if node.kind == .Constructor {
		if .Static in flags {
			return grammar_error_on_node(c, last_static, diag._0_modifier_cannot_appear_on_a_constructor_declaration, "static")
		}
		if .Override in flags {
			return grammar_error_on_node(c, last_override, diag._0_modifier_cannot_appear_on_a_constructor_declaration, "override")
		}
		if .Async in flags {
			return grammar_error_on_node(c, last_async, diag._0_modifier_cannot_appear_on_a_constructor_declaration, "async")
		}
		return false
	} else if (node.kind == .Import_Declaration || node.kind == .Import_Equals_Declaration) && .Ambient in flags {
		return grammar_error_on_node(c, last_declare, diag.A_0_modifier_cannot_be_used_with_an_import_declaration, "declare")
	} else if node.kind == .Parameter && flags & ast.MODIFIER_PARAMETER_PROPERTY != {} && ast.is_binding_pattern(node.data.(ast.Variable_Like).name) {
		return grammar_error_on_node(c, node, diag.A_parameter_property_may_not_be_declared_using_a_binding_pattern)
	} else if node.kind == .Parameter && flags & ast.MODIFIER_PARAMETER_PROPERTY != {} && node.data.(ast.Variable_Like).dot_dot_dot_token != nil {
		return grammar_error_on_node(c, node, diag.A_parameter_property_cannot_be_declared_using_a_rest_parameter)
	}
	if .Async in flags {
		return check_grammar_async_modifier(c, node, last_async)
	}
	return false
}

check_grammar_async_modifier :: proc(c: ^Checker, node: ^Node, async_modifier: ^Node) -> bool {
	#partial switch node.kind {
	case .Method_Declaration, .Function_Declaration, .Function_Expression, .Arrow_Function:
		return false
	}
	return grammar_error_on_node(c, async_modifier, diag._0_modifier_cannot_be_used_here, "async")
}

check_grammar_for_disallowed_trailing_comma :: proc(c: ^Checker, list: ^ast.Node_List, message: Message = diag.Trailing_comma_not_allowed) -> bool {
	if list != nil && list.has_trailing_comma && len(list.nodes) > 0 {
		return grammar_error_at_pos(c, list.nodes[0], list.end - 1, 1, message)
	}
	return false
}

check_grammar_type_parameter_list :: proc(c: ^Checker, type_parameters: ^ast.Node_List, node: ^Node) -> bool {
	if type_parameters != nil && len(type_parameters.nodes) == 0 {
		sf := ast.get_source_file_of_node(node)
		start := type_parameters.pos - 1
		end := scanner.skip_trivia(sf.text, type_parameters.end) + 1
		return grammar_error_at_pos(c, node, start, end - start, diag.Type_parameter_list_cannot_be_empty)
	}
	return false
}

check_grammar_parameter_list :: proc(c: ^Checker, parameters: ^ast.Node_List) -> bool {
	seen_optional_parameter := false
	params := ast.nodes(parameters)
	for parameter, i in params {
		p := parameter.data.(ast.Variable_Like)
		if p.dot_dot_dot_token != nil {
			if i != len(params) - 1 {
				return grammar_error_on_node(c, p.dot_dot_dot_token, diag.A_rest_parameter_must_be_last_in_a_parameter_list)
			}
			if .Ambient not_in parameter.flags {
				check_grammar_for_disallowed_trailing_comma(c, parameters, diag.A_rest_parameter_or_binding_pattern_may_not_have_a_trailing_comma)
			}
			if p.question_token != nil {
				return grammar_error_on_node(c, p.question_token, diag.A_rest_parameter_cannot_be_optional)
			}
			if p.initializer != nil {
				return grammar_error_on_node(c, p.name, diag.A_rest_parameter_cannot_have_an_initializer)
			}
		} else if has_effective_question_token(parameter) {
			seen_optional_parameter = true
			if p.question_token != nil && p.initializer != nil {
				return grammar_error_on_node(c, p.name, diag.Parameter_cannot_have_question_mark_and_initializer)
			}
		} else if seen_optional_parameter && p.initializer == nil {
			return grammar_error_on_node(c, p.name, diag.A_required_parameter_cannot_follow_an_optional_parameter)
		}
	}
	return false
}

// findUseStrictPrologue
find_use_strict_prologue :: proc(statements: []^Node) -> ^Node {
	for statement in statements {
		if statement.kind != .Expression_Statement { break }
		expr := ast.expression_of(statement)
		if expr == nil || expr.kind != .String_Literal { break }
		t := text_of_node(expr)
		if len(t) >= 2 && t[1:len(t) - 1] == "use strict" {
			return statement
		}
	}
	return nil
}

check_grammar_for_use_strict_simple_parameter_list :: proc(c: ^Checker, node: ^Node) -> bool {
	if c.language_version >= .ES2016 {
		body := ast.body_of(node)
		if body == nil || body.kind != .Block { return false }
		use_strict_directive := find_use_strict_prologue(ast.nodes(body.data.(ast.List_Node).list))
		if use_strict_directive == nil { return false }
		non_simple := make([dynamic]^Node, context.temp_allocator)
		for p in ast.nodes(ast.parameters_of(node)) {
			v := p.data.(ast.Variable_Like)
			if v.initializer != nil || ast.is_binding_pattern(v.name) || v.dot_dot_dot_token != nil {
				append(&non_simple, p)
			}
		}
		if len(non_simple) > 0 {
			for parameter in non_simple {
				add_related_info(error(c, parameter, diag.This_parameter_is_not_allowed_with_use_strict_directive),
					create_diagnostic_for_node(c, use_strict_directive, diag.use_strict_directive_used_here))
			}
			d := error(c, use_strict_directive, diag.use_strict_directive_cannot_be_used_with_non_simple_parameter_list)
			for parameter, index in non_simple {
				add_related_info(d, create_diagnostic_for_node(c, parameter, index == 0 ? diag.Non_simple_parameter_declared_here : diag.and_here))
			}
			return true
		}
	}
	return false
}

check_grammar_function_like_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	return check_grammar_modifiers(c, node) ||
		check_grammar_type_parameter_list(c, type_parameter_list_of(node), node) ||
		check_grammar_parameter_list(c, ast.parameters_of(node)) ||
		check_grammar_arrow_function(c, node) ||
		(is_function_like_declaration(node) && check_grammar_for_use_strict_simple_parameter_list(c, node))
}

check_grammar_class_like_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	return check_grammar_class_declaration_heritage_clauses(c, node) ||
		check_grammar_type_parameter_list(c, type_parameter_list_of(node), node)
}

check_grammar_arrow_function :: proc(c: ^Checker, node: ^Node) -> bool {
	if node.kind != .Arrow_Function { return false }
	f := node.data.(ast.Function_Like)
	sf := ast.get_source_file_of_node(node)
	if tps := f.type_parameters; tps != nil && len(tps.nodes) > 0 {
		if !(len(tps.nodes) > 1 || tps.has_trailing_comma || tps.nodes[0].data.(ast.Type_Parameter).constraint != nil) {
			if strings.has_suffix(sf.file_name, ".mts") || strings.has_suffix(sf.file_name, ".cts") {
				grammar_error_on_node(c, tps.nodes[0], diag.This_syntax_is_reserved_in_files_with_the_mts_or_cts_extension_Add_a_trailing_comma_or_explicit_constraint)
			}
		}
	}
	arrow := f.equals_greater_than_token
	if arrow == nil { return false }
	for i in arrow.pos ..< min(arrow.end, len(sf.text)) {
		if scanner.is_line_break(rune(sf.text[i])) {
			return grammar_error_on_node(c, arrow, diag.Line_terminator_not_permitted_before_arrow)
		}
	}
	return false
}

check_grammar_index_signature_parameters :: proc(c: ^Checker, node: ^Node) -> bool {
	params := ast.parameters_of(node)
	list := ast.nodes(params)
	parameter: ^Node = len(list) > 0 ? list[0] : nil
	if len(list) != 1 {
		if parameter != nil {
			return grammar_error_on_node(c, parameter.data.(ast.Variable_Like).name, diag.An_index_signature_must_have_exactly_one_parameter)
		}
		return grammar_error_on_node(c, node, diag.An_index_signature_must_have_exactly_one_parameter)
	}
	check_grammar_for_disallowed_trailing_comma(c, params, diag.An_index_signature_cannot_have_a_trailing_comma)
	p := parameter.data.(ast.Variable_Like)
	if p.dot_dot_dot_token != nil {
		return grammar_error_on_node(c, p.dot_dot_dot_token, diag.An_index_signature_cannot_have_a_rest_parameter)
	}
	if ast.get_effective_modifier_flags(parameter) != {} {
		return grammar_error_on_node(c, p.name, diag.An_index_signature_parameter_cannot_have_an_accessibility_modifier)
	}
	if p.question_token != nil {
		return grammar_error_on_node(c, p.question_token, diag.An_index_signature_parameter_cannot_have_a_question_mark)
	}
	if p.initializer != nil {
		return grammar_error_on_node(c, p.name, diag.An_index_signature_parameter_cannot_have_an_initializer)
	}
	if p.type == nil {
		return grammar_error_on_node(c, p.name, diag.An_index_signature_parameter_must_have_a_type_annotation)
	}
	type := get_type_from_type_node(c, p.type)
	if some_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return t.flags & TF_String_Or_Number_Literal_Or_Unique != 0 }) || is_generic_type(c, type) {
		return grammar_error_on_node(c, p.name, diag.An_index_signature_parameter_type_cannot_be_a_literal_type_or_generic_type_Consider_using_a_mapped_object_type_instead)
	}
	if !every_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_valid_index_key_type(c, t) }) {
		return grammar_error_on_node(c, p.name, diag.An_index_signature_parameter_type_must_be_string_number_symbol_or_a_template_literal_type)
	}
	if node.data.(ast.Function_Like).type == nil {
		return grammar_error_on_node(c, node, diag.An_index_signature_must_have_a_type_annotation)
	}
	return false
}

check_grammar_index_signature :: proc(c: ^Checker, node: ^Node) -> bool {
	return check_grammar_modifiers(c, node) || check_grammar_index_signature_parameters(c, node)
}

check_grammar_for_at_least_one_type_argument :: proc(c: ^Checker, node: ^Node, type_arguments: ^ast.Node_List) -> bool {
	if type_arguments != nil && len(type_arguments.nodes) == 0 {
		sf := ast.get_source_file_of_node(node)
		start := type_arguments.pos - 1
		end := scanner.skip_trivia(sf.text, type_arguments.end) + 1
		return grammar_error_at_pos(c, node, start, end - start, diag.Type_argument_list_cannot_be_empty)
	}
	return false
}

check_grammar_type_arguments :: proc(c: ^Checker, node: ^Node, type_arguments: ^ast.Node_List) -> bool {
	return check_grammar_for_disallowed_trailing_comma(c, type_arguments) ||
		check_grammar_for_at_least_one_type_argument(c, node, type_arguments)
}

check_grammar_heritage_clause :: proc(c: ^Checker, node: ^Node) -> bool {
	l := node.data.(ast.List_Node)
	types := l.list
	if check_grammar_for_disallowed_trailing_comma(c, types) { return true }
	if types != nil && len(types.nodes) == 0 {
		return grammar_error_at_pos(c, node, types.pos, 0, diag._0_list_cannot_be_empty, ast.token_text(l.op))
	}
	for t in ast.nodes(types) {
		if check_grammar_expression_with_type_arguments(c, t) { return true }
	}
	return false
}

check_grammar_expression_with_type_arguments :: proc(c: ^Checker, node: ^Node) -> bool {
	r := node.data.(ast.Type_Reference)
	if node.kind == .Expression_With_Type_Arguments && r.name != nil && r.name.kind == .Import_Keyword && r.type_arguments != nil {
		return grammar_error_on_node(c, node, diag.This_use_of_import_is_invalid_import_calls_can_be_written_but_they_must_have_parentheses_and_cannot_have_type_arguments)
	}
	return check_grammar_type_arguments(c, node, r.type_arguments)
}

check_grammar_class_declaration_heritage_clauses :: proc(c: ^Checker, node: ^Node) -> bool {
	seen_extends_clause := false
	seen_implements_clause := false
	clauses := node.data.(ast.Class_Like).heritage_clauses
	if !check_grammar_modifiers(c, node) && clauses != nil {
		for heritage_clause in clauses.nodes {
			l := heritage_clause.data.(ast.List_Node)
			if l.op == .Extends_Keyword {
				if seen_extends_clause {
					return grammar_error_on_first_token(c, heritage_clause, diag.extends_clause_already_seen)
				}
				if seen_implements_clause {
					return grammar_error_on_first_token(c, heritage_clause, diag.extends_clause_must_precede_implements_clause)
				}
				if l.list != nil && len(l.list.nodes) > 1 {
					return grammar_error_on_first_token(c, l.list.nodes[1], diag.Classes_can_only_extend_a_single_class)
				}
				seen_extends_clause = true
			} else {
				if seen_implements_clause {
					return grammar_error_on_first_token(c, heritage_clause, diag.implements_clause_already_seen)
				}
				seen_implements_clause = true
			}
			check_grammar_heritage_clause(c, heritage_clause)
		}
	}
	return false
}

check_grammar_interface_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	seen_extends_clause := false
	clauses := node.data.(ast.Class_Like).heritage_clauses
	for heritage_clause in ast.nodes(clauses) {
		l := heritage_clause.data.(ast.List_Node)
		if l.op == .Extends_Keyword {
			if seen_extends_clause {
				return grammar_error_on_first_token(c, heritage_clause, diag.extends_clause_already_seen)
			}
			seen_extends_clause = true
		} else {
			return grammar_error_on_first_token(c, heritage_clause, diag.Interface_declaration_cannot_have_implements_clause)
		}
		check_grammar_heritage_clause(c, heritage_clause)
	}
	return false
}

check_grammar_computed_property_name :: proc(c: ^Checker, node: ^Node) -> bool {
	if node.kind != .Computed_Property_Name { return false }
	expr := ast.expression_of(node)
	if expr.kind == .Binary_Expression && expr.data.(ast.Binary).operator_token.kind == .Comma_Token {
		return grammar_error_on_node(c, expr, diag.A_comma_expression_is_not_allowed_in_a_computed_property_name)
	}
	return false
}

check_grammar_for_generator :: proc(c: ^Checker, node: ^Node) -> bool {
	f := node.data.(ast.Function_Like)
	if f.asterisk_token != nil {
		if .Ambient in node.flags {
			return grammar_error_on_node(c, f.asterisk_token, diag.Generators_are_not_allowed_in_an_ambient_context)
		}
		if f.body == nil {
			return grammar_error_on_node(c, f.asterisk_token, diag.An_overload_signature_cannot_be_declared_as_a_generator)
		}
	}
	return false
}

check_grammar_for_invalid_question_mark :: proc(c: ^Checker, question_token: ^Node, message: Message) -> bool {
	return question_token != nil && grammar_error_on_node(c, question_token, message)
}

check_grammar_for_invalid_exclamation_token :: proc(c: ^Checker, exclamation_token: ^Node, message: Message) -> bool {
	return exclamation_token != nil && grammar_error_on_node(c, exclamation_token, message)
}

@(private = "file")
_unused_core :: core.Script_Target.ES5

// host.getEmitModuleFormatOfFile
get_emit_module_format_of_file :: proc(c: ^Checker, sf: ^ast.Source_File) -> core.Module_Kind {
	#partial switch implied_node_format(c, sf) {
	case .ES_Next:   return .ESNext
	case .Common_JS: return .CommonJS
	}
	return c.module_kind
}

// ---------------------------------------------------------------------------
// Object literals, for-in/of, accessors, type operators, methods

Declaration_Meaning :: enum u8 {
	None               = 0,
	Get_Accessor       = 1,
	Set_Accessor       = 2,
	Property_Assignment = 4,
	Method             = 8,
	Private_Static     = 16,
	Get_Or_Set_Accessor = 3,
	Property_Assignment_Or_Method = 12,
}

get_effective_property_name_for_property_name_node :: proc(c: ^Checker, node: ^Node) -> (string, bool) {
	if name, ok := get_property_name_for_property_name_node(node); ok { return name, true }
	if node.kind == .Computed_Property_Name {
		return try_get_name_from_type(get_type_of_expression(c, ast.expression_of(node)))
	}
	return "", false
}

check_grammar_object_literal_expression :: proc(c: ^Checker, node: ^Node, in_destructuring: bool) -> bool {
	seen := make(map[string]u8, 8, context.temp_allocator)
	for prop in ast.nodes(node.data.(ast.List_Node).list) {
		if prop.kind == .Spread_Assignment {
			if in_destructuring {
				expression := ast.skip_parentheses(ast.expression_of(prop))
				if expression.kind == .Array_Literal_Expression || expression.kind == .Object_Literal_Expression {
					return grammar_error_on_node(c, ast.expression_of(prop), diag.A_rest_element_cannot_contain_a_binding_pattern)
				}
			}
			continue
		}
		name := ast.node_name(prop)
		if name.kind == .Computed_Property_Name {
			check_grammar_computed_property_name(c, name)
		}
		if prop.kind == .Shorthand_Property_Assignment && !in_destructuring {
			v := prop.data.(ast.Variable_Like)
			if v.initializer != nil && v.equals_token != nil {
				grammar_error_on_node(c, v.equals_token, diag.Did_you_mean_to_use_a_Colon_An_can_only_follow_a_property_name_when_the_containing_object_literal_is_part_of_a_destructuring_pattern)
			}
		}
		if name.kind == .Private_Identifier {
			grammar_error_on_node(c, name, diag.Private_identifiers_are_not_allowed_outside_class_bodies)
		}
		for mod in ast.nodes(ast.node_modifiers(prop)) {
			if mod.kind != .Decorator && (mod.kind != .Async_Keyword || prop.kind != .Method_Declaration) {
				grammar_error_on_node(c, mod, diag._0_modifier_cannot_be_used_here, text_of_node(mod))
			}
		}
		current_kind: u8
		#partial switch prop.kind {
		case .Shorthand_Property_Assignment, .Property_Assignment:
			v := prop.data.(ast.Variable_Like)
			check_grammar_for_invalid_exclamation_token(c, v.exclamation_token, diag.A_definite_assignment_assertion_is_not_permitted_in_this_context)
			check_grammar_for_invalid_question_mark(c, v.question_token, diag.An_object_member_cannot_be_declared_optional)
			if name.kind == .Numeric_Literal {
				check_grammar_numeric_literal(c, name)
			}
			if name.kind == .Big_Int_Literal {
				add_error_or_suggestion(c, true, create_diagnostic_for_node(c, name, diag.A_bigint_literal_cannot_be_used_as_a_property_name))
			}
			current_kind = u8(Declaration_Meaning.Property_Assignment)
		case .Method_Declaration:
			current_kind = u8(Declaration_Meaning.Method)
		case .Get_Accessor:
			current_kind = u8(Declaration_Meaning.Get_Accessor)
		case .Set_Accessor:
			current_kind = u8(Declaration_Meaning.Set_Accessor)
		case:
			continue
		}
		if !in_destructuring {
			effective_name, ok := get_effective_property_name_for_property_name_node(c, name)
			if !ok { continue }
			existing_kind, found := seen[effective_name]
			if !found || existing_kind == 0 {
				seen[effective_name] = current_kind
			} else {
				METHOD :: u8(Declaration_Meaning.Method)
				PROP :: u8(Declaration_Meaning.Property_Assignment)
				GETSET :: u8(Declaration_Meaning.Get_Or_Set_Accessor)
				if current_kind & METHOD != 0 && existing_kind & METHOD != 0 {
					grammar_error_on_node(c, name, diag.Duplicate_identifier_0, text_of_node(name))
				} else if current_kind & PROP != 0 && existing_kind & PROP != 0 {
					grammar_error_on_node(c, name, diag.An_object_literal_cannot_have_multiple_properties_with_the_same_name, text_of_node(name))
				} else if current_kind & GETSET != 0 && existing_kind & GETSET != 0 {
					if existing_kind != GETSET && current_kind != existing_kind {
						seen[effective_name] = current_kind | existing_kind
					} else {
						return grammar_error_on_node(c, name, diag.An_object_literal_cannot_have_multiple_get_Slashset_accessors_with_the_same_name)
					}
				} else {
					return grammar_error_on_node(c, name, diag.An_object_literal_cannot_have_property_and_accessor_with_the_same_name)
				}
			}
		}
	}
	return false
}

is_iteration_statement :: proc(node: ^Node, look_in_labeled_statements: bool) -> bool {
	#partial switch node.kind {
	case .For_Statement, .For_In_Statement, .For_Of_Statement, .Do_Statement, .While_Statement:
		return true
	case .Labeled_Statement:
		return look_in_labeled_statements && is_iteration_statement(node.data.(ast.Pair).second, look_in_labeled_statements)
	}
	return false
}

check_grammar_for_in_or_for_of_statement :: proc(c: ^Checker, node: ^Node) -> bool {
	if check_grammar_statement_in_ambient_context(c, node) { return true }
	f := node.data.(ast.For_Like)
	if node.kind == .For_Of_Statement && f.await_modifier != nil {
		if .Await_Context not_in node.flags {
			sf := ast.get_source_file_of_node(node)
			if ast.is_in_top_level_context(node) {
				if !has_parse_diagnostics(sf) {
					if !is_effective_external_module(c, sf) {
						diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node(c, f.await_modifier, diag.for_await_loops_are_only_allowed_at_the_top_level_of_a_file_when_that_file_is_a_module_but_this_file_has_no_imports_or_exports_Consider_adding_an_empty_export_to_make_this_file_a_module))
					}
					report_top_level := false
					#partial switch c.module_kind {
					case .Node16, .Node18, .Node20, .NodeNext:
						if implied_node_format(c, sf) == .Common_JS {
							diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node(c, f.await_modifier, diag.The_current_file_is_a_CommonJS_module_and_cannot_use_await_at_the_top_level))
						} else if c.language_version < .ES2017 {
							report_top_level = true
						}
					case .ES2022, .ESNext, .Preserve, .System:
						if c.language_version < .ES2017 { report_top_level = true }
					case:
						report_top_level = true
					}
					if report_top_level {
						diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node(c, f.await_modifier, diag.Top_level_for_await_loops_are_only_allowed_when_the_module_option_is_set_to_es2022_esnext_system_node16_node18_node20_nodenext_or_preserve_and_the_target_option_is_set_to_es2017_or_higher))
					}
				}
			} else {
				if !has_parse_diagnostics(sf) {
					d := create_diagnostic_for_node(c, f.await_modifier, diag.for_await_loops_are_only_allowed_within_async_functions_and_at_the_top_levels_of_modules)
					func := get_containing_function(node)
					if func != nil && func.kind != .Constructor {
						add_related_info(d, create_diagnostic_for_node(c, func, diag.Did_you_mean_to_mark_this_function_as_async))
					}
					diagnostic_collection_add(&c.diagnostics, d)
					return true
				}
			}
		}
	}
	if node.kind == .For_Of_Statement && .Await_Context not_in node.flags && f.initializer != nil && f.initializer.kind == .Identifier && ast.identifier_text(f.initializer) == "async" {
		grammar_error_on_node(c, f.initializer, diag.The_left_hand_side_of_a_for_of_statement_may_not_be_async)
		return false
	}
	if f.initializer != nil && f.initializer.kind == .Variable_Declaration_List {
		variable_list := f.initializer
		if !check_grammar_variable_declaration_list(c, variable_list) {
			declarations := ast.nodes(variable_list.data.(ast.List_Node).list)
			if len(declarations) == 0 { return false }
			is_for_in := node.kind == .For_In_Statement
			if len(declarations) > 1 {
				return grammar_error_on_first_token(c, declarations[1], is_for_in ? diag.Only_a_single_variable_declaration_is_allowed_in_a_for_in_statement : diag.Only_a_single_variable_declaration_is_allowed_in_a_for_of_statement)
			}
			first_declaration := declarations[0].data.(ast.Variable_Like)
			if first_declaration.initializer != nil {
				return grammar_error_on_node(c, first_declaration.name, is_for_in ? diag.The_variable_declaration_of_a_for_in_statement_cannot_have_an_initializer : diag.The_variable_declaration_of_a_for_of_statement_cannot_have_an_initializer)
			}
			if first_declaration.type != nil {
				return grammar_error_on_node(c, declarations[0], is_for_in ? diag.The_left_hand_side_of_a_for_in_statement_cannot_use_a_type_annotation : diag.The_left_hand_side_of_a_for_of_statement_cannot_use_a_type_annotation)
			}
		}
	}
	return false
}

does_accessor_have_correct_parameter_count :: proc(accessor: ^Node) -> bool {
	n := len(ast.nodes(ast.parameters_of(accessor)))
	return get_accessor_this_parameter(accessor) != nil || n == (accessor.kind == .Get_Accessor ? 0 : 1)
}

check_grammar_accessor :: proc(c: ^Checker, accessor: ^Node) -> bool {
	f := accessor.data.(ast.Function_Like)
	parent_kind := accessor.parent.kind
	if .Ambient not_in accessor.flags && parent_kind != .Type_Literal && parent_kind != .Interface_Declaration {
		if c.language_version < .ES2015 && f.name != nil && f.name.kind == .Private_Identifier {
			return grammar_error_on_node(c, f.name, diag.Private_identifiers_are_only_available_when_targeting_ECMAScript_2015_and_higher)
		}
		if f.body == nil && !ast.has_syntactic_modifier(accessor, .Abstract) {
			return grammar_error_at_pos(c, accessor, accessor.end - 1, 1, diag._0_expected, "{")
		}
	}
	if f.body != nil {
		if ast.has_syntactic_modifier(accessor, .Abstract) {
			return grammar_error_on_node(c, accessor, diag.An_abstract_accessor_cannot_have_an_implementation)
		}
		if parent_kind == .Type_Literal || parent_kind == .Interface_Declaration {
			return grammar_error_on_node(c, f.body, diag.An_implementation_cannot_be_declared_in_ambient_contexts)
		}
	}
	if f.type_parameters != nil {
		return grammar_error_on_node(c, f.name, diag.An_accessor_cannot_have_type_parameters)
	}
	if !does_accessor_have_correct_parameter_count(accessor) {
		return grammar_error_on_node(c, f.name, accessor.kind == .Get_Accessor ? diag.A_get_accessor_cannot_have_parameters : diag.A_set_accessor_must_have_exactly_one_parameter)
	}
	if accessor.kind == .Set_Accessor {
		if f.type != nil {
			return grammar_error_on_node(c, f.name, diag.A_set_accessor_cannot_have_a_return_type_annotation)
		}
		parameter := get_set_accessor_value_parameter(accessor)
		if parameter != nil {
			p := parameter.data.(ast.Variable_Like)
			if p.dot_dot_dot_token != nil {
				return grammar_error_on_node(c, p.dot_dot_dot_token, diag.A_set_accessor_cannot_have_rest_parameter)
			}
			if p.question_token != nil {
				return grammar_error_on_node(c, p.question_token, diag.A_set_accessor_cannot_have_an_optional_parameter)
			}
			if p.initializer != nil {
				return grammar_error_on_node(c, f.name, diag.A_set_accessor_parameter_cannot_have_an_initializer)
			}
		}
	}
	return false
}

check_grammar_type_operator_node :: proc(c: ^Checker, node: ^Node) -> bool {
	s := node.data.(ast.Single)
	if s.op == .Unique_Keyword {
		if s.child.kind != .Symbol_Keyword {
			return grammar_error_on_node(c, s.child, diag._0_expected, ast.token_text(.Symbol_Keyword))
		}
		parent := walk_up_parenthesized_types(node.parent)
		if ast.is_in_js_file(parent) && parent.kind == .JSDoc_Type_Expression {
			if host := ast.get_jsdoc_host(parent); host != nil {
				v := ast.get_single_variable_of_variable_statement(host)
				parent = v != nil ? v : host
			}
		}
		#partial switch parent.kind {
		case .Variable_Declaration:
			v := parent.data.(ast.Variable_Like)
			if v.name.kind != .Identifier {
				return grammar_error_on_node(c, node, diag.unique_symbol_types_may_not_be_used_on_a_variable_declaration_with_a_binding_name)
			}
			if !is_variable_declaration_in_variable_statement(parent) {
				return grammar_error_on_node(c, node, diag.unique_symbol_types_are_only_allowed_on_variables_in_a_variable_statement)
			}
			if .Const not_in parent.parent.flags {
				return grammar_error_on_node(c, v.name, diag.A_variable_whose_type_is_a_unique_symbol_type_must_be_const)
			}
		case .Property_Declaration:
			if !ast.is_static(parent) || .Readonly not_in get_effective_modifier_flags(parent) {
				return grammar_error_on_node(c, ast.node_name(parent), diag.A_property_of_a_class_whose_type_is_a_unique_symbol_type_must_be_both_static_and_readonly)
			}
		case .Property_Signature:
			if !ast.has_syntactic_modifier(parent, .Readonly) {
				return grammar_error_on_node(c, ast.node_name(parent), diag.A_property_of_an_interface_or_type_literal_whose_type_is_a_unique_symbol_type_must_be_readonly)
			}
		case:
			return grammar_error_on_node(c, node, diag.unique_symbol_types_are_not_allowed_here)
		}
	} else if s.op == .Readonly_Keyword {
		if s.child.kind != .Array_Type && s.child.kind != .Tuple_Type {
			return grammar_error_on_first_token(c, node, diag.readonly_type_modifier_is_only_permitted_on_array_and_tuple_literal_types, ast.token_text(.Symbol_Keyword))
		}
	}
	return false
}

check_grammar_for_invalid_dynamic_name :: proc(c: ^Checker, node: ^Node, message: Message) -> bool {
	if node == nil { return false }
	if is_non_bindable_dynamic_name(c, node) {
		expr := node.kind == .Element_Access_Expression ? ast.skip_parentheses(node.data.(ast.Access).name) : ast.expression_of(node)
		if !ast.is_entity_name_expression(expr) {
			return grammar_error_on_node(c, node, message)
		}
	}
	return false
}

check_grammar_method :: proc(c: ^Checker, node: ^Node) -> bool {
	if check_grammar_function_like_declaration(c, node) { return true }
	f := node.data.(ast.Function_Like)
	if node.kind == .Method_Declaration {
		if node.parent.kind == .Object_Literal_Expression {
			mods := ast.nodes(f.modifiers)
			if f.modifiers != nil && !(len(mods) == 1 && mods[0].kind == .Async_Keyword) {
				return grammar_error_on_first_token(c, node, diag.Modifiers_cannot_appear_here)
			} else if check_grammar_for_invalid_question_mark(c, f.question_token, diag.An_object_member_cannot_be_declared_optional) {
				return true
			} else if check_grammar_for_invalid_exclamation_token(c, f.exclamation_token, diag.A_definite_assignment_assertion_is_not_permitted_in_this_context) {
				return true
			} else if f.body == nil {
				return grammar_error_at_pos(c, node, node.end - 1, 1, diag._0_expected, "{")
			}
		}
		if check_grammar_for_generator(c, node) { return true }
	}
	if ast.is_class_like(node.parent) {
		if c.language_version < .ES2015 && f.name != nil && f.name.kind == .Private_Identifier {
			return grammar_error_on_node(c, f.name, diag.Private_identifiers_are_only_available_when_targeting_ECMAScript_2015_and_higher)
		}
		if .Ambient in node.flags {
			return check_grammar_for_invalid_dynamic_name(c, f.name, diag.A_computed_property_name_in_an_ambient_context_must_refer_to_an_expression_whose_type_is_a_literal_type_or_a_unique_symbol_type)
		} else if node.kind == .Method_Declaration && f.body == nil {
			return check_grammar_for_invalid_dynamic_name(c, f.name, diag.A_computed_property_name_in_a_method_overload_must_refer_to_an_expression_whose_type_is_a_literal_type_or_a_unique_symbol_type)
		}
	} else if node.parent.kind == .Interface_Declaration {
		return check_grammar_for_invalid_dynamic_name(c, f.name, diag.A_computed_property_name_in_an_interface_must_refer_to_an_expression_whose_type_is_a_literal_type_or_a_unique_symbol_type)
	} else if node.parent.kind == .Type_Literal {
		return check_grammar_for_invalid_dynamic_name(c, f.name, diag.A_computed_property_name_in_a_type_literal_must_refer_to_an_expression_whose_type_is_a_literal_type_or_a_unique_symbol_type)
	}
	return false
}

check_grammar_break_or_continue_statement :: proc(c: ^Checker, node: ^Node) -> bool {
	label := node.data.(ast.Single).child
	for current := node; current != nil; current = current.parent {
		if ast.is_function_like_or_class_static_block_declaration(current) {
			return grammar_error_on_node(c, node, diag.Jump_target_cannot_cross_function_boundary)
		}
		#partial switch current.kind {
		case .Labeled_Statement:
			p := current.data.(ast.Pair)
			if label != nil && ast.identifier_text(p.first) == ast.identifier_text(label) {
				if node.kind == .Continue_Statement && !is_iteration_statement(p.second, true) {
					return grammar_error_on_node(c, node, diag.A_continue_statement_can_only_jump_to_a_label_of_an_enclosing_iteration_statement)
				}
				return false
			}
		case .Switch_Statement:
			if node.kind == .Break_Statement && label == nil { return false }
		case:
			if is_iteration_statement(current, false) && label == nil { return false }
		}
	}
	if label != nil {
		return grammar_error_on_node(c, node, node.kind == .Break_Statement ? diag.A_break_statement_can_only_jump_to_a_label_of_an_enclosing_statement : diag.A_continue_statement_can_only_jump_to_a_label_of_an_enclosing_iteration_statement)
	}
	return grammar_error_on_node(c, node, node.kind == .Break_Statement ? diag.A_break_statement_can_only_be_used_within_an_enclosing_iteration_or_switch_statement : diag.A_continue_statement_can_only_be_used_within_an_enclosing_iteration_statement)
}

check_grammar_binding_element :: proc(c: ^Checker, node: ^Node) -> bool {
	v := node.data.(ast.Variable_Like)
	if v.dot_dot_dot_token != nil {
		elements := node.parent.data.(ast.List_Node).list
		list := ast.nodes(elements)
		if len(list) == 0 || node != list[len(list) - 1] {
			return grammar_error_on_node(c, node, diag.A_rest_element_must_be_last_in_a_destructuring_pattern)
		}
		check_grammar_for_disallowed_trailing_comma(c, elements, diag.A_rest_parameter_or_binding_pattern_may_not_have_a_trailing_comma)
		if v.property_name != nil {
			return grammar_error_on_node(c, v.name, diag.A_rest_element_cannot_have_a_property_name)
		}
	}
	if v.dot_dot_dot_token != nil && v.initializer != nil {
		return grammar_error_at_pos(c, node, v.initializer.pos - 1, 1, diag.A_rest_element_cannot_have_an_initializer)
	}
	return false
}

@(private = "file")
is_minus_prefix_of :: proc(expr: ^Node, kind: ast.Kind) -> bool {
	if expr.kind != .Prefix_Unary_Expression { return false }
	s := expr.data.(ast.Single)
	return s.op == .Minus_Token && s.child.kind == kind
}

is_string_or_number_literal_expression :: proc(expr: ^Node) -> bool {
	return ast.is_string_or_numeric_literal_like(expr) || is_minus_prefix_of(expr, .Numeric_Literal)
}

is_big_int_literal_expression :: proc(expr: ^Node) -> bool {
	return expr.kind == .Big_Int_Literal || is_minus_prefix_of(expr, .Big_Int_Literal)
}

is_simple_literal_enum_reference :: proc(c: ^Checker, expr: ^Node) -> bool {
	if expr.kind == .Property_Access_Expression || expr.kind == .Element_Access_Expression && is_string_or_number_literal_expression(expr.data.(ast.Access).name) {
		if ast.is_entity_name_expression(expr.data.(ast.Access).expression) {
			return check_expression_cached(c, expr).flags & TF_Enum_Like != 0
		}
	}
	return false
}

check_ambient_initializer :: proc(c: ^Checker, node: ^Node) -> bool {
	v := node.data.(ast.Variable_Like)
	initializer := v.initializer
	if initializer == nil { return false }
	is_invalid_initializer := !(is_string_or_number_literal_expression(initializer) ||
		is_simple_literal_enum_reference(c, initializer) ||
		initializer.kind == .True_Keyword || initializer.kind == .False_Keyword ||
		is_big_int_literal_expression(initializer))
	is_const_or_readonly := is_declaration_readonly(c, node) || node.kind == .Variable_Declaration && is_var_const_like(c, node)
	if is_const_or_readonly && v.type == nil {
		if is_invalid_initializer {
			return grammar_error_on_node(c, initializer, diag.A_const_initializer_in_an_ambient_context_must_be_a_string_or_numeric_literal_or_literal_enum_reference)
		}
	} else {
		return grammar_error_on_node(c, initializer, diag.Initializers_are_not_allowed_in_ambient_contexts)
	}
	return false
}

check_grammar_variable_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	node_flags := get_combined_node_flags_cached(c, node)
	block_scope_kind := node_flags & ast.BLOCK_SCOPED_FLAGS
	v := node.data.(ast.Variable_Like)
	if ast.is_binding_pattern(v.name) {
		if block_scope_kind == ast.AWAIT_USING_FLAGS {
			return grammar_error_on_node(c, node, diag._0_declarations_may_not_have_binding_patterns, "await using")
		} else if block_scope_kind == {.Using} {
			return grammar_error_on_node(c, node, diag._0_declarations_may_not_have_binding_patterns, "using")
		}
	}
	grand := node.parent.parent
	if grand.kind != .For_In_Statement && grand.kind != .For_Of_Statement {
		if .Ambient in node_flags {
			check_ambient_initializer(c, node)
		} else if v.initializer == nil {
			if ast.is_binding_pattern(v.name) && !ast.is_binding_pattern(node.parent) {
				return grammar_error_on_node(c, node, diag.A_destructuring_declaration_must_have_an_initializer)
			}
			if block_scope_kind == ast.AWAIT_USING_FLAGS {
				return grammar_error_on_node(c, node, diag._0_declarations_must_be_initialized, "await using")
			} else if block_scope_kind == {.Using} {
				return grammar_error_on_node(c, node, diag._0_declarations_must_be_initialized, "using")
			} else if block_scope_kind == {.Const} {
				return grammar_error_on_node(c, node, diag._0_declarations_must_be_initialized, "const")
			}
		}
	}
	if v.exclamation_token != nil && (grand.kind != .Variable_Statement || v.type == nil || v.initializer != nil || .Ambient in node_flags) {
		message := v.initializer != nil ? diag.Declarations_with_initializers_cannot_also_have_definite_assignment_assertions : v.type == nil ? diag.Declarations_with_definite_assignment_assertions_must_also_have_type_annotations : diag.A_definite_assignment_assertion_is_not_permitted_in_this_context
		return grammar_error_on_node(c, v.exclamation_token, message)
	}
	if get_emit_module_format_of_file(c, ast.get_source_file_of_node(node)) < .System && .Ambient not_in grand.flags && ast.has_syntactic_modifier(grand, .Export) {
		check_es_module_marker(c, v.name)
	}
	return block_scope_kind != {} && check_grammar_name_in_let_or_const_declarations(c, v.name)
}

check_es_module_marker :: proc(c: ^Checker, name: ^Node) -> bool {
	if name.kind == .Identifier {
		if ast.identifier_text(name) == "__esModule" {
			sf := ast.get_source_file_of_node(name)
			if !has_parse_diagnostics(sf) {
				error_skipped_on(c, "noEmit", name, diag.Identifier_expected_esModule_is_reserved_as_an_exported_marker_when_transforming_ECMAScript_modules)
				return true
			}
			return false
		}
	} else {
		for element in ast.nodes(name.data.(ast.List_Node).list) {
			if element.kind != .Omitted_Expression {
				return check_es_module_marker(c, element.data.(ast.Variable_Like).name)
			}
		}
	}
	return false
}

check_grammar_name_in_let_or_const_declarations :: proc(c: ^Checker, name: ^Node) -> bool {
	if name.kind == .Identifier {
		if ast.identifier_text(name) == "let" {
			return grammar_error_on_node(c, name, diag.let_is_not_allowed_to_be_used_as_a_name_in_let_or_const_declarations)
		}
	} else {
		for element in ast.nodes(name.data.(ast.List_Node).list) {
			if element.kind != .Omitted_Expression {
				check_grammar_name_in_let_or_const_declarations(c, element.data.(ast.Variable_Like).name)
			}
		}
	}
	return false
}

check_grammar_variable_declaration_list :: proc(c: ^Checker, declaration_list: ^Node) -> bool {
	declarations := declaration_list.data.(ast.List_Node).list
	if check_grammar_for_disallowed_trailing_comma(c, declarations) { return true }
	if declarations == nil || len(declarations.nodes) == 0 {
		pos := declarations != nil ? declarations.pos : declaration_list.end
		end := declarations != nil ? declarations.end : declaration_list.end
		return grammar_error_at_pos(c, declaration_list, pos, end - pos, diag.Variable_declaration_list_cannot_be_empty)
	}
	block_scope_flags := declaration_list.flags & ast.BLOCK_SCOPED_FLAGS
	if block_scope_flags == {.Using} || block_scope_flags == ast.AWAIT_USING_FLAGS {
		is_using := block_scope_flags == {.Using}
		if declaration_list.parent.kind == .For_In_Statement {
			return grammar_error_on_node(c, declaration_list, is_using ? diag.The_left_hand_side_of_a_for_in_statement_cannot_be_a_using_declaration : diag.The_left_hand_side_of_a_for_in_statement_cannot_be_an_await_using_declaration)
		}
		if .Ambient in declaration_list.flags {
			return grammar_error_on_node(c, declaration_list, is_using ? diag.using_declarations_are_not_allowed_in_ambient_contexts : diag.await_using_declarations_are_not_allowed_in_ambient_contexts)
		}
		if !is_using {
			return check_await_grammar(c, declaration_list)
		}
	}
	return false
}

allow_block_declarations :: proc(parent: ^Node) -> bool {
	#partial switch parent.kind {
	case .If_Statement, .Do_Statement, .While_Statement, .With_Statement, .For_Statement, .For_In_Statement, .For_Of_Statement:
		return false
	case .Labeled_Statement:
		return allow_block_declarations(parent.parent)
	}
	return true
}

check_grammar_for_disallowed_block_scoped_variable_statement :: proc(c: ^Checker, node: ^Node) {
	if !allow_block_declarations(node.parent) {
		block_scope_kind := get_combined_node_flags_cached(c, variable_statement_declaration_list(node)) & ast.BLOCK_SCOPED_FLAGS
		if block_scope_kind != {} {
			keyword := "let"
			if block_scope_kind == {.Const} { keyword = "const" }
			else if block_scope_kind == {.Using} { keyword = "using" }
			else if block_scope_kind == ast.AWAIT_USING_FLAGS { keyword = "await using" }
			error(c, node, diag._0_declarations_can_only_be_declared_inside_a_block, keyword)
		}
	}
}

check_grammar_meta_property :: proc(c: ^Checker, node: ^Node) -> bool {
	s := node.data.(ast.Single)
	escaped_text := ast.identifier_text(s.child)
	#partial switch s.op {
	case .New_Keyword:
		if escaped_text != "target" {
			return grammar_error_on_node(c, s.child, diag._0_is_not_a_valid_meta_property_for_keyword_1_Did_you_mean_2, escaped_text, ast.token_text(s.op), "target")
		}
	case .Import_Keyword:
		if escaped_text != "meta" {
			is_callee := node.parent != nil && node.parent.kind == .Call_Expression && node.parent.data.(ast.Call).expression == node
			if escaped_text == "defer" {
				if !is_callee {
					return grammar_error_at_pos(c, node, node.end, 0, diag._0_expected, "(")
				}
			} else {
				if is_callee {
					return grammar_error_on_node(c, s.child, diag._0_is_not_a_valid_meta_property_for_keyword_import_Did_you_mean_meta_or_defer, escaped_text)
				}
				return grammar_error_on_node(c, s.child, diag._0_is_not_a_valid_meta_property_for_keyword_1_Did_you_mean_2, escaped_text, ast.token_text(s.op), "meta")
			}
		}
	}
	return false
}

check_grammar_constructor_type_parameters :: proc(c: ^Checker, node: ^Node) -> bool {
	tps := node.data.(ast.Function_Like).type_parameters
	rpos, rend := -1, -1
	if tps != nil {
		rpos, rend = tps.pos, tps.end
	} else if ast.is_in_js_file(node) {
		if decls := ast.get_jsdoc_type_parameter_declarations(node); len(decls) > 0 {
			rpos, rend = decls[0].pos, decls[0].end
		}
	}
	if rpos >= 0 {
		sf := ast.get_source_file_of_node(node)
		pos := rpos == rend ? rpos : scanner.skip_trivia(sf.text, rpos)
		return grammar_error_at_pos(c, node, pos, rend - pos, diag.Type_parameters_cannot_appear_on_a_constructor_declaration)
	}
	return false
}

check_grammar_constructor_type_annotation :: proc(c: ^Checker, node: ^Node) -> bool {
	type := node.data.(ast.Function_Like).type
	if type == nil { type = ast.get_effective_return_type_node(node) }
	if type != nil {
		return grammar_error_on_node(c, type, diag.Type_annotation_cannot_appear_on_a_constructor_declaration)
	}
	return false
}

check_grammar_property :: proc(c: ^Checker, node: ^Node) -> bool {
	v := node.data.(ast.Variable_Like)
	name := v.name
	if name.kind == .Computed_Property_Name {
		expr := ast.expression_of(name)
		if expr.kind == .Binary_Expression && expr.data.(ast.Binary).operator_token.kind == .In_Keyword {
			members: []^Node
			#partial switch pd in node.parent.data {
			case ast.Class_Like: members = ast.nodes(pd.members)
			case ast.List_Node:  members = ast.nodes(pd.list)
			case ast.Declaration: members = ast.nodes(pd.members)
			}
			return grammar_error_on_node(c, len(members) > 0 ? members[0] : node, diag.A_mapped_type_may_not_declare_properties_or_methods)
		}
	}
	if ast.is_class_like(node.parent) {
		if name.kind == .String_Literal && ast.identifier_text(name) == "constructor" {
			return grammar_error_on_node(c, name, diag.Classes_may_not_have_a_field_named_constructor)
		}
		if check_grammar_for_invalid_dynamic_name(c, name, diag.A_computed_property_name_in_a_class_property_declaration_must_have_a_simple_literal_type_or_a_unique_symbol_type) {
			return true
		}
		if c.language_version < .ES2015 && name.kind == .Private_Identifier {
			return grammar_error_on_node(c, name, diag.Private_identifiers_are_only_available_when_targeting_ECMAScript_2015_and_higher)
		}
		if c.language_version < .ES2015 && ast.is_auto_accessor_property_declaration(node) && .Ambient not_in node.flags {
			return grammar_error_on_node(c, name, diag.Properties_with_the_accessor_modifier_are_only_available_when_targeting_ECMAScript_2015_and_higher)
		}
		if ast.is_auto_accessor_property_declaration(node) && check_grammar_for_invalid_question_mark(c, v.question_token, diag.An_accessor_property_cannot_be_declared_optional) {
			return true
		}
	} else if node.parent.kind == .Interface_Declaration {
		if check_grammar_for_invalid_dynamic_name(c, name, diag.A_computed_property_name_in_an_interface_must_refer_to_an_expression_whose_type_is_a_literal_type_or_a_unique_symbol_type) {
			return true
		}
		if v.initializer != nil {
			return grammar_error_on_node(c, v.initializer, diag.An_interface_property_cannot_have_an_initializer)
		}
	} else if node.parent.kind == .Type_Literal {
		if check_grammar_for_invalid_dynamic_name(c, name, diag.A_computed_property_name_in_a_type_literal_must_refer_to_an_expression_whose_type_is_a_literal_type_or_a_unique_symbol_type) {
			return true
		}
		if v.initializer != nil {
			return grammar_error_on_node(c, v.initializer, diag.A_type_literal_property_cannot_have_an_initializer)
		}
	}
	if .Ambient in node.flags {
		check_ambient_initializer(c, node)
	}
	if node.kind == .Property_Declaration && v.exclamation_token != nil &&
	   (!ast.is_class_like(node.parent) || v.type == nil || v.initializer != nil || .Ambient in node.flags || ast.is_static(node) || ast.has_syntactic_modifier(node, .Abstract)) {
		message := v.initializer != nil ? diag.Declarations_with_initializers_cannot_also_have_definite_assignment_assertions : v.type == nil ? diag.Declarations_with_definite_assignment_assertions_must_also_have_type_annotations : diag.A_definite_assignment_assertion_is_not_permitted_in_this_context
		return grammar_error_on_node(c, v.exclamation_token, message)
	}
	return false
}

check_grammar_top_level_element_for_required_declare_modifier :: proc(c: ^Checker, node: ^Node) -> bool {
	#partial switch node.kind {
	case .Interface_Declaration, .Type_Alias_Declaration, .Import_Declaration, .Import_Equals_Declaration,
	     .Export_Declaration, .Export_Assignment, .Namespace_Export_Declaration:
		return false
	}
	if ast.has_syntactic_modifiers(node, {.Ambient, .Export, .Default}) { return false }
	return grammar_error_on_first_token(c, node, diag.Top_level_declarations_in_d_ts_files_must_start_with_either_a_declare_or_export_modifier)
}

check_grammar_top_level_elements_for_required_declare_modifier :: proc(c: ^Checker, file: ^Node) -> bool {
	for decl in ast.nodes(file.data.(ast.Source_File_Data).statements) {
		if ast.is_declaration(decl) || decl.kind == .Variable_Statement {
			if check_grammar_top_level_element_for_required_declare_modifier(c, decl) { return true }
		}
	}
	return false
}

check_grammar_source_file :: proc(c: ^Checker, node: ^Node) -> bool {
	return .Ambient in node.flags && check_grammar_top_level_elements_for_required_declare_modifier(c, node)
}

check_grammar_statement_in_ambient_context :: proc(c: ^Checker, node: ^Node) -> bool {
	if .Ambient in node.flags {
		links := get_node_links(c, node)
		if !links.has_reported_statement_in_ambient_context && (ast.is_function_like(node.parent) || ast.is_accessor(node.parent)) {
			links.has_reported_statement_in_ambient_context = grammar_error_on_first_token(c, node, diag.An_implementation_cannot_be_declared_in_ambient_contexts)
			return links.has_reported_statement_in_ambient_context
		}
		if node.parent.kind == .Block || node.parent.kind == .Module_Block || node.parent.kind == .Source_File {
			parent_links := get_node_links(c, node.parent)
			if !parent_links.has_reported_statement_in_ambient_context {
				parent_links.has_reported_statement_in_ambient_context = grammar_error_on_first_token(c, node, diag.Statements_are_not_allowed_in_ambient_contexts)
				return parent_links.has_reported_statement_in_ambient_context
			}
		}
	}
	return false
}

check_grammar_numeric_literal :: proc(c: ^Checker, node: ^Node) {
	is_fractional := strings.contains(text_of_node(node), ".")
	is_scientific := node.data.(ast.Literal).token_flags & (u32(1) << u32(scanner.Token_Flag.Scientific)) != 0
	if is_fractional || is_scientific { return }
	value := string_to_number(node.data.(ast.Literal).text)
	if value <= 9007199254740991 { return }
	add_error_or_suggestion(c, false, create_diagnostic_for_node(c, node, diag.Numeric_literals_with_absolute_values_equal_to_2_53_or_greater_are_too_large_to_be_represented_accurately_as_integers))
}

check_grammar_big_int_literal :: proc(c: ^Checker, node: ^Node) -> bool {
	parent := node.parent
	literal_type := parent.kind == .Literal_Type || parent.kind == .Prefix_Unary_Expression && parent.parent != nil && parent.parent.kind == .Literal_Type
	if !literal_type {
		if .Ambient not_in node.flags && c.language_version < .ES2020 {
			if grammar_error_on_node(c, node, diag.BigInt_literals_are_not_available_when_targeting_lower_than_ES2020) {
				return true
			}
		}
	}
	return false
}

check_grammar_import_clause :: proc(c: ^Checker, node: ^Node) -> bool {
	p := node.data.(ast.Pair)
	if p.is_type_only {
		if p.first != nil && p.second != nil {
			return grammar_error_on_node(c, node, diag.A_type_only_import_can_specify_a_default_import_or_named_bindings_but_not_both)
		}
		if p.second != nil && p.second.kind == .Named_Imports {
			return check_grammar_named_imports_or_exports(c, p.second)
		}
	} else if p.is_defer {
		if p.first != nil {
			return grammar_error_on_node(c, node, diag.Default_imports_are_not_allowed_in_a_deferred_import)
		}
		if p.second != nil && p.second.kind == .Named_Imports {
			return grammar_error_on_node(c, node, diag.Named_imports_are_not_allowed_in_a_deferred_import)
		}
		mk := core.get_emit_module_kind(c.options)
		if mk != .ESNext && mk != .Preserve {
			return grammar_error_on_node(c, node, diag.Deferred_imports_are_only_supported_when_the_module_flag_is_set_to_esnext_or_preserve)
		}
	}
	return false
}

check_grammar_named_imports_or_exports :: proc(c: ^Checker, named_bindings: ^Node) -> bool {
	for specifier in ast.nodes(named_bindings.data.(ast.List_Node).list) {
		if specifier.data.(ast.Pair).is_type_only {
			return grammar_error_on_first_token(c, specifier, specifier.kind == .Import_Specifier ? diag.The_type_modifier_cannot_be_used_on_a_named_import_when_import_type_is_used_on_its_import_statement : diag.The_type_modifier_cannot_be_used_on_a_named_export_when_export_type_is_used_on_its_export_statement)
		}
	}
	return false
}

get_verbatim_module_syntax_error_message :: proc(node: ^Node) -> Message {
	name := ast.get_source_file_of_node(node).file_name
	if strings.has_suffix(name, ".cts") || strings.has_suffix(name, ".cjs") {
		return diag.ECMAScript_imports_and_exports_cannot_be_written_in_a_CommonJS_file_under_verbatimModuleSyntax
	}
	return diag.ECMAScript_imports_and_exports_cannot_be_written_in_a_CommonJS_file_under_verbatimModuleSyntax_Adjust_the_type_field_in_the_nearest_package_json_to_make_this_file_an_ECMAScript_module_or_adjust_your_verbatimModuleSyntax_module_and_moduleResolution_settings_in_TypeScript
}

check_grammar_import_call_expression :: proc(c: ^Checker, node: ^Node) -> bool {
	call := node.data.(ast.Call)
	if (c.options.verbatim_module_syntax.? or_else false) && c.module_kind == .CommonJS {
		return grammar_error_on_node(c, node, get_verbatim_module_syntax_error_message(node))
	}
	if call.expression.kind == .Meta_Property {
		if c.module_kind != .ESNext && c.module_kind != .Preserve {
			return grammar_error_on_node(c, node, diag.Deferred_imports_are_only_supported_when_the_module_flag_is_set_to_esnext_or_preserve)
		}
	} else if c.module_kind == .ES2015 {
		return grammar_error_on_node(c, node, diag.Dynamic_imports_are_only_supported_when_the_module_flag_is_set_to_es2020_es2022_esnext_commonjs_amd_system_umd_node16_node18_node20_or_nodenext)
	}
	if call.type_arguments != nil {
		return grammar_error_on_node(c, node, diag.This_use_of_import_is_invalid_import_calls_can_be_written_but_they_must_have_parentheses_and_cannot_have_type_arguments)
	}
	node_arguments := ast.nodes(call.arguments)
	if !(.Node16 <= c.module_kind && c.module_kind <= .NodeNext) && c.module_kind != .ESNext && c.module_kind != .Preserve {
		check_grammar_for_disallowed_trailing_comma(c, call.arguments)
		if len(node_arguments) > 1 {
			return grammar_error_on_node(c, node_arguments[1], diag.Dynamic_imports_only_support_a_second_argument_when_the_module_option_is_set_to_esnext_node16_node18_node20_nodenext_or_preserve)
		}
	}
	if len(node_arguments) == 0 || len(node_arguments) > 2 {
		return grammar_error_on_node(c, node, diag.Dynamic_imports_can_only_accept_a_module_specifier_and_an_optional_set_of_attributes_as_arguments)
	}
	for a in node_arguments {
		if a.kind == .Spread_Element {
			return grammar_error_on_node(c, a, diag.Argument_of_dynamic_import_cannot_be_spread_element)
		}
	}
	return false
}

check_grammar_export_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	d := node.data.(ast.Module_Import_Export)
	if d.is_type_only && d.clause != nil && d.clause.kind == .Named_Exports {
		return check_grammar_named_imports_or_exports(c, d.clause)
	}
	return false
}
