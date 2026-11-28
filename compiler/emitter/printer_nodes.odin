package emitter

// Per-node emit functions of the printer (emitter.ts emitXxx).

import "core:strings"

import "../ast"
import "../scanner"

@(private)
pipeline_emit_with_hint_worker :: proc(p: ^Printer, hint_in: Emit_Hint, node_in: ^Node) {
	hint := hint_in
	node := node_in
	switch hint {
	case .Source_File:
		emit_source_file(p, node); return
	case .Identifier_Name:
		emit_identifier(p, node); return
	case .Jsx_Attribute_Value:
		emit_literal(p, node, true); return
	case .Mapped_Type_Parameter:
		d := node.data.(ast.Type_Parameter)
		emit(p, d.name)
		write_space(p)
		write_keyword(p, "in")
		write_space(p)
		emit(p, d.constraint)
		return
	case .Import_Type_Node_Attributes:
		emit_import_type_node_attributes(p, node); return
	case .Embedded_Statement:
		write_punctuation(p, ";"); return
	case .Expression, .Unspecified:
	}
	if hint == .Unspecified {
		#partial switch node.kind {
		case .Template_Head, .Template_Middle, .Template_Tail:
			emit_literal(p, node, false); return
		case .Identifier:
			emit_identifier(p, node); return
		case .Private_Identifier:
			write_(p, get_text_of_node(p, node)); return
		case .Qualified_Name:
			d := node.data.(ast.Pair)
			emit_entity_name(p, d.first)
			write_punctuation(p, ".")
			emit(p, d.second)
			return
		case .Computed_Property_Name:
			write_punctuation(p, "[")
			emit_expression(p, node.data.(ast.Single).child, rule(parenthesize_expression_of_computed_property_name))
			write_punctuation(p, "]")
			return
		case .Type_Parameter:
			emit_type_parameter(p, node); return
		case .Parameter:
			emit_parameter(p, node); return
		case .Decorator:
			write_punctuation(p, "@")
			emit_expression(p, node.data.(ast.Single).child, rule(parenthesize_left_side_of_access))
			return
		case .Property_Signature:
			d := node.data.(ast.Variable_Like)
			emit_modifier_list(p, node, d.modifiers)
			emit(p, d.name)
			emit(p, d.question_token)
			emit_type_annotation(p, d.type)
			write_trailing_semicolon(p)
			return
		case .Property_Declaration:
			d := node.data.(ast.Variable_Like)
			emit_decorators_and_modifiers(p, node, d.modifiers, true)
			emit(p, d.name)
			emit(p, d.question_token)
			emit(p, d.exclamation_token)
			emit_type_annotation(p, d.type)
			pos := d.type != nil ? d.type.end : d.question_token != nil ? d.question_token.end : d.name.end
			emit_initializer(p, d.initializer, pos, node)
			write_trailing_semicolon(p)
			return
		case .Method_Signature:
			d := node.data.(ast.Function_Like)
			emit_modifier_list(p, node, d.modifiers)
			emit(p, d.name)
			emit(p, d.question_token)
			emit_signature_and_body(p, node, .Signature, .Empty)
			return
		case .Method_Declaration:
			d := node.data.(ast.Function_Like)
			emit_decorators_and_modifiers(p, node, d.modifiers, true)
			emit(p, d.asterisk_token)
			emit(p, d.name)
			emit(p, d.question_token)
			emit_signature_and_body(p, node, .Signature, .Function)
			return
		case .Class_Static_Block_Declaration:
			write_keyword(p, "static")
			push_name_generation_scope(p, node)
			emit_block_function_body(p, node.data.(ast.Function_Like).body)
			pop_name_generation_scope(p, node)
			return
		case .Constructor:
			d := node.data.(ast.Function_Like)
			emit_decorators_and_modifiers(p, node, d.modifiers, false)
			write_keyword(p, "constructor")
			emit_signature_and_body(p, node, .Signature, .Function)
			return
		case .Get_Accessor, .Set_Accessor:
			d := node.data.(ast.Function_Like)
			pos := emit_decorators_and_modifiers(p, node, d.modifiers, true)
			emit_token_with_comment(p, node.kind == .Get_Accessor ? .Get_Keyword : .Set_Keyword, pos, node)
			write_space(p)
			emit(p, d.name)
			emit_signature_and_body(p, node, .Signature, .Function)
			return
		case .Call_Signature:
			emit_signature_and_body(p, node, .Signature, .Empty); return
		case .Construct_Signature:
			write_keyword(p, "new")
			write_space(p)
			emit_signature_and_body(p, node, .Signature, .Empty)
			return
		case .Index_Signature:
			d := node.data.(ast.Function_Like)
			emit_decorators_and_modifiers(p, node, d.modifiers, false)
			emit_list(p, node, d.parameters, LF_INDEX_SIGNATURE_PARAMETERS)
			emit_type_annotation(p, d.type)
			write_trailing_semicolon(p)
			return
		case .Semicolon_Class_Element:
			write_trailing_semicolon(p); return
		case .Template_Literal_Type_Span:
			d := node.data.(ast.Pair)
			emit(p, d.first)
			emit(p, d.second)
			return

		// Types
		case .Type_Predicate:
			d := node.data.(ast.Triple)
			if d.first != nil {
				emit(p, d.first)
				write_space(p)
			}
			emit(p, d.second)
			if d.third != nil {
				write_space(p)
				write_keyword(p, "is")
				write_space(p)
				emit(p, d.third)
			}
			return
		case .Type_Reference:
			d := node.data.(ast.Type_Reference)
			emit(p, d.name)
			emit_type_arguments(p, node, d.type_arguments)
			return
		case .Function_Type:
			emit_signature_and_body(p, node, .Function_Type, .Function_Type); return
		case .Constructor_Type:
			d := node.data.(ast.Function_Like)
			emit_modifier_list(p, node, d.modifiers)
			write_keyword(p, "new")
			write_space(p)
			emit_signature_and_body(p, node, .Function_Type, .Function_Type)
			return
		case .Type_Query:
			d := node.data.(ast.Type_Reference)
			write_keyword(p, "typeof")
			write_space(p)
			emit(p, d.name)
			emit_type_arguments(p, node, d.type_arguments)
			return
		case .Type_Literal:
			push_name_generation_scope(p, node)
			list := node.data.(ast.List_Node).list
			generate_member_names_list(p, list)
			write_punctuation(p, "{")
			f := .Single_Line in ast.get_emit_flags(node) ? LF_SINGLE_LINE_TYPE_LITERAL_MEMBERS : LF_MULTI_LINE_TYPE_LITERAL_MEMBERS
			emit_list(p, node, list, f | LF_NO_SPACE_IF_EMPTY)
			write_punctuation(p, "}")
			pop_name_generation_scope(p, node)
			return
		case .Array_Type:
			emit(p, node.data.(ast.Single).child, rule(parenthesize_non_array_type_of_postfix_type))
			write_punctuation(p, "[")
			write_punctuation(p, "]")
			return
		case .Tuple_Type:
			list := node.data.(ast.List_Node).list
			emit_token_with_comment(p, .Open_Bracket_Token, node.pos, node)
			f := .Single_Line in ast.get_emit_flags(node) ? LF_SINGLE_LINE_TUPLE_TYPE_ELEMENTS : LF_MULTI_LINE_TUPLE_TYPE_ELEMENTS
			emit_list(p, node, list, f | LF_NO_SPACE_IF_EMPTY, rule(parenthesize_element_type_of_tuple_type))
			emit_token_with_comment(p, .Close_Bracket_Token, list != nil ? list.end : node.pos, node)
			return
		case .Optional_Type:
			emit(p, node.data.(ast.Single).child, rule(parenthesize_type_of_optional_type))
			write_punctuation(p, "?")
			return
		case .Union_Type:
			emit_list(p, node, node.data.(ast.List_Node).list, LF_UNION_TYPE_CONSTITUENTS, rule(parenthesize_constituent_type_of_union_type))
			return
		case .Intersection_Type:
			emit_list(p, node, node.data.(ast.List_Node).list, LF_INTERSECTION_TYPE_CONSTITUENTS, rule(parenthesize_constituent_type_of_intersection_type))
			return
		case .Conditional_Type:
			d := node.data.(ast.Conditional_Type)
			emit(p, d.check_type, rule(parenthesize_check_type_of_conditional_type))
			write_space(p)
			write_keyword(p, "extends")
			write_space(p)
			emit(p, d.extends_type, rule(parenthesize_extends_type_of_conditional_type))
			write_space(p)
			write_punctuation(p, "?")
			write_space(p)
			emit(p, d.true_type)
			write_space(p)
			write_punctuation(p, ":")
			write_space(p)
			emit(p, d.false_type)
			return
		case .Infer_Type:
			write_keyword(p, "infer")
			write_space(p)
			emit(p, node.data.(ast.Single).child)
			return
		case .Parenthesized_Type:
			write_punctuation(p, "(")
			emit(p, node.data.(ast.Single).child)
			write_punctuation(p, ")")
			return
		case .Expression_With_Type_Arguments:
			emit_expression_with_type_arguments(p, node); return
		case .This_Type:
			write_keyword(p, "this"); return
		case .Type_Operator:
			d := node.data.(ast.Single)
			write_token_text(p, d.op)
			write_space(p)
			emit(p, d.child, rule(d.op == .Readonly_Keyword ? parenthesize_operand_of_readonly_type_operator : parenthesize_operand_of_type_operator))
			return
		case .Indexed_Access_Type:
			d := node.data.(ast.Pair)
			emit(p, d.first, rule(parenthesize_non_array_type_of_postfix_type))
			write_punctuation(p, "[")
			emit(p, d.second)
			write_punctuation(p, "]")
			return
		case .Mapped_Type:
			emit_mapped_type(p, node); return
		case .Literal_Type:
			emit_expression(p, node.data.(ast.Single).child); return
		case .Named_Tuple_Member:
			d := node.data.(ast.Variable_Like)
			emit(p, d.dot_dot_dot_token)
			emit(p, d.name)
			emit(p, d.question_token)
			emit_token_with_comment(p, .Colon_Token, d.name.end, node)
			write_space(p)
			emit(p, d.type)
			return
		case .Template_Literal_Type:
			d := node.data.(ast.Template)
			emit(p, d.head)
			emit_list(p, node, d.spans, LF_TEMPLATE_EXPRESSION_SPANS)
			return
		case .Import_Type:
			emit_import_type_node(p, node); return
		case .Rest_Type, .JSDoc_Variadic_Type:
			write_punctuation(p, "...")
			emit(p, node.data.(ast.Single).child)
			return
		case .JSDoc_All_Type:
			write_punctuation(p, "*"); return
		case .JSDoc_Unknown_Type:
			write_punctuation(p, "?"); return
		case .JSDoc_Nullable_Type:
			write_punctuation(p, "?")
			emit(p, node.data.(ast.Single).child)
			return
		case .JSDoc_Non_Nullable_Type:
			write_punctuation(p, "!")
			emit(p, node.data.(ast.Single).child)
			return
		case .JSDoc_Optional_Type:
			emit(p, node.data.(ast.Single).child)
			write_punctuation(p, "=")
			return
		case .JSDoc_Function_Type:
			d := node.data.(ast.Function_Like)
			write_keyword(p, "function")
			emit_list(p, node, d.parameters, LF_PARAMETERS)
			write_punctuation(p, ":")
			emit(p, d.type)
			return

		// Binding patterns
		case .Object_Binding_Pattern:
			write_punctuation(p, "{")
			emit_list(p, node, node.data.(ast.List_Node).list, LF_OBJECT_BINDING_PATTERN_ELEMENTS)
			write_punctuation(p, "}")
			return
		case .Array_Binding_Pattern:
			write_punctuation(p, "[")
			emit_list(p, node, node.data.(ast.List_Node).list, LF_ARRAY_BINDING_PATTERN_ELEMENTS)
			write_punctuation(p, "]")
			return
		case .Binding_Element:
			d := node.data.(ast.Variable_Like)
			emit(p, d.dot_dot_dot_token)
			if d.property_name != nil {
				emit(p, d.property_name)
				write_punctuation(p, ":")
				write_space(p)
			}
			emit(p, d.name)
			emit_initializer(p, d.initializer, d.name.end, node, rule(parenthesize_expression_for_disallowed_comma))
			return

		// Misc
		case .Template_Span:
			d := node.data.(ast.Pair)
			emit_expression(p, d.first)
			emit(p, d.second)
			return
		case .Block:
			emit_block(p, node); return
		case .Variable_Statement:
			d := node.data.(ast.Statement_Like)
			emit_decorators_and_modifiers(p, node, d.modifiers, false)
			emit(p, d.child)
			write_trailing_semicolon(p)
			return
		case .Empty_Statement:
			write_trailing_semicolon(p); return
		case .Expression_Statement:
			emit_expression(p, node.data.(ast.Single).child, rule(parenthesize_expression_of_expression_statement))
			if p.current_source_file == nil || !p.current_source_file.is_json || node_is_synthesized(node.data.(ast.Single).child) {
				write_trailing_semicolon(p)
			}
			return
		case .If_Statement:
			emit_if_statement(p, node); return
		case .Do_Statement:
			d := node.data.(ast.Pair)
			emit_token_with_comment(p, .Do_Keyword, node.pos, node)
			emit_embedded_statement(p, node, d.first)
			if d.first.kind == .Block && !p.preserve_source_newlines {
				write_space(p)
			} else {
				write_line_or_space(p, node, d.first, d.second)
			}
			emit_while_clause(p, node, d.second, d.first.end)
			write_trailing_semicolon(p)
			return
		case .While_Statement:
			d := node.data.(ast.Pair)
			emit_while_clause(p, node, d.first, node.pos)
			emit_embedded_statement(p, node, d.second)
			return
		case .For_Statement:
			emit_for_statement(p, node); return
		case .For_In_Statement, .For_Of_Statement:
			emit_for_in_or_of_statement(p, node); return
		case .Continue_Statement, .Break_Statement:
			emit_token_with_comment(p, node.kind == .Continue_Statement ? .Continue_Keyword : .Break_Keyword, node.pos, node)
			emit_with_leading_space(p, node.data.(ast.Single).child)
			write_trailing_semicolon(p)
			return
		case .Return_Statement:
			emit_token_with_comment(p, .Return_Keyword, node.pos, node)
			e := node.data.(ast.Single).child
			if e != nil {
				write_space(p)
				emit_expression(p, parenthesize_expression_for_no_asi(p, e), rule(parenthesize_expression_for_no_asi_rule))
			}
			write_trailing_semicolon(p)
			return
		case .With_Statement:
			d := node.data.(ast.Pair)
			open_paren_pos := emit_token_with_comment(p, .With_Keyword, node.pos, node)
			write_space(p)
			emit_token_with_comment(p, .Open_Paren_Token, open_paren_pos, node)
			emit_expression(p, d.first)
			emit_token_with_comment(p, .Close_Paren_Token, d.first.end, node)
			emit_embedded_statement(p, node, d.second)
			return
		case .Switch_Statement:
			d := node.data.(ast.Pair)
			open_paren_pos := emit_token_with_comment(p, .Switch_Keyword, node.pos, node)
			write_space(p)
			emit_token_with_comment(p, .Open_Paren_Token, open_paren_pos, node)
			emit_expression(p, d.first)
			emit_token_with_comment(p, .Close_Paren_Token, d.first.end, node)
			write_space(p)
			emit(p, d.second)
			return
		case .Labeled_Statement:
			d := node.data.(ast.Pair)
			emit(p, d.first)
			emit_token_with_comment(p, .Colon_Token, d.first.end, node)
			write_space(p)
			emit(p, d.second)
			return
		case .Throw_Statement:
			emit_token_with_comment(p, .Throw_Keyword, node.pos, node)
			e := node.data.(ast.Single).child
			if e != nil {
				write_space(p)
				emit_expression(p, parenthesize_expression_for_no_asi(p, e), rule(parenthesize_expression_for_no_asi_rule))
			}
			write_trailing_semicolon(p)
			return
		case .Try_Statement:
			d := node.data.(ast.Triple)
			emit_token_with_comment(p, .Try_Keyword, node.pos, node)
			write_space(p)
			emit(p, d.first)
			if d.second != nil {
				write_line_or_space(p, node, d.first, d.second)
				emit(p, d.second)
			}
			if d.third != nil {
				prev := d.second != nil ? d.second : d.first
				write_line_or_space(p, node, prev, d.third)
				emit_token_with_comment(p, .Finally_Keyword, prev.end, node)
				write_space(p)
				emit(p, d.third)
			}
			return
		case .Debugger_Statement:
			write_token(p, .Debugger_Keyword, node.pos)
			write_trailing_semicolon(p)
			return

		// Declarations
		case .Variable_Declaration:
			d := node.data.(ast.Variable_Like)
			emit(p, d.name)
			emit(p, d.exclamation_token)
			emit_type_annotation(p, d.type)
			pos := d.name.end
			if d.type != nil {
				pos = d.type.end
			} else if d.name.emit_node != nil && d.name.emit_node.type_node != nil {
				pos = d.name.emit_node.type_node.end
			}
			emit_initializer(p, d.initializer, pos, node, rule(parenthesize_expression_for_disallowed_comma))
			return
		case .Variable_Declaration_List:
			emit_variable_declaration_list(p, node); return
		case .Function_Declaration:
			emit_function_declaration_or_expression(p, node); return
		case .Class_Declaration:
			emit_class_declaration_or_expression(p, node); return
		case .Interface_Declaration:
			emit_interface_declaration(p, node); return
		case .Type_Alias_Declaration:
			d := node.data.(ast.Declaration)
			emit_decorators_and_modifiers(p, node, d.modifiers, false)
			write_keyword(p, "type")
			write_space(p)
			emit(p, d.name)
			emit_type_parameters(p, node, d.type_parameters)
			write_space(p)
			write_punctuation(p, "=")
			write_space(p)
			emit(p, d.body)
			write_trailing_semicolon(p)
			return
		case .Enum_Declaration:
			d := node.data.(ast.Declaration)
			emit_decorators_and_modifiers(p, node, d.modifiers, false)
			write_keyword(p, "enum")
			write_space(p)
			emit(p, d.name)
			write_space(p)
			write_punctuation(p, "{")
			emit_list(p, node, d.members, LF_ENUM_MEMBERS)
			write_punctuation(p, "}")
			return
		case .Module_Declaration:
			emit_module_declaration(p, node); return
		case .Module_Block:
			list := node.data.(ast.List_Node).list
			push_name_generation_scope(p, node)
			if list != nil { for s in list.nodes { generate_names(p, s) } }
			emit_block_statements(p, node, is_empty_block(p, node))
			pop_name_generation_scope(p, node)
			return
		case .Case_Block:
			list := node.data.(ast.List_Node).list
			emit_token_with_comment(p, .Open_Brace_Token, node.pos, node)
			emit_list(p, node, list, LF_CASE_BLOCK_CLAUSES)
			emit_token_with_comment(p, .Close_Brace_Token, list != nil ? list.end : node.pos, node, true)
			return
		case .Namespace_Export_Declaration:
			d := node.data.(ast.Declaration)
			next_pos := emit_token_with_comment(p, .Export_Keyword, node.pos, node)
			write_space(p)
			next_pos = emit_token_with_comment(p, .As_Keyword, next_pos, node)
			write_space(p)
			next_pos = emit_token_with_comment(p, .Namespace_Keyword, next_pos, node)
			write_space(p)
			emit(p, d.name)
			write_trailing_semicolon(p)
			return
		case .Import_Equals_Declaration:
			emit_import_equals_declaration(p, node); return
		case .Import_Declaration:
			emit_import_declaration(p, node); return
		case .Import_Clause:
			d := node.data.(ast.Pair)
			if d.is_type_only {
				emit_token_with_comment(p, .Type_Keyword, node.pos, node)
				write_space(p)
			} else if d.is_defer {
				emit_token_with_comment(p, .Defer_Keyword, node.pos, node)
				write_space(p)
			}
			emit(p, d.first)
			if d.first != nil && d.second != nil {
				emit_token_with_comment(p, .Comma_Token, d.first.end, node)
				write_space(p)
			}
			emit(p, d.second)
			return
		case .Namespace_Import, .Namespace_Export:
			as_pos := emit_token_with_comment(p, .Asterisk_Token, node.pos, node)
			write_space(p)
			emit_token_with_comment(p, .As_Keyword, as_pos, node)
			write_space(p)
			emit(p, node.data.(ast.Single).child)
			return
		case .Named_Imports, .Named_Exports:
			write_punctuation(p, "{")
			emit_list(p, node, node.data.(ast.List_Node).list, LF_NAMED_IMPORTS_OR_EXPORTS_ELEMENTS)
			write_punctuation(p, "}")
			return
		case .Import_Specifier, .Export_Specifier:
			d := node.data.(ast.Pair)
			if d.is_type_only {
				write_keyword(p, "type")
				write_space(p)
			}
			if d.first != nil {
				emit(p, d.first)
				write_space(p)
				emit_token_with_comment(p, .As_Keyword, d.first.end, node)
				write_space(p)
			}
			emit(p, d.second)
			return
		case .Export_Assignment:
			emit_export_assignment(p, node); return
		case .Export_Declaration:
			emit_export_declaration(p, node); return
		case .Import_Attributes:
			d := node.data.(ast.List_Node)
			emit_token_with_comment(p, d.op, node.pos, node)
			write_space(p)
			emit_list(p, node, d.list, LF_IMPORT_ATTRIBUTES)
			return
		case .Import_Attribute:
			d := node.data.(ast.Pair)
			emit(p, d.first)
			write_punctuation(p, ":")
			write_space(p)
			if .No_Leading_Comments not_in ast.get_emit_flags(d.second) {
				emit_trailing_comments_of_position(p, ast.get_comment_range(d.second).pos)
			}
			emit(p, d.second)
			return
		case .Missing_Declaration:
			return
		case .External_Module_Reference:
			write_keyword(p, "require")
			write_punctuation(p, "(")
			emit_expression(p, node.data.(ast.Single).child)
			write_punctuation(p, ")")
			return

		// JSX (non-expression)
		case .Jsx_Text:
			writer_write_literal(p.writer, node.data.(ast.Literal).text); return
		case .Jsx_Opening_Element, .Jsx_Opening_Fragment:
			emit_jsx_opening_element_or_fragment(p, node); return
		case .Jsx_Closing_Element, .Jsx_Closing_Fragment:
			write_punctuation(p, "</")
			if node.kind == .Jsx_Closing_Element { emit_jsx_tag_name(p, node.data.(ast.Single).child) }
			write_punctuation(p, ">")
			return
		case .Jsx_Attribute:
			d := node.data.(ast.Pair)
			emit(p, d.first)
			if d.second != nil {
				write_punctuation(p, "=")
				emit_jsx_attribute_value(p, d.second)
			}
			return
		case .Jsx_Attributes:
			emit_list(p, node, node.data.(ast.List_Node).list, LF_JSX_ELEMENT_ATTRIBUTES); return
		case .Jsx_Spread_Attribute:
			write_punctuation(p, "{...")
			emit_expression(p, node.data.(ast.Single).child)
			write_punctuation(p, "}")
			return
		case .Jsx_Expression:
			emit_jsx_expression(p, node); return
		case .Jsx_Namespaced_Name:
			d := node.data.(ast.Pair)
			emit_identifier_name(p, d.first)
			write_punctuation(p, ":")
			emit_identifier_name(p, d.second)
			return

		// Clauses
		case .Case_Clause:
			d := node.data.(ast.Case_Clause)
			emit_token_with_comment(p, .Case_Keyword, node.pos, node)
			write_space(p)
			emit_expression(p, d.expression, rule(parenthesize_expression_for_disallowed_comma))
			emit_case_or_default_clause_rest(p, node, d.statements, d.expression.end)
			return
		case .Default_Clause:
			pos := emit_token_with_comment(p, .Default_Keyword, node.pos, node)
			emit_case_or_default_clause_rest(p, node, node.data.(ast.Case_Clause).statements, pos)
			return
		case .Heritage_Clause:
			d := node.data.(ast.List_Node)
			write_space(p)
			write_token_text(p, d.op)
			write_space(p)
			emit_list(p, node, d.list, LF_HERITAGE_CLAUSE_TYPES)
			return
		case .Catch_Clause:
			d := node.data.(ast.Pair)
			open_paren_pos := emit_token_with_comment(p, .Catch_Keyword, node.pos, node)
			write_space(p)
			if d.first != nil {
				emit_token_with_comment(p, .Open_Paren_Token, open_paren_pos, node)
				emit(p, d.first)
				emit_token_with_comment(p, .Close_Paren_Token, d.first.end, node)
				write_space(p)
			}
			emit(p, d.second)
			return

		// Property assignments
		case .Property_Assignment:
			d := node.data.(ast.Variable_Like)
			emit(p, d.name)
			write_punctuation(p, ":")
			write_space(p)
			init := d.initializer
			if .No_Leading_Comments not_in ast.get_emit_flags(init) {
				emit_trailing_comments_of_position(p, ast.get_comment_range(init).pos)
			}
			emit_expression(p, init, rule(parenthesize_expression_for_disallowed_comma))
			return
		case .Shorthand_Property_Assignment:
			d := node.data.(ast.Variable_Like)
			emit(p, d.name)
			if d.initializer != nil {
				write_space(p)
				write_punctuation(p, "=")
				write_space(p)
				emit_expression(p, d.initializer, rule(parenthesize_expression_for_disallowed_comma))
			}
			return
		case .Spread_Assignment:
			e := node.data.(ast.Single).child
			if e != nil {
				emit_token_with_comment(p, .Dot_Dot_Dot_Token, node.pos, node)
				emit_expression(p, e, rule(parenthesize_expression_for_disallowed_comma))
			}
			return

		// Enum
		case .Enum_Member:
			d := node.data.(ast.Variable_Like)
			emit(p, d.name)
			emit_initializer(p, d.initializer, d.name.end, node, rule(parenthesize_expression_for_disallowed_comma))
			return

		case .Source_File:
			emit_source_file(p, node); return

		case .Not_Emitted_Statement, .Not_Emitted_Type_Element:
			return
		}
		if ast.is_expression(node) {
			hint = .Expression
			if p.handlers.substitute_node != nil {
				sub := p.handlers.substitute_node(p.handlers.user, hint, node)
				if sub != nil && sub != node {
					node = sub
					if p.current_paren_rule.fn != nil { node = apply_rule(p.current_paren_rule, node) }
				}
			}
		}
	}
	if hint == .Expression {
		#partial switch node.kind {
		case .Numeric_Literal, .Big_Int_Literal, .String_Literal, .Regular_Expression_Literal, .No_Substitution_Template_Literal:
			emit_literal(p, node, false); return
		case .Identifier:
			emit_identifier(p, node); return
		case .Private_Identifier:
			write_(p, get_text_of_node(p, node)); return
		case .Array_Literal_Expression:
			d := node.data.(ast.List_Node)
			prefer := d.multiline ? LF_PREFER_NEW_LINE : LF_NONE
			emit_expression_list(p, node, d.list, LF_ARRAY_LITERAL_EXPRESSION_ELEMENTS | prefer, rule(parenthesize_expression_for_disallowed_comma))
			return
		case .Object_Literal_Expression:
			emit_object_literal_expression(p, node); return
		case .Property_Access_Expression:
			emit_property_access_expression(p, node); return
		case .Element_Access_Expression:
			d := node.data.(ast.Access)
			emit_expression(p, d.expression, rule(parenthesize_left_side_of_access))
			emit(p, d.question_dot_token)
			emit_token_with_comment(p, .Open_Bracket_Token, d.expression.end, node)
			emit_expression(p, d.name)
			emit_token_with_comment(p, .Close_Bracket_Token, d.name.end, node)
			return
		case .Call_Expression:
			d := node.data.(ast.Call)
			indirect := .Indirect_Call in ast.get_internal_emit_flags(node)
			if indirect {
				write_punctuation(p, "(")
				write_literal(p, "0")
				write_punctuation(p, ",")
				write_space(p)
			}
			emit_expression(p, d.expression, rule(parenthesize_left_side_of_access))
			if indirect { write_punctuation(p, ")") }
			emit(p, d.question_dot_token)
			emit_type_arguments(p, node, d.type_arguments)
			emit_expression_list(p, node, d.arguments, LF_CALL_EXPRESSION_ARGUMENTS, rule(parenthesize_expression_for_disallowed_comma))
			return
		case .New_Expression:
			d := node.data.(ast.Call)
			emit_token_with_comment(p, .New_Keyword, node.pos, node)
			write_space(p)
			emit_expression(p, d.expression, rule(parenthesize_expression_of_new))
			emit_type_arguments(p, node, d.type_arguments)
			emit_expression_list(p, node, d.arguments, LF_NEW_EXPRESSION_ARGUMENTS, rule(parenthesize_expression_for_disallowed_comma))
			return
		case .Tagged_Template_Expression:
			d := node.data.(ast.Tagged_Template)
			indirect := .Indirect_Call in ast.get_internal_emit_flags(node)
			if indirect {
				write_punctuation(p, "(")
				write_literal(p, "0")
				write_punctuation(p, ",")
				write_space(p)
			}
			emit_expression(p, d.tag, rule(parenthesize_left_side_of_access))
			if indirect { write_punctuation(p, ")") }
			emit_type_arguments(p, node, d.type_arguments)
			write_space(p)
			emit_expression(p, d.template)
			return
		case .Type_Assertion_Expression:
			d := node.data.(ast.Pair)
			write_punctuation(p, "<")
			emit(p, d.first)
			write_punctuation(p, ">")
			emit_expression(p, d.second, rule(parenthesize_operand_of_prefix_unary))
			return
		case .Parenthesized_Expression:
			e := node.data.(ast.Single).child
			open_paren_pos := emit_token_with_comment(p, .Open_Paren_Token, node.pos, node)
			indented := write_line_separators_and_indent_before(p, e, node)
			emit_expression(p, e)
			write_line_separators_after(p, e, node)
			decrease_indent_if(p, indented)
			emit_token_with_comment(p, .Close_Paren_Token, e != nil ? e.end : open_paren_pos, node)
			return
		case .Function_Expression:
			generate_name_if_needed(p, node.data.(ast.Function_Like).name)
			emit_function_declaration_or_expression(p, node)
			return
		case .Arrow_Function:
			emit_modifier_list(p, node, node.data.(ast.Function_Like).modifiers)
			emit_signature_and_body(p, node, .Arrow, .Arrow)
			return
		case .Delete_Expression, .Type_Of_Expression, .Void_Expression, .Await_Expression:
			kw: Kind
			#partial switch node.kind {
			case .Delete_Expression: kw = .Delete_Keyword
			case .Type_Of_Expression: kw = .Type_Of_Keyword
			case .Void_Expression: kw = .Void_Keyword
			case: kw = .Await_Keyword
			}
			emit_token_with_comment(p, kw, node.pos, node)
			write_space(p)
			emit_expression(p, node.data.(ast.Single).child, rule(parenthesize_operand_of_prefix_unary))
			return
		case .Prefix_Unary_Expression:
			d := node.data.(ast.Single)
			write_token_text(p, d.op)
			if should_emit_whitespace_before_operand(node) { write_space(p) }
			emit_expression(p, d.child, rule(parenthesize_operand_of_prefix_unary))
			return
		case .Postfix_Unary_Expression:
			d := node.data.(ast.Single)
			emit_expression(p, d.child, rule(parenthesize_operand_of_postfix_unary))
			write_token_text(p, d.op)
			return
		case .Binary_Expression:
			emit_binary_expression(p, node); return
		case .Conditional_Expression:
			emit_conditional_expression(p, node); return
		case .Template_Expression:
			d := node.data.(ast.Template)
			emit(p, d.head)
			emit_list(p, node, d.spans, LF_TEMPLATE_EXPRESSION_SPANS)
			return
		case .Yield_Expression:
			d := node.data.(ast.Pair)
			emit_token_with_comment(p, .Yield_Keyword, node.pos, node)
			emit(p, d.first)
			if d.second != nil {
				write_space(p)
				emit_expression(p, parenthesize_expression_for_no_asi(p, d.second), rule(parenthesize_expression_for_no_asi_and_disallowed_comma_rule))
			}
			return
		case .Spread_Element:
			emit_token_with_comment(p, .Dot_Dot_Dot_Token, node.pos, node)
			emit_expression(p, node.data.(ast.Single).child, rule(parenthesize_expression_for_disallowed_comma))
			return
		case .Class_Expression:
			generate_name_if_needed(p, node.data.(ast.Class_Like).name)
			emit_class_declaration_or_expression(p, node)
			return
		case .Omitted_Expression:
			return
		case .As_Expression, .Satisfies_Expression:
			d := node.data.(ast.Pair)
			emit_expression(p, d.first)
			if d.second != nil {
				write_space(p)
				write_keyword(p, node.kind == .As_Expression ? "as" : "satisfies")
				write_space(p)
				emit(p, d.second)
			}
			return
		case .Non_Null_Expression:
			emit_expression(p, node.data.(ast.Single).child, rule(parenthesize_left_side_of_access))
			write_operator(p, "!")
			return
		case .Expression_With_Type_Arguments:
			emit_expression_with_type_arguments(p, node); return
		case .Meta_Property:
			d := node.data.(ast.Single)
			write_token(p, d.op, node.pos)
			write_punctuation(p, ".")
			emit(p, d.child)
			return
		case .Missing_Declaration:
			return
		case .Jsx_Element, .Jsx_Fragment:
			d := node.data.(ast.Jsx_Element)
			emit(p, d.opening)
			emit_list(p, node, d.children, LF_JSX_ELEMENT_OR_FRAGMENT_CHILDREN)
			emit(p, d.closing)
			return
		case .Jsx_Self_Closing_Element:
			d := node.data.(ast.Jsx_Opening)
			write_punctuation(p, "<")
			emit_jsx_tag_name(p, d.tag_name)
			emit_type_arguments(p, node, d.type_arguments)
			write_space(p)
			emit(p, d.attributes)
			write_punctuation(p, "/>")
			return
		case .Not_Emitted_Statement:
			return
		case .Partially_Emitted_Expression:
			e := node.data.(ast.Single).child
			flags := ast.get_emit_flags(node)
			if .No_Leading_Comments not_in flags && node.pos != e.pos {
				emit_trailing_comments_of_position(p, e.pos)
			}
			emit_expression(p, e)
			if .No_Trailing_Comments not_in flags && node.end != e.end {
				emit_leading_comments_of_position(p, e.end)
			}
			return
		case .Comma_List_Expression:
			emit_expression_list(p, node, node.data.(ast.List_Node).list, LF_COMMA_LIST_ELEMENTS)
			return
		}
	}
	if ast.is_keyword(node.kind) || ast.is_punctuation(node.kind) {
		write_token_node(p, node)
		return
	}
}

// ---------------------------------------------------------------------------

@(private)
emit_literal :: proc(p: ^Printer, node: ^Node, jsx_attribute_escape: bool) {
	text := get_literal_text_of_node(p, node, p.options.never_ascii_escape, jsx_attribute_escape)
	write_(p, text)
}

@(private)
emit_identifier :: proc(p: ^Printer, node: ^Node) {
	write_(p, get_text_of_node(p, node))
}

@(private)
emit_entity_name :: proc(p: ^Printer, node: ^Node) {
	if node.kind == .Identifier { emit_expression(p, node) } else { emit(p, node) }
}

@(private)
emit_type_parameter :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Type_Parameter)
	emit_modifier_list(p, node, d.modifiers)
	emit(p, d.name)
	if d.constraint != nil {
		write_space(p)
		write_keyword(p, "extends")
		write_space(p)
		emit(p, d.constraint)
	}
	if d.default_ != nil {
		write_space(p)
		write_operator(p, "=")
		write_space(p)
		emit(p, d.default_)
	}
}

@(private)
emit_parameter :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Variable_Like)
	emit_decorators_and_modifiers(p, node, d.modifiers, true)
	emit(p, d.dot_dot_dot_token)
	emit(p, d.name)
	emit(p, d.question_token)
	if node.parent != nil && node.parent.kind == .JSDoc_Function_Type && d.name == nil {
		emit(p, d.type)
	} else {
		emit_type_annotation(p, d.type)
	}
	pos := node.pos
	if d.type != nil {
		pos = d.type.end
	} else if d.question_token != nil {
		pos = d.question_token.end
	} else if d.name != nil {
		pos = d.name.end
	} else if d.modifiers != nil {
		pos = d.modifiers.end
	}
	emit_initializer(p, d.initializer, pos, node, rule(parenthesize_expression_for_disallowed_comma))
}

@(private)
emit_type_annotation :: proc(p: ^Printer, node: ^Node) {
	if node != nil {
		write_punctuation(p, ":")
		write_space(p)
		emit(p, node)
	}
}

@(private)
emit_initializer :: proc(p: ^Printer, node: ^Node, equal_comment_start_pos: int, container: ^Node, r: Paren_Rule = {}) {
	if node != nil {
		write_space(p)
		emit_token_with_comment(p, .Equals_Token, equal_comment_start_pos, container)
		write_space(p)
		emit_expression(p, node, r)
	}
}

@(private)
emit_with_leading_space :: proc(p: ^Printer, node: ^Node) {
	if node != nil {
		write_space(p)
		emit(p, node)
	}
}

@(private)
emit_expression_with_leading_space :: proc(p: ^Printer, node: ^Node, r: Paren_Rule = {}) {
	if node != nil {
		write_space(p)
		emit_expression(p, node, r)
	}
}

@(private)
emit_with_trailing_space :: proc(p: ^Printer, node: ^Node) {
	if node != nil {
		emit(p, node)
		write_space(p)
	}
}

@(private)
is_decorator :: #force_inline proc(n: ^Node) -> bool { return n.kind == .Decorator }

// emit_decorators_and_modifiers returns the position after the last modifier.
@(private)
emit_decorators_and_modifiers :: proc(p: ^Printer, node: ^Node, modifiers: ^Node_List, allow_decorators: bool) -> int {
	if modifiers != nil && len(modifiers.nodes) > 0 {
		all_modifiers := true
		all_decorators := true
		for m in modifiers.nodes {
			if is_decorator(m) { all_modifiers = false } else { all_decorators = false }
		}
		if all_modifiers { return emit_modifier_list(p, node, modifiers) }
		if all_decorators {
			if allow_decorators {
				emit_list(p, node, modifiers, LF_DECORATORS)
				last := modifiers.nodes[len(modifiers.nodes) - 1]
				return !position_is_synthesized(last.end) ? last.end : node.pos
			}
			return node.pos
		}
		last_mode := -1 // 0 modifiers, 1 decorators
		mode := -1
		start := 0
		pos := 0
		last_modifier: ^Node
		for start < len(modifiers.nodes) {
			for pos < len(modifiers.nodes) {
				last_modifier = modifiers.nodes[pos]
				mode = is_decorator(last_modifier) ? 1 : 0
				if last_mode == -1 {
					last_mode = mode
				} else if mode != last_mode {
					break
				}
				pos += 1
			}
			range_pos := -1
			range_end := -1
			if start == 0 { range_pos = modifiers.pos }
			if pos == len(modifiers.nodes) - 1 { range_end = modifiers.end }
			if last_mode == 0 || allow_decorators {
				emit_node_list_items(p, false, node, modifiers.nodes, last_mode == 0 ? LF_MODIFIERS : LF_DECORATORS, {}, start, pos - start, false, range_pos, range_end)
			}
			start = pos
			last_mode = mode
			pos += 1
		}
		if last_modifier != nil && !position_is_synthesized(last_modifier.end) {
			return last_modifier.end
		}
	}
	return node.pos
}

@(private)
emit_modifier_list :: proc(p: ^Printer, node: ^Node, modifiers: ^Node_List) -> int {
	emit_list(p, node, modifiers, LF_MODIFIERS)
	if modifiers != nil && len(modifiers.nodes) > 0 {
		last := modifiers.nodes[len(modifiers.nodes) - 1]
		if !position_is_synthesized(last.end) { return last.end }
	}
	return node.pos
}

@(private)
emit_type_arguments :: proc(p: ^Printer, parent: ^Node, type_arguments: ^Node_List) {
	emit_list(p, parent, type_arguments, LF_TYPE_ARGUMENTS, rule(parenthesize_leading_type_argument), first_rule_only = true)
}

@(private)
emit_type_parameters :: proc(p: ^Printer, parent: ^Node, type_parameters: ^Node_List) {
	emit_list(p, parent, type_parameters, LF_TYPE_PARAMETERS | (parent.kind == .Arrow_Function ? LF_ALLOW_TRAILING_COMMA : LF_NONE))
}

@(private)
can_emit_simple_arrow_head :: proc(parent: ^Node, parameters: ^Node_List) -> bool {
	if parameters == nil || len(parameters.nodes) != 1 { return false }
	parameter := parameters.nodes[0]
	if parameter.pos != parent.pos || parent.kind != .Arrow_Function { return false }
	fd := parent.data.(ast.Function_Like)
	if fd.type != nil { return false }
	if fd.modifiers != nil && len(fd.modifiers.nodes) > 0 { return false }
	if fd.type_parameters != nil && len(fd.type_parameters.nodes) > 0 { return false }
	pd := parameter.data.(ast.Variable_Like)
	if pd.modifiers != nil && len(pd.modifiers.nodes) > 0 { return false }
	return pd.dot_dot_dot_token == nil && pd.question_token == nil && pd.type == nil && pd.initializer == nil && pd.name != nil && pd.name.kind == .Identifier
}

@(private)
Sig_Head :: enum u8 { Signature, Function_Type, Arrow }
@(private)
Sig_Body :: enum u8 { Empty, Function, Function_Type, Arrow }

@(private)
emit_signature_and_body :: proc(p: ^Printer, node: ^Node, head: Sig_Head, body: Sig_Body) {
	d := node.data.(ast.Function_Like)
	indented := .Indented in ast.get_emit_flags(node)
	if indented { increase_indent(p) }
	push_name_generation_scope(p, node)
	if d.parameters != nil { for prm in d.parameters.nodes { generate_names(p, prm) } }
	switch head {
	case .Signature:
		emit_type_parameters(p, node, d.type_parameters)
		emit_list(p, node, d.parameters, LF_PARAMETERS)
		emit_type_annotation(p, d.type)
	case .Function_Type:
		emit_type_parameters(p, node, d.type_parameters)
		emit_parameters_for_arrow(p, node, d.parameters)
		write_space(p)
		write_punctuation(p, "=>")
	case .Arrow:
		emit_type_parameters(p, node, d.type_parameters)
		emit_parameters_for_arrow(p, node, d.parameters)
		emit_type_annotation(p, d.type)
		write_space(p)
		emit(p, d.equals_greater_than_token)
	}
	switch body {
	case .Empty:
		write_trailing_semicolon(p)
	case .Function:
		if d.body != nil { emit_block_function_body(p, d.body) } else { write_trailing_semicolon(p) }
	case .Function_Type:
		write_space(p)
		emit(p, d.type)
	case .Arrow:
		if d.body.kind == .Block {
			emit_block_function_body(p, d.body)
		} else {
			write_space(p)
			emit_expression(p, d.body, rule(parenthesize_concise_body_of_arrow_function))
		}
	}
	pop_name_generation_scope(p, node)
	if indented { decrease_indent(p) }
}

@(private)
emit_parameters_for_arrow :: proc(p: ^Printer, parent: ^Node, parameters: ^Node_List) {
	if can_emit_simple_arrow_head(parent, parameters) {
		emit_list(p, parent, parameters, LF_PARAMETERS & ~LF_PARENTHESIS)
	} else {
		emit_list(p, parent, parameters, LF_PARAMETERS)
	}
}

@(private)
should_emit_block_function_body_on_single_line :: proc(p: ^Printer, body: ^Node) -> bool {
	if .Single_Line in ast.get_emit_flags(body) { return true }
	d := body.data.(ast.List_Node)
	if d.multiline { return false }
	if !node_is_synthesized(body) && p.current_source_file != nil && !range_is_on_single_line(p, body) { return false }
	stmts := d.list != nil ? d.list.nodes : nil
	first: ^Node = len(stmts) > 0 ? stmts[0] : nil
	last: ^Node = len(stmts) > 0 ? stmts[len(stmts) - 1] : nil
	if get_leading_line_terminator_count(p, body, first, LF_PRESERVE_LINES) > 0 ||
	   get_closing_line_terminator_count(p, body, last, LF_PRESERVE_LINES, d.list != nil ? d.list.end : -1) > 0 {
		return false
	}
	previous: ^Node
	for s in stmts {
		if get_separating_line_terminator_count(p, previous, s, LF_PRESERVE_LINES) > 0 { return false }
		previous = s
	}
	return true
}

@(private)
emit_block_function_body :: proc(p: ^Printer, body: ^Node) {
	generate_names(p, body)
	write_space(p)
	write_punctuation(p, "{")
	increase_indent(p)
	single := should_emit_block_function_body_on_single_line(p, body)
	list := body.data.(ast.List_Node).list
	emit_body_with_detached_comments(p, body, list != nil ? list.pos : body.pos, list != nil ? list.end : body.end, emit_block_function_body_worker, single)
	decrease_indent(p)
	write_token(p, .Close_Brace_Token, list != nil ? list.end : body.end, body)
}

@(private)
emit_block_function_body_worker :: proc(p: ^Printer, body: ^Node, single_line: bool) {
	list := body.data.(ast.List_Node).list
	statement_offset := emit_prologue_directives(p, list)
	pos := writer_text_pos(p.writer)
	emit_helpers(p, body)
	if statement_offset == 0 && pos == writer_text_pos(p.writer) && single_line {
		decrease_indent(p)
		emit_list(p, body, list, LF_SINGLE_LINE_FUNCTION_BODY_STATEMENTS)
		increase_indent(p)
	} else {
		emit_list(p, body, list, LF_MULTI_LINE_FUNCTION_BODY_STATEMENTS, {}, statement_offset)
	}
}

@(private)
is_empty_block :: proc(p: ^Printer, block: ^Node) -> bool {
	list := block.data.(ast.List_Node).list
	return (list == nil || len(list.nodes) == 0) && (p.current_source_file == nil || node_is_synthesized(block) || range_end_on_same_line_as_range_start(p, block.end, block.pos))
}

@(private)
emit_block :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.List_Node)
	emit_block_statements(p, node, !d.multiline && is_empty_block(p, node))
}

@(private)
emit_block_statements :: proc(p: ^Printer, node: ^Node, force_single_line: bool) {
	list := node.data.(ast.List_Node).list
	emit_token_with_comment(p, .Open_Brace_Token, node.pos, node)
	format := force_single_line || .Single_Line in ast.get_emit_flags(node) ? LF_SINGLE_LINE_BLOCK_STATEMENTS : LF_MULTI_LINE_BLOCK_STATEMENTS
	emit_list(p, node, list, format)
	emit_token_with_comment(p, .Close_Brace_Token, list != nil ? list.end : node.end, node, format & LF_MULTI_LINE != 0)
}

@(private)
emit_embedded_statement :: proc(p: ^Printer, parent, node: ^Node) {
	if node.kind == .Block || .Single_Line in ast.get_emit_flags(parent) ||
	   p.preserve_source_newlines && get_leading_line_terminator_count(p, parent, node, LF_NONE) == 0 {
		write_space(p)
		emit(p, node)
	} else {
		write_line(p)
		increase_indent(p)
		if node.kind == .Empty_Statement {
			pipeline_emit(p, .Embedded_Statement, node, {})
		} else {
			emit(p, node)
		}
		decrease_indent(p)
	}
}

@(private)
emit_if_statement :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Triple)
	open_paren_pos := emit_token_with_comment(p, .If_Keyword, node.pos, node)
	write_space(p)
	emit_token_with_comment(p, .Open_Paren_Token, open_paren_pos, node)
	emit_expression(p, d.first)
	emit_token_with_comment(p, .Close_Paren_Token, d.first.end, node)
	emit_embedded_statement(p, node, d.second)
	if d.third != nil {
		write_line_or_space(p, node, d.second, d.third)
		emit_token_with_comment(p, .Else_Keyword, d.second.end, node)
		if d.third.kind == .If_Statement {
			write_space(p)
			emit(p, d.third)
		} else {
			emit_embedded_statement(p, node, d.third)
		}
	}
}

@(private)
emit_while_clause :: proc(p: ^Printer, node, expression: ^Node, start_pos: int) {
	open_paren_pos := emit_token_with_comment(p, .While_Keyword, start_pos, node)
	write_space(p)
	emit_token_with_comment(p, .Open_Paren_Token, open_paren_pos, node)
	emit_expression(p, expression)
	emit_token_with_comment(p, .Close_Paren_Token, expression.end, node)
}

@(private)
emit_for_binding :: proc(p: ^Printer, node: ^Node) {
	if node != nil {
		if node.kind == .Variable_Declaration_List { emit(p, node) } else { emit_expression(p, node) }
	}
}

@(private)
emit_for_statement :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.For_Like)
	open_paren_pos := emit_token_with_comment(p, .For_Keyword, node.pos, node)
	write_space(p)
	pos := emit_token_with_comment(p, .Open_Paren_Token, open_paren_pos, node)
	emit_for_binding(p, d.initializer)
	pos = emit_token_with_comment(p, .Semicolon_Token, d.initializer != nil ? d.initializer.end : pos, node)
	emit_expression_with_leading_space(p, d.condition)
	pos = emit_token_with_comment(p, .Semicolon_Token, d.condition != nil ? d.condition.end : pos, node)
	emit_expression_with_leading_space(p, d.incrementor)
	emit_token_with_comment(p, .Close_Paren_Token, d.incrementor != nil ? d.incrementor.end : pos, node)
	emit_embedded_statement(p, node, d.statement)
}

@(private)
emit_for_in_or_of_statement :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.For_Like)
	open_paren_pos := emit_token_with_comment(p, .For_Keyword, node.pos, node)
	write_space(p)
	if node.kind == .For_Of_Statement { emit_with_trailing_space(p, d.await_modifier) }
	emit_token_with_comment(p, .Open_Paren_Token, open_paren_pos, node)
	emit_for_binding(p, d.initializer)
	write_space(p)
	emit_token_with_comment(p, node.kind == .For_Of_Statement ? .Of_Keyword : .In_Keyword, d.initializer.end, node)
	write_space(p)
	emit_expression(p, d.condition)
	emit_token_with_comment(p, .Close_Paren_Token, d.condition.end, node)
	emit_embedded_statement(p, node, d.statement)
}

@(private)
emit_variable_declaration_list :: proc(p: ^Printer, node: ^Node) {
	f := node.flags & ast.BLOCK_SCOPED_FLAGS
	if f == ast.AWAIT_USING_FLAGS {
		write_keyword(p, "await")
		write_space(p)
		write_keyword(p, "using")
	} else {
		head := "var"
		if f == {.Let} {
			head = "let"
		} else if f == {.Const} {
			head = "const"
		} else if f == {.Using} {
			head = "using"
		}
		write_keyword(p, head)
	}
	write_space(p)
	emit_list(p, node, node.data.(ast.List_Node).list, LF_VARIABLE_DECLARATION_LIST)
}

@(private)
emit_function_declaration_or_expression :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Function_Like)
	emit_decorators_and_modifiers(p, node, d.modifiers, false)
	write_keyword(p, "function")
	emit(p, d.asterisk_token)
	write_space(p)
	emit_identifier_name(p, d.name)
	emit_signature_and_body(p, node, .Signature, .Function)
}

@(private)
move_range_past_modifiers_pos :: proc(node: ^Node, modifiers: ^Node_List) -> int {
	if modifiers != nil && len(modifiers.nodes) > 0 {
		last := modifiers.nodes[len(modifiers.nodes) - 1]
		if !position_is_synthesized(last.end) { return last.end }
	}
	return node.pos
}

@(private)
emit_class_declaration_or_expression :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Class_Like)
	emit_decorators_and_modifiers(p, node, d.modifiers, true)
	emit_token_with_comment(p, .Class_Keyword, move_range_past_modifiers_pos(node, d.modifiers), node)
	if d.name != nil {
		write_space(p)
		emit_identifier_name(p, d.name)
	}
	indented := .Indented in ast.get_emit_flags(node)
	if indented { increase_indent(p) }
	emit_type_parameters(p, node, d.type_parameters)
	emit_list(p, node, d.heritage_clauses, LF_CLASS_HERITAGE_CLAUSES)
	write_space(p)
	write_punctuation(p, "{")
	push_name_generation_scope(p, node)
	generate_member_names_list(p, d.members)
	emit_list(p, node, d.members, LF_CLASS_MEMBERS)
	pop_name_generation_scope(p, node)
	write_punctuation(p, "}")
	if indented { decrease_indent(p) }
}

@(private)
emit_interface_declaration :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Class_Like)
	emit_decorators_and_modifiers(p, node, d.modifiers, false)
	write_keyword(p, "interface")
	write_space(p)
	emit(p, d.name)
	emit_type_parameters(p, node, d.type_parameters)
	emit_list(p, node, d.heritage_clauses, LF_HERITAGE_CLAUSES)
	write_space(p)
	write_punctuation(p, "{")
	push_name_generation_scope(p, node)
	generate_member_names_list(p, d.members)
	emit_list(p, node, d.members, LF_INTERFACE_MEMBERS)
	pop_name_generation_scope(p, node)
	write_punctuation(p, "}")
}

@(private)
emit_module_declaration :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Declaration)
	emit_decorators_and_modifiers(p, node, d.modifiers, false)
	if .Global_Augmentation not_in node.flags {
		write_keyword(p, .Namespace in node.flags ? "namespace" : "module")
		write_space(p)
	}
	emit(p, d.name)
	body := d.body
	if body == nil {
		write_trailing_semicolon(p)
		return
	}
	for body != nil && body.kind == .Module_Declaration {
		bd := body.data.(ast.Declaration)
		write_punctuation(p, ".")
		emit(p, bd.name)
		body = bd.body
	}
	write_space(p)
	emit(p, body)
}

@(private)
emit_import_equals_declaration :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Declaration)
	emit_decorators_and_modifiers(p, node, d.modifiers, false)
	emit_token_with_comment(p, .Import_Keyword, d.modifiers != nil ? d.modifiers.end : node.pos, node)
	write_space(p)
	if d.is_type_only {
		emit_token_with_comment(p, .Type_Keyword, node.pos, node)
		write_space(p)
	}
	emit(p, d.name)
	write_space(p)
	emit_token_with_comment(p, .Equals_Token, d.name.end, node)
	write_space(p)
	if d.body.kind == .Identifier { emit_expression(p, d.body) } else { emit(p, d.body) }
	write_trailing_semicolon(p)
}

@(private)
emit_import_declaration :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Module_Import_Export)
	emit_decorators_and_modifiers(p, node, d.modifiers, false)
	emit_token_with_comment(p, .Import_Keyword, d.modifiers != nil ? d.modifiers.end : node.pos, node)
	write_space(p)
	if d.clause != nil {
		emit(p, d.clause)
		write_space(p)
		emit_token_with_comment(p, .From_Keyword, d.clause.end, node)
		write_space(p)
	}
	emit_expression(p, d.module_specifier)
	if d.attributes != nil { emit_with_leading_space(p, d.attributes) }
	write_trailing_semicolon(p)
}

@(private)
emit_export_assignment :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Statement_Like)
	next_pos := emit_token_with_comment(p, .Export_Keyword, node.pos, node)
	write_space(p)
	if d.is_export_equals {
		emit_token_with_comment(p, .Equals_Token, next_pos, node)
	} else {
		emit_token_with_comment(p, .Default_Keyword, next_pos, node)
	}
	write_space(p)
	emit_expression(p, d.child, d.is_export_equals ? rule(parenthesize_right_side_of_binary, .Equals_Token) : rule(parenthesize_expression_of_export_default))
	write_trailing_semicolon(p)
}

@(private)
emit_export_declaration :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Module_Import_Export)
	emit_decorators_and_modifiers(p, node, d.modifiers, false)
	next_pos := emit_token_with_comment(p, .Export_Keyword, node.pos, node)
	write_space(p)
	if d.is_type_only {
		next_pos = emit_token_with_comment(p, .Type_Keyword, next_pos, node)
		write_space(p)
	}
	if d.clause != nil {
		emit(p, d.clause)
	} else {
		next_pos = emit_token_with_comment(p, .Asterisk_Token, next_pos, node)
	}
	if d.module_specifier != nil {
		write_space(p)
		from_pos := d.clause != nil ? d.clause.end : next_pos
		emit_token_with_comment(p, .From_Keyword, from_pos, node)
		write_space(p)
		emit_expression(p, d.module_specifier)
	}
	if d.attributes != nil { emit_with_leading_space(p, d.attributes) }
	write_trailing_semicolon(p)
}

@(private)
emit_import_type_node_attributes :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.List_Node)
	write_punctuation(p, "{")
	write_space(p)
	write_keyword(p, d.op == .Assert_Keyword ? "assert" : "with")
	write_punctuation(p, ":")
	write_space(p)
	emit_list(p, node, d.list, LF_IMPORT_ATTRIBUTES)
	write_space(p)
	write_punctuation(p, "}")
}

@(private)
emit_import_type_node :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Import_Type)
	if d.is_type_of {
		write_keyword(p, "typeof")
		write_space(p)
	}
	write_keyword(p, "import")
	write_punctuation(p, "(")
	emit(p, d.argument)
	if d.attributes != nil {
		write_punctuation(p, ",")
		write_space(p)
		pipeline_emit(p, .Import_Type_Node_Attributes, d.attributes, {})
	}
	write_punctuation(p, ")")
	if d.qualifier != nil {
		write_punctuation(p, ".")
		emit(p, d.qualifier)
	}
	emit_type_arguments(p, node, d.type_arguments)
}

@(private)
emit_mapped_type :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Mapped_Type)
	flags := ast.get_emit_flags(node)
	write_punctuation(p, "{")
	if .Single_Line in flags {
		write_space(p)
	} else {
		write_line(p)
		increase_indent(p)
	}
	if d.readonly_token != nil {
		emit(p, d.readonly_token)
		if d.readonly_token.kind != .Readonly_Keyword { write_keyword(p, "readonly") }
		write_space(p)
	}
	write_punctuation(p, "[")
	pipeline_emit(p, .Mapped_Type_Parameter, d.type_parameter, {})
	if d.name_type != nil {
		write_space(p)
		write_keyword(p, "as")
		write_space(p)
		emit(p, d.name_type)
	}
	write_punctuation(p, "]")
	if d.question_token != nil {
		emit(p, d.question_token)
		if d.question_token.kind != .Question_Token { write_punctuation(p, "?") }
	}
	write_punctuation(p, ":")
	write_space(p)
	emit(p, d.type)
	write_trailing_semicolon(p)
	if .Single_Line in flags {
		write_space(p)
	} else {
		write_line(p)
		decrease_indent(p)
	}
	emit_list(p, node, d.members, LF_PRESERVE_LINES)
	write_punctuation(p, "}")
}

@(private)
emit_expression_with_type_arguments :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Type_Reference)
	emit_expression(p, d.name, rule(parenthesize_left_side_of_access))
	emit_type_arguments(p, node, d.type_arguments)
}

@(private)
emit_object_literal_expression :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.List_Node)
	push_name_generation_scope(p, node)
	generate_member_names_list(p, d.list)
	indented := .Indented in ast.get_emit_flags(node)
	if indented { increase_indent(p) }
	prefer := d.multiline ? LF_PREFER_NEW_LINE : LF_NONE
	allow_trailing_comma := p.current_source_file != nil && !p.current_source_file.is_json ? LF_ALLOW_TRAILING_COMMA : LF_NONE
	emit_list(p, node, d.list, LF_OBJECT_LITERAL_EXPRESSION_PROPERTIES | allow_trailing_comma | prefer)
	if indented { decrease_indent(p) }
	pop_name_generation_scope(p, node)
}

@(private)
emit_property_access_expression :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Access)
	emit_expression(p, d.expression, rule(parenthesize_left_side_of_access))
	token := d.question_dot_token
	dot: Node
	if token == nil {
		dot = Node{kind = .Dot_Token, pos = d.expression.end, end = d.name.pos}
		token = &dot
	}
	lines_before_dot := get_lines_between_nodes(p, node, d.expression, token)
	lines_after_dot := get_lines_between_nodes(p, node, token, d.name)
	write_lines_and_indent(p, lines_before_dot, false)
	should_emit_dot_dot := token.kind != .Question_Dot_Token && may_need_dot_dot_for_property_access(p, d.expression) &&
		!writer_has_trailing_comment(p.writer) && !writer_has_trailing_whitespace(p.writer)
	if should_emit_dot_dot { write_punctuation(p, ".") }
	if d.question_dot_token != nil {
		emit(p, token)
	} else {
		emit_token_with_comment(p, token.kind, d.expression.end, node)
	}
	write_lines_and_indent(p, lines_after_dot, false)
	emit(p, d.name)
	decrease_indent_if(p, lines_before_dot, lines_after_dot)
}

@(private)
skip_partially_emitted_expressions :: proc(n: ^Node) -> ^Node {
	n := n
	for n.kind == .Partially_Emitted_Expression { n = n.data.(ast.Single).child }
	return n
}

@(private)
may_need_dot_dot_for_property_access :: proc(p: ^Printer, expression: ^Node) -> bool {
	e := skip_partially_emitted_expressions(expression)
	if e.kind == .Numeric_Literal {
		text := get_literal_text_of_node(p, e, true, false)
		flags := transmute(scanner.Token_Flags)e.data.(ast.Literal).token_flags
		with_specifier := flags & {.Hex_Specifier, .Binary_Specifier, .Octal_Specifier} != {}
		return !with_specifier && !strings.contains(text, ".") && !strings.contains(text, "E") && !strings.contains(text, "e")
	} else if e.kind == .Property_Access_Expression || e.kind == .Element_Access_Expression {
		if v, ok := ast.get_constant_value(e).(f64); ok {
			return v >= 0 && v == f64(i64(v)) && v < 1e300
		}
	}
	return false
}

@(private)
should_emit_whitespace_before_operand :: proc(node: ^Node) -> bool {
	d := node.data.(ast.Single)
	operand := d.child
	if operand.kind != .Prefix_Unary_Expression { return false }
	op := operand.data.(ast.Single).op
	return d.op == .Plus_Token && (op == .Plus_Token || op == .Plus_Plus_Token) ||
		d.op == .Minus_Token && (op == .Minus_Token || op == .Minus_Minus_Token)
}

@(private)
emit_binary_expression :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Binary)
	op := d.operator_token.kind
	emit_expression(p, d.left, rule(parenthesize_left_side_of_binary, op))
	is_comma_operator := op != .Comma_Token
	lines_before := get_lines_between_nodes(p, node, d.left, d.operator_token)
	lines_after := get_lines_between_nodes(p, node, d.operator_token, d.right)
	write_lines_and_indent(p, lines_before, is_comma_operator)
	emit_leading_comments_of_position(p, d.operator_token.pos)
	write_token_node(p, d.operator_token)
	emit_trailing_comments_of_position(p, d.operator_token.end, true)
	write_lines_and_indent(p, lines_after, true)
	emit_expression(p, d.right, rule(parenthesize_right_side_of_binary, op))
	decrease_indent_if(p, lines_before, lines_after)
}

@(private)
emit_conditional_expression :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Conditional_Expression)
	lines_before_question := get_lines_between_nodes(p, node, d.condition, d.question_token)
	lines_after_question := get_lines_between_nodes(p, node, d.question_token, d.when_true)
	lines_before_colon := get_lines_between_nodes(p, node, d.when_true, d.colon_token)
	lines_after_colon := get_lines_between_nodes(p, node, d.colon_token, d.when_false)
	emit_expression(p, d.condition, rule(parenthesize_condition_of_conditional_expression))
	write_lines_and_indent(p, lines_before_question, true)
	emit(p, d.question_token)
	write_lines_and_indent(p, lines_after_question, true)
	emit_expression(p, d.when_true, rule(parenthesize_branch_of_conditional_expression))
	decrease_indent_if(p, lines_before_question, lines_after_question)
	write_lines_and_indent(p, lines_before_colon, true)
	emit(p, d.colon_token)
	write_lines_and_indent(p, lines_after_colon, true)
	emit_expression(p, d.when_false, rule(parenthesize_branch_of_conditional_expression))
	decrease_indent_if(p, lines_before_colon, lines_after_colon)
}

@(private)
emit_case_or_default_clause_rest :: proc(p: ^Printer, parent: ^Node, statements: ^Node_List, colon_pos: int) {
	n := statements != nil ? len(statements.nodes) : 0
	emit_as_single := n == 1 && (p.current_source_file == nil || node_is_synthesized(parent) || node_is_synthesized(statements.nodes[0]) ||
		range_start_positions_on_same_line(p, parent, statements.nodes[0]))
	format := LF_CASE_OR_DEFAULT_CLAUSE_STATEMENTS
	if emit_as_single {
		write_token(p, .Colon_Token, colon_pos, parent)
		write_space(p)
		format &= ~(LF_MULTI_LINE | LF_INDENTED)
	} else {
		emit_token_with_comment(p, .Colon_Token, colon_pos, parent)
	}
	emit_list(p, parent, statements, format)
}

@(private)
emit_jsx_opening_element_or_fragment :: proc(p: ^Printer, node: ^Node) {
	write_punctuation(p, "<")
	if node.kind == .Jsx_Opening_Element {
		d := node.data.(ast.Jsx_Opening)
		indented := write_line_separators_and_indent_before(p, d.tag_name, node)
		emit_jsx_tag_name(p, d.tag_name)
		emit_type_arguments(p, node, d.type_arguments)
		props := d.attributes.data.(ast.List_Node).list
		if props != nil && len(props.nodes) > 0 { write_space(p) }
		emit(p, d.attributes)
		write_line_separators_after(p, d.attributes, node)
		decrease_indent_if(p, indented)
	}
	write_punctuation(p, ">")
}

@(private)
emit_jsx_tag_name :: proc(p: ^Printer, node: ^Node) {
	if node.kind == .Identifier { emit_expression(p, node) } else { emit(p, node) }
}

@(private)
has_comments_at_position :: proc(p: ^Printer, pos: int) -> bool {
	text := p.current_source_file != nil ? p.current_source_file.text : ""
	t := scanner.get_trailing_comment_ranges(text, pos + 1, context.temp_allocator)
	if len(t) > 0 { return true }
	l := scanner.get_leading_comment_ranges(text, pos + 1, context.temp_allocator)
	return len(l) > 0
}

@(private)
emit_jsx_expression :: proc(p: ^Printer, node: ^Node) {
	d := node.data.(ast.Pair)
	if d.second != nil || (!p.comments_disabled && !node_is_synthesized(node) && has_comments_at_position(p, node.pos)) {
		is_multiline := p.current_source_file != nil && !node_is_synthesized(node) && line_of(p, node.pos) != line_of(p, node.end)
		if is_multiline { writer_increase_indent(p.writer) }
		end := emit_token_with_comment(p, .Open_Brace_Token, node.pos, node)
		emit(p, d.first)
		emit_expression(p, d.second)
		emit_token_with_comment(p, .Close_Brace_Token, d.second != nil ? d.second.end : end, node)
		if is_multiline { writer_decrease_indent(p.writer) }
	}
}

@(private)
emit_source_file :: proc(p: ^Printer, node: ^Node) {
	write_line(p)
	statements := node.data.(ast.Source_File_Data).statements
	n := statements != nil ? len(statements.nodes) : 0
	should_emit_detached := n == 0 || !ast.is_prologue_directive(statements.nodes[0]) || node_is_synthesized(statements.nodes[0])
	if should_emit_detached {
		emit_body_with_detached_comments(p, node, statements != nil ? statements.pos : 0, statements != nil ? statements.end : 0, emit_source_file_worker)
		return
	}
	emit_source_file_worker(p, node, false)
}

@(private)
emit_source_file_worker :: proc(p: ^Printer, node: ^Node, _: bool) {
	statements := node.data.(ast.Source_File_Data).statements
	push_name_generation_scope(p, node)
	if statements != nil { for s in statements.nodes { generate_names(p, s) } }
	emit_helpers(p, node)
	index := -1
	if statements != nil {
		for s, i in statements.nodes {
			if !ast.is_prologue_directive(s) { index = i; break }
		}
	}
	emit_triple_slash_directives_if_needed(p, node)
	n := statements != nil ? len(statements.nodes) : 0
	emit_list(p, node, statements, LF_MULTI_LINE, {}, index == -1 ? n : index)
	pop_name_generation_scope(p, node)
}

@(private)
emit_triple_slash_directives_if_needed :: proc(p: ^Printer, node: ^Node) {
	sf := node.data.(ast.Source_File_Data).file
	if sf == nil || !sf.is_declaration_file { return }
	if sf.has_no_default_lib {
		write_comment(p, `/// <reference no-default-lib="true"/>`)
		write_line(p)
	}
	if sf.module_name != "" {
		write_comment(p, strings.concatenate({`/// <amd-module name="`, sf.module_name, `" />`}, context.temp_allocator))
		write_line(p)
	}
	for dep in sf.amd_dependencies {
		if dep.name != "" {
			write_comment(p, strings.concatenate({`/// <amd-dependency name="`, dep.name, `" path="`, dep.path, `" />`}, context.temp_allocator))
		} else {
			write_comment(p, strings.concatenate({`/// <amd-dependency path="`, dep.path, `" />`}, context.temp_allocator))
		}
		write_line(p)
	}
	write_directives :: proc(p: ^Printer, kind: string, directives: []ast.File_Reference) {
		for d in directives {
			mode := ""
			#partial switch d.resolution_mode {
			case .ES_Next: mode = `resolution-mode="import" `
			case .Common_JS: mode = `resolution-mode="require" `
			}
			preserve := d.preserve ? `preserve="true" ` : ""
			write_comment(p, strings.concatenate({"/// <reference ", kind, `="`, d.file_name, `" `, mode, preserve, "/>"}, context.temp_allocator))
			write_line(p)
		}
	}
	write_directives(p, "path", sf.referenced_files[:])
	write_directives(p, "types", sf.type_reference_directives[:])
	write_directives(p, "lib", sf.lib_reference_directives[:])
}

// ---------------------------------------------------------------------------
// parenthesizeExpressionForNoAsi (printer-local)

@(private)
will_emit_leading_new_line :: proc(p: ^Printer, node: ^Node) -> bool {
	if p.current_source_file == nil { return false }
	if node.pos >= 0 {
		ranges := scanner.get_leading_comment_ranges(p.current_source_file.text, node.pos, context.temp_allocator)
		if len(ranges) > 0 {
			parse_node := ast.get_parse_tree_node(node)
			if parse_node != nil && parse_node.parent != nil && parse_node.parent.kind == .Parenthesized_Expression { return true }
		}
		for c in ranges { if !c.multi_line || c.has_trailing_newline { return true } }
	}
	for c in ast.get_synthetic_leading_comments(node) {
		if c.kind == .Single_Line_Comment_Trivia || c.has_trailing_new_line { return true }
	}
	if node.kind == .Partially_Emitted_Expression {
		e := node.data.(ast.Single).child
		if node.pos != e.pos && e.pos >= 0 {
			for c in scanner.get_trailing_comment_ranges(p.current_source_file.text, e.pos, context.temp_allocator) {
				if !c.multi_line || c.has_trailing_newline { return true }
			}
		}
		return will_emit_leading_new_line(p, e)
	}
	return false
}

@(private)
parenthesize_expression_for_no_asi :: proc(p: ^Printer, node: ^Node) -> ^Node {
	if p.comments_disabled { return node }
	#partial switch node.kind {
	case .Partially_Emitted_Expression:
		if will_emit_leading_new_line(p, node) {
			parse_node := ast.get_parse_tree_node(node)
			if parse_node != nil && parse_node.kind == .Parenthesized_Expression {
				parens := create_parenthesized_expression(node.data.(ast.Single).child)
				ast.set_original_node(parens, node)
				parens.pos, parens.end = parse_node.pos, parse_node.end
				return parens
			}
			return create_parenthesized_expression(node)
		}
		return update_single(node, parenthesize_expression_for_no_asi(p, node.data.(ast.Single).child))
	case .Property_Access_Expression, .Element_Access_Expression:
		d := node.data.(ast.Access)
		e := parenthesize_expression_for_no_asi(p, d.expression)
		if e == d.expression { return node }
		d.expression = e
		return clone_with_data(node, d)
	case .Call_Expression:
		d := node.data.(ast.Call)
		e := parenthesize_expression_for_no_asi(p, d.expression)
		if e == d.expression { return node }
		d.expression = e
		return clone_with_data(node, d)
	case .Tagged_Template_Expression:
		d := node.data.(ast.Tagged_Template)
		e := parenthesize_expression_for_no_asi(p, d.tag)
		if e == d.tag { return node }
		d.tag = e
		return clone_with_data(node, d)
	case .Postfix_Unary_Expression, .Non_Null_Expression:
		return update_single(node, parenthesize_expression_for_no_asi(p, node.data.(ast.Single).child))
	case .Binary_Expression:
		d := node.data.(ast.Binary)
		e := parenthesize_expression_for_no_asi(p, d.left)
		if e == d.left { return node }
		d.left = e
		return clone_with_data(node, d)
	case .Conditional_Expression:
		d := node.data.(ast.Conditional_Expression)
		e := parenthesize_expression_for_no_asi(p, d.condition)
		if e == d.condition { return node }
		d.condition = e
		return clone_with_data(node, d)
	case .As_Expression, .Satisfies_Expression:
		d := node.data.(ast.Pair)
		e := parenthesize_expression_for_no_asi(p, d.first)
		if e == d.first { return node }
		d.first = e
		return clone_with_data(node, d)
	}
	return node
}

// The no-ASI rules are applied by the printer before emit; as list rules
// they are identity (the printer's own instance is used above).
@(private)
parenthesize_expression_for_no_asi_rule :: proc(n: ^Node, _: Kind) -> ^Node { return n }

@(private)
parenthesize_expression_for_no_asi_and_disallowed_comma_rule :: proc(n: ^Node, _: Kind) -> ^Node {
	return parenthesize_expression_for_disallowed_comma(n, .Unknown)
}

@(private)
update_single :: proc(node: ^Node, child: ^Node) -> ^Node {
	d := node.data.(ast.Single)
	if d.child == child { return node }
	d.child = child
	return clone_with_data(node, d)
}

// clone_with_data: a synthesized copy of `node` with new data, as TS
// update functions do (setOriginalNode + setTextRange).
clone_with_data :: proc(node: ^Node, data: ast.Node_Data) -> ^Node {
	n := new(Node)
	n.kind = node.kind
	n.flags = node.flags | {.Synthesized}
	n.pos, n.end = node.pos, node.end
	n.data = data
	n.parent = node.parent
	ast.set_original_node(n, node)
	return n
}
