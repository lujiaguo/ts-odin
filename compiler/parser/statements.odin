package parser

import "../ast"
import diag "../diagnostics"
import "../scanner"

// ---------------------------------------------------------------------------
// Statement classification

is_start_of_statement :: proc(p: ^Parser) -> bool {
	#partial switch token(p) {
	case .At_Token, .Semicolon_Token, .Open_Brace_Token, .Var_Keyword, .Let_Keyword, .Using_Keyword,
	     .Function_Keyword, .Class_Keyword, .Enum_Keyword, .If_Keyword, .Do_Keyword, .While_Keyword,
	     .For_Keyword, .Continue_Keyword, .Break_Keyword, .Return_Keyword, .With_Keyword,
	     .Switch_Keyword, .Throw_Keyword, .Try_Keyword, .Debugger_Keyword, .Catch_Keyword,
	     .Finally_Keyword:
		return true
	case .Import_Keyword:
		return is_start_of_declaration(p) || look_ahead(p, next_token_is_open_paren_or_less_than_or_dot)
	case .Const_Keyword, .Export_Keyword:
		return is_start_of_declaration(p)
	case .Async_Keyword, .Declare_Keyword, .Interface_Keyword, .Module_Keyword, .Namespace_Keyword,
	     .Type_Keyword, .Global_Keyword:
		return true
	case .Accessor_Keyword, .Public_Keyword, .Private_Keyword, .Protected_Keyword, .Static_Keyword,
	     .Readonly_Keyword:
		return is_start_of_declaration(p) || !look_ahead(p, next_token_is_identifier_or_keyword_on_same_line)
	}
	return is_start_of_expression(p)
}

is_start_of_declaration :: proc(p: ^Parser) -> bool {
	return look_ahead(p, is_declaration)
}

is_declaration :: proc(p: ^Parser) -> bool {
	for {
		#partial switch token(p) {
		case .Var_Keyword, .Let_Keyword, .Const_Keyword, .Function_Keyword, .Class_Keyword, .Enum_Keyword:
			return true
		case .Using_Keyword:
			return is_using_declaration(p)
		case .Await_Keyword:
			return is_await_using_declaration(p)
		case .Interface_Keyword, .Type_Keyword:
			return next_token_is_identifier_on_same_line(p)
		case .Module_Keyword, .Namespace_Keyword:
			return next_token_is_identifier_or_string_literal_on_same_line(p)
		case .Abstract_Keyword, .Accessor_Keyword, .Async_Keyword, .Declare_Keyword, .Private_Keyword,
		     .Protected_Keyword, .Public_Keyword, .Readonly_Keyword:
			previous := token(p)
			next_token(p)
			if has_preceding_line_break(p) { return false }
			if previous == .Declare_Keyword && token(p) == .Type_Keyword { return true }
			continue
		case .Global_Keyword:
			next_token(p)
			return token(p) == .Open_Brace_Token || token(p) == .Identifier || token(p) == .Export_Keyword
		case .Import_Keyword:
			next_token(p)
			t := token(p)
			return t == .String_Literal || t == .Asterisk_Token || t == .Open_Brace_Token || ast.is_identifier_or_keyword(t)
		case .Export_Keyword:
			current := next_token(p)
			if current == .Type_Keyword {
				current = look_ahead_kind(p, next_token)
			}
			#partial switch current {
			case .Equals_Token, .Asterisk_Token, .Open_Brace_Token, .Default_Keyword, .As_Keyword, .At_Token:
				return true
			}
			continue
		case .Static_Keyword:
			next_token(p)
			continue
		case:
			return false
		}
	}
}

is_let_declaration :: proc(p: ^Parser) -> bool {
	return look_ahead(p, next_token_is_binding_identifier_or_start_of_destructuring)
}

is_using_declaration :: proc(p: ^Parser) -> bool {
	return look_ahead(p, next_token_is_binding_identifier_or_start_of_destructuring_on_same_line_disallow_of)
}

is_await_using_declaration :: proc(p: ^Parser) -> bool {
	return look_ahead(p, next_is_using_keyword_then_binding_identifier_or_start_of_object_destructuring_on_same_line)
}

// ---------------------------------------------------------------------------
// Statements

parse_statement :: proc(p: ^Parser) -> ^Node {
	#partial switch token(p) {
	case .Semicolon_Token:
		return parse_empty_statement(p)
	case .Open_Brace_Token:
		return parse_block(p, false)
	case .Var_Keyword:
		return parse_variable_statement(p, node_pos(p), nil)
	case .Let_Keyword:
		if is_let_declaration(p) { return parse_variable_statement(p, node_pos(p), nil) }
	case .Await_Keyword:
		if is_await_using_declaration(p) { return parse_variable_statement(p, node_pos(p), nil) }
	case .Using_Keyword:
		if is_using_declaration(p) { return parse_variable_statement(p, node_pos(p), nil) }
	case .Function_Keyword:
		return parse_function_declaration(p, node_pos(p), nil)
	case .Class_Keyword:
		return parse_class_declaration_or_expression(p, node_pos(p), nil, .Class_Declaration)
	case .If_Keyword:
		return parse_if_statement(p)
	case .Do_Keyword:
		return parse_do_statement(p)
	case .While_Keyword:
		return parse_while_statement(p)
	case .For_Keyword:
		return parse_for_or_for_in_or_for_of_statement(p)
	case .Continue_Keyword:
		return parse_break_or_continue_statement(p, .Continue_Statement)
	case .Break_Keyword:
		return parse_break_or_continue_statement(p, .Break_Statement)
	case .Return_Keyword:
		return parse_return_statement(p)
	case .With_Keyword:
		return parse_with_statement(p)
	case .Switch_Keyword:
		return parse_switch_statement(p)
	case .Throw_Keyword:
		return parse_throw_statement(p)
	case .Try_Keyword, .Catch_Keyword, .Finally_Keyword:
		return parse_try_statement(p)
	case .Debugger_Keyword:
		return parse_debugger_statement(p)
	case .At_Token:
		return parse_declaration(p)
	case .Async_Keyword, .Interface_Keyword, .Type_Keyword, .Module_Keyword, .Namespace_Keyword,
	     .Declare_Keyword, .Const_Keyword, .Enum_Keyword, .Export_Keyword, .Import_Keyword,
	     .Private_Keyword, .Protected_Keyword, .Public_Keyword, .Abstract_Keyword, .Accessor_Keyword,
	     .Static_Keyword, .Readonly_Keyword, .Global_Keyword:
		if is_start_of_declaration(p) { return parse_declaration(p) }
	}
	return parse_expression_or_labeled_statement(p)
}

parse_empty_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Semicolon_Token)
	return finish(p, new_node(p, .Empty_Statement), pos)
}

parse_block :: proc(p: ^Parser, ignore_missing_open_brace: bool, message: Maybe(diag.Message) = nil) -> ^Node {
	pos := node_pos(p)
	open_brace_position := p.s.token_start
	open_brace_parsed := parse_expected(p, .Open_Brace_Token, message)
	if open_brace_parsed || ignore_missing_open_brace {
		multiline := has_preceding_line_break(p)
		statements := parse_list(p, .Block_Statements, parse_statement)
		parse_expected_matching_brackets(p, .Open_Brace_Token, .Close_Brace_Token, open_brace_parsed, open_brace_position)
		result := finish(p, new_node(p, .Block, ast.List_Node{list = statements, multiline = multiline}), pos)
		if token(p) == .Equals_Token {
			error_at_current_token(p, diag.Declaration_or_statement_expected_This_follows_a_block_of_statements_so_if_you_intended_to_write_a_destructuring_assignment_you_might_need_to_wrap_the_whole_assignment_in_parentheses)
			next_token(p)
		}
		return result
	}
	statements := create_missing_list(p)
	return finish(p, new_node(p, .Block, ast.List_Node{list = statements}), pos)
}

parse_block_proc :: proc(p: ^Parser) -> ^Node { return parse_block(p, false) }

parse_if_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .If_Keyword)
	open_pos := p.s.token_start
	open_parsed := parse_expected(p, .Open_Paren_Token)
	expression := allow_in_and(p, parse_expression)
	parse_expected_matching_brackets(p, .Open_Paren_Token, .Close_Paren_Token, open_parsed, open_pos)
	then_statement := parse_statement(p)
	else_statement: ^Node
	if parse_optional(p, .Else_Keyword) { else_statement = parse_statement(p) }
	return finish(p, new_node(p, .If_Statement, ast.Triple{expression, then_statement, else_statement}), pos)
}

parse_do_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Do_Keyword)
	statement := parse_statement(p)
	parse_expected(p, .While_Keyword)
	open_pos := p.s.token_start
	open_parsed := parse_expected(p, .Open_Paren_Token)
	expression := allow_in_and(p, parse_expression)
	parse_expected_matching_brackets(p, .Open_Paren_Token, .Close_Paren_Token, open_parsed, open_pos)
	// From: https://mail.mozilla.org/pipermail/es-discuss/2011-August/016188.html
	// 157 min --- All allen at wirfs-brock.com CONF --- "do{;}while(false)false" prohibited in
	// spec but allowed in consensus reality. Approved -- this is the de-facto standard whereby
	//  do;while(0)x will have a semicolon inserted before x.
	parse_optional(p, .Semicolon_Token)
	return finish(p, new_node(p, .Do_Statement, ast.Pair{first = statement, second = expression}), pos)
}

parse_while_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .While_Keyword)
	open_pos := p.s.token_start
	open_parsed := parse_expected(p, .Open_Paren_Token)
	expression := allow_in_and(p, parse_expression)
	parse_expected_matching_brackets(p, .Open_Paren_Token, .Close_Paren_Token, open_parsed, open_pos)
	statement := parse_statement(p)
	return finish(p, new_node(p, .While_Statement, ast.Pair{first = expression, second = statement}), pos)
}

parse_for_or_for_in_or_for_of_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .For_Keyword)
	await_token := parse_optional_token(p, .Await_Keyword)
	parse_expected(p, .Open_Paren_Token)

	initializer: ^Node
	if token(p) != .Semicolon_Token {
		t := token(p)
		if t == .Var_Keyword || t == .Let_Keyword || t == .Const_Keyword ||
		   (t == .Using_Keyword && look_ahead(p, next_token_is_binding_identifier_or_start_of_destructuring_on_same_line_disallow_of)) ||
		   (t == .Await_Keyword && look_ahead(p, next_is_using_keyword_then_binding_identifier_or_start_of_object_destructuring_on_same_line)) {
			initializer = parse_variable_declaration_list(p, true)
		} else {
			initializer = disallow_in_and(p, parse_expression)
		}
	}

	n: ^Node
	is_of := await_token != nil ? parse_expected(p, .Of_Keyword) : parse_optional(p, .Of_Keyword)
	if is_of {
		expression := allow_in_and(p, parse_assignment_expression_or_higher_allow_return_type)
		parse_expected(p, .Close_Paren_Token)
		n = new_node(p, .For_Of_Statement, ast.For_Like{await_modifier = await_token, initializer = initializer, condition = expression, statement = parse_statement(p)})
	} else if parse_optional(p, .In_Keyword) {
		expression := allow_in_and(p, parse_expression)
		parse_expected(p, .Close_Paren_Token)
		n = new_node(p, .For_In_Statement, ast.For_Like{initializer = initializer, condition = expression, statement = parse_statement(p)})
	} else {
		parse_expected(p, .Semicolon_Token)
		condition: ^Node
		if token(p) != .Semicolon_Token && token(p) != .Close_Paren_Token {
			condition = allow_in_and(p, parse_expression)
		}
		parse_expected(p, .Semicolon_Token)
		incrementor: ^Node
		if token(p) != .Close_Paren_Token {
			incrementor = allow_in_and(p, parse_expression)
		}
		parse_expected(p, .Close_Paren_Token)
		n = new_node(p, .For_Statement, ast.For_Like{initializer = initializer, condition = condition, incrementor = incrementor, statement = parse_statement(p)})
	}
	return finish(p, n, pos)
}

parse_break_or_continue_statement :: proc(p: ^Parser, kind: Kind) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, kind == .Break_Statement ? .Break_Keyword : .Continue_Keyword)
	label: ^Node
	if !can_parse_semicolon(p) { label = parse_identifier(p) }
	parse_semicolon(p)
	return finish(p, new_node(p, kind, ast.Single{child = label}), pos)
}

parse_return_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Return_Keyword)
	expression: ^Node
	if !can_parse_semicolon(p) { expression = allow_in_and(p, parse_expression) }
	parse_semicolon(p)
	return finish(p, new_node(p, .Return_Statement, ast.Single{child = expression}), pos)
}

parse_with_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .With_Keyword)
	open_pos := p.s.token_start
	open_parsed := parse_expected(p, .Open_Paren_Token)
	expression := allow_in_and(p, parse_expression)
	parse_expected_matching_brackets(p, .Open_Paren_Token, .Close_Paren_Token, open_parsed, open_pos)
	statement := with_context(p, {.In_With_Statement}, {}, parse_statement)
	return finish(p, new_node(p, .With_Statement, ast.Pair{first = expression, second = statement}), pos)
}

parse_case_clause :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Case_Keyword)
	expression := allow_in_and(p, parse_expression)
	parse_expected(p, .Colon_Token)
	statements := parse_list(p, .Switch_Clause_Statements, parse_statement)
	return finish(p, new_node(p, .Case_Clause, ast.Case_Clause{expression = expression, statements = statements}), pos)
}

parse_default_clause :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Default_Keyword)
	parse_expected(p, .Colon_Token)
	statements := parse_list(p, .Switch_Clause_Statements, parse_statement)
	return finish(p, new_node(p, .Default_Clause, ast.Case_Clause{statements = statements}), pos)
}

parse_case_or_default_clause :: proc(p: ^Parser) -> ^Node {
	return token(p) == .Case_Keyword ? parse_case_clause(p) : parse_default_clause(p)
}

parse_switch_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Switch_Keyword)
	parse_expected(p, .Open_Paren_Token)
	expression := allow_in_and(p, parse_expression)
	parse_expected(p, .Close_Paren_Token)
	block_pos := node_pos(p)
	parse_expected(p, .Open_Brace_Token)
	clauses := parse_list(p, .Switch_Clauses, parse_case_or_default_clause)
	parse_expected(p, .Close_Brace_Token)
	case_block := finish(p, new_node(p, .Case_Block, ast.List_Node{list = clauses}), block_pos)
	return finish(p, new_node(p, .Switch_Statement, ast.Pair{first = expression, second = case_block}), pos)
}

parse_throw_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Throw_Keyword)
	expression: ^Node
	if !has_preceding_line_break(p) {
		expression = allow_in_and(p, parse_expression)
	}
	if expression == nil {
		expression = finish(p, new_node(p, .Identifier, ast.Identifier{}), node_pos(p))
	}
	if !try_parse_semicolon(p) {
		parse_error_for_missing_semicolon_after(p, expression)
	}
	return finish(p, new_node(p, .Throw_Statement, ast.Single{child = expression}), pos)
}

parse_try_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Try_Keyword)
	try_block := parse_block(p, false)
	catch_clause: ^Node
	if token(p) == .Catch_Keyword { catch_clause = parse_catch_clause(p) }
	finally_block: ^Node
	if catch_clause == nil || token(p) == .Finally_Keyword {
		parse_expected(p, .Finally_Keyword, diag.catch_or_finally_expected)
		finally_block = parse_block(p, false)
	}
	return finish(p, new_node(p, .Try_Statement, ast.Triple{try_block, catch_clause, finally_block}), pos)
}

parse_catch_clause :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Catch_Keyword)
	variable_declaration: ^Node
	if parse_optional(p, .Open_Paren_Token) {
		variable_declaration = parse_variable_declaration(p, false)
		parse_expected(p, .Close_Paren_Token)
	}
	block := parse_block(p, false)
	return finish(p, new_node(p, .Catch_Clause, ast.Pair{first = variable_declaration, second = block}), pos)
}

parse_debugger_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Debugger_Keyword)
	parse_semicolon(p)
	return finish(p, new_node(p, .Debugger_Statement), pos)
}

parse_expression_or_labeled_statement :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	expression := allow_in_and(p, parse_expression)
	if expression.kind == .Identifier && parse_optional(p, .Colon_Token) {
		statement := parse_statement(p)
		return finish(p, new_node(p, .Labeled_Statement, ast.Pair{first = expression, second = statement}), pos)
	}
	if !try_parse_semicolon(p) {
		parse_error_for_missing_semicolon_after(p, expression)
	}
	return finish(p, new_node(p, .Expression_Statement, ast.Single{child = expression}), pos)
}


// ---------------------------------------------------------------------------
// Variable declarations

parse_variable_statement :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	declaration_list := parse_variable_declaration_list(p, false)
	parse_semicolon(p)
	return finish(p, new_node(p, .Variable_Statement, ast.Statement_Like{modifiers = modifiers, child = declaration_list}), pos)
}

can_follow_contextual_of_keyword :: proc(p: ^Parser) -> bool {
	return next_token_is_identifier(p) && next_token(p) == .Close_Paren_Token
}

parse_variable_declaration_list :: proc(p: ^Parser, in_for_statement_initializer: bool) -> ^Node {
	pos := node_pos(p)
	flags: ast.Node_Flags
	#partial switch token(p) {
	case .Var_Keyword:
	case .Let_Keyword:   flags = {.Let}
	case .Const_Keyword: flags = {.Const}
	case .Using_Keyword: flags = {.Using}
	case .Await_Keyword:
		flags = ast.AWAIT_USING_FLAGS
		next_token(p)
	}
	next_token(p)

	declarations: ^Node_List
	if token(p) == .Of_Keyword && look_ahead(p, can_follow_contextual_of_keyword) {
		declarations = create_missing_list(p)
	} else {
		saved := p.context_flags
		set_context(p, .Disallow_In, in_for_statement_initializer)
		declarations = parse_delimited_list(p, .Variable_Declarations,
			in_for_statement_initializer ? parse_variable_declaration_no_exclamation : parse_variable_declaration_allow_exclamation)
		p.context_flags = saved
	}
	n := finish(p, new_node(p, .Variable_Declaration_List, ast.List_Node{list = declarations}), pos)
	n.flags += flags
	return n
}

parse_variable_declaration_allow_exclamation :: proc(p: ^Parser) -> ^Node { return parse_variable_declaration(p, true) }
parse_variable_declaration_no_exclamation :: proc(p: ^Parser) -> ^Node { return parse_variable_declaration(p, false) }

parse_variable_declaration :: proc(p: ^Parser, allow_exclamation: bool) -> ^Node {
	pos := node_pos(p)
	name := parse_identifier_or_pattern(p, diag.Private_identifiers_are_not_allowed_in_variable_declarations)
	exclamation_token: ^Node
	if allow_exclamation && name.kind == .Identifier && token(p) == .Exclamation_Token && !has_preceding_line_break(p) {
		exclamation_token = parse_token_node(p)
	}
	type := parse_type_annotation(p)
	initializer: ^Node
	if !is_in_or_of_keyword(token(p)) { initializer = parse_initializer(p) }
	return finish(p, new_node(p, .Variable_Declaration, ast.Variable_Like{name = name, exclamation_token = exclamation_token, type = type, initializer = initializer}), pos)
}

parse_initializer :: proc(p: ^Parser) -> ^Node {
	return parse_optional(p, .Equals_Token) ? parse_assignment_expression_or_higher(p, true) : nil
}

parse_initializer_proc :: proc(p: ^Parser) -> ^Node { return parse_initializer(p) }

parse_type_annotation :: proc(p: ^Parser) -> ^Node {
	return parse_optional(p, .Colon_Token) ? parse_type(p) : nil
}

// ---------------------------------------------------------------------------
// Binding patterns

is_binding_identifier_or_private_identifier_or_pattern :: proc(p: ^Parser) -> bool {
	t := token(p)
	return t == .Open_Brace_Token || t == .Open_Bracket_Token || t == .Private_Identifier || is_binding_identifier(p)
}

parse_identifier_or_pattern :: proc(p: ^Parser, private_identifier_message: Maybe(diag.Message) = nil) -> ^Node {
	if token(p) == .Open_Bracket_Token { return parse_array_binding_pattern(p) }
	if token(p) == .Open_Brace_Token { return parse_object_binding_pattern(p) }
	return parse_binding_identifier(p, private_identifier_message)
}

parse_array_binding_element :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	if token(p) == .Comma_Token {
		return finish(p, new_node(p, .Omitted_Expression), pos)
	}
	dot_dot_dot := parse_optional_token(p, .Dot_Dot_Dot_Token)
	name := parse_identifier_or_pattern(p)
	initializer := parse_initializer(p)
	return finish(p, new_node(p, .Binding_Element, ast.Variable_Like{dot_dot_dot_token = dot_dot_dot, name = name, initializer = initializer}), pos)
}

parse_object_binding_element :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	dot_dot_dot := parse_optional_token(p, .Dot_Dot_Dot_Token)
	token_is_identifier := is_binding_identifier(p)
	property_name := parse_property_name(p)
	name: ^Node
	if token_is_identifier && token(p) != .Colon_Token {
		name = property_name
		property_name = nil
	} else {
		parse_expected(p, .Colon_Token)
		name = parse_identifier_or_pattern(p)
	}
	initializer := parse_initializer(p)
	return finish(p, new_node(p, .Binding_Element, ast.Variable_Like{dot_dot_dot_token = dot_dot_dot, property_name = property_name, name = name, initializer = initializer}), pos)
}

parse_object_binding_pattern :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Open_Brace_Token)
	saved := p.context_flags
	p.context_flags -= {.Disallow_In}
	elements := parse_delimited_list(p, .Object_Binding_Elements, parse_object_binding_element)
	p.context_flags = saved
	parse_expected(p, .Close_Brace_Token)
	return finish(p, new_node(p, .Object_Binding_Pattern, ast.List_Node{list = elements}), pos)
}

parse_array_binding_pattern :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Open_Bracket_Token)
	saved := p.context_flags
	p.context_flags -= {.Disallow_In}
	elements := parse_delimited_list(p, .Array_Binding_Elements, parse_array_binding_element)
	p.context_flags = saved
	parse_expected(p, .Close_Bracket_Token)
	return finish(p, new_node(p, .Array_Binding_Pattern, ast.List_Node{list = elements}), pos)
}

// ---------------------------------------------------------------------------
// Declarations

parse_declaration :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	modifiers := parse_modifiers(p, true)
	is_ambient := modifiers_has(modifiers, .Declare_Keyword)
	if is_ambient {
		for m in modifiers.nodes { m.flags += {.Ambient} }
		saved := p.context_flags
		p.context_flags += {.Ambient}
		result := parse_declaration_worker(p, pos, modifiers)
		p.context_flags = saved
		return result
	}
	return parse_declaration_worker(p, pos, modifiers)
}

modifiers_has :: proc(modifiers: ^Node_List, kind: Kind) -> bool {
	if modifiers == nil { return false }
	for m in modifiers.nodes {
		if m.kind == kind { return true }
	}
	return false
}

parse_declaration_worker :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	#partial switch token(p) {
	case .Var_Keyword, .Let_Keyword, .Const_Keyword, .Using_Keyword, .Await_Keyword:
		return parse_variable_statement(p, pos, modifiers)
	case .Function_Keyword:
		return parse_function_declaration(p, pos, modifiers)
	case .Class_Keyword:
		return parse_class_declaration_or_expression(p, pos, modifiers, .Class_Declaration)
	case .Interface_Keyword:
		return parse_interface_declaration(p, pos, modifiers)
	case .Type_Keyword:
		return parse_type_alias_declaration(p, pos, modifiers)
	case .Enum_Keyword:
		return parse_enum_declaration(p, pos, modifiers)
	case .Global_Keyword, .Module_Keyword, .Namespace_Keyword:
		return parse_module_declaration(p, pos, modifiers)
	case .Import_Keyword:
		return parse_import_declaration_or_import_equals_declaration(p, pos, modifiers)
	case .Export_Keyword:
		next_token(p)
		#partial switch token(p) {
		case .Default_Keyword, .Equals_Token:
			return parse_export_assignment(p, pos, modifiers)
		case .As_Keyword:
			return parse_namespace_export_declaration(p, pos, modifiers)
		}
		return parse_export_declaration(p, pos, modifiers)
	}
	if modifiers != nil {
		missing := create_missing_node(p, .Missing_Declaration, true, diag.Declaration_expected)
		missing.pos = pos
		missing.data = ast.Declaration{modifiers = modifiers}
		return missing
	}
	// Unreachable for valid callers: parse_statement only calls us when
	// is_start_of_declaration said yes.
	return parse_expression_or_labeled_statement(p)
}

parse_function_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	saved_await := in_context(p, .Await)
	parse_expected(p, .Function_Keyword)
	asterisk := parse_optional_token(p, .Asterisk_Token)
	name := modifiers_has(modifiers, .Default_Keyword) ? parse_optional_binding_identifier(p) : parse_binding_identifier(p)
	flags: Signature_Flags
	if asterisk != nil { flags += {.Yield} }
	if modifiers_has(modifiers, .Async_Keyword) { flags += {.Await} }
	type_parameters := parse_type_parameters(p)
	if modifiers_has(modifiers, .Export_Keyword) { set_context(p, .Await, true) }
	parameters := parse_parameters(p, flags)
	type := parse_return_type(p, .Colon_Token, false)
	body := parse_function_block_or_semicolon(p, flags, diag.or_expected)
	set_context(p, .Await, saved_await)
	return finish(p, new_node(p, .Function_Declaration, ast.Function_Like{
		modifiers = modifiers, asterisk_token = asterisk, name = name,
		type_parameters = type_parameters, parameters = parameters, type = type, body = body,
	}), pos)
}

parse_function_block :: proc(p: ^Parser, flags: Signature_Flags, message: Maybe(diag.Message) = nil) -> ^Node {
	saved_flags := p.context_flags
	set_context(p, .Yield, .Yield in flags)
	set_context(p, .Await, .Await in flags)
	saved_top_level := p.top_level
	p.top_level = false
	set_context(p, .Decorator, false)
	block := parse_block(p, .Ignore_Missing_Open_Brace in flags, message)
	p.top_level = saved_top_level
	p.context_flags = saved_flags
	return block
}

parse_function_block_or_semicolon :: proc(p: ^Parser, flags: Signature_Flags, message: Maybe(diag.Message) = nil) -> ^Node {
	if token(p) != .Open_Brace_Token {
		if .Type in flags {
			parse_type_member_semicolon(p)
			return nil
		}
		if can_parse_semicolon(p) {
			parse_semicolon(p)
			return nil
		}
	}
	return parse_function_block(p, flags, message)
}

// ---------------------------------------------------------------------------
// Classes and interfaces

parse_class_declaration_or_expression :: proc(p: ^Parser, pos: int, modifiers: ^Node_List, kind: Kind) -> ^Node {
	saved_await := in_context(p, .Await)
	parse_expected(p, .Class_Keyword)
	name: ^Node
	if is_binding_identifier(p) && !is_implements_clause(p) {
		name = create_identifier(p, is_binding_identifier(p))
	}
	type_parameters := parse_type_parameters(p)
	if modifiers_has(modifiers, .Export_Keyword) { set_context(p, .Await, true) }
	heritage_clauses := parse_heritage_clauses(p)
	members: ^Node_List
	if parse_expected(p, .Open_Brace_Token) {
		members = parse_list(p, .Class_Members, parse_class_element)
		parse_expected(p, .Close_Brace_Token)
	} else {
		members = create_missing_list(p)
	}
	set_context(p, .Await, saved_await)
	return finish(p, new_node(p, kind, ast.Class_Like{
		modifiers = modifiers, name = name, type_parameters = type_parameters,
		heritage_clauses = heritage_clauses, members = members,
	}), pos)
}

is_implements_clause :: proc(p: ^Parser) -> bool {
	return token(p) == .Implements_Keyword && look_ahead(p, next_token_is_identifier_or_keyword)
}

is_heritage_clause :: proc(p: ^Parser) -> bool {
	return token(p) == .Extends_Keyword || token(p) == .Implements_Keyword
}

parse_heritage_clauses :: proc(p: ^Parser) -> ^Node_List {
	if is_heritage_clause(p) {
		return parse_list(p, .Heritage_Clauses, parse_heritage_clause)
	}
	return nil
}

parse_heritage_clause :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	tok := token(p)
	next_token(p)
	types := parse_delimited_list(p, .Heritage_Clause_Element, parse_expression_with_type_arguments)
	return finish(p, new_node(p, .Heritage_Clause, ast.List_Node{list = types, op = tok}), pos)
}

parse_expression_with_type_arguments :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	expression := parse_left_hand_side_expression_or_higher(p)
	if expression.kind == .Expression_With_Type_Arguments { return expression }
	type_arguments := try_parse_type_arguments(p)
	return finish(p, new_node(p, .Expression_With_Type_Arguments, ast.Type_Reference{name = expression, type_arguments = type_arguments}), pos)
}

is_class_member_modifier :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Public_Keyword, .Private_Keyword, .Protected_Keyword, .Readonly_Keyword,
	     .Static_Keyword, .Override_Keyword, .Accessor_Keyword:
		return true
	}
	return false
}

is_class_member_start :: proc(p: ^Parser) -> bool {
	id_token := Kind.Unknown
	has_id := false
	if token(p) == .At_Token { return true }
	for is_modifier_kind(token(p)) {
		id_token = token(p)
		has_id = true
		if is_class_member_modifier(id_token) { return true }
		next_token(p)
	}
	if token(p) == .Asterisk_Token { return true }
	if is_literal_property_name(p) {
		id_token = token(p)
		has_id = true
		next_token(p)
	}
	if token(p) == .Open_Bracket_Token { return true }
	if has_id {
		if !ast.is_keyword(id_token) || id_token == .Set_Keyword || id_token == .Get_Keyword { return true }
		#partial switch token(p) {
		case .Open_Paren_Token, .Less_Than_Token, .Exclamation_Token, .Colon_Token, .Equals_Token, .Question_Token:
			return true
		}
		return can_parse_semicolon(p)
	}
	return false
}

parse_class_element :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	if token(p) == .Semicolon_Token {
		next_token(p)
		return finish(p, new_node(p, .Semicolon_Class_Element), pos)
	}
	modifiers := parse_modifiers(p, true, true, true)
	if token(p) == .Static_Keyword && look_ahead(p, next_token_is_open_brace) {
		return parse_class_static_block_declaration(p, pos, modifiers)
	}
	if parse_contextual_modifier(p, .Get_Keyword) {
		return parse_accessor_declaration(p, pos, modifiers, .Get_Accessor, {})
	}
	if parse_contextual_modifier(p, .Set_Keyword) {
		return parse_accessor_declaration(p, pos, modifiers, .Set_Accessor, {})
	}
	if token(p) == .Constructor_Keyword || token(p) == .String_Literal {
		if c := try_parse_constructor_declaration(p, pos, modifiers); c != nil { return c }
	}
	if is_index_signature(p) {
		return parse_index_signature_declaration(p, pos, modifiers)
	}
	t := token(p)
	if ast.is_identifier_or_keyword(t) || t == .String_Literal || t == .Numeric_Literal ||
	   t == .Big_Int_Literal || t == .Asterisk_Token || t == .Open_Bracket_Token {
		if modifiers_has(modifiers, .Declare_Keyword) {
			for m in modifiers.nodes { m.flags += {.Ambient} }
			saved := p.context_flags
			p.context_flags += {.Ambient}
			r := parse_property_or_method_declaration(p, pos, modifiers)
			p.context_flags = saved
			return r
		}
		return parse_property_or_method_declaration(p, pos, modifiers)
	}
	// It is very important that we check this *after* checking indexers because
	// the [ token can start an index signature or a computed property name.
	name := create_missing_node(p, .Identifier, true, diag.Declaration_expected)
	return parse_property_declaration(p, pos, modifiers, name, nil)
}

parse_class_static_block_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	parse_expected_token(p, .Static_Keyword)
	saved := p.context_flags
	p.context_flags -= {.Yield}
	p.context_flags += {.Await}
	body := parse_block(p, false)
	p.context_flags = saved
	return finish(p, new_node(p, .Class_Static_Block_Declaration, ast.Function_Like{modifiers = modifiers, body = body}), pos)
}

@(private = "file")
parse_constructor_name :: proc(p: ^Parser) -> bool {
	if token(p) == .Constructor_Keyword {
		return parse_expected(p, .Constructor_Keyword)
	}
	if token(p) == .String_Literal && look_ahead(p, next_token_is_open_paren) {
		m := mark(p)
		lit := parse_literal_node(p)
		if ast.identifier_text(lit) == "constructor" { return true }
		rewind(p, m)
	}
	return false
}

try_parse_constructor_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	m := mark(p)
	if parse_constructor_name(p) {
		type_parameters := parse_type_parameters(p)
		parameters := parse_parameters(p, {})
		type := parse_return_type(p, .Colon_Token, false)
		body := parse_function_block_or_semicolon(p, {}, diag.or_expected)
		return finish(p, new_node(p, .Constructor, ast.Function_Like{
			modifiers = modifiers, type_parameters = type_parameters, parameters = parameters,
			type = type, body = body,
		}), pos)
	}
	rewind(p, m)
	return nil
}

parse_property_or_method_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	asterisk := parse_optional_token(p, .Asterisk_Token)
	name := parse_property_name(p)
	question := parse_optional_token(p, .Question_Token)
	if asterisk != nil || token(p) == .Open_Paren_Token || token(p) == .Less_Than_Token {
		return parse_method_declaration(p, pos, modifiers, asterisk, name, question, nil, diag.or_expected)
	}
	return parse_property_declaration(p, pos, modifiers, name, question)
}

parse_method_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List, asterisk, name, question, exclamation: ^Node, message: Maybe(diag.Message) = nil) -> ^Node {
	flags: Signature_Flags
	if asterisk != nil { flags += {.Yield} }
	if modifiers_has(modifiers, .Async_Keyword) { flags += {.Await} }
	type_parameters := parse_type_parameters(p)
	parameters := parse_parameters(p, flags)
	type := parse_return_type(p, .Colon_Token, false)
	body := parse_function_block_or_semicolon(p, flags, message)
	return finish(p, new_node(p, .Method_Declaration, ast.Function_Like{
		modifiers = modifiers, asterisk_token = asterisk, name = name, question_token = question,
		exclamation_token = exclamation, type_parameters = type_parameters, parameters = parameters,
		type = type, body = body,
	}), pos)
}

parse_property_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List, name, question: ^Node) -> ^Node {
	exclamation: ^Node
	if question == nil && !has_preceding_line_break(p) {
		exclamation = parse_optional_token(p, .Exclamation_Token)
	}
	type := parse_type_annotation(p)
	initializer := with_context(p, {}, {.Yield, .Await, .Disallow_In}, parse_initializer_proc)
	parse_semicolon_after_property_name(p, name, type, initializer)
	return finish(p, new_node(p, .Property_Declaration, ast.Variable_Like{
		modifiers = modifiers, name = name, question_token = question, exclamation_token = exclamation,
		type = type, initializer = initializer,
	}), pos)
}

parse_semicolon_after_property_name :: proc(p: ^Parser, name, type, initializer: ^Node) {
	if token(p) == .At_Token && !has_preceding_line_break(p) {
		error_at_current_token(p, diag.Decorators_must_precede_the_name_and_all_keywords_of_property_declarations)
		return
	}
	if token(p) == .Open_Paren_Token {
		error_at_current_token(p, diag.Cannot_start_a_function_call_in_a_type_annotation)
		next_token(p)
		return
	}
	if type != nil && !can_parse_semicolon(p) {
		if initializer != nil {
			error_at_current_token(p, diag._0_expected, ";")
		} else {
			error_at_current_token(p, diag.Expected_for_property_initializer)
		}
		return
	}
	if try_parse_semicolon(p) { return }
	if initializer != nil {
		error_at_current_token(p, diag._0_expected, ";")
		return
	}
	parse_error_for_missing_semicolon_after(p, name)
}

parse_accessor_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List, kind: Kind, flags: Signature_Flags) -> ^Node {
	name := parse_property_name(p)
	type_parameters := parse_type_parameters(p)
	parameters := parse_parameters(p, {})
	type := parse_return_type(p, .Colon_Token, false)
	body := parse_function_block_or_semicolon(p, flags)
	return finish(p, new_node(p, kind, ast.Function_Like{
		modifiers = modifiers, name = name, type_parameters = type_parameters,
		parameters = parameters, type = type, body = body,
	}), pos)
}

parse_interface_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	parse_expected(p, .Interface_Keyword)
	name := parse_identifier(p)
	type_parameters := parse_type_parameters(p)
	heritage_clauses := parse_heritage_clauses(p)
	members := parse_object_type_members(p)
	return finish(p, new_node(p, .Interface_Declaration, ast.Class_Like{
		modifiers = modifiers, name = name, type_parameters = type_parameters,
		heritage_clauses = heritage_clauses, members = members,
	}), pos)
}

parse_type_alias_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	parse_expected(p, .Type_Keyword)
	if has_preceding_line_break(p) {
		error_at_current_token(p, diag.Line_break_not_permitted_here)
	}
	name := parse_identifier(p)
	type_parameters := parse_type_parameters(p)
	parse_expected(p, .Equals_Token)
	type: ^Node
	if token(p) == .Intrinsic_Keyword {
		type = try_parse_node(p, parse_keyword_and_no_dot)
	}
	if type == nil { type = parse_type(p) }
	parse_semicolon(p)
	return finish(p, new_node(p, .Type_Alias_Declaration, ast.Declaration{
		modifiers = modifiers, name = name, type_parameters = type_parameters, body = type,
	}), pos)
}

parse_enum_member :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	name := parse_property_name(p)
	initializer := allow_in_and(p, parse_initializer_proc)
	return finish(p, new_node(p, .Enum_Member, ast.Variable_Like{name = name, initializer = initializer}), pos)
}

parse_enum_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	parse_expected(p, .Enum_Keyword)
	name := parse_identifier(p)
	members: ^Node_List
	if parse_expected(p, .Open_Brace_Token) {
		saved := p.context_flags
		p.context_flags -= {.Yield, .Await}
		members = parse_delimited_list(p, .Enum_Members, parse_enum_member)
		p.context_flags = saved
		parse_expected(p, .Close_Brace_Token)
	} else {
		members = create_missing_list(p)
	}
	return finish(p, new_node(p, .Enum_Declaration, ast.Declaration{modifiers = modifiers, name = name, members = members}), pos)
}

parse_module_block :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	statements: ^Node_List
	if parse_expected(p, .Open_Brace_Token) {
		statements = parse_list(p, .Block_Statements, parse_statement)
		parse_expected(p, .Close_Brace_Token)
	} else {
		statements = create_missing_list(p)
	}
	return finish(p, new_node(p, .Module_Block, ast.List_Node{list = statements}), pos)
}

parse_module_or_namespace_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List, flags: ast.Node_Flags) -> ^Node {
	name := .Nested_Namespace in flags ? parse_identifier_name(p) : parse_identifier(p)
	body: ^Node
	if parse_optional(p, .Dot_Token) {
		body = parse_module_or_namespace_declaration(p, node_pos(p), nil, {.Nested_Namespace} | (flags & {.Namespace}))
	} else {
		body = parse_module_block(p)
	}
	n := finish(p, new_node(p, .Module_Declaration, ast.Declaration{modifiers = modifiers, name = name, body = body}), pos)
	n.flags += flags
	return n
}

parse_ambient_external_module_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	flags: ast.Node_Flags
	name: ^Node
	if token(p) == .Global_Keyword {
		name = parse_identifier(p)
		flags += {.Global_Augmentation}
	} else {
		name = parse_literal_node(p)
	}
	body: ^Node
	if token(p) == .Open_Brace_Token {
		body = parse_module_block(p)
	} else {
		parse_semicolon(p)
	}
	n := finish(p, new_node(p, .Module_Declaration, ast.Declaration{modifiers = modifiers, name = name, body = body}), pos)
	n.flags += flags
	return n
}

parse_module_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	flags: ast.Node_Flags
	if token(p) == .Global_Keyword {
		return parse_ambient_external_module_declaration(p, pos, modifiers)
	} else if parse_optional(p, .Namespace_Keyword) {
		flags += {.Namespace}
	} else {
		parse_expected(p, .Module_Keyword)
		if token(p) == .String_Literal {
			return parse_ambient_external_module_declaration(p, pos, modifiers)
		}
	}
	return parse_module_or_namespace_declaration(p, pos, modifiers, flags)
}

// ---------------------------------------------------------------------------
// Imports and exports

@(private = "file")
next_token_is_from_keyword_or_equals_token :: proc(p: ^Parser) -> bool {
	next_token(p)
	return token(p) == .From_Keyword || token(p) == .Equals_Token
}

parse_import_declaration_or_import_equals_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	parse_expected(p, .Import_Keyword)
	after_import_pos := p.s.full_start

	identifier: ^Node
	if is_identifier(p) { identifier = parse_identifier(p) }

	is_type_only := false
	is_defer := false
	if identifier != nil && ast.identifier_text(identifier) == "type" &&
	   (token(p) != .From_Keyword || (is_identifier(p) && look_ahead(p, next_token_is_from_keyword_or_equals_token))) &&
	   (is_identifier(p) || token(p) == .Asterisk_Token || token(p) == .Open_Brace_Token) {
		is_type_only = true
		identifier = is_identifier(p) ? parse_identifier(p) : nil
	} else if identifier != nil && ast.identifier_text(identifier) == "defer" &&
	          (token(p) == .From_Keyword ? !look_ahead(p, next_token_is_string_literal) : token(p) != .Comma_Token && token(p) != .Equals_Token) {
		is_defer = true
		identifier = is_identifier(p) ? parse_identifier(p) : nil
	}

	if identifier != nil && token(p) != .Comma_Token && token(p) != .From_Keyword && !is_defer {
		return parse_import_equals_declaration(p, pos, modifiers, identifier, is_type_only)
	}

	import_clause: ^Node
	if identifier != nil || token(p) == .Asterisk_Token || token(p) == .Open_Brace_Token {
		import_clause = parse_import_clause(p, identifier, after_import_pos, is_type_only, is_defer)
		parse_expected(p, .From_Keyword)
	}
	module_specifier := parse_module_specifier(p)
	attributes := try_parse_import_attributes(p)
	parse_semicolon(p)
	return finish(p, new_node(p, .Import_Declaration, ast.Module_Import_Export{
		modifiers = modifiers, clause = import_clause, module_specifier = module_specifier, attributes = attributes,
	}), pos)
}

try_parse_import_attributes :: proc(p: ^Parser) -> ^Node {
	current := token(p)
	if (current == .With_Keyword || current == .Assert_Keyword) && !has_preceding_line_break(p) {
		return parse_import_attributes(p, current, false)
	}
	return nil
}

parse_import_attribute :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	name: ^Node
	if ast.is_identifier_or_keyword(token(p)) {
		name = parse_identifier_name(p)
	} else {
		name = parse_literal_like_node(p, .String_Literal)
	}
	parse_expected(p, .Colon_Token)
	value := parse_assignment_expression_or_higher(p, true)
	return finish(p, new_node(p, .Import_Attribute, ast.Pair{first = name, second = value}), pos)
}

parse_import_attributes :: proc(p: ^Parser, tok: Kind, skip_keyword: bool) -> ^Node {
	pos := node_pos(p)
	if !skip_keyword { parse_expected(p, tok) }
	if parse_expected(p, .Open_Brace_Token) {
		multiline := has_preceding_line_break(p)
		elements := parse_delimited_list(p, .Import_Attributes, parse_import_attribute, true)
		parse_expected(p, .Close_Brace_Token)
		return finish(p, new_node(p, .Import_Attributes, ast.List_Node{list = elements, op = tok, multiline = multiline}), pos)
	}
	elements := make_list(p, nil, node_pos(p))
	return finish(p, new_node(p, .Import_Attributes, ast.List_Node{list = elements, op = tok}), pos)
}

parse_import_equals_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List, identifier: ^Node, is_type_only: bool) -> ^Node {
	parse_expected(p, .Equals_Token)
	module_reference: ^Node
	if token(p) == .Require_Keyword && look_ahead(p, next_token_is_open_paren) {
		ref_pos := node_pos(p)
		parse_expected(p, .Require_Keyword)
		parse_expected(p, .Open_Paren_Token)
		expression := parse_module_specifier(p)
		parse_expected(p, .Close_Paren_Token)
		module_reference = finish(p, new_node(p, .External_Module_Reference, ast.Single{child = expression}), ref_pos)
	} else {
		module_reference = parse_entity_name(p, false)
	}
	parse_semicolon(p)
	return finish(p, new_node(p, .Import_Equals_Declaration, ast.Declaration{
		modifiers = modifiers, name = identifier, body = module_reference, is_type_only = is_type_only,
	}), pos)
}

parse_import_clause :: proc(p: ^Parser, identifier: ^Node, pos: int, is_type_only: bool, is_defer := false, skip_jsdoc_leading_asterisks := false) -> ^Node {
	named_bindings: ^Node
	if identifier == nil || parse_optional(p, .Comma_Token) {
		if skip_jsdoc_leading_asterisks { scanner.set_skip_jsdoc_leading_asterisks(&p.s, true) }
		if token(p) == .Asterisk_Token {
			named_bindings = parse_namespace_import(p)
		} else {
			named_bindings = parse_named_imports_or_exports(p, .Named_Imports)
		}
		if skip_jsdoc_leading_asterisks { scanner.set_skip_jsdoc_leading_asterisks(&p.s, false) }
	}
	return finish(p, new_node(p, .Import_Clause, ast.Pair{first = identifier, second = named_bindings, is_type_only = is_type_only, is_defer = is_defer}), pos)
}

parse_namespace_import :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Asterisk_Token)
	parse_expected(p, .As_Keyword)
	name := parse_identifier(p)
	return finish(p, new_node(p, .Namespace_Import, ast.Single{child = name}), pos)
}

parse_module_specifier :: proc(p: ^Parser) -> ^Node {
	if token(p) == .String_Literal {
		return parse_literal_node(p)
	}
	return parse_expression(p)
}

parse_named_imports_or_exports :: proc(p: ^Parser, kind: Kind) -> ^Node {
	pos := node_pos(p)
	elements := parse_bracketed_list(p, .Import_Or_Export_Specifiers,
		kind == .Named_Imports ? parse_import_specifier : parse_export_specifier,
		.Open_Brace_Token, .Close_Brace_Token)
	return finish(p, new_node(p, kind, ast.List_Node{list = elements}), pos)
}

parse_import_specifier :: proc(p: ^Parser) -> ^Node { return parse_import_or_export_specifier(p, .Import_Specifier) }
parse_export_specifier :: proc(p: ^Parser) -> ^Node { return parse_import_or_export_specifier(p, .Export_Specifier) }

@(private = "file")
parse_module_export_name :: proc(p: ^Parser) -> ^Node {
	if token(p) == .String_Literal { return parse_literal_node(p) }
	return parse_identifier_name(p)
}

Keyword_Check :: struct {
	is_keyword: bool,
	start, end: int,
}

@(private)
record_keyword_check :: proc(p: ^Parser, check: ^Keyword_Check) {
	check.is_keyword = ast.is_keyword(token(p)) && !is_identifier(p)
	check.start = p.s.token_start
	check.end = p.s.pos
}

// parseModuleExportName(parseNameWithKeywordCheck)
@(private)
parse_module_export_name_with_keyword_check :: proc(p: ^Parser, check: ^Keyword_Check) -> ^Node {
	if token(p) == .String_Literal { return parse_literal_node(p) }
	record_keyword_check(p, check)
	return parse_identifier_name(p)
}

parse_import_or_export_specifier :: proc(p: ^Parser, kind: Kind) -> ^Node {
	pos := node_pos(p)
	// ImportSpecifier:
	//   BindingIdentifier
	//   ModuleExportName as BindingIdentifier
	// ExportSpecifier:
	//   ModuleExportName
	//   ModuleExportName as ModuleExportName
	check: Keyword_Check
	record_keyword_check(p, &check)
	is_type_only := false
	property_name: ^Node
	can_parse_as_keyword := true
	name := parse_module_export_name(p)
	if name.kind == .Identifier && ast.identifier_text(name) == "type" {
		// import { type } from "mod";          - isTypeOnly: false,   name: type
		// import { type as } from "mod";       - isTypeOnly: true,    name: as
		// import { type as as } from "mod";    - isTypeOnly: false,   name: as,    propertyName: type
		// import { type as as as } from "mod"; - isTypeOnly: true,    name: as,    propertyName: as
		if token(p) == .As_Keyword {
			first_as := parse_identifier_name(p)
			if token(p) == .As_Keyword {
				second_as := parse_identifier_name(p)
				if can_parse_module_export_name(p) {
					is_type_only = true
					property_name = first_as
					name = parse_module_export_name_with_keyword_check(p, &check)
					can_parse_as_keyword = false
				} else {
					property_name = name
					name = second_as
					can_parse_as_keyword = false
				}
			} else if can_parse_module_export_name(p) {
				property_name = name
				can_parse_as_keyword = false
				name = parse_module_export_name_with_keyword_check(p, &check)
			} else {
				is_type_only = true
				name = first_as
			}
		} else if can_parse_module_export_name(p) {
			is_type_only = true
			name = parse_module_export_name_with_keyword_check(p, &check)
		}
	}
	if can_parse_as_keyword && token(p) == .As_Keyword {
		property_name = name
		parse_expected(p, .As_Keyword)
		name = parse_module_export_name_with_keyword_check(p, &check)
	}
	if kind == .Import_Specifier {
		if name.kind != .Identifier {
			// ImportSpecifier's name must be an identifier
			start := scanner.skip_trivia(p.s.text, name.pos)
			error_at(p, start, name.end - start, diag.Identifier_expected)
			missing := create_missing_node(p, .Identifier, false)
			missing.pos = name.pos
			missing.end = name.pos
			name = missing
		} else if check.is_keyword {
			error_at(p, check.start, check.end - check.start, diag.Identifier_expected)
		}
	}
	return finish(p, new_node(p, kind, ast.Pair{first = property_name, second = name, is_type_only = is_type_only}), pos)
}

can_parse_module_export_name :: proc(p: ^Parser) -> bool {
	return ast.is_identifier_or_keyword(token(p)) || token(p) == .String_Literal
}

parse_export_assignment :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	saved_await := in_context(p, .Await)
	set_context(p, .Await, true)
	is_export_equals := false
	if parse_optional(p, .Equals_Token) {
		is_export_equals = true
	} else {
		parse_expected(p, .Default_Keyword)
	}
	expression := parse_assignment_expression_or_higher(p, true)
	parse_semicolon(p)
	set_context(p, .Await, saved_await)
	return finish(p, new_node(p, .Export_Assignment, ast.Statement_Like{modifiers = modifiers, child = expression, is_export_equals = is_export_equals}), pos)
}

parse_namespace_export_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	parse_expected(p, .As_Keyword)
	parse_expected(p, .Namespace_Keyword)
	name := parse_identifier(p)
	parse_semicolon(p)
	return finish(p, new_node(p, .Namespace_Export_Declaration, ast.Declaration{modifiers = modifiers, name = name}), pos)
}

parse_export_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	saved_await := in_context(p, .Await)
	set_context(p, .Await, true)
	export_clause: ^Node
	module_specifier: ^Node
	attributes: ^Node
	is_type_only := parse_optional(p, .Type_Keyword)
	namespace_export_pos := node_pos(p)
	if parse_optional(p, .Asterisk_Token) {
		if parse_optional(p, .As_Keyword) {
			name := parse_module_export_name(p)
			export_clause = finish(p, new_node(p, .Namespace_Export, ast.Single{child = name}), namespace_export_pos)
		}
		parse_expected(p, .From_Keyword)
		module_specifier = parse_module_specifier(p)
	} else {
		export_clause = parse_named_imports_or_exports(p, .Named_Exports)
		if token(p) == .From_Keyword || (token(p) == .String_Literal && !has_preceding_line_break(p)) {
			parse_expected(p, .From_Keyword)
			module_specifier = parse_module_specifier(p)
		}
	}
	current := token(p)
	if module_specifier != nil && (current == .With_Keyword || current == .Assert_Keyword) && !has_preceding_line_break(p) {
		attributes = parse_import_attributes(p, current, false)
	}
	parse_semicolon(p)
	set_context(p, .Await, saved_await)
	return finish(p, new_node(p, .Export_Declaration, ast.Module_Import_Export{
		modifiers = modifiers, clause = export_clause, module_specifier = module_specifier,
		attributes = attributes, is_type_only = is_type_only,
	}), pos)
}

// ---------------------------------------------------------------------------
// Modifiers and decorators

is_modifier_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Abstract_Keyword, .Accessor_Keyword, .Async_Keyword, .Const_Keyword, .Declare_Keyword,
	     .Default_Keyword, .Export_Keyword, .In_Keyword, .Public_Keyword, .Private_Keyword,
	     .Protected_Keyword, .Readonly_Keyword, .Static_Keyword, .Out_Keyword, .Override_Keyword:
		return true
	}
	return false
}

can_follow_modifier :: proc(p: ^Parser) -> bool {
	t := token(p)
	return t == .Open_Bracket_Token || t == .Open_Brace_Token || t == .Asterisk_Token ||
		t == .Dot_Dot_Dot_Token || is_literal_property_name(p)
}

can_follow_get_or_set_keyword :: proc(p: ^Parser) -> bool {
	return token(p) == .Open_Bracket_Token || is_literal_property_name(p)
}

can_follow_export_modifier :: proc(p: ^Parser) -> bool {
	t := token(p)
	return t == .At_Token || (t != .Asterisk_Token && t != .As_Keyword && t != .Open_Brace_Token && can_follow_modifier(p))
}

next_token_can_follow_export_modifier :: proc(p: ^Parser) -> bool {
	next_token(p)
	return can_follow_export_modifier(p)
}

next_token_is_on_same_line_and_can_follow_modifier :: proc(p: ^Parser) -> bool {
	next_token(p)
	if has_preceding_line_break(p) { return false }
	return can_follow_modifier(p)
}

next_token_can_follow_default_keyword :: proc(p: ^Parser) -> bool {
	next_token(p)
	#partial switch token(p) {
	case .Class_Keyword, .Function_Keyword, .Interface_Keyword, .At_Token:
		return true
	case .Abstract_Keyword:
		return look_ahead(p, next_token_is_class_keyword_on_same_line)
	case .Async_Keyword:
		return look_ahead(p, next_token_is_function_keyword_on_same_line)
	}
	return false
}

next_token_can_follow_modifier :: proc(p: ^Parser) -> bool {
	#partial switch token(p) {
	case .Const_Keyword:
		// 'const' is only a modifier if followed by 'enum'.
		return next_token(p) == .Enum_Keyword
	case .Export_Keyword:
		next_token(p)
		if token(p) == .Default_Keyword {
			return look_ahead(p, next_token_can_follow_default_keyword)
		}
		if token(p) == .Type_Keyword {
			return look_ahead(p, next_token_can_follow_export_modifier)
		}
		return can_follow_export_modifier(p)
	case .Default_Keyword:
		return next_token_can_follow_default_keyword(p)
	case .Static_Keyword:
		next_token(p)
		return can_follow_modifier(p)
	case .Get_Keyword, .Set_Keyword:
		next_token(p)
		return can_follow_get_or_set_keyword(p)
	}
	return next_token_is_on_same_line_and_can_follow_modifier(p)
}

parse_any_contextual_modifier :: proc(p: ^Parser) -> bool {
	return is_modifier_kind(token(p)) && try_parse_bool(p, next_token_can_follow_modifier)
}

parse_contextual_modifier :: proc(p: ^Parser, kind: Kind) -> bool {
	return token(p) == kind && try_parse_bool(p, next_token_can_follow_modifier)
}

try_parse_modifier :: proc(p: ^Parser, has_seen_static: bool, permit_const_as_modifier: bool, stop_on_start_of_class_static_block: bool) -> ^Node {
	pos := node_pos(p)
	kind := token(p)
	if token(p) == .Const_Keyword && permit_const_as_modifier {
		// We need to ensure that any subsequent modifiers appear on the same line
		// so that when 'const' is a standalone declaration, we don't issue an error.
		if !try_parse_bool(p, next_token_is_on_same_line_and_can_follow_modifier) { return nil }
	} else if stop_on_start_of_class_static_block && token(p) == .Static_Keyword && look_ahead(p, next_token_is_open_brace) {
		return nil
	} else if has_seen_static && token(p) == .Static_Keyword {
		return nil
	} else {
		if !parse_any_contextual_modifier(p) { return nil }
	}
	return finish(p, new_node(p, kind), pos)
}

try_parse_decorator :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	if !parse_optional(p, .At_Token) { return nil }
	expression := with_context(p, {.Decorator}, {}, parse_decorator_expression)
	return finish(p, new_node(p, .Decorator, ast.Single{child = expression}), pos)
}

parse_decorator_expression :: proc(p: ^Parser) -> ^Node {
	if in_context(p, .Await) && token(p) == .Await_Keyword {
		// `@await` is is disallowed in an [Await] context, but can cause parsing to go off the rails
		// This simply parses the missing identifier and moves on.
		pos := node_pos(p)
		await_expression := parse_identifier(p, diag.Expression_expected)
		next_token(p)
		member_expression := parse_member_expression_rest(p, pos, await_expression, true)
		return parse_call_expression_rest(p, pos, member_expression)
	}
	return parse_left_hand_side_expression_or_higher(p)
}

parse_modifiers :: proc(p: ^Parser, allow_decorators: bool, permit_const_as_modifier := false, stop_on_start_of_class_static_block := false) -> ^Node_List {
	pos := node_pos(p)
	list: [dynamic]^Node
	has_seen_static := false
	has_leading_modifier := false
	has_trailing_decorator := false

	// Decorators should be contiguous in a list of modifiers but can potentially
	// appear in two places (i.e., `[...leadingDecorators, ...leadingModifiers,
	// ...trailingDecorators, ...trailingModifiers]`).
	if allow_decorators && token(p) == .At_Token {
		for d := try_parse_decorator(p); d != nil; d = try_parse_decorator(p) {
			if list == nil { list = make([dynamic]^Node, p.allocator) }
			append(&list, d)
		}
	}
	for m := try_parse_modifier(p, has_seen_static, permit_const_as_modifier, stop_on_start_of_class_static_block); m != nil;
	    m = try_parse_modifier(p, has_seen_static, permit_const_as_modifier, stop_on_start_of_class_static_block) {
		if m.kind == .Static_Keyword { has_seen_static = true }
		if list == nil { list = make([dynamic]^Node, p.allocator) }
		append(&list, m)
		has_leading_modifier = true
	}
	if has_leading_modifier && allow_decorators && token(p) == .At_Token {
		for d := try_parse_decorator(p); d != nil; d = try_parse_decorator(p) {
			append(&list, d)
			has_trailing_decorator = true
		}
	}
	if has_trailing_decorator {
		for m := try_parse_modifier(p, has_seen_static, permit_const_as_modifier, stop_on_start_of_class_static_block); m != nil;
		    m = try_parse_modifier(p, has_seen_static, permit_const_as_modifier, stop_on_start_of_class_static_block) {
			if m.kind == .Static_Keyword { has_seen_static = true }
			append(&list, m)
		}
	}
	if list == nil { return nil }
	return make_list(p, list[:], pos)
}

parse_modifiers_for_arrow_function :: proc(p: ^Parser) -> ^Node_List {
	if token(p) == .Async_Keyword {
		pos := node_pos(p)
		next_token(p)
		modifier := finish(p, new_node(p, .Async_Keyword), pos)
		nodes := make([]^Node, 1, p.allocator)
		nodes[0] = modifier
		return make_list(p, nodes, pos)
	}
	return nil
}

parse_modifiers_for_constructor_type :: proc(p: ^Parser) -> ^Node_List {
	if token(p) == .Abstract_Keyword {
		pos := node_pos(p)
		next_token(p)
		modifier := finish(p, new_node(p, .Abstract_Keyword), pos)
		nodes := make([]^Node, 1, p.allocator)
		nodes[0] = modifier
		return make_list(p, nodes, pos)
	}
	return nil
}

// ---------------------------------------------------------------------------
// Parameters

is_start_of_parameter :: proc(p: ^Parser, is_jsdoc_parameter: bool) -> bool {
	t := token(p)
	return t == .Dot_Dot_Dot_Token || is_binding_identifier_or_private_identifier_or_pattern(p) ||
		is_modifier_kind(t) || t == .At_Token || is_start_of_type(p, !is_jsdoc_parameter)
}

is_parameter_name_start :: proc(p: ^Parser) -> bool {
	return is_binding_identifier(p) || token(p) == .Open_Bracket_Token || token(p) == .Open_Brace_Token
}

parse_name_of_parameter :: proc(p: ^Parser, modifiers: ^Node_List) -> ^Node {
	// FormalParameter [Yield,Await]:
	//      BindingElement[?Yield,?Await]
	name := parse_identifier_or_pattern(p, diag.Private_identifiers_cannot_be_used_as_parameters)
	if name.end - name.pos == 0 && ast.list_len(modifiers) == 0 && is_modifier_kind(token(p)) {
		// in cases like
		// 'use strict'
		// function foo(static)
		// isParameter('static') === true, because of isModifier('static')
		// however 'static' is not a legal identifier in a strict mode.
		// so result of this function will be ParameterDeclaration (flags = 0, name = missing, type = undefined, initializer = undefined)
		// and current token will not change => parsing of the enclosing parameter list will last till the end of time (or OOM)
		// to avoid this we'll advance cursor to the next token.
		next_token(p)
	}
	return name
}

parse_parameter_worker :: proc(p: ^Parser, in_outer_await_context: bool, allow_ambiguity: bool) -> ^Node {
	pos := node_pos(p)
	saved := p.context_flags
	set_context(p, .Await, in_outer_await_context)
	modifiers := parse_modifiers(p, true)
	p.context_flags = saved

	if token(p) == .This_Keyword {
		name := create_identifier(p, true)
		type := parse_type_annotation(p)
		if ast.list_len(modifiers) > 0 {
			error_at_range(p, modifiers.nodes[0], diag.Neither_decorators_nor_modifiers_may_be_applied_to_this_parameters)
		}
		return finish(p, new_node(p, .Parameter, ast.Variable_Like{modifiers = modifiers, name = name, type = type}), pos)
	}

	saved_top_level := p.top_level
	p.top_level = false
	dot_dot_dot := parse_optional_token(p, .Dot_Dot_Dot_Token)
	if !allow_ambiguity && !is_parameter_name_start(p) {
		p.top_level = saved_top_level
		return nil
	}
	name := parse_name_of_parameter(p, modifiers)
	question := parse_optional_token(p, .Question_Token)
	type := parse_type_annotation(p)
	initializer := parse_initializer(p)
	n := finish(p, new_node(p, .Parameter, ast.Variable_Like{
		modifiers = modifiers, dot_dot_dot_token = dot_dot_dot, name = name,
		question_token = question, type = type, initializer = initializer,
	}), pos)
	p.top_level = saved_top_level
	return n
}

// The four combinations of (outer await context, allow ambiguity) as plain
// procs, since Odin procedures cannot capture.
parse_parameter_await_ambiguous :: proc(p: ^Parser) -> ^Node { return parse_parameter_worker(p, true, true) }
parse_parameter_ambiguous :: proc(p: ^Parser) -> ^Node { return parse_parameter_worker(p, false, true) }
parse_parameter_await_speculative :: proc(p: ^Parser) -> ^Node { return parse_parameter_worker(p, true, false) }
parse_parameter_speculative :: proc(p: ^Parser) -> ^Node { return parse_parameter_worker(p, false, false) }

parse_parameters_worker :: proc(p: ^Parser, flags: Signature_Flags, allow_ambiguity: bool) -> ^Node_List {
	// FormalParameters [Yield,Await]: (modified)
	//      [empty]
	//      FormalParameterList[?Yield,Await]
	saved := p.context_flags
	saved_await := in_context(p, .Await)
	set_context(p, .Yield, .Yield in flags)
	set_context(p, .Await, .Await in flags)
	elem: proc(p: ^Parser) -> ^Node
	if .JSDoc in flags {
		elem = parse_jsdoc_parameter
	} else if allow_ambiguity {
		elem = saved_await ? parse_parameter_await_ambiguous : parse_parameter_ambiguous
	} else {
		elem = saved_await ? parse_parameter_await_speculative : parse_parameter_speculative
	}
	parameters := parse_delimited_list(p, .JSDoc in flags ? .JSDoc_Parameters : .Parameters, elem)
	p.context_flags = saved
	return parameters
}

parse_parameters :: proc(p: ^Parser, flags: Signature_Flags) -> ^Node_List {
	// FormalParameters [Yield,Await]: (modified)
	//      [empty]
	//      FormalParameterList[?Yield,Await]
	//
	// FormalParameter[Yield,Await]: (modified)
	//      BindingElement[?Yield,Await]
	//
	// BindingElement [Yield,Await]: (modified)
	//      SingleNameBinding[?Yield,?Await]
	//      BindingPattern[?Yield,?Await]Initializer [In, ?Yield,?Await] opt
	//
	// SingleNameBinding [Yield,Await]:
	//      BindingIdentifier[?Yield,?Await]Initializer [In, ?Yield,?Await] opt
	if !parse_expected(p, .Open_Paren_Token) {
		return create_missing_list(p)
	}
	parameters := parse_parameters_worker(p, flags, true)
	parse_expected(p, .Close_Paren_Token)
	return parameters
}

parse_return_type :: proc(p: ^Parser, return_token: Kind, is_type: bool) -> ^Node {
	if should_parse_return_type(p, return_token, is_type) {
		return allow_conditional_types_and(p, parse_type_or_type_predicate)
	}
	return nil
}

should_parse_return_type :: proc(p: ^Parser, return_token: Kind, is_type: bool) -> bool {
	if return_token == .Equals_Greater_Than_Token {
		parse_expected(p, return_token)
		return true
	} else if parse_optional(p, .Colon_Token) {
		return true
	} else if is_type && token(p) == .Equals_Greater_Than_Token {
		// This is easy to get backward, especially in type contexts, so parse the type anyway
		error_at_current_token(p, diag._0_expected, ":")
		next_token(p)
		return true
	}
	return false
}

parse_type_member_semicolon :: proc(p: ^Parser) {
	// We allow type members to be separated by commas or (possibly ASI) semicolons.
	// First check if it was a comma.  If so, we're done with the member.
	if parse_optional(p, .Comma_Token) { return }
	// Didn't have a comma.  We must have a (possible ASI) semicolon.
	parse_semicolon(p)
}
