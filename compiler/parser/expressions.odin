package parser

import "../ast"
import diag "../diagnostics"
import "../scanner"

// TypeScript's OperatorPrecedence.
Precedence :: enum i8 {
	Invalid = -1,
	Comma = 0,
	Spread,
	Yield,
	Assignment,
	Conditional,
	Logical_Or,
	Coalesce = Logical_Or, // matches tsc's parse of `a ?? b || c`

	Logical_And,
	Bitwise_Or,
	Bitwise_Xor,
	Bitwise_And,
	Equality,
	Relational,
	Shift,
	Additive,
	Multiplicative,
	Exponentiation,
	Unary,
	Update,
	Left_Hand_Side,
	Member,
	Primary,
	Highest = Primary,
	Lowest = Comma,
}

binary_operator_precedence :: proc(k: Kind) -> Precedence {
	#partial switch k {
	case .Question_Question_Token: return .Coalesce
	case .Bar_Bar_Token: return .Logical_Or
	case .Ampersand_Ampersand_Token: return .Logical_And
	case .Bar_Token: return .Bitwise_Or
	case .Caret_Token: return .Bitwise_Xor
	case .Ampersand_Token: return .Bitwise_And
	case .Equals_Equals_Token, .Exclamation_Equals_Token, .Equals_Equals_Equals_Token, .Exclamation_Equals_Equals_Token:
		return .Equality
	case .Less_Than_Token, .Greater_Than_Token, .Less_Than_Equals_Token, .Greater_Than_Equals_Token,
	     .Instance_Of_Keyword, .In_Keyword, .As_Keyword, .Satisfies_Keyword:
		return .Relational
	case .Less_Than_Less_Than_Token, .Greater_Than_Greater_Than_Token, .Greater_Than_Greater_Than_Greater_Than_Token:
		return .Shift
	case .Plus_Token, .Minus_Token: return .Additive
	case .Asterisk_Token, .Slash_Token, .Percent_Token: return .Multiplicative
	case .Asterisk_Asterisk_Token: return .Exponentiation
	}
	return .Invalid
}

is_binary_operator :: proc(p: ^Parser) -> bool {
	if in_context(p, .Disallow_In) && token(p) == .In_Keyword { return false }
	return binary_operator_precedence(token(p)) > .Comma
}

is_start_of_left_hand_side_expression :: proc(p: ^Parser) -> bool {
	#partial switch token(p) {
	case .This_Keyword, .Super_Keyword, .Null_Keyword, .True_Keyword, .False_Keyword,
	     .Numeric_Literal, .Big_Int_Literal, .String_Literal, .No_Substitution_Template_Literal,
	     .Template_Head, .Open_Paren_Token, .Open_Bracket_Token, .Open_Brace_Token,
	     .Function_Keyword, .Class_Keyword, .New_Keyword, .Slash_Token, .Slash_Equals_Token,
	     .Identifier:
		return true
	case .Import_Keyword:
		return look_ahead(p, next_token_is_open_paren_or_less_than_or_dot)
	}
	return is_identifier(p)
}

is_start_of_expression :: proc(p: ^Parser) -> bool {
	if is_start_of_left_hand_side_expression(p) { return true }
	#partial switch token(p) {
	case .Plus_Token, .Minus_Token, .Tilde_Token, .Exclamation_Token, .Delete_Keyword,
	     .Type_Of_Keyword, .Void_Keyword, .Plus_Plus_Token, .Minus_Minus_Token, .Less_Than_Token,
	     .Await_Keyword, .Yield_Keyword, .Private_Identifier, .At_Token:
		// Yield/await always starts an expression.  Either it is an identifier (in which case
		// it is definitely an expression).  Or it's a keyword (either because we're in
		// a generator or async function, or in strict mode (or both)) and it started a yield
		// or await expression.
		return true
	}
	// Error tolerance.  If we see the start of some binary operator, we consider
	// that the start of an expression.  That way we'll parse out a missing identifier,
	// give a good message about an identifier being missing, and then consume the
	// rest of the binary expression.
	if is_binary_operator(p) { return true }
	return is_identifier(p)
}

is_start_of_expression_statement :: proc(p: ^Parser) -> bool {
	// As per the grammar, none of '{' or 'function' or 'class' can start an expression statement.
	t := token(p)
	return t != .Open_Brace_Token && t != .Function_Keyword && t != .Class_Keyword && t != .At_Token &&
		is_start_of_expression(p)
}

is_left_hand_side_expression_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Property_Access_Expression, .Element_Access_Expression, .New_Expression, .Call_Expression,
	     .Tagged_Template_Expression, .Array_Literal_Expression, .Parenthesized_Expression,
	     .Object_Literal_Expression, .Class_Expression, .Function_Expression, .Identifier,
	     .Private_Identifier, .Regular_Expression_Literal, .Numeric_Literal, .Big_Int_Literal,
	     .String_Literal, .No_Substitution_Template_Literal, .Template_Expression, .False_Keyword,
	     .Null_Keyword, .This_Keyword, .True_Keyword, .Super_Keyword, .Non_Null_Expression,
	     .Expression_With_Type_Arguments, .Meta_Property, .Import_Keyword, .Missing_Declaration:
		return true
	}
	return false
}

// ---------------------------------------------------------------------------
// Expressions

parse_expression :: proc(p: ^Parser) -> ^Node {
	// Expression[in]:
	//      AssignmentExpression[in]
	//      Expression[in] , AssignmentExpression[in]

	// clear the decorator context when parsing Expression, as it should be unambiguous when parsing a decorator
	saved_decorator := in_context(p, .Decorator)
	if saved_decorator { set_context(p, .Decorator, false) }
	pos := node_pos(p)
	expr := parse_assignment_expression_or_higher(p, true)
	for {
		operator_token := parse_optional_token(p, .Comma_Token)
		if operator_token == nil { break }
		expr = make_binary_expression(p, expr, operator_token, parse_assignment_expression_or_higher(p, true), pos)
	}
	if saved_decorator { set_context(p, .Decorator, true) }
	return expr
}

parse_assignment_expression_or_higher_allow_return_type :: proc(p: ^Parser) -> ^Node {
	return parse_assignment_expression_or_higher(p, true)
}

parse_assignment_expression_or_higher_disallow_return_type :: proc(p: ^Parser) -> ^Node {
	return parse_assignment_expression_or_higher(p, false)
}

parse_assignment_expression_or_higher :: proc(p: ^Parser, allow_return_type_in_arrow_function: bool) -> ^Node {
	//  AssignmentExpression[in,yield]:
	//      1) ConditionalExpression[?in,?yield]
	//      2) LeftHandSideExpression = AssignmentExpression[?in,?yield]
	//      3) LeftHandSideExpression AssignmentOperator AssignmentExpression[?in,?yield]
	//      4) ArrowFunctionExpression[?in,?yield]
	//      5) AsyncArrowFunctionExpression[in,yield,await]
	//      6) [+Yield] YieldExpression[?In]
	if is_yield_expression(p) {
		return parse_yield_expression(p)
	}

	// Then, check if we have an arrow function (production '4' and '5') that starts with a parenthesized
	// parameter list or is an async arrow function.
	if arrow := try_parse_parenthesized_arrow_function_expression(p, allow_return_type_in_arrow_function); arrow != nil {
		return arrow
	}
	if arrow := try_parse_async_simple_arrow_function_expression(p, allow_return_type_in_arrow_function); arrow != nil {
		return arrow
	}

	// Now try to see if we're in production '1', '2' or '3'.  A conditional expression can
	// start with a LogicalOrExpression, while the assignment productions can only start with
	// LeftHandSideExpressions.
	pos := node_pos(p)
	expr := parse_binary_expression_or_higher(p, .Lowest)

	// To avoid a look-ahead, we did not handle the case of an arrow function with a single un-parenthesized
	// parameter ('x => ...') above.  We handle it here by checking if the parsed expression was a single
	// identifier and the current token is an arrow.
	if expr.kind == .Identifier && token(p) == .Equals_Greater_Than_Token {
		return parse_simple_arrow_function_expression(p, pos, expr, allow_return_type_in_arrow_function, nil)
	}

	// Now see if we might be in cases '2' or '3'.
	if is_left_hand_side_expression_kind(expr.kind) && ast.is_assignment_operator(re_scan_greater_token(p)) {
		operator_token := parse_token_node(p)
		right := parse_assignment_expression_or_higher(p, allow_return_type_in_arrow_function)
		return make_binary_expression(p, expr, operator_token, right, pos)
	}

	// It wasn't an assignment or a lambda.  This is a conditional expression:
	return parse_conditional_expression_rest(p, expr, pos, allow_return_type_in_arrow_function)
}

is_yield_expression :: proc(p: ^Parser) -> bool {
	if token(p) == .Yield_Keyword {
		// If we have a 'yield' keyword, and this is a context where yield expressions are
		// allowed, then definitely parse out a yield expression.
		if in_context(p, .Yield) { return true }
		// We're in a context where 'yield expr' is not allowed.  However, if we can
		// definitely tell that the user was trying to parse a 'yield expr' and not
		// just a normal expr that start with a 'yield' identifier, then parse out
		// a 'yield expr'.  We can then report an error later that they are only
		// allowed in generator expressions.
		return look_ahead(p, next_token_is_identifier_or_keyword_or_literal_on_same_line)
	}
	return false
}

parse_yield_expression :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	// YieldExpression[In] :
	//      yield
	//      yield [no LineTerminator here] [Lexical goal InputElementRegExp]AssignmentExpression[?In, Yield]
	//      yield [no LineTerminator here] * [Lexical goal InputElementRegExp]AssignmentExpression[?In, Yield]
	next_token(p)
	if !has_preceding_line_break(p) && (token(p) == .Asterisk_Token || is_start_of_expression(p)) {
		asterisk := parse_optional_token(p, .Asterisk_Token)
		expression := parse_assignment_expression_or_higher(p, true)
		return finish(p, new_node(p, .Yield_Expression, ast.Pair{first = asterisk, second = expression}), pos)
	}
	// if the next token is not on the same line as yield.  or we don't have an '*' or
	// the start of an expression, then this is just a simple "yield" expression.
	return finish(p, new_node(p, .Yield_Expression, ast.Pair{}), pos)
}

parse_simple_arrow_function_expression :: proc(p: ^Parser, pos: int, identifier: ^Node, allow_return_type_in_arrow_function: bool, async_modifier: ^Node_List) -> ^Node {
	parameter := new_node(p, .Parameter, ast.Variable_Like{name = identifier})
	finish(p, parameter, identifier.pos, identifier.end)
	if .JavaScript_File in p.context_flags { p.simple_arrow_parameters[parameter] = {} }
	nodes := make([]^Node, 1, p.allocator)
	nodes[0] = parameter
	parameters := make_list(p, nodes, parameter.pos, parameter.end)
	equals_greater_than := parse_expected_token(p, .Equals_Greater_Than_Token)
	body := parse_arrow_function_expression_body(p, async_modifier != nil, allow_return_type_in_arrow_function)
	return finish(p, new_node(p, .Arrow_Function, ast.Function_Like{
		modifiers = async_modifier, parameters = parameters,
		equals_greater_than_token = equals_greater_than, body = body,
	}), pos)
}

try_parse_parenthesized_arrow_function_expression :: proc(p: ^Parser, allow_return_type_in_arrow_function: bool) -> ^Node {
	tri := is_parenthesized_arrow_function_expression(p)
	if tri == .False {
		// It's definitely not a parenthesized arrow function expression.
		return nil
	}
	// If we definitely have an arrow function, then we can just parse one, not requiring a
	// following => or { token. Otherwise, we *might* have an arrow function.  Try to parse
	// it out, but don't allow any ambiguity, and return 'undefined' if this could be an
	// expression instead.
	if tri == .True {
		return parse_parenthesized_arrow_function_expression(p, true, true)
	}
	m := mark(p)
	r := parse_possible_parenthesized_arrow_function_expression(p, allow_return_type_in_arrow_function)
	if r == nil { rewind(p, m) }
	return r
}

// True        -> We definitely expect a parenthesized arrow function here.
// False       -> There *cannot* be a parenthesized arrow function here.
// Unknown     -> There *might* be a parenthesized arrow function here.
//                Speculatively look ahead to be sure, and rollback if not.
is_parenthesized_arrow_function_expression :: proc(p: ^Parser) -> Tristate {
	if token(p) == .Open_Paren_Token || token(p) == .Less_Than_Token || token(p) == .Async_Keyword {
		return look_ahead_tristate(p, is_parenthesized_arrow_function_expression_worker)
	}
	if token(p) == .Equals_Greater_Than_Token {
		// ERROR RECOVERY TWEAK:
		// If we see a standalone => try to parse it as an arrow function expression as that's
		// likely what the user intended to write.
		return .True
	}
	// Definitely not a parenthesized arrow function.
	return .False
}

is_parenthesized_arrow_function_expression_worker :: proc(p: ^Parser) -> Tristate {
	if token(p) == .Async_Keyword {
		next_token(p)
		if has_preceding_line_break(p) { return .False }
		if token(p) != .Open_Paren_Token && token(p) != .Less_Than_Token { return .False }
	}
	first := token(p)
	second := next_token(p)

	if first == .Open_Paren_Token {
		if second == .Close_Paren_Token {
			// Simple cases: "() =>", "(): ", and "() {".
			// This is an arrow function with no parameters.
			// The last one is not actually an arrow function,
			// but this is probably what the user intended.
			third := next_token(p)
			#partial switch third {
			case .Equals_Greater_Than_Token, .Colon_Token, .Open_Brace_Token:
				return .True
			}
			return .False
		}

		// If encounter "([" or "({", this could be the start of a binding pattern.
		// Examples:
		//      ([ x ]) => { }
		//      ({ x }) => { }
		//      ([ x ])
		//      ({ x })
		if second == .Open_Bracket_Token || second == .Open_Brace_Token {
			return .Unknown
		}

		// Simple case: "(..."
		// This is an arrow function with a rest parameter.
		if second == .Dot_Dot_Dot_Token {
			return .True
		}

		// Check for "(xxx yyy", where xxx is a modifier and yyy is an identifier. This
		// isn't actually allowed, but we want to treat it as a lambda so we can provide
		// a good error message.
		if is_modifier_kind(second) && second != .Async_Keyword && look_ahead(p, next_token_is_identifier) {
			if next_token(p) == .As_Keyword {
				// https://github.com/microsoft/TypeScript/issues/44466
				return .False
			}
			return .True
		}

		// If we had "(" followed by something that's not an identifier,
		// then this definitely doesn't look like a lambda.  "this" is not
		// valid, but we want to parse it and then give a semantic error.
		if !is_identifier(p) && second != .This_Keyword {
			return .False
		}

		#partial switch next_token(p) {
		case .Colon_Token:
			// If we have something like "(a:", then we must have a
			// type-annotated parameter in an arrow function expression.
			return .True
		case .Question_Token:
			next_token(p)
			// If we have "(a?:" or "(a?," or "(a?=" or "(a?)" then it is definitely a lambda.
			#partial switch token(p) {
			case .Colon_Token, .Comma_Token, .Equals_Token, .Close_Paren_Token:
				return .True
			}
			// Otherwise it is definitely not a lambda.
			return .False
		case .Comma_Token, .Equals_Token, .Close_Paren_Token:
			// If we have "(a," or "(a=" or "(a)" this *could* be an arrow function
			return .Unknown
		}
		// It is definitely not an arrow function
		return .False
	}

	// first == .Less_Than_Token
	// If we have "<" not followed by an identifier,
	// then this definitely is not an arrow function.
	if !is_identifier(p) && token(p) != .Const_Keyword {
		return .False
	}
	// JSX overrides
	if p.s.language_variant == .JSX {
		is_arrow := look_ahead(p, proc(p: ^Parser) -> bool {
			parse_optional(p, .Const_Keyword)
			third := next_token(p)
			if third == .Extends_Keyword {
				fourth := next_token(p)
				#partial switch fourth {
				case .Equals_Token, .Greater_Than_Token, .Slash_Token:
					return false
				}
				return true
			} else if third == .Comma_Token || third == .Equals_Token {
				return true
			}
			return false
		})
		if is_arrow { return .True }
		return .False
	}
	// This *could* be a parenthesized arrow function.
	return .Unknown
}

parse_possible_parenthesized_arrow_function_expression :: proc(p: ^Parser, allow_return_type_in_arrow_function: bool) -> ^Node {
	token_pos := p.s.token_start
	if token_pos in p.not_parenthesized_arrow { return nil }
	result := parse_parenthesized_arrow_function_expression(p, false, allow_return_type_in_arrow_function)
	if result == nil {
		p.not_parenthesized_arrow[token_pos] = {}
	}
	return result
}

try_parse_async_simple_arrow_function_expression :: proc(p: ^Parser, allow_return_type_in_arrow_function: bool) -> ^Node {
	// We do a check here so that we won't be doing unnecessarily call to "lookAhead"
	if token(p) == .Async_Keyword {
		if look_ahead_tristate(p, is_un_parenthesized_async_arrow_function_worker) == .True {
			pos := node_pos(p)
			async_modifier := parse_modifiers_for_arrow_function(p)
			expr := parse_binary_expression_or_higher(p, .Lowest)
			return parse_simple_arrow_function_expression(p, pos, expr, allow_return_type_in_arrow_function, async_modifier)
		}
	}
	return nil
}

is_un_parenthesized_async_arrow_function_worker :: proc(p: ^Parser) -> Tristate {
	// AsyncArrowFunctionExpression:
	//      1) async[no LineTerminator here]AsyncArrowBindingIdentifier[?Yield][no LineTerminator here]=>AsyncConciseBody[?In]
	//      2) CoverCallExpressionAndAsyncArrowHead[?Yield, ?Await][no LineTerminator here]=>AsyncConciseBody[?In]
	if token(p) == .Async_Keyword {
		next_token(p)
		// If the "async" is followed by "=>" token then it is not a beginning of an async arrow-function
		// but instead a simple arrow-function which will be parsed inside "parseAssignmentExpressionOrHigher"
		if has_preceding_line_break(p) || token(p) == .Equals_Greater_Than_Token {
			return .False
		}
		// Check for un-parenthesized AsyncArrowFunction
		expr := parse_binary_expression_or_higher(p, .Lowest)
		if !has_preceding_line_break(p) && expr.kind == .Identifier && token(p) == .Equals_Greater_Than_Token {
			return .True
		}
	}
	return .False
}

type_has_arrow_function_blocking_parse_error :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Type_Reference:
		return ast.node_is_missing(n.data.(ast.Type_Reference).name)
	case .Function_Type, .Constructor_Type:
		d := n.data.(ast.Function_Like)
		return is_missing_list(d.parameters) || type_has_arrow_function_blocking_parse_error(d.type)
	case .Parenthesized_Type:
		return type_has_arrow_function_blocking_parse_error(n.data.(ast.Single).child)
	}
	return false
}

parse_parenthesized_arrow_function_expression :: proc(p: ^Parser, allow_ambiguity: bool, allow_return_type_in_arrow_function: bool) -> ^Node {
	pos := node_pos(p)
	modifiers := parse_modifiers_for_arrow_function(p)
	flags: Signature_Flags
	if modifiers_has(modifiers, .Async_Keyword) { flags += {.Await} }
	// Arrow functions are never generators.
	//
	// If we're speculatively parsing a signature for a parenthesized arrow function, then
	// we have to have a complete parameter list.  Otherwise we might see something like
	// a => (b => c)
	// And think that "(b =>" was actually a parenthesized arrow function with a missing
	// close paren.
	type_parameters := parse_type_parameters(p)

	parameters: ^Node_List
	if !parse_expected(p, .Open_Paren_Token) {
		if !allow_ambiguity { return nil }
		parameters = create_missing_list(p)
	} else {
		parameters = parse_parameters_worker(p, flags, allow_ambiguity)
		if parameters == nil { return nil }
		if !parse_expected(p, .Close_Paren_Token) && !allow_ambiguity { return nil }
	}

	has_return_colon := token(p) == .Colon_Token
	type := parse_return_type(p, .Colon_Token, false)
	if type != nil && !allow_ambiguity && type_has_arrow_function_blocking_parse_error(type) {
		return nil
	}

	// Parsing a signature isn't enough.
	// Parenthesized arrow signatures often look like other valid expressions.
	// For instance:
	//  - "(x = 10)" is an assignment expression parsed as a signature with a default parameter value.
	//  - "(x,y)" is a comma expression parsed as a signature with two parameters.
	//  - "a ? (b): c" will have "(b):" parsed as a signature with a return type annotation.
	//  - "a ? (b): function() {}" will too, since function() is a valid JSDoc function type.
	//  - "a ? (b): (function() {})" as well, but inside of a parenthesized type with an arbitrary amount of nesting.
	//
	// So we need just a bit of lookahead to ensure that it can only be a signature.
	if !allow_ambiguity && token(p) != .Equals_Greater_Than_Token && token(p) != .Open_Brace_Token {
		// Returning undefined here will cause our caller to rewind to where we started from.
		return nil
	}

	// If we have an arrow, then try to parse the body. Even if not, try to parse if we have an opening brace, just in case we're in an error state.
	last_token := token(p)
	equals_greater_than := parse_expected_token(p, .Equals_Greater_Than_Token)
	body: ^Node
	if last_token == .Equals_Greater_Than_Token || last_token == .Open_Brace_Token {
		body = parse_arrow_function_expression_body(p, modifiers_has(modifiers, .Async_Keyword), allow_return_type_in_arrow_function)
	} else {
		body = parse_identifier(p)
	}

	// Given:
	//     x ? (a): b => c
	// `(a): b => c` is a valid arrow function, but `x ? (a)` is also a valid conditional
	// expression. When the return type is disallowed (we're parsing the true branch of a
	// conditional) and there's no colon after the signature, there was never a return type.
	if !allow_return_type_in_arrow_function && has_return_colon {
		// However, if the arrow function we were able to parse is followed by another colon
		// as in:
		//     a ? (x): string => x : y
		// then allow the arrow function, and treat the second colon as terminating
		// the conditional expression. It's okay to do this because this code would
		// be a syntax error in JavaScript (as the second colon shouldn't be there).
		if token(p) != .Colon_Token { return nil }
	}

	return finish(p, new_node(p, .Arrow_Function, ast.Function_Like{
		modifiers = modifiers, type_parameters = type_parameters, parameters = parameters,
		type = type, equals_greater_than_token = equals_greater_than, body = body,
	}), pos)
}

parse_arrow_function_expression_body :: proc(p: ^Parser, is_async: bool, allow_return_type_in_arrow_function: bool) -> ^Node {
	if token(p) == .Open_Brace_Token {
		return parse_function_block(p, is_async ? {.Await} : {})
	}
	if token(p) != .Semicolon_Token && token(p) != .Function_Keyword && token(p) != .Class_Keyword &&
	   is_start_of_statement(p) && !is_start_of_expression_statement(p) {
		// Check if we got a plain statement (i.e. no expression-statements, no function/class expressions/declarations)
		//
		// Here we try to recover from a potential error situation in the case where the
		// user meant to supply a block. For example, if the user wrote:
		//
		//  a =>
		//      let v = 0;
		//  }
		//
		// they may be missing an open brace.  Check to see if that's the case so we can
		// try to recover better.  If we don't do this, then the next close curly we see may end
		// up preemptively closing the containing construct.
		//
		// Note: even when 'IgnoreMissingOpenBrace' is passed, parseBody will still error.
		return parse_function_block(p, is_async ? {.Ignore_Missing_Open_Brace, .Await} : {.Ignore_Missing_Open_Brace})
	}
	saved_top_level := p.top_level
	p.top_level = false
	saved := p.context_flags
	set_context(p, .Yield, false)
	set_context(p, .Await, is_async)
	node := parse_assignment_expression_or_higher(p, allow_return_type_in_arrow_function)
	p.context_flags = saved
	p.top_level = saved_top_level
	return node
}

parse_conditional_expression_rest :: proc(p: ^Parser, left_operand: ^Node, pos: int, allow_return_type_in_arrow_function: bool) -> ^Node {
	// Note: we are passed in an expression which was produced from parseBinaryExpressionOrHigher.
	question := parse_optional_token(p, .Question_Token)
	if question == nil { return left_operand }

	// Note: we explicitly 'allowIn' in the whenTrue part of the condition expression, and
	// we do not that for the 'whenFalse' part.
	saved := p.context_flags
	p.context_flags -= {.Disallow_In, .Decorator}
	when_true := parse_assignment_expression_or_higher(p, false)
	p.context_flags = saved
	colon := parse_expected_token(p, .Colon_Token)
	when_false: ^Node
	if !ast.node_is_missing(colon) {
		when_false = parse_assignment_expression_or_higher(p, allow_return_type_in_arrow_function)
	} else {
		when_false = create_missing_node(p, .Identifier, false, diag._0_expected, ":")
	}
	return finish(p, new_node(p, .Conditional_Expression, ast.Conditional_Expression{
		condition = left_operand, question_token = question, when_true = when_true,
		colon_token = colon, when_false = when_false,
	}), pos)
}

parse_binary_expression_or_higher :: proc(p: ^Parser, precedence: Precedence) -> ^Node {
	pos := node_pos(p)
	left_operand := parse_unary_expression_or_higher(p)
	return parse_binary_expression_rest(p, precedence, left_operand, pos)
}

parse_binary_expression_rest :: proc(p: ^Parser, precedence: Precedence, left: ^Node, pos: int) -> ^Node {
	left_operand := left
	for {
		// We either have a binary operator here, or we're finished.  We call
		// reScanGreaterToken so that we merge token sequences like > and = into >=
		re_scan_greater_token(p)
		new_precedence := binary_operator_precedence(token(p))

		// Check the precedence to see if we should "take" this operator
		// - For left associative operator (all operator but **), consume the operator,
		//   recursively call the function below, and parse binaryExpression as a rightOperand
		//   of the caller if the new precedence of the operator is greater then or equal to the current precedence.
		//   For example:
		//      a - b - c;
		//            ^token; leftOperand = b. Return b to the caller as a rightOperand
		//      a * b - c
		//            ^token; leftOperand = b. Return b to the caller as a rightOperand
		//      a - b * c;
		//            ^token; leftOperand = b. Return b * c to the caller as a rightOperand
		// - For right associative operator (**), consume the operator, recursively call the function
		//   and parse binaryExpression as a rightOperand of the caller if the new precedence of
		//   the operator is strictly grater than the current precedence
		//   For example:
		//      a ** b ** c;
		//             ^^token; leftOperand = b. Return b ** c to the caller as a rightOperand
		//      a - b ** c;
		//            ^^token; leftOperand = b. Return b ** c to the caller as a rightOperand
		//      a ** b - c
		//             ^token; leftOperand = b. Return b to the caller as a rightOperand
		consume := token(p) == .Asterisk_Asterisk_Token ? new_precedence >= precedence : new_precedence > precedence
		if !consume { break }

		if token(p) == .In_Keyword && in_context(p, .Disallow_In) { break }

		if token(p) == .As_Keyword || token(p) == .Satisfies_Keyword {
			// Make sure we *do* perform ASI for constructs like this:
			//    var x = foo
			//    as (Bar)
			// This should be parsed as an initialized variable, followed
			// by a function call to 'as' with the argument 'Bar'
			if has_preceding_line_break(p) { break }
			keyword := token(p)
			next_token(p)
			type := parse_type(p)
			left_operand = finish(p, new_node(p, keyword == .Satisfies_Keyword ? .Satisfies_Expression : .As_Expression, ast.Pair{first = left_operand, second = type}), left_operand.pos)
		} else {
			operator_token := parse_token_node(p)
			right := parse_binary_expression_or_higher(p, new_precedence)
			left_operand = make_binary_expression(p, left_operand, operator_token, right, pos)
		}
	}
	return left_operand
}

make_binary_expression :: proc(p: ^Parser, left, operator_token, right: ^Node, pos: int) -> ^Node {
	return finish(p, new_node(p, .Binary_Expression, ast.Binary{left = left, operator_token = operator_token, right = right}), pos)
}

// ---------------------------------------------------------------------------
// Unary expressions

is_update_expression :: proc(p: ^Parser) -> bool {
	// This function is called inside parseUnaryExpression to decide
	// whether to call parseSimpleUnaryExpression or call parseUpdateExpression directly
	#partial switch token(p) {
	case .Plus_Token, .Minus_Token, .Tilde_Token, .Exclamation_Token, .Delete_Keyword,
	     .Type_Of_Keyword, .Void_Keyword, .Await_Keyword:
		return false
	case .Less_Than_Token:
		// If we are not in JSX context, we are parsing TypeAssertion which is an UnaryExpression
		if p.s.language_variant != .JSX { return false }
	}
	return true
}

parse_unary_expression_or_higher :: proc(p: ^Parser) -> ^Node {
	// ES7 UpdateExpression:
	//      1) LeftHandSideExpression[?Yield]
	//      2) LeftHandSideExpression[?Yield][no LineTerminator here]++
	//      3) LeftHandSideExpression[?Yield][no LineTerminator here]--
	//      4) ++UnaryExpression[?Yield]
	//      5) --UnaryExpression[?Yield]
	if is_update_expression(p) {
		pos := node_pos(p)
		update_expression := parse_update_expression(p)
		if token(p) == .Asterisk_Asterisk_Token {
			return parse_binary_expression_rest(p, binary_operator_precedence(token(p)), update_expression, pos)
		}
		return update_expression
	}
	// ES7 UnaryExpression:
	//      1) UpdateExpression[?yield]
	//      2) delete UpdateExpression[?yield]
	//      3) void UpdateExpression[?yield]
	//      4) typeof UpdateExpression[?yield]
	//      5) + UpdateExpression[?yield]
	//      6) - UpdateExpression[?yield]
	//      7) ~ UpdateExpression[?yield]
	//      8) ! UpdateExpression[?yield]
	unary_operator := token(p)
	simple := parse_simple_unary_expression(p)
	if token(p) == .Asterisk_Asterisk_Token {
		start := scanner.skip_trivia(p.s.text, simple.pos)
		if simple.kind == .Type_Assertion_Expression {
			error_at(p, start, simple.end - start, diag.A_type_assertion_expression_is_not_allowed_in_the_left_hand_side_of_an_exponentiation_expression_Consider_enclosing_the_expression_in_parentheses)
		} else {
			error_at(p, start, simple.end - start, diag.An_unary_expression_with_the_0_operator_is_not_allowed_in_the_left_hand_side_of_an_exponentiation_expression_Consider_enclosing_the_expression_in_parentheses, ast.token_text(unary_operator))
		}
	}
	return simple
}

parse_simple_unary_expression :: proc(p: ^Parser) -> ^Node {
	#partial switch token(p) {
	case .Plus_Token, .Minus_Token, .Tilde_Token, .Exclamation_Token:
		return parse_prefix_unary_expression(p)
	case .Delete_Keyword:
		return parse_keyword_unary(p, .Delete_Expression)
	case .Type_Of_Keyword:
		return parse_keyword_unary(p, .Type_Of_Expression)
	case .Void_Keyword:
		return parse_keyword_unary(p, .Void_Expression)
	case .Less_Than_Token:
		// Just like in parseUpdateExpression, we need to avoid parsing type assertions when
		// in JSX and we see an expression like "+ <foo> bar".
		if p.s.language_variant == .JSX {
			return parse_jsx_element_or_self_closing_element_or_fragment(p, true, -1, nil, true)
		}
		// This is modified UnaryExpression grammar in TypeScript
		//  UnaryExpression (modified):
		//      < type > UnaryExpression
		return parse_type_assertion(p)
	case .Await_Keyword:
		if is_await_expression(p) {
			return parse_keyword_unary(p, .Await_Expression)
		}
	}
	return parse_update_expression(p)
}

parse_prefix_unary_expression :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	operator := token(p)
	next_token(p)
	operand := parse_simple_unary_expression(p)
	return finish(p, new_node(p, .Prefix_Unary_Expression, ast.Single{child = operand, op = operator}), pos)
}

parse_keyword_unary :: proc(p: ^Parser, kind: Kind) -> ^Node {
	pos := node_pos(p)
	next_token(p)
	expression := parse_simple_unary_expression(p)
	return finish(p, new_node(p, kind, ast.Single{child = expression}), pos)
}

is_await_expression :: proc(p: ^Parser) -> bool {
	if token(p) == .Await_Keyword {
		if in_context(p, .Await) { return true }
		// here we are using similar heuristics as 'isYieldExpression'
		return look_ahead(p, next_token_is_identifier_or_keyword_or_literal_on_same_line)
	}
	return false
}

parse_type_assertion :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Less_Than_Token)
	type := parse_type(p)
	parse_expected(p, .Greater_Than_Token)
	expression := parse_simple_unary_expression(p)
	return finish(p, new_node(p, .Type_Assertion_Expression, ast.Pair{first = type, second = expression}), pos)
}

parse_update_expression :: proc(p: ^Parser) -> ^Node {
	if token(p) == .Plus_Plus_Token || token(p) == .Minus_Minus_Token {
		pos := node_pos(p)
		operator := token(p)
		next_token(p)
		operand := parse_left_hand_side_expression_or_higher(p)
		return finish(p, new_node(p, .Prefix_Unary_Expression, ast.Single{child = operand, op = operator}), pos)
	} else if p.s.language_variant == .JSX && token(p) == .Less_Than_Token && look_ahead(p, next_token_is_identifier_or_keyword_or_greater_than) {
		// JSXElement is part of primaryExpression
		return parse_jsx_element_or_self_closing_element_or_fragment(p, true)
	}

	expression := parse_left_hand_side_expression_or_higher(p)
	if (token(p) == .Plus_Plus_Token || token(p) == .Minus_Minus_Token) && !has_preceding_line_break(p) {
		operator := token(p)
		next_token(p)
		return finish(p, new_node(p, .Postfix_Unary_Expression, ast.Single{child = expression, op = operator}), expression.pos)
	}
	return expression
}

// ---------------------------------------------------------------------------
// Left-hand-side expressions

parse_left_hand_side_expression_or_higher :: proc(p: ^Parser) -> ^Node {
	// Original Ecma:
	// LeftHandSideExpression: See 11.2
	//      NewExpression
	//      CallExpression
	//
	// Our simplification:
	//
	// LeftHandSideExpression: See 11.2
	//      MemberExpression
	//      CallExpression
	//
	// See comment in parseMemberExpressionOrHigher on how we replaced NewExpression with
	// MemberExpression to make our lives easier.
	//
	// to best understand the below code, it's important to see how CallExpression expands
	// out into its own productions:
	//
	// CallExpression:
	//      MemberExpression Arguments
	//      CallExpression Arguments
	//      CallExpression[Expression]
	//      CallExpression.IdentifierName
	//      import (AssignmentExpression)
	//      super Arguments
	//      super.IdentifierName
	//
	// Because of the recursion in these calls, we need to bottom out first. There are three
	// bottom out states we can run into: 1) We see 'super' which must start either of
	// the last two CallExpression productions. 2) We see 'import' which must start import call.
	// 3)we have a MemberExpression which either completes the LeftHandSideExpression,
	// or starts the beginning of the first four CallExpression productions.
	pos := node_pos(p)
	expression: ^Node
	if token(p) == .Import_Keyword {
		if look_ahead(p, next_token_is_open_paren_or_less_than) {
			// We don't want to eagerly consume all import keyword as import call expression so we look ahead to find "("
			// For example:
			//      var foo3 = require("subfolder
			//      import * as foo1 from "module-foo"; // Error: Expected ';' or '}'
			p.source_flags += {.Possibly_Contains_Dynamic_Import}
			expression = parse_token_node(p)
		} else if look_ahead(p, next_token_is_dot) {
			// This is an 'import.*' metaproperty (i.e. 'import.meta')
			next_token(p) // advance past the 'import'
			next_token(p) // advance past the dot
			name := parse_identifier_name(p)
			expression = finish(p, new_node(p, .Meta_Property, ast.Single{child = name, op = .Import_Keyword}), pos)
			if ast.identifier_text(name) == "defer" {
				if token(p) == .Open_Paren_Token || token(p) == .Less_Than_Token {
					p.source_flags += {.Possibly_Contains_Dynamic_Import}
				}
			} else {
				p.source_flags += {.Possibly_Contains_Import_Meta}
			}
		} else {
			expression = parse_member_expression_or_higher(p)
		}
	} else if token(p) == .Super_Keyword {
		expression = parse_super_expression(p)
	} else {
		expression = parse_member_expression_or_higher(p)
	}
	// Now, we *may* be complete.  However, we might have consumed the start of a
	// CallExpression or OptionalExpression.  As such, we need to consume the rest
	// of it here to be complete.
	return parse_call_expression_rest(p, pos, expression)
}

parse_member_expression_or_higher :: proc(p: ^Parser) -> ^Node {
	// Note: to make our lives simpler, we decompose the NewExpression productions and
	// place ObjectCreationExpression and FunctionExpression into PrimaryExpression.
	// like so:
	//
	//   PrimaryExpression : See 11.1
	//      this
	//      Identifier
	//      Literal
	//      ArrayLiteral
	//      ObjectLiteral
	//      (Expression)
	//      FunctionExpression
	//      new MemberExpression Arguments?
	//
	//   MemberExpression : See 11.2
	//      PrimaryExpression
	//      MemberExpression[Expression]
	//      MemberExpression.IdentifierName
	//
	//   CallExpression : See 11.2
	//      MemberExpression
	//      CallExpression Arguments
	//      CallExpression[Expression]
	//      CallExpression.IdentifierName
	//
	// Technically this is ambiguous.  i.e. CallExpression defines:
	//
	//   CallExpression:
	//      CallExpression Arguments
	//
	// If you see: "new Foo()"
	//
	// Then that could be treated as a single ObjectCreationExpression, or it could be
	// treated as the invocation of "new Foo".  We disambiguate that in code (to match
	// the original grammar) by making sure that if we see an ObjectCreationExpression
	// we always consume arguments if they are there. So we treat "new Foo()" as an
	// object creation only, and not at all as an invocation.  Another way to think
	// about this is that for every "new" that we see, we will consume an argument list if
	// it is there as part of the *associated* object creation node.  Any additional
	// argument lists we see, will become invocation expressions.
	//
	// Because there are no other places in the grammar now that refer to FunctionExpression
	// or ObjectCreationExpression, it is safe to push down into the PrimaryExpression
	// production.
	//
	// Because CallExpression and MemberExpression are left recursive, we need to bottom out
	// of the recursion immediately.  So we parse out a primary expression to start with.
	pos := node_pos(p)
	expression := parse_primary_expression(p)
	return parse_member_expression_rest(p, pos, expression, true)
}

parse_super_expression :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	expression := parse_token_node(p)
	if token(p) == .Less_Than_Token {
		start_pos := node_pos(p)
		m := mark(p)
		type_arguments := parse_type_arguments_in_expression(p)
		if type_arguments == nil {
			rewind(p, m)
		} else {
			error_at(p, start_pos, node_pos(p) - start_pos, diag.super_may_not_use_type_arguments)
			if !is_template_start_of_tagged_template(p) {
				// TypeScript creates this node without finishing it (pos = end = -1)
				expression = new_node(p, .Expression_With_Type_Arguments, ast.Type_Reference{name = expression, type_arguments = type_arguments})
				expression.pos = -1
				expression.end = -1
			}
		}
	}
	if token(p) == .Open_Paren_Token || token(p) == .Dot_Token || token(p) == .Open_Bracket_Token {
		return expression
	}
	// If we have seen "super" it must be followed by '(' or '.'.
	// If it wasn't then just try to parse out a '.' and report an error.
	parse_expected_token(p, .Dot_Token, diag.super_must_be_followed_by_an_argument_list_or_member_access)
	name := parse_right_side_of_dot(p, true, true)
	return finish(p, new_node(p, .Property_Access_Expression, ast.Access{expression = expression, name = name}), pos)
}

is_start_of_optional_property_or_element_access_chain :: proc(p: ^Parser) -> bool {
	return token(p) == .Question_Dot_Token && look_ahead(p, next_token_is_identifier_or_keyword_or_open_bracket_or_template)
}

parse_right_side_of_dot :: proc(p: ^Parser, allow_identifier_names: bool, allow_private_identifiers: bool, allow_unicode_escape_sequence_in_identifier_name := true) -> ^Node {
	// Technically a keyword is valid here as all identifiers and keywords are identifier names.
	// However, often we'll encounter this in error situations when the identifier or keyword
	// is actually starting another valid construct.
	//
	// So, we check for the following specific case:
	//
	//      name.
	//      identifierOrKeyword identifierNameOrKeyword
	//
	// Note: the newlines are important here.  For example, if that above code
	// were rewritten into:
	//
	//      name.identifierOrKeyword
	//      identifierNameOrKeyword
	//
	// Then we would consider it valid.  That's because ASI would take effect and
	// the code would be implicitly: "name.identifierOrKeyword; identifierNameOrKeyword".
	// In the first case though, ASI will not take effect because there is not a
	// line terminator after the identifier or keyword.
	if has_preceding_line_break(p) && ast.is_identifier_or_keyword(token(p)) {
		if look_ahead(p, next_token_is_identifier_or_keyword_on_same_line) {
			// Report that we need an identifier.  However, report it right after the dot,
			// and not on the next token.  This is because the next token might actually
			// be an identifier and the error would be quite confusing.
			return create_missing_node(p, .Identifier, true, diag.Identifier_expected)
		}
	}
	if token(p) == .Private_Identifier {
		n := parse_private_identifier(p)
		return allow_private_identifiers ? n : create_missing_node(p, .Identifier, true, diag.Identifier_expected)
	}
	if allow_identifier_names {
		return allow_unicode_escape_sequence_in_identifier_name ? parse_identifier_name(p) : parse_identifier_name_error_on_unicode_escape_sequence(p)
	}
	return parse_identifier(p)
}

try_reparse_optional_chain :: proc(node: ^Node) -> bool {
	if .Optional_Chain in node.flags { return true }
	// check for an optional chain in a non-null expression
	if node.kind == .Non_Null_Expression {
		expr := node.data.(ast.Single).child
		for expr.kind == .Non_Null_Expression && !(.Optional_Chain in expr.flags) {
			expr = expr.data.(ast.Single).child
		}
		if .Optional_Chain in expr.flags {
			// this is part of an optional chain. Walk down from `node` to `expression` and set the flag.
			n := node
			for n.kind == .Non_Null_Expression {
				n.flags += {.Optional_Chain}
				n = n.data.(ast.Single).child
			}
			return true
		}
	}
	return false
}

parse_member_expression_rest :: proc(p: ^Parser, pos: int, expr: ^Node, allow_optional_chain: bool) -> ^Node {
	expression := expr
	for {
		question_dot: ^Node
		is_property_access := false
		if allow_optional_chain && is_start_of_optional_property_or_element_access_chain(p) {
			question_dot = parse_expected_token(p, .Question_Dot_Token)
			is_property_access = ast.is_identifier_or_keyword(token(p))
		} else {
			is_property_access = parse_optional(p, .Dot_Token)
		}

		// property access
		if is_property_access {
			name := parse_right_side_of_dot(p, true, true)
			is_optional_chain := question_dot != nil || try_reparse_optional_chain(expression)
			n := new_node(p, .Property_Access_Expression, ast.Access{expression = expression, question_dot_token = question_dot, name = name})
			if is_optional_chain {
				n.flags += {.Optional_Chain}
				if name.kind == .Private_Identifier {
					error_at_range(p, name, diag.An_optional_chain_cannot_contain_private_identifiers)
				}
			}
			if expression.kind == .Expression_With_Type_Arguments {
				if targs := expression.data.(ast.Type_Reference).type_arguments; targs != nil {
					start := targs.pos - 1
					end := scanner.skip_trivia(p.s.text, targs.end) + 1
					error_at(p, start, end - start, diag.An_instantiation_expression_cannot_be_followed_by_a_property_access)
				}
			}
			expression = finish(p, n, pos)
			continue
		}

		// when in the [Decorator] context, we do not parse ElementAccess as it could be part of a ComputedPropertyName
		if (question_dot != nil || !in_context(p, .Decorator)) && parse_optional(p, .Open_Bracket_Token) {
			expression = parse_element_access_expression_rest(p, pos, expression, question_dot)
			continue
		}

		if is_template_start_of_tagged_template(p) {
			// Absorb type arguments into TemplateExpression when preceding expression is ExpressionWithTypeArguments
			if question_dot == nil && expression.kind == .Expression_With_Type_Arguments {
				d := expression.data.(ast.Type_Reference)
				expression = parse_tagged_template_rest(p, pos, d.name, question_dot, d.type_arguments)
			} else {
				expression = parse_tagged_template_rest(p, pos, expression, question_dot, nil)
			}
			continue
		}

		if question_dot == nil {
			if token(p) == .Exclamation_Token && !has_preceding_line_break(p) {
				next_token(p)
				expression = finish(p, new_node(p, .Non_Null_Expression, ast.Single{child = expression}), pos)
				continue
			}
			m := mark(p)
			type_arguments := parse_type_arguments_in_expression(p)
			if type_arguments != nil {
				expression = finish(p, new_node(p, .Expression_With_Type_Arguments, ast.Type_Reference{name = expression, type_arguments = type_arguments}), pos)
				continue
			}
			rewind(p, m)
		}
		return expression
	}
}

parse_element_access_expression_rest :: proc(p: ^Parser, pos: int, expression, question_dot: ^Node) -> ^Node {
	argument: ^Node
	if token(p) == .Close_Bracket_Token {
		argument = create_missing_node(p, .Identifier, true, diag.An_element_access_expression_should_take_an_argument)
	} else {
		argument = allow_in_and(p, parse_expression)
	}
	parse_expected(p, .Close_Bracket_Token)
	n := finish(p, new_node(p, .Element_Access_Expression, ast.Access{expression = expression, question_dot_token = question_dot, name = argument}), pos)
	if question_dot != nil || try_reparse_optional_chain(expression) { n.flags += {.Optional_Chain} }
	return n
}

parse_tagged_template_rest :: proc(p: ^Parser, pos: int, tag, question_dot: ^Node, type_arguments: ^Node_List) -> ^Node {
	template: ^Node
	if token(p) == .No_Substitution_Template_Literal {
		re_scan_template_token(p, true)
		template = parse_literal_node(p)
	} else {
		template = parse_template_expression(p, true)
	}
	n := finish(p, new_node(p, .Tagged_Template_Expression, ast.Tagged_Template{tag = tag, question_dot_token = question_dot, type_arguments = type_arguments, template = template}), pos)
	if question_dot != nil || .Optional_Chain in tag.flags { n.flags += {.Optional_Chain} }
	return n
}

parse_call_expression_rest :: proc(p: ^Parser, pos: int, expr: ^Node) -> ^Node {
	expression := expr
	for {
		expression = parse_member_expression_rest(p, pos, expression, true)
		type_arguments: ^Node_List
		question_dot := parse_optional_token(p, .Question_Dot_Token)
		if question_dot != nil {
			m := mark(p)
			type_arguments = parse_type_arguments_in_expression(p)
			if type_arguments == nil { rewind(p, m) }
			if is_template_start_of_tagged_template(p) {
				expression = parse_tagged_template_rest(p, pos, expression, question_dot, type_arguments)
				continue
			}
		}
		if type_arguments != nil || token(p) == .Open_Paren_Token {
			// Absorb type arguments into CallExpression when preceding expression is ExpressionWithTypeArguments
			if question_dot == nil && expression.kind == .Expression_With_Type_Arguments {
				d := expression.data.(ast.Type_Reference)
				type_arguments = d.type_arguments
				expression = d.name
			}
			arguments := parse_argument_list(p)
			n := finish(p, new_node(p, .Call_Expression, ast.Call{expression = expression, question_dot_token = question_dot, type_arguments = type_arguments, arguments = arguments}), pos)
			if question_dot != nil || try_reparse_optional_chain(expression) { n.flags += {.Optional_Chain} }
			expression = n
			continue
		}
		if question_dot != nil {
			// We parsed `?.` but then failed to parse anything, so report a missing identifier here.
			name := create_missing_node(p, .Identifier, false, diag.Identifier_expected)
			expression = finish(p, new_node(p, .Property_Access_Expression, ast.Access{expression = expression, question_dot_token = question_dot, name = name}), pos)
			expression.flags += {.Optional_Chain}
		}
		break
	}
	return expression
}

parse_argument_list :: proc(p: ^Parser) -> ^Node_List {
	parse_expected(p, .Open_Paren_Token)
	result := parse_delimited_list(p, .Argument_Expressions, parse_argument_expression)
	parse_expected(p, .Close_Paren_Token)
	return result
}

parse_argument_expression :: proc(p: ^Parser) -> ^Node {
	return with_context(p, {}, {.Disallow_In, .Decorator}, parse_argument_or_array_literal_element)
}

parse_argument_or_array_literal_element :: proc(p: ^Parser) -> ^Node {
	if token(p) == .Dot_Dot_Dot_Token { return parse_spread_element(p) }
	if token(p) == .Comma_Token {
		return finish(p, new_node(p, .Omitted_Expression), node_pos(p))
	}
	return parse_assignment_expression_or_higher(p, true)
}

parse_spread_element :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Dot_Dot_Dot_Token)
	expression := parse_assignment_expression_or_higher(p, true)
	return finish(p, new_node(p, .Spread_Element, ast.Single{child = expression}), pos)
}

parse_type_arguments_in_expression :: proc(p: ^Parser) -> ^Node_List {
	if in_context(p, .JavaScript_File) { return nil }
	if re_scan_less_than_token(p) != .Less_Than_Token { return nil }
	next_token(p)
	type_arguments := parse_delimited_list(p, .Type_Arguments, parse_type)
	if re_scan_greater_token(p) != .Greater_Than_Token {
		// If it doesn't have the closing `>` then it's definitely not an type argument list.
		return nil
	}
	next_token(p)
	// We successfully parsed a type argument list. The next token determines whether we want to
	// treat it as such. If the type argument list is followed by `(` or a template literal, as in
	// `f<number>(42)`, we favor the type argument interpretation even though JavaScript would view
	// it as a relational expression.
	if type_arguments != nil && can_follow_type_arguments_in_expression(p) {
		return type_arguments
	}
	return nil
}

can_follow_type_arguments_in_expression :: proc(p: ^Parser) -> bool {
	#partial switch token(p) {
	// These tokens can follow a type argument list in a call expression.
	case .Open_Paren_Token, .No_Substitution_Template_Literal, .Template_Head:
		return true
	// A type argument list followed by `<` never makes sense, and a type argument list followed
	// by `>` is ambiguous with a (re-scanned) `>>` operator, so we disqualify both. Also, in
	// this context, `+` and `-` are unary operators, not binary operators.
	case .Less_Than_Token, .Greater_Than_Token, .Plus_Token, .Minus_Token:
		return false
	}
	// We favor the type argument list interpretation when it is immediately followed by
	// a line break, a binary operator, or something that can't start an expression.
	return has_preceding_line_break(p) || is_binary_operator(p) || !is_start_of_expression(p)
}

// ---------------------------------------------------------------------------
// Primary expressions

parse_primary_expression :: proc(p: ^Parser) -> ^Node {
	#partial switch token(p) {
	case .No_Substitution_Template_Literal:
		if .Contains_Invalid_Escape in p.s.token_flags {
			re_scan_template_token(p, false)
		}
		return parse_literal_node(p)
	case .Numeric_Literal, .Big_Int_Literal, .String_Literal:
		return parse_literal_node(p)
	case .This_Keyword, .Super_Keyword, .Null_Keyword, .True_Keyword, .False_Keyword:
		return parse_token_node(p)
	case .Open_Paren_Token:
		return parse_parenthesized_expression(p)
	case .Open_Bracket_Token:
		return parse_array_literal_expression(p)
	case .Open_Brace_Token:
		return parse_object_literal_expression(p)
	case .Async_Keyword:
		// Async arrow functions are parsed earlier in parseAssignmentExpressionOrHigher.
		// If we encounter `async [no LineTerminator here] function` then this is an async
		// function; otherwise, its an identifier.
		if look_ahead(p, next_token_is_function_keyword_on_same_line) {
			return parse_function_expression(p)
		}
	case .At_Token:
		return parse_decorated_expression(p)
	case .Class_Keyword:
		return parse_class_declaration_or_expression(p, node_pos(p), nil, .Class_Expression)
	case .Function_Keyword:
		return parse_function_expression(p)
	case .New_Keyword:
		return parse_new_expression_or_new_dot_target(p)
	case .Slash_Token, .Slash_Equals_Token:
		if re_scan_slash_token(p) == .Regular_Expression_Literal {
			return parse_literal_node(p)
		}
	case .Template_Head:
		return parse_template_expression(p, false)
	case .Private_Identifier:
		return parse_private_identifier(p)
	}
	return parse_identifier(p, diag.Expression_expected)
}

parse_parenthesized_expression :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Open_Paren_Token)
	expression := allow_in_and(p, parse_expression)
	parse_expected(p, .Close_Paren_Token)
	return finish(p, new_node(p, .Parenthesized_Expression, ast.Single{child = expression}), pos)
}

parse_array_literal_expression :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	open_pos := p.s.token_start
	open_parsed := parse_expected(p, .Open_Bracket_Token)
	multiline := has_preceding_line_break(p)
	elements := parse_delimited_list(p, .Array_Literal_Members, parse_argument_or_array_literal_element)
	parse_expected_matching_brackets(p, .Open_Bracket_Token, .Close_Bracket_Token, open_parsed, open_pos)
	return finish(p, new_node(p, .Array_Literal_Expression, ast.List_Node{list = elements, multiline = multiline}), pos)
}

parse_object_literal_element :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	if parse_optional_token(p, .Dot_Dot_Dot_Token) != nil {
		expression := parse_assignment_expression_or_higher(p, true)
		return finish(p, new_node(p, .Spread_Assignment, ast.Single{child = expression}), pos)
	}
	modifiers := parse_modifiers(p, true)
	if parse_contextual_modifier(p, .Get_Keyword) {
		return parse_accessor_declaration(p, pos, modifiers, .Get_Accessor, {})
	}
	if parse_contextual_modifier(p, .Set_Keyword) {
		return parse_accessor_declaration(p, pos, modifiers, .Set_Accessor, {})
	}
	asterisk := parse_optional_token(p, .Asterisk_Token)
	token_is_identifier := is_identifier(p)
	name := parse_property_name(p)

	// Disallowing of optional property assignments and definite assignment assertion happens in the grammar checker.
	question := parse_optional_token(p, .Question_Token)
	exclamation := parse_optional_token(p, .Exclamation_Token)

	if asterisk != nil || token(p) == .Open_Paren_Token || token(p) == .Less_Than_Token {
		return parse_method_declaration(p, pos, modifiers, asterisk, name, question, exclamation)
	}

	// check if it is short-hand property assignment or normal property assignment
	// NOTE: if token is EqualsToken it is interpreted as short-hand property assignment with initializer
	// CoverInitializedName[Yield] :
	//     IdentifierReference[?Yield] Initializer[In, ?Yield]
	// this is necessary because ObjectLiteral productions are also used to cover grammar for ObjectAssignmentPattern
	if token_is_identifier && token(p) != .Colon_Token {
		equals := parse_optional_token(p, .Equals_Token)
		initializer: ^Node
		if equals != nil {
			initializer = allow_in_and(p, parse_assignment_expression_or_higher_allow_return_type)
		}
		return finish(p, new_node(p, .Shorthand_Property_Assignment, ast.Variable_Like{
			modifiers = modifiers, name = name, question_token = question, exclamation_token = exclamation,
			equals_token = equals, initializer = initializer,
		}), pos)
	}
	parse_expected(p, .Colon_Token)
	initializer := allow_in_and(p, parse_assignment_expression_or_higher_allow_return_type)
	return finish(p, new_node(p, .Property_Assignment, ast.Variable_Like{
		modifiers = modifiers, name = name, question_token = question, exclamation_token = exclamation,
		initializer = initializer,
	}), pos)
}

parse_object_literal_expression :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	open_pos := p.s.token_start
	open_parsed := parse_expected(p, .Open_Brace_Token)
	multiline := has_preceding_line_break(p)
	properties := parse_delimited_list(p, .Object_Literal_Members, parse_object_literal_element, true)
	parse_expected_matching_brackets(p, .Open_Brace_Token, .Close_Brace_Token, open_parsed, open_pos)
	return finish(p, new_node(p, .Object_Literal_Expression, ast.List_Node{list = properties, multiline = multiline}), pos)
}

parse_function_expression :: proc(p: ^Parser) -> ^Node {
	// GeneratorExpression:
	//      function* BindingIdentifier [Yield][opt](FormalParameters[Yield]){ GeneratorBody }
	//
	// FunctionExpression:
	//      function BindingIdentifier[opt](FormalParameters){ FunctionBody }
	saved_decorator := in_context(p, .Decorator)
	set_context(p, .Decorator, false)

	pos := node_pos(p)
	modifiers := parse_modifiers(p, false)
	parse_expected(p, .Function_Keyword)
	asterisk := parse_optional_token(p, .Asterisk_Token)
	flags: Signature_Flags
	if asterisk != nil { flags += {.Yield} }
	if modifiers_has(modifiers, .Async_Keyword) { flags += {.Await} }

	// doInYieldContext / doInAwaitContext only ever turn a context on
	saved := p.context_flags
	if .Yield in flags { set_context(p, .Yield, true) }
	if .Await in flags { set_context(p, .Await, true) }
	name := parse_optional_binding_identifier(p)
	p.context_flags = saved

	type_parameters := parse_type_parameters(p)
	parameters := parse_parameters(p, flags)
	type := parse_return_type(p, .Colon_Token, false)
	body := parse_function_block(p, flags)

	set_context(p, .Decorator, saved_decorator)
	return finish(p, new_node(p, .Function_Expression, ast.Function_Like{
		modifiers = modifiers, asterisk_token = asterisk, name = name,
		type_parameters = type_parameters, parameters = parameters, type = type, body = body,
	}), pos)
}

parse_decorated_expression :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	modifiers := parse_modifiers(p, true)
	if token(p) == .Class_Keyword {
		return parse_class_declaration_or_expression(p, pos, modifiers, .Class_Expression)
	}
	missing := create_missing_node(p, .Missing_Declaration, true, diag.Expression_expected)
	missing.pos = pos
	missing.data = ast.Declaration{modifiers = modifiers}
	return missing
}

parse_new_expression_or_new_dot_target :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .New_Keyword)
	if parse_optional(p, .Dot_Token) {
		name := parse_identifier_name(p)
		return finish(p, new_node(p, .Meta_Property, ast.Single{child = name, op = .New_Keyword}), pos)
	}
	expression_pos := node_pos(p)
	expression := parse_member_expression_rest(p, expression_pos, parse_primary_expression(p), false)
	type_arguments: ^Node_List
	// Absorb type arguments into NewExpression when preceding expression is ExpressionWithTypeArguments
	if expression.kind == .Expression_With_Type_Arguments {
		d := expression.data.(ast.Type_Reference)
		type_arguments = d.type_arguments
		expression = d.name
	}
	if token(p) == .Question_Dot_Token {
		start := scanner.skip_trivia(p.s.text, expression.pos)
		error_at_current_token(p, diag.Invalid_optional_chain_from_new_expression_Did_you_mean_to_call_0, p.s.text[start:expression.end])
	}
	arguments: ^Node_List
	if token(p) == .Open_Paren_Token { arguments = parse_argument_list(p) }
	return finish(p, new_node(p, .New_Expression, ast.Call{expression = expression, type_arguments = type_arguments, arguments = arguments}), pos)
}

// ---------------------------------------------------------------------------
// Templates

parse_template_head :: proc(p: ^Parser, is_tagged_template: bool) -> ^Node {
	if !is_tagged_template && .Contains_Invalid_Escape in p.s.token_flags {
		re_scan_template_token(p, false)
	}
	return parse_literal_like_node(p, token(p))
}

parse_template_middle_or_tail :: proc(p: ^Parser) -> ^Node {
	return parse_literal_like_node(p, token(p))
}

parse_literal_of_template_span :: proc(p: ^Parser, is_tagged_template: bool) -> ^Node {
	if token(p) == .Close_Brace_Token {
		re_scan_template_token(p, is_tagged_template)
		return parse_template_middle_or_tail(p)
	}
	return parse_expected_token(p, .Template_Tail, diag._0_expected, "}")
}

parse_template_spans :: proc(p: ^Parser, is_tagged_template: bool) -> ^Node_List {
	pos := node_pos(p)
	b := builder_make(p)
	for {
		span_pos := node_pos(p)
		expression := allow_in_and(p, parse_expression)
		literal := parse_literal_of_template_span(p, is_tagged_template)
		span := finish(p, new_node(p, .Template_Span, ast.Pair{first = expression, second = literal}), span_pos)
		push(&b, span)
		if literal.kind != .Template_Middle { break }
	}
	return make_list(p, b.nodes[:], pos)
}

parse_template_expression :: proc(p: ^Parser, is_tagged_template: bool) -> ^Node {
	pos := node_pos(p)
	head := parse_template_head(p, is_tagged_template)
	spans := parse_template_spans(p, is_tagged_template)
	return finish(p, new_node(p, .Template_Expression, ast.Template{head = head, spans = spans}), pos)
}
