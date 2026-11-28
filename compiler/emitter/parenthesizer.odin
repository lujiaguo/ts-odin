package emitter

// Parenthesizer rules (TS factory/parenthesizerRules.ts) and the operator
// precedence utilities they use.

import "../ast"

Associativity :: enum u8 { Left, Right }

// Operator_Precedence: TS OperatorPrecedence.
Operator_Precedence :: enum i8 {
	Invalid = -1,
	Comma = 0,
	Spread,
	Yield,
	Assignment,
	Conditional,
	Logical_OR,
	Logical_AND,
	Bitwise_OR,
	Bitwise_XOR,
	Bitwise_AND,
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
}
PREC_COALESCE :: Operator_Precedence.Logical_OR

@(private)
is_assignment_operator_token :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Equals_Token, .Plus_Equals_Token, .Minus_Equals_Token, .Asterisk_Asterisk_Equals_Token, .Asterisk_Equals_Token,
	     .Slash_Equals_Token, .Percent_Equals_Token, .Less_Than_Less_Than_Equals_Token, .Greater_Than_Greater_Than_Equals_Token,
	     .Greater_Than_Greater_Than_Greater_Than_Equals_Token, .Ampersand_Equals_Token, .Caret_Equals_Token, .Bar_Equals_Token,
	     .Bar_Bar_Equals_Token, .Ampersand_Ampersand_Equals_Token, .Question_Question_Equals_Token:
		return true
	}
	return false
}

get_operator_associativity :: proc(kind: Kind, operator: Kind, has_arguments := false) -> Associativity {
	#partial switch kind {
	case .New_Expression:
		return has_arguments ? .Left : .Right
	case .Prefix_Unary_Expression, .Type_Of_Expression, .Void_Expression, .Delete_Expression, .Await_Expression,
	     .Conditional_Expression, .Yield_Expression:
		return .Right
	case .Binary_Expression:
		if operator == .Asterisk_Asterisk_Token || is_assignment_operator_token(operator) { return .Right }
	}
	return .Left
}

@(private)
get_operator :: proc(e: ^Node) -> Kind {
	#partial switch e.kind {
	case .Binary_Expression: return e.data.(ast.Binary).operator_token.kind
	case .Prefix_Unary_Expression, .Postfix_Unary_Expression: return e.data.(ast.Single).op
	}
	return e.kind
}

@(private)
new_has_arguments :: proc(e: ^Node) -> bool {
	return e.kind == .New_Expression && e.data.(ast.Call).arguments != nil
}

get_expression_associativity :: proc(e: ^Node) -> Associativity {
	return get_operator_associativity(e.kind, get_operator(e), new_has_arguments(e))
}

get_expression_precedence :: proc(e: ^Node) -> Operator_Precedence {
	return get_operator_precedence(e.kind, get_operator(e), new_has_arguments(e))
}

get_operator_precedence :: proc(node_kind: Kind, operator_kind: Kind, has_arguments := false) -> Operator_Precedence {
	#partial switch node_kind {
	case .Comma_List_Expression: return .Comma
	case .Spread_Element: return .Spread
	case .Yield_Expression: return .Yield
	case .Conditional_Expression: return .Conditional
	case .Binary_Expression:
		if operator_kind == .Comma_Token { return .Comma }
		if is_assignment_operator_token(operator_kind) { return .Assignment }
		return get_binary_operator_precedence(operator_kind)
	case .Type_Assertion_Expression, .Non_Null_Expression, .Prefix_Unary_Expression, .Type_Of_Expression,
	     .Void_Expression, .Delete_Expression, .Await_Expression:
		return .Unary
	case .Postfix_Unary_Expression: return .Update
	case .Call_Expression: return .Left_Hand_Side
	case .New_Expression: return has_arguments ? .Member : .Left_Hand_Side
	case .Tagged_Template_Expression, .Property_Access_Expression, .Element_Access_Expression, .Meta_Property:
		return .Member
	case .As_Expression, .Satisfies_Expression: return .Relational
	case .This_Keyword, .Super_Keyword, .Identifier, .Private_Identifier, .Null_Keyword, .True_Keyword, .False_Keyword,
	     .Numeric_Literal, .Big_Int_Literal, .String_Literal, .Array_Literal_Expression, .Object_Literal_Expression,
	     .Function_Expression, .Arrow_Function, .Class_Expression, .Regular_Expression_Literal,
	     .No_Substitution_Template_Literal, .Template_Expression, .Parenthesized_Expression, .Omitted_Expression,
	     .Jsx_Element, .Jsx_Self_Closing_Element, .Jsx_Fragment:
		return .Primary
	}
	return .Invalid
}

get_binary_operator_precedence :: proc(kind: Kind) -> Operator_Precedence {
	#partial switch kind {
	case .Question_Question_Token: return PREC_COALESCE
	case .Bar_Bar_Token: return .Logical_OR
	case .Ampersand_Ampersand_Token: return .Logical_AND
	case .Bar_Token: return .Bitwise_OR
	case .Caret_Token: return .Bitwise_XOR
	case .Ampersand_Token: return .Bitwise_AND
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

// get_leftmost_expression: TS getLeftmostExpression.
get_leftmost_expression :: proc(node: ^Node, stop_at_call_expressions: bool) -> ^Node {
	n := node
	for {
		#partial switch n.kind {
		case .Postfix_Unary_Expression:
			n = n.data.(ast.Single).child
			continue
		case .Binary_Expression:
			n = n.data.(ast.Binary).left
			continue
		case .Conditional_Expression:
			n = n.data.(ast.Conditional_Expression).condition
			continue
		case .Tagged_Template_Expression:
			n = n.data.(ast.Tagged_Template).tag
			continue
		case .Call_Expression:
			if stop_at_call_expressions { return n }
			n = n.data.(ast.Call).expression
			continue
		case .Element_Access_Expression, .Property_Access_Expression:
			n = n.data.(ast.Access).expression
			continue
		case .As_Expression, .Satisfies_Expression:
			n = n.data.(ast.Pair).first
			continue
		case .Non_Null_Expression, .Partially_Emitted_Expression:
			n = n.data.(ast.Single).child
			continue
		}
		return n
	}
}

is_unary_expression_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Prefix_Unary_Expression, .Postfix_Unary_Expression, .Delete_Expression, .Type_Of_Expression,
	     .Void_Expression, .Await_Expression, .Type_Assertion_Expression:
		return true
	}
	return ast.is_left_hand_side_expression_kind(k)
}

is_unary_expression :: proc(n: ^Node) -> bool {
	return is_unary_expression_kind(skip_partially_emitted_expressions(n).kind)
}

is_left_hand_side_expression :: proc(n: ^Node) -> bool {
	return ast.is_left_hand_side_expression_kind(skip_partially_emitted_expressions(n).kind)
}

is_comma_sequence :: proc(n: ^Node) -> bool {
	return n.kind == .Binary_Expression && n.data.(ast.Binary).operator_token.kind == .Comma_Token || n.kind == .Comma_List_Expression
}

@(private)
mixing_binary_operators_requires_parentheses :: proc(a, b: Kind) -> bool {
	if a == .Question_Question_Token { return b == .Ampersand_Ampersand_Token || b == .Bar_Bar_Token }
	if b == .Question_Question_Token { return a == .Ampersand_Ampersand_Token || a == .Bar_Bar_Token }
	return false
}

@(private)
operator_has_associative_property :: proc(op: Kind) -> bool {
	#partial switch op {
	case .Asterisk_Token, .Bar_Token, .Ampersand_Token, .Caret_Token, .Comma_Token: return true
	}
	return false
}

@(private)
get_literal_kind_of_binary_plus_operand :: proc(node: ^Node) -> Kind {
	n := skip_partially_emitted_expressions(node)
	if ast.is_literal(n.kind) { return n.kind }
	if n.kind == .Binary_Expression && n.data.(ast.Binary).operator_token.kind == .Plus_Token {
		d := n.data.(ast.Binary)
		left := get_literal_kind_of_binary_plus_operand(d.left)
		if ast.is_literal(left) && left == get_literal_kind_of_binary_plus_operand(d.right) { return left }
	}
	return .Unknown
}

@(private)
binary_operand_needs_parentheses :: proc(op: Kind, operand: ^Node, is_left: bool, left_operand: ^Node) -> bool {
	emitted := skip_partially_emitted_expressions(operand)
	if emitted.kind == .Binary_Expression && mixing_binary_operators_requires_parentheses(op, emitted.data.(ast.Binary).operator_token.kind) {
		return true
	}
	op_prec := get_operator_precedence(.Binary_Expression, op)
	op_assoc := get_operator_associativity(.Binary_Expression, op)
	if !is_left && operand.kind == .Arrow_Function && op_prec > .Assignment { return true }
	operand_prec := get_expression_precedence(emitted)
	if operand_prec < op_prec {
		if !is_left && op_assoc == .Right && operand.kind == .Yield_Expression { return false }
		return true
	} else if operand_prec > op_prec {
		return false
	}
	if is_left { return op_assoc == .Right }
	if emitted.kind == .Binary_Expression && emitted.data.(ast.Binary).operator_token.kind == op {
		if operator_has_associative_property(op) { return false }
		if op == .Plus_Token {
			left_kind := left_operand != nil ? get_literal_kind_of_binary_plus_operand(left_operand) : Kind.Unknown
			if ast.is_literal(left_kind) && left_kind == get_literal_kind_of_binary_plus_operand(emitted) { return false }
		}
	}
	return get_expression_associativity(emitted) == .Left
}

@(private)
parenthesize_binary_operand :: proc(op: Kind, operand: ^Node, is_left: bool, left_operand: ^Node = nil) -> ^Node {
	if skip_partially_emitted_expressions(operand).kind == .Parenthesized_Expression { return operand }
	return binary_operand_needs_parentheses(op, operand, is_left, left_operand) ? create_parenthesized_expression(operand) : operand
}

parenthesize_left_side_of_binary :: proc(n: ^Node, op: Kind) -> ^Node {
	return parenthesize_binary_operand(op, n, true)
}

parenthesize_right_side_of_binary :: proc(n: ^Node, op: Kind) -> ^Node {
	return parenthesize_binary_operand(op, n, false)
}

parenthesize_right_side_of_binary_with_left :: proc(op: Kind, left, right: ^Node) -> ^Node {
	return parenthesize_binary_operand(op, right, false, left)
}

parenthesize_expression_of_computed_property_name :: proc(n: ^Node, _: Kind) -> ^Node {
	return is_comma_sequence(n) ? create_parenthesized_expression(n) : n
}

parenthesize_condition_of_conditional_expression :: proc(n: ^Node, _: Kind) -> ^Node {
	cond_prec := get_operator_precedence(.Conditional_Expression, .Question_Token)
	if get_expression_precedence(skip_partially_emitted_expressions(n)) <= cond_prec {
		return create_parenthesized_expression(n)
	}
	return n
}

parenthesize_branch_of_conditional_expression :: proc(n: ^Node, _: Kind) -> ^Node {
	return is_comma_sequence(skip_partially_emitted_expressions(n)) ? create_parenthesized_expression(n) : n
}

parenthesize_expression_of_export_default :: proc(n: ^Node, _: Kind) -> ^Node {
	check := skip_partially_emitted_expressions(n)
	needs := is_comma_sequence(check)
	if !needs {
		#partial switch get_leftmost_expression(check, false).kind {
		case .Class_Expression, .Function_Expression: needs = true
		}
	}
	return needs ? create_parenthesized_expression(n) : n
}

parenthesize_expression_of_new :: proc(n: ^Node, _: Kind) -> ^Node {
	leftmost := get_leftmost_expression(n, true)
	#partial switch leftmost.kind {
	case .Call_Expression:
		return create_parenthesized_expression(n)
	case .New_Expression:
		return leftmost.data.(ast.Call).arguments == nil ? create_parenthesized_expression(n) : n
	}
	return parenthesize_left_side_of_access(n, .Unknown)
}

// parenthesize_left_side_of_access; op = .Question_Dot_Token means "optional chain allowed".
parenthesize_left_side_of_access :: proc(n: ^Node, op: Kind) -> ^Node {
	emitted := skip_partially_emitted_expressions(n)
	if ast.is_left_hand_side_expression_kind(emitted.kind) &&
	   (emitted.kind != .New_Expression || emitted.data.(ast.Call).arguments != nil) &&
	   (op == .Question_Dot_Token || !ast.is_optional_chain(emitted)) {
		return n
	}
	return set_text_range(create_parenthesized_expression(n), n)
}

parenthesize_operand_of_postfix_unary :: proc(n: ^Node, _: Kind) -> ^Node {
	return is_left_hand_side_expression(n) ? n : set_text_range(create_parenthesized_expression(n), n)
}

parenthesize_operand_of_prefix_unary :: proc(n: ^Node, _: Kind) -> ^Node {
	return is_unary_expression(n) ? n : set_text_range(create_parenthesized_expression(n), n)
}

parenthesize_expression_for_disallowed_comma :: proc(n: ^Node, _: Kind) -> ^Node {
	emitted := skip_partially_emitted_expressions(n)
	if get_expression_precedence(emitted) > get_operator_precedence(.Binary_Expression, .Comma_Token) { return n }
	return set_text_range(create_parenthesized_expression(n), n)
}

parenthesize_expression_of_expression_statement :: proc(n: ^Node, _: Kind) -> ^Node {
	emitted := skip_partially_emitted_expressions(n)
	if emitted.kind == .Call_Expression {
		d := emitted.data.(ast.Call)
		kind := skip_partially_emitted_expressions(d.expression).kind
		if kind == .Function_Expression || kind == .Arrow_Function {
			d.expression = set_text_range(create_parenthesized_expression(d.expression), d.expression)
			updated := clone_with_data(emitted, d)
			return restore_outer_partially_emitted(n, updated)
		}
	}
	leftmost := get_leftmost_expression(emitted, false).kind
	if leftmost == .Object_Literal_Expression || leftmost == .Function_Expression {
		return set_text_range(create_parenthesized_expression(n), n)
	}
	return n
}

@(private)
restore_outer_partially_emitted :: proc(outer, inner: ^Node) -> ^Node {
	if outer.kind == .Partially_Emitted_Expression {
		return update_single(outer, restore_outer_partially_emitted(outer.data.(ast.Single).child, inner))
	}
	return inner
}

parenthesize_concise_body_of_arrow_function :: proc(n: ^Node, _: Kind) -> ^Node {
	if n.kind != .Block && (is_comma_sequence(n) || get_leftmost_expression(n, false).kind == .Object_Literal_Expression) {
		return set_text_range(create_parenthesized_expression(n), n)
	}
	return n
}

parenthesize_check_type_of_conditional_type :: proc(n: ^Node, _: Kind) -> ^Node {
	#partial switch n.kind {
	case .Function_Type, .Constructor_Type, .Conditional_Type: return create_parenthesized_type(n)
	}
	return n
}

parenthesize_extends_type_of_conditional_type :: proc(n: ^Node, _: Kind) -> ^Node {
	if n.kind == .Conditional_Type { return create_parenthesized_type(n) }
	return n
}

parenthesize_constituent_type_of_union_type :: proc(n: ^Node, _: Kind) -> ^Node {
	#partial switch n.kind {
	case .Union_Type, .Intersection_Type: return create_parenthesized_type(n)
	}
	return parenthesize_check_type_of_conditional_type(n, .Unknown)
}

parenthesize_constituent_type_of_intersection_type :: proc(n: ^Node, _: Kind) -> ^Node {
	#partial switch n.kind {
	case .Union_Type, .Intersection_Type: return create_parenthesized_type(n)
	}
	return parenthesize_constituent_type_of_union_type(n, .Unknown)
}

parenthesize_operand_of_type_operator :: proc(n: ^Node, _: Kind) -> ^Node {
	if n.kind == .Intersection_Type { return create_parenthesized_type(n) }
	return parenthesize_constituent_type_of_intersection_type(n, .Unknown)
}

parenthesize_operand_of_readonly_type_operator :: proc(n: ^Node, _: Kind) -> ^Node {
	if n.kind == .Type_Operator { return create_parenthesized_type(n) }
	return parenthesize_operand_of_type_operator(n, .Unknown)
}

parenthesize_non_array_type_of_postfix_type :: proc(n: ^Node, _: Kind) -> ^Node {
	#partial switch n.kind {
	case .Infer_Type, .Type_Operator, .Type_Query: return create_parenthesized_type(n)
	}
	return parenthesize_operand_of_type_operator(n, .Unknown)
}

parenthesize_element_type_of_tuple_type :: proc(n: ^Node, _: Kind) -> ^Node {
	return n // JSDoc postfix `?` types are not produced by this parser
}

parenthesize_type_of_optional_type :: proc(n: ^Node, _: Kind) -> ^Node {
	return parenthesize_non_array_type_of_postfix_type(n, .Unknown)
}

parenthesize_leading_type_argument :: proc(n: ^Node, _: Kind) -> ^Node {
	if (n.kind == .Function_Type || n.kind == .Constructor_Type) {
		tp := n.data.(ast.Function_Like).type_parameters
		if tp != nil { return create_parenthesized_type(n) }
	}
	return n
}
