package parser

import "../ast"
import diag "../diagnostics"
import "../scanner"

// ---------------------------------------------------------------------------
// Type classification

is_start_of_type :: proc(p: ^Parser, in_start_of_parameter := false) -> bool {
	#partial switch token(p) {
	case .Any_Keyword, .Unknown_Keyword, .String_Keyword, .Number_Keyword, .Big_Int_Keyword,
	     .Boolean_Keyword, .Readonly_Keyword, .Symbol_Keyword, .Unique_Keyword, .Void_Keyword,
	     .Undefined_Keyword, .Null_Keyword, .This_Keyword, .Type_Of_Keyword, .Never_Keyword,
	     .Open_Brace_Token, .Open_Bracket_Token, .Less_Than_Token, .Bar_Token, .Ampersand_Token,
	     .New_Keyword, .String_Literal, .Numeric_Literal, .Big_Int_Literal, .True_Keyword,
	     .False_Keyword, .Object_Keyword, .Asterisk_Token, .Question_Token, .Exclamation_Token,
	     .Dot_Dot_Dot_Token, .Infer_Keyword, .Import_Keyword, .Asserts_Keyword,
	     .No_Substitution_Template_Literal, .Template_Head:
		return true
	case .Function_Keyword:
		return !in_start_of_parameter
	case .Minus_Token:
		return !in_start_of_parameter && look_ahead(p, next_token_is_numeric_or_big_int_literal)
	case .Open_Paren_Token:
		// Only consider '(' the start of a type if followed by ')', '...', an identifier, a modifier,
		// or something that starts a type. We don't want to consider things like '(1)' a type.
		return !in_start_of_parameter && look_ahead(p, is_start_of_parenthesized_or_function_type)
	}
	return is_identifier(p)
}

is_start_of_parenthesized_or_function_type :: proc(p: ^Parser) -> bool {
	next_token(p)
	return token(p) == .Close_Paren_Token || is_start_of_parameter(p, false) || is_start_of_type(p)
}

is_start_of_function_type_or_constructor_type :: proc(p: ^Parser) -> bool {
	if token(p) == .Less_Than_Token { return true }
	if token(p) == .Open_Paren_Token && look_ahead(p, is_unambiguously_start_of_function_type) { return true }
	return token(p) == .New_Keyword || (token(p) == .Abstract_Keyword && look_ahead(p, next_token_is_new_keyword))
}

skip_parameter_start :: proc(p: ^Parser) -> bool {
	if is_modifier_kind(token(p)) {
		// Skip modifiers
		parse_modifiers(p, false)
	}
	if is_identifier(p) || token(p) == .This_Keyword {
		next_token(p)
		return true
	}
	if token(p) == .Open_Bracket_Token || token(p) == .Open_Brace_Token {
		// Return true if we can parse an array or object binding pattern with no errors
		previous_error_count := len(p.file.diagnostics)
		parse_identifier_or_pattern(p)
		return previous_error_count == len(p.file.diagnostics)
	}
	return false
}

is_unambiguously_start_of_function_type :: proc(p: ^Parser) -> bool {
	next_token(p)
	if token(p) == .Close_Paren_Token || token(p) == .Dot_Dot_Dot_Token {
		// ( )
		// ( ...
		return true
	}
	if skip_parameter_start(p) {
		// We successfully skipped modifiers (if any) and an identifier or binding pattern,
		// now see if we have something that indicates a parameter declaration
		#partial switch token(p) {
		case .Colon_Token, .Comma_Token, .Question_Token, .Equals_Token:
			// ( xxx :
			// ( xxx ,
			// ( xxx ?
			// ( xxx =
			return true
		case .Close_Paren_Token:
			next_token(p)
			if token(p) == .Equals_Greater_Than_Token {
				// ( xxx ) =>
				return true
			}
		}
	}
	return false
}

// ---------------------------------------------------------------------------
// Types

parse_type :: proc(p: ^Parser) -> ^Node {
	if p.context_flags & {.Yield, .Await} != {} {
		return with_context(p, {}, {.Yield, .Await}, parse_type)
	}
	if is_start_of_function_type_or_constructor_type(p) {
		return parse_function_or_constructor_type(p)
	}
	pos := node_pos(p)
	type := parse_union_type_or_higher(p)
	if !in_context(p, .Disallow_Conditional_Types) && !has_preceding_line_break(p) && parse_optional(p, .Extends_Keyword) {
		// The type following 'extends' is not permitted to be another conditional type
		extends_type := disallow_conditional_types_and(p, parse_type)
		parse_expected(p, .Question_Token)
		true_type := allow_conditional_types_and(p, parse_type)
		parse_expected(p, .Colon_Token)
		false_type := allow_conditional_types_and(p, parse_type)
		return finish(p, new_node(p, .Conditional_Type, ast.Conditional_Type{type, extends_type, true_type, false_type}), pos)
	}
	return type
}

parse_type_or_type_predicate :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	type_predicate_variable: ^Node
	if is_identifier(p) {
		type_predicate_variable = try_parse_node(p, parse_type_predicate_prefix)
	}
	type := parse_type(p)
	if type_predicate_variable != nil {
		return finish(p, new_node(p, .Type_Predicate, ast.Triple{nil, type_predicate_variable, type}), pos)
	}
	return type
}

parse_type_predicate_prefix :: proc(p: ^Parser) -> ^Node {
	id := parse_identifier(p)
	if token(p) == .Is_Keyword && !has_preceding_line_break(p) {
		next_token(p)
		return id
	}
	return nil
}

parse_asserts_type_predicate :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	asserts_modifier := parse_expected_token(p, .Asserts_Keyword)
	parameter_name := token(p) == .This_Keyword ? parse_this_type_node(p) : parse_identifier(p)
	type: ^Node
	if parse_optional(p, .Is_Keyword) { type = parse_type(p) }
	return finish(p, new_node(p, .Type_Predicate, ast.Triple{asserts_modifier, parameter_name, type}), pos)
}

parse_function_or_constructor_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	modifiers := parse_modifiers_for_constructor_type(p)
	is_constructor_type := parse_optional(p, .New_Keyword)
	type_parameters := parse_type_parameters(p)
	parameters := parse_parameters(p, {.Type})
	type := parse_return_type(p, .Equals_Greater_Than_Token, false)
	return finish(p, new_node(p, is_constructor_type ? .Constructor_Type : .Function_Type, ast.Function_Like{
		modifiers = modifiers, type_parameters = type_parameters, parameters = parameters, type = type,
	}), pos)
}

parse_function_or_constructor_type_to_error :: proc(p: ^Parser, is_in_union_type: bool) -> ^Node {
	// the function type and constructor type shorthand notation
	// are not allowed directly in unions and intersections, but we'll
	// try to parse them gracefully and issue a helpful message.
	if is_start_of_function_type_or_constructor_type(p) {
		type := parse_function_or_constructor_type(p)
		message: diag.Message
		if type.kind == .Function_Type {
			message = is_in_union_type ? diag.Function_type_notation_must_be_parenthesized_when_used_in_a_union_type : diag.Function_type_notation_must_be_parenthesized_when_used_in_an_intersection_type
		} else {
			message = is_in_union_type ? diag.Constructor_type_notation_must_be_parenthesized_when_used_in_a_union_type : diag.Constructor_type_notation_must_be_parenthesized_when_used_in_an_intersection_type
		}
		error_at_range(p, type, message)
		return type
	}
	return nil
}

parse_union_or_intersection_type :: proc(p: ^Parser, operator: Kind, parse_constituent_type: proc(p: ^Parser) -> ^Node, kind: Kind) -> ^Node {
	pos := node_pos(p)
	is_union := operator == .Bar_Token
	has_leading_operator := parse_optional(p, operator)
	type: ^Node
	if has_leading_operator { type = parse_function_or_constructor_type_to_error(p, is_union) }
	if type == nil { type = parse_constituent_type(p) }
	if token(p) == operator || has_leading_operator {
		b := builder_make(p)
		push(&b, type)
		for parse_optional(p, operator) {
			t := parse_function_or_constructor_type_to_error(p, is_union)
			if t == nil { t = parse_constituent_type(p) }
			push(&b, t)
		}
		types := make_list(p, b.nodes[:], pos)
		type = finish(p, new_node(p, kind, ast.List_Node{list = types}), pos)
	}
	return type
}

parse_intersection_type_or_higher :: proc(p: ^Parser) -> ^Node {
	return parse_union_or_intersection_type(p, .Ampersand_Token, parse_type_operator_or_higher, .Intersection_Type)
}

parse_union_type_or_higher :: proc(p: ^Parser) -> ^Node {
	return parse_union_or_intersection_type(p, .Bar_Token, parse_intersection_type_or_higher, .Union_Type)
}

parse_type_operator :: proc(p: ^Parser, operator: Kind) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, operator)
	type := parse_type_operator_or_higher(p)
	return finish(p, new_node(p, .Type_Operator, ast.Single{child = type, op = operator}), pos)
}

try_parse_constraint_of_infer_type :: proc(p: ^Parser) -> ^Node {
	if parse_optional(p, .Extends_Keyword) {
		constraint := disallow_conditional_types_and(p, parse_type)
		if in_context(p, .Disallow_Conditional_Types) || token(p) != .Question_Token {
			return constraint
		}
	}
	return nil
}

parse_type_parameter_of_infer_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	name := parse_identifier(p)
	constraint := try_parse_node(p, try_parse_constraint_of_infer_type)
	return finish(p, new_node(p, .Type_Parameter, ast.Type_Parameter{name = name, constraint = constraint}), pos)
}

parse_infer_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Infer_Keyword)
	type_parameter := parse_type_parameter_of_infer_type(p)
	return finish(p, new_node(p, .Infer_Type, ast.Single{child = type_parameter}), pos)
}

parse_type_operator_or_higher :: proc(p: ^Parser) -> ^Node {
	operator := token(p)
	#partial switch operator {
	case .Key_Of_Keyword, .Unique_Keyword, .Readonly_Keyword:
		return parse_type_operator(p, operator)
	case .Infer_Keyword:
		return parse_infer_type(p)
	}
	return allow_conditional_types_and(p, parse_postfix_type_or_higher)
}

parse_postfix_type_or_higher :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	type := parse_non_array_type(p)
	for !has_preceding_line_break(p) {
		#partial switch token(p) {
		case .Exclamation_Token:
			next_token(p)
			type = finish(p, new_node(p, .JSDoc_Non_Nullable_Type, ast.Single{child = type}), pos)
		case .Question_Token:
			// If next token is start of a type we have a conditional type
			if look_ahead(p, next_token_is_start_of_type) { return type }
			next_token(p)
			type = finish(p, new_node(p, .JSDoc_Nullable_Type, ast.Single{child = type}), pos)
		case .Open_Bracket_Token:
			parse_expected(p, .Open_Bracket_Token)
			if is_start_of_type(p) {
				index_type := parse_type(p)
				parse_expected(p, .Close_Bracket_Token)
				type = finish(p, new_node(p, .Indexed_Access_Type, ast.Pair{first = type, second = index_type}), pos)
			} else {
				parse_expected(p, .Close_Bracket_Token)
				type = finish(p, new_node(p, .Array_Type, ast.Single{child = type}), pos)
			}
		case:
			return type
		}
	}
	return type
}

parse_keyword_and_no_dot :: proc(p: ^Parser) -> ^Node {
	n := parse_token_node(p)
	return token(p) == .Dot_Token ? nil : n
}

parse_this_type_node :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	next_token(p)
	return finish(p, new_node(p, .This_Type), pos)
}

parse_this_type_predicate :: proc(p: ^Parser, lhs: ^Node) -> ^Node {
	next_token(p)
	type := parse_type(p)
	return finish(p, new_node(p, .Type_Predicate, ast.Triple{nil, lhs, type}), lhs.pos)
}

parse_literal_type_node :: proc(p: ^Parser, negative: bool) -> ^Node {
	pos := node_pos(p)
	if negative { next_token(p) }
	expression: ^Node
	if token(p) == .True_Keyword || token(p) == .False_Keyword || token(p) == .Null_Keyword {
		expression = parse_token_node(p)
	} else {
		expression = parse_literal_like_node(p, token(p))
	}
	if negative {
		expression = finish(p, new_node(p, .Prefix_Unary_Expression, ast.Single{child = expression, op = .Minus_Token}), pos)
	}
	return finish(p, new_node(p, .Literal_Type, ast.Single{child = expression}), pos)
}

parse_entity_name :: proc(p: ^Parser, allow_reserved_words: bool, message: Maybe(diag.Message) = nil) -> ^Node {
	pos := node_pos(p)
	entity := allow_reserved_words ? parse_identifier_name(p, message) : parse_identifier(p, message)
	for parse_optional(p, .Dot_Token) {
		if token(p) == .Less_Than_Token {
			// The entity is part of a JSDoc-style generic. We will use the gap between `typeName` and
			// `typeArguments` to report it as a grammar error in the checker.
			break
		}
		right := parse_right_side_of_dot(p, allow_reserved_words, false)
		entity = finish(p, new_node(p, .Qualified_Name, ast.Pair{first = entity, second = right}), pos)
	}
	return entity
}

parse_entity_name_of_type_reference :: proc(p: ^Parser) -> ^Node {
	return parse_entity_name(p, true, diag.Type_expected)
}

parse_type_arguments_of_type_reference :: proc(p: ^Parser) -> ^Node_List {
	if !has_preceding_line_break(p) && re_scan_less_than_token(p) == .Less_Than_Token {
		return parse_bracketed_list(p, .Type_Arguments, parse_type, .Less_Than_Token, .Greater_Than_Token)
	}
	return nil
}

parse_type_reference :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	name := parse_entity_name_of_type_reference(p)
	type_arguments := parse_type_arguments_of_type_reference(p)
	return finish(p, new_node(p, .Type_Reference, ast.Type_Reference{name = name, type_arguments = type_arguments}), pos)
}

try_parse_type_arguments :: proc(p: ^Parser) -> ^Node_List {
	if token(p) == .Less_Than_Token {
		return parse_bracketed_list(p, .Type_Arguments, parse_type, .Less_Than_Token, .Greater_Than_Token)
	}
	return nil
}

parse_type_query :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Type_Of_Keyword)
	entity_name := parse_entity_name(p, true)
	// Make sure we perform ASI to prevent parsing the next line's type arguments as part of an instantiation expression.
	type_arguments: ^Node_List
	if !has_preceding_line_break(p) { type_arguments = try_parse_type_arguments(p) }
	return finish(p, new_node(p, .Type_Query, ast.Type_Reference{name = entity_name, type_arguments = type_arguments}), pos)
}

is_start_of_type_of_import_type :: proc(p: ^Parser) -> bool {
	next_token(p)
	return token(p) == .Import_Keyword
}

parse_import_type :: proc(p: ^Parser) -> ^Node {
	p.source_flags += {.Possibly_Contains_Dynamic_Import}
	pos := node_pos(p)
	is_type_of := parse_optional(p, .Type_Of_Keyword)
	parse_expected(p, .Import_Keyword)
	parse_expected(p, .Open_Paren_Token)
	type := parse_type(p)
	attributes: ^Node
	if parse_optional(p, .Comma_Token) {
		parse_expected(p, .Open_Brace_Token)
		current := token(p)
		if current == .With_Keyword || current == .Assert_Keyword {
			next_token(p)
		} else {
			error_at_current_token(p, diag._0_expected, "with")
		}
		parse_expected(p, .Colon_Token)
		attributes = parse_import_attributes(p, current, true)
		parse_optional(p, .Comma_Token)
		parse_expected(p, .Close_Brace_Token)
	}
	parse_expected(p, .Close_Paren_Token)
	qualifier: ^Node
	if parse_optional(p, .Dot_Token) { qualifier = parse_entity_name_of_type_reference(p) }
	type_arguments := parse_type_arguments_of_type_reference(p)
	return finish(p, new_node(p, .Import_Type, ast.Import_Type{
		argument = type, attributes = attributes, qualifier = qualifier,
		type_arguments = type_arguments, is_type_of = is_type_of,
	}), pos)
}

// ---------------------------------------------------------------------------
// Object types

parse_object_type_members :: proc(p: ^Parser) -> ^Node_List {
	if parse_expected(p, .Open_Brace_Token) {
		members := parse_list(p, .Type_Members, parse_type_member)
		parse_expected(p, .Close_Brace_Token)
		return members
	}
	return create_missing_list(p)
}

parse_type_literal :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	members := parse_object_type_members(p)
	return finish(p, new_node(p, .Type_Literal, ast.List_Node{list = members}), pos)
}

is_type_member_start :: proc(p: ^Parser) -> bool {
	// Return true if we have the start of a signature member
	t := token(p)
	if t == .Open_Paren_Token || t == .Less_Than_Token || t == .Get_Keyword || t == .Set_Keyword {
		return true
	}
	id_token := false
	// Eat up all modifiers, but hold on to the last one in case it is actually an identifier
	for is_modifier_kind(token(p)) {
		id_token = true
		next_token(p)
	}
	// Index signatures and computed property names are type members
	if token(p) == .Open_Bracket_Token { return true }
	// Try to get the first property-like token following all modifiers
	if is_literal_property_name(p) {
		id_token = true
		next_token(p)
	}
	// If we were able to get any potential identifier, check that it is
	// the start of a member declaration
	if id_token {
		#partial switch token(p) {
		case .Open_Paren_Token, .Less_Than_Token, .Question_Token, .Colon_Token, .Comma_Token:
			return true
		}
		return can_parse_semicolon(p)
	}
	return false
}

parse_signature_member :: proc(p: ^Parser, kind: Kind) -> ^Node {
	pos := node_pos(p)
	if kind == .Construct_Signature { parse_expected(p, .New_Keyword) }
	type_parameters := parse_type_parameters(p)
	parameters := parse_parameters(p, {.Type})
	type := parse_return_type(p, .Colon_Token, true)
	parse_type_member_semicolon(p)
	return finish(p, new_node(p, kind, ast.Function_Like{type_parameters = type_parameters, parameters = parameters, type = type}), pos)
}

is_index_signature :: proc(p: ^Parser) -> bool {
	return token(p) == .Open_Bracket_Token && look_ahead(p, is_unambiguously_index_signature)
}

is_unambiguously_index_signature :: proc(p: ^Parser) -> bool {
	// The only allowed sequence is:
	//
	//   [id:
	//
	// However, for error recovery, we also check the following cases:
	//
	//   [...
	//   [id,
	//   [id?,
	//   [id?:
	//   [id?]
	//   [public id
	//   [private id
	//   [protected id
	//   []
	//
	next_token(p)
	if token(p) == .Dot_Dot_Dot_Token || token(p) == .Close_Bracket_Token { return true }
	if is_modifier_kind(token(p)) {
		next_token(p)
		if is_identifier(p) { return true }
	} else if !is_identifier(p) {
		return false
	} else {
		// Skip the identifier
		next_token(p)
	}
	// A colon signifies a well formed indexer
	// A comma should be a badly formed indexer because comma expressions are not allowed
	// in computed properties.
	if token(p) == .Colon_Token || token(p) == .Comma_Token { return true }
	// Question mark could be an indexer with an optional property,
	// or it could be a conditional expression in a computed property.
	if token(p) != .Question_Token { return false }
	// If any of the following tokens are after the question mark, it cannot
	// be a conditional expression, so treat it as an indexer.
	next_token(p)
	return token(p) == .Colon_Token || token(p) == .Comma_Token || token(p) == .Close_Bracket_Token
}

parse_index_signature_parameter :: proc(p: ^Parser) -> ^Node { return parse_parameter_worker(p, false, true) }

parse_index_signature_declaration :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	parameters := parse_bracketed_list(p, .Parameters, parse_index_signature_parameter, .Open_Bracket_Token, .Close_Bracket_Token)
	type := parse_type_annotation(p)
	parse_type_member_semicolon(p)
	return finish(p, new_node(p, .Index_Signature, ast.Function_Like{modifiers = modifiers, parameters = parameters, type = type}), pos)
}

parse_property_or_method_signature :: proc(p: ^Parser, pos: int, modifiers: ^Node_List) -> ^Node {
	name := parse_property_name(p)
	question := parse_optional_token(p, .Question_Token)
	n: ^Node
	if token(p) == .Open_Paren_Token || token(p) == .Less_Than_Token {
		// Method signatures don't exist in expression contexts.  So they have neither
		// [Yield] nor [Await]
		type_parameters := parse_type_parameters(p)
		parameters := parse_parameters(p, {.Type})
		type := parse_return_type(p, .Colon_Token, true)
		n = new_node(p, .Method_Signature, ast.Function_Like{
			modifiers = modifiers, name = name, question_token = question,
			type_parameters = type_parameters, parameters = parameters, type = type,
		})
	} else {
		type := parse_type_annotation(p)
		// Although type literal properties cannot not have initializers, we attempt
		// to parse an initializer so we can report in the checker that an interface
		// property or type literal property cannot have an initializer.
		initializer: ^Node
		if token(p) == .Equals_Token { initializer = parse_initializer(p) }
		n = new_node(p, .Property_Signature, ast.Variable_Like{
			modifiers = modifiers, name = name, question_token = question, type = type, initializer = initializer,
		})
	}
	parse_type_member_semicolon(p)
	return finish(p, n, pos)
}

parse_type_member :: proc(p: ^Parser) -> ^Node {
	if token(p) == .Open_Paren_Token || token(p) == .Less_Than_Token {
		return parse_signature_member(p, .Call_Signature)
	}
	if token(p) == .New_Keyword && look_ahead(p, next_token_is_open_paren_or_less_than) {
		return parse_signature_member(p, .Construct_Signature)
	}
	pos := node_pos(p)
	modifiers := parse_modifiers(p, false)
	if parse_contextual_modifier(p, .Get_Keyword) {
		return parse_accessor_declaration(p, pos, modifiers, .Get_Accessor, {.Type})
	}
	if parse_contextual_modifier(p, .Set_Keyword) {
		return parse_accessor_declaration(p, pos, modifiers, .Set_Accessor, {.Type})
	}
	if is_index_signature(p) {
		return parse_index_signature_declaration(p, pos, modifiers)
	}
	return parse_property_or_method_signature(p, pos, modifiers)
}

is_start_of_mapped_type :: proc(p: ^Parser) -> bool {
	next_token(p)
	if token(p) == .Plus_Token || token(p) == .Minus_Token {
		return next_token(p) == .Readonly_Keyword
	}
	if token(p) == .Readonly_Keyword { next_token(p) }
	return token(p) == .Open_Bracket_Token && next_token_is_identifier(p) && next_token(p) == .In_Keyword
}

parse_mapped_type_parameter :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	name := parse_identifier_name(p)
	parse_expected(p, .In_Keyword)
	type := parse_type(p)
	return finish(p, new_node(p, .Type_Parameter, ast.Type_Parameter{name = name, constraint = type}), pos)
}

parse_mapped_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Open_Brace_Token)
	readonly_token: ^Node
	if token(p) == .Readonly_Keyword || token(p) == .Plus_Token || token(p) == .Minus_Token {
		readonly_token = parse_token_node(p)
		if readonly_token.kind != .Readonly_Keyword {
			parse_expected(p, .Readonly_Keyword)
		}
	}
	parse_expected(p, .Open_Bracket_Token)
	type_parameter := parse_mapped_type_parameter(p)
	name_type: ^Node
	if parse_optional(p, .As_Keyword) { name_type = parse_type(p) }
	parse_expected(p, .Close_Bracket_Token)
	question_token: ^Node
	if token(p) == .Question_Token || token(p) == .Plus_Token || token(p) == .Minus_Token {
		question_token = parse_token_node(p)
		if question_token.kind != .Question_Token {
			parse_expected(p, .Question_Token)
		}
	}
	type := parse_type_annotation(p)
	parse_semicolon(p)
	members := parse_list(p, .Type_Members, parse_type_member)
	parse_expected(p, .Close_Brace_Token)
	return finish(p, new_node(p, .Mapped_Type, ast.Mapped_Type{
		readonly_token = readonly_token, type_parameter = type_parameter, name_type = name_type,
		question_token = question_token, type = type, members = members,
	}), pos)
}

// ---------------------------------------------------------------------------
// Tuples, parenthesized and template types

parse_tuple_element_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	if parse_optional(p, .Dot_Dot_Dot_Token) {
		type := parse_type(p)
		return finish(p, new_node(p, .Rest_Type, ast.Single{child = type}), pos)
	}
	type := parse_type(p)
	if type.kind == .JSDoc_Nullable_Type {
		inner := type.data.(ast.Single).child
		if type.pos == inner.pos {
			n := new_node(p, .Optional_Type, ast.Single{child = inner})
			n.pos = type.pos
			n.end = type.end
			n.flags = type.flags
			return n
		}
	}
	return type
}

is_next_token_colon_or_question_colon :: proc(p: ^Parser) -> bool {
	return next_token(p) == .Colon_Token || (token(p) == .Question_Token && next_token(p) == .Colon_Token)
}

is_tuple_element_name :: proc(p: ^Parser) -> bool {
	if token(p) == .Dot_Dot_Dot_Token {
		return ast.is_identifier_or_keyword(next_token(p)) && is_next_token_colon_or_question_colon(p)
	}
	return ast.is_identifier_or_keyword(token(p)) && is_next_token_colon_or_question_colon(p)
}

parse_tuple_element_name_or_tuple_element_type :: proc(p: ^Parser) -> ^Node {
	if look_ahead(p, is_tuple_element_name) {
		pos := node_pos(p)
		dot_dot_dot := parse_optional_token(p, .Dot_Dot_Dot_Token)
		name := parse_identifier_name(p)
		question := parse_optional_token(p, .Question_Token)
		parse_expected(p, .Colon_Token)
		type := parse_tuple_element_type(p)
		return finish(p, new_node(p, .Named_Tuple_Member, ast.Variable_Like{
			dot_dot_dot_token = dot_dot_dot, name = name, question_token = question, type = type,
		}), pos)
	}
	return parse_tuple_element_type(p)
}

parse_tuple_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	elements := parse_bracketed_list(p, .Tuple_Element_Types, parse_tuple_element_name_or_tuple_element_type, .Open_Bracket_Token, .Close_Bracket_Token)
	return finish(p, new_node(p, .Tuple_Type, ast.List_Node{list = elements}), pos)
}

parse_parenthesized_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Open_Paren_Token)
	type := parse_type(p)
	parse_expected(p, .Close_Paren_Token)
	return finish(p, new_node(p, .Parenthesized_Type, ast.Single{child = type}), pos)
}

parse_template_type_spans :: proc(p: ^Parser) -> ^Node_List {
	pos := node_pos(p)
	b := builder_make(p)
	for {
		span_pos := node_pos(p)
		type := parse_type(p)
		literal := parse_literal_of_template_span(p, false)
		span := finish(p, new_node(p, .Template_Literal_Type_Span, ast.Pair{first = type, second = literal}), span_pos)
		push(&b, span)
		if literal.kind != .Template_Middle { break }
	}
	return make_list(p, b.nodes[:], pos)
}

parse_template_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	head := parse_template_head(p, false)
	spans := parse_template_type_spans(p)
	return finish(p, new_node(p, .Template_Literal_Type, ast.Template{head = head, spans = spans}), pos)
}

parse_non_array_type :: proc(p: ^Parser) -> ^Node {
	#partial switch token(p) {
	case .Any_Keyword, .Unknown_Keyword, .String_Keyword, .Number_Keyword, .Big_Int_Keyword,
	     .Symbol_Keyword, .Boolean_Keyword, .Undefined_Keyword, .Never_Keyword, .Object_Keyword:
		// If these are followed by a dot, then parse these out as a dotted type reference instead.
		if n := try_parse_node(p, parse_keyword_and_no_dot); n != nil { return n }
		return parse_type_reference(p)
	case .Asterisk_Equals_Token:
		// If there is '*=', treat it as * followed by postfix =
		scanner.re_scan_asterisk_equals_token(&p.s)
		return parse_jsdoc_all_type(p)
	case .Asterisk_Token:
		return parse_jsdoc_all_type(p)
	case .Question_Question_Token:
		// If there is '??', treat it as prefix-'?' in JSDoc type.
		scanner.re_scan_question_token(&p.s)
		return parse_jsdoc_unknown_or_nullable_type(p)
	case .Question_Token:
		return parse_jsdoc_unknown_or_nullable_type(p)
	case .Function_Keyword:
		return parse_jsdoc_function_type(p)
	case .Exclamation_Token:
		return parse_jsdoc_non_nullable_type(p)
	case .No_Substitution_Template_Literal, .String_Literal, .Numeric_Literal, .Big_Int_Literal,
	     .True_Keyword, .False_Keyword, .Null_Keyword:
		return parse_literal_type_node(p, false)
	case .Minus_Token:
		if look_ahead(p, next_token_is_numeric_or_big_int_literal) {
			return parse_literal_type_node(p, true)
		}
		return parse_type_reference(p)
	case .Void_Keyword:
		return parse_token_node(p)
	case .This_Keyword:
		this_keyword := parse_this_type_node(p)
		if token(p) == .Is_Keyword && !has_preceding_line_break(p) {
			return parse_this_type_predicate(p, this_keyword)
		}
		return this_keyword
	case .Type_Of_Keyword:
		if look_ahead(p, is_start_of_type_of_import_type) { return parse_import_type(p) }
		return parse_type_query(p)
	case .Open_Brace_Token:
		if look_ahead(p, is_start_of_mapped_type) { return parse_mapped_type(p) }
		return parse_type_literal(p)
	case .Open_Bracket_Token:
		return parse_tuple_type(p)
	case .Open_Paren_Token:
		return parse_parenthesized_type(p)
	case .Import_Keyword:
		return parse_import_type(p)
	case .Asserts_Keyword:
		if look_ahead(p, next_token_is_identifier_or_keyword_on_same_line) {
			return parse_asserts_type_predicate(p)
		}
		return parse_type_reference(p)
	case .Template_Head:
		return parse_template_type(p)
	}
	return parse_type_reference(p)
}

// ---------------------------------------------------------------------------
// Type parameters

parse_type_parameter :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	modifiers := parse_modifiers(p, false, true)
	name := parse_identifier(p)
	constraint: ^Node
	expression: ^Node
	if parse_optional(p, .Extends_Keyword) {
		// It's not uncommon for people to write improper constraints to a generic.  If the
		// user writes a constraint that is an expression and not an actual type, then parse
		// it out as an expression (so we can recover well), but report that a type is needed
		// instead.
		if is_start_of_type(p) || !is_start_of_expression(p) {
			constraint = parse_type(p)
		} else {
			// It was not a type, and it looked like an expression.  Parse out an expression
			// here so we recover well.  Note: it is important that we call parseUnaryExpression
			// and not parseExpression here.  If the user has:
			//
			//      <T extends "">
			//
			// We do *not* want to consume the `>` as we're consuming the expression for "".
			expression = parse_unary_expression_or_higher(p)
		}
	}
	default_type: ^Node
	if parse_optional(p, .Equals_Token) { default_type = parse_type(p) }
	return finish(p, new_node(p, .Type_Parameter, ast.Type_Parameter{
		modifiers = modifiers, name = name, constraint = constraint, default_ = default_type, expression = expression,
	}), pos)
}

parse_type_parameters :: proc(p: ^Parser) -> ^Node_List {
	if token(p) == .Less_Than_Token {
		return parse_bracketed_list(p, .Type_Parameters, parse_type_parameter, .Less_Than_Token, .Greater_Than_Token)
	}
	return nil
}

// ---------------------------------------------------------------------------
// JSDoc-style types. These are accepted in TypeScript files too (the checker
// reports them), so the tree must contain them.

parse_jsdoc_all_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	next_token(p)
	return finish(p, new_node(p, .JSDoc_All_Type), pos)
}

parse_jsdoc_non_nullable_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	next_token(p)
	type := parse_non_array_type(p)
	return finish(p, new_node(p, .JSDoc_Non_Nullable_Type, ast.Single{child = type}), pos)
}

parse_jsdoc_unknown_or_nullable_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	// skip the ?
	next_token(p)
	// Need to lookahead to decide if this is a nullable or unknown type.
	//
	// Here are cases where we'll pick the unknown type:
	//
	//      Foo(?,
	//      { a: ? }
	//      Foo(?)
	//      Foo<?>
	//      Foo(?=
	//      (?|
	#partial switch token(p) {
	case .Comma_Token, .Close_Brace_Token, .Close_Paren_Token, .Greater_Than_Token, .Equals_Token, .Bar_Token:
		return finish(p, new_node(p, .JSDoc_Unknown_Type), pos)
	}
	type := parse_type(p)
	return finish(p, new_node(p, .JSDoc_Nullable_Type, ast.Single{child = type}), pos)
}

parse_jsdoc_function_type :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	if try_parse_bool(p, next_token_is_open_paren) {
		parameters := parse_parameters(p, {.Type, .JSDoc})
		type := parse_return_type(p, .Colon_Token, false)
		return finish(p, new_node(p, .JSDoc_Function_Type, ast.Function_Like{parameters = parameters, type = type}), pos)
	}
	name := parse_identifier_name(p)
	return finish(p, new_node(p, .Type_Reference, ast.Type_Reference{name = name}), pos)
}

parse_jsdoc_parameter :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	name: ^Node
	if token(p) == .This_Keyword || token(p) == .New_Keyword {
		name = parse_identifier_name(p)
		parse_expected(p, .Colon_Token)
	}
	type := parse_jsdoc_type(p)
	return finish(p, new_node(p, .Parameter, ast.Variable_Like{name = name, type = type}), pos)
}

parse_jsdoc_type :: proc(p: ^Parser) -> ^Node {
	scanner.set_skip_jsdoc_leading_asterisks(&p.s, true)
	pos := node_pos(p)
	if parse_optional(p, .Module_Keyword) {
		module_tag := new_node(p, .JSDoc_Namepath_Type, ast.Single{})
		terminate: for {
			#partial switch token(p) {
			case .Close_Brace_Token, .End_Of_File, .Comma_Token, .Whitespace_Trivia:
				break terminate
			}
			next_token_jsdoc(p)
		}
		scanner.set_skip_jsdoc_leading_asterisks(&p.s, false)
		return finish(p, module_tag, pos)
	}
	has_dot_dot_dot := parse_optional(p, .Dot_Dot_Dot_Token)
	type := parse_type_or_type_predicate(p)
	scanner.set_skip_jsdoc_leading_asterisks(&p.s, false)
	if has_dot_dot_dot {
		type = finish(p, new_node(p, .JSDoc_Variadic_Type, ast.Single{child = type}), pos)
	}
	if token(p) == .Equals_Token {
		next_token(p)
		return finish(p, new_node(p, .JSDoc_Optional_Type, ast.Single{child = type}), pos)
	}
	return type
}
