package parser

import "../ast"
import diag "../diagnostics"
import "../scanner"

// JSX parsing, following TypeScript's parser.ts.

next_token_is_slash :: proc(p: ^Parser) -> bool {
	return next_token(p) == .Slash_Token
}

next_token_is_identifier_or_keyword_or_greater_than :: proc(p: ^Parser) -> bool {
	next_token(p)
	return ast.is_identifier_or_keyword(token(p)) || token(p) == .Greater_Than_Token
}

scan_jsx_text :: proc(p: ^Parser) -> Kind {
	p.tok = scanner.scan_jsx_token(&p.s)
	return p.tok
}

scan_jsx_identifier :: proc(p: ^Parser) -> Kind {
	p.tok = scanner.scan_jsx_identifier(&p.s)
	return p.tok
}

scan_jsx_attribute_value :: proc(p: ^Parser) -> Kind {
	p.tok = scanner.scan_jsx_attribute_value(&p.s)
	return p.tok
}

re_scan_jsx_token :: proc(p: ^Parser) -> Kind {
	p.tok = scanner.re_scan_jsx_token(&p.s)
	return p.tok
}

// tag_names_are_equivalent is TypeScript's tagNamesAreEquivalent.
tag_names_are_equivalent :: proc(lhs, rhs: ^Node) -> bool {
	if lhs.kind != rhs.kind { return false }
	#partial switch lhs.kind {
	case .Identifier:
		return ast.identifier_text(lhs) == ast.identifier_text(rhs)
	case .This_Keyword:
		return true
	case .Jsx_Namespaced_Name:
		l := lhs.data.(ast.Pair)
		r := rhs.data.(ast.Pair)
		return ast.identifier_text(l.first) == ast.identifier_text(r.first) &&
			ast.identifier_text(l.second) == ast.identifier_text(r.second)
	}
	l := lhs.data.(ast.Access)
	r := rhs.data.(ast.Access)
	return ast.identifier_text(l.name) == ast.identifier_text(r.name) && tag_names_are_equivalent(l.expression, r.expression)
}

@(private)
text_of_node :: proc(p: ^Parser, n: ^Node) -> string {
	start := scanner.skip_trivia(p.s.text, n.pos)
	if start > n.end { return "" }
	return p.s.text[start:n.end]
}

@(private)
jsx_tag_name :: proc(n: ^Node) -> ^Node {
	#partial switch d in n.data {
	case ast.Jsx_Opening: return d.tag_name
	case ast.Single: if n.kind == .Jsx_Closing_Element { return d.child }
	}
	return nil
}

parse_jsx_element_or_self_closing_element_or_fragment :: proc(p: ^Parser, in_expression_context: bool, top_invalid_node_position := -1, opening_tag: ^Node = nil, must_be_unary := false) -> ^Node {
	pos := node_pos(p)
	opening := parse_jsx_opening_or_self_closing_element_or_opening_fragment(p, in_expression_context)
	result: ^Node
	#partial switch opening.kind {
	case .Jsx_Opening_Element:
		children := parse_jsx_children(p, opening)
		closing_element: ^Node
		last_child: ^Node = len(children.nodes) > 0 ? children.nodes[len(children.nodes) - 1] : nil
		opening_tag_name := jsx_tag_name(opening)
		if last_child != nil && last_child.kind == .Jsx_Element {
			lc := last_child.data.(ast.Jsx_Element)
			lc_open := jsx_tag_name(lc.opening)
			lc_close := jsx_tag_name(lc.closing)
			if !tag_names_are_equivalent(lc_open, lc_close) && tag_names_are_equivalent(opening_tag_name, lc_close) {
				// when an unclosed JsxOpeningElement incorrectly parses its parent's JsxClosingElement,
				// restructure (<div>(...<span>...</div>)) --> (<div>(...<span>...</>)</div>)
				// (no need to error; the parent will error)
				end := lc.children.end
				empty_name := new_node(p, .Identifier, ast.Identifier{})
				empty_name.pos = end
				empty_name.end = end
				new_closing := new_node(p, .Jsx_Closing_Element, ast.Single{child = empty_name})
				new_closing.pos = end
				new_closing.end = end
				new_last := new_node(p, .Jsx_Element, ast.Jsx_Element{opening = lc.opening, children = lc.children, closing = new_closing})
				new_last.pos = lc.opening.pos
				new_last.end = end
				nodes := make([]^Node, len(children.nodes), p.allocator)
				copy(nodes, children.nodes)
				nodes[len(nodes) - 1] = new_last
				children = make_list(p, nodes, children.pos, end)
				closing_element = lc.closing
			}
		}
		if closing_element == nil {
			closing_element = parse_jsx_closing_element(p, opening, in_expression_context)
			closing_tag_name := jsx_tag_name(closing_element)
			if !tag_names_are_equivalent(opening_tag_name, closing_tag_name) {
				if opening_tag != nil && opening_tag.kind == .Jsx_Opening_Element && tag_names_are_equivalent(closing_tag_name, jsx_tag_name(opening_tag)) {
					// opening incorrectly matched with its parent's closing -- put error on opening
					error_at_range(p, opening_tag_name, diag.JSX_element_0_has_no_corresponding_closing_tag, text_of_node(p, opening_tag_name))
				} else {
					// other opening/closing mismatches -- put error on closing
					error_at_range(p, closing_tag_name, diag.Expected_corresponding_JSX_closing_tag_for_0, text_of_node(p, opening_tag_name))
				}
			}
		}
		result = finish(p, new_node(p, .Jsx_Element, ast.Jsx_Element{opening = opening, children = children, closing = closing_element}), pos)
	case .Jsx_Opening_Fragment:
		children := parse_jsx_children(p, opening)
		closing := parse_jsx_closing_fragment(p, in_expression_context)
		result = finish(p, new_node(p, .Jsx_Fragment, ast.Jsx_Element{opening = opening, children = children, closing = closing}), pos)
	case:
		// Nothing else to do for self-closing elements
		result = opening
	}

	// If the user writes the invalid code '<div></div><div></div>' in an
	// expression context, speculatively parse another JSX element and wrap
	// both in a synthetic comma expression for a better error.
	if !must_be_unary && in_expression_context && token(p) == .Less_Than_Token {
		top_bad_pos := top_invalid_node_position < 0 ? result.pos : top_invalid_node_position
		// (TypeScript uses tryParse here, but the parse always produces a
		// node, so the speculation is always kept.)
		invalid_element := parse_jsx_element_or_self_closing_element_or_fragment(p, true, top_bad_pos)
		operator_token := create_missing_node(p, .Comma_Token, false)
		operator_token.pos = invalid_element.pos
		operator_token.end = invalid_element.pos
		start := scanner.skip_trivia(p.s.text, top_bad_pos)
		error_at(p, start, invalid_element.end - start, diag.JSX_expressions_must_have_one_parent_element)
		return finish(p, new_node(p, .Binary_Expression, ast.Binary{left = result, operator_token = operator_token, right = invalid_element}), pos)
	}
	return result
}

parse_jsx_text :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	flags: u32 = token(p) == .Jsx_Text_All_White_Spaces ? ast.JSX_TEXT_ALL_WHITE_SPACES : 0
	n := new_node(p, .Jsx_Text, ast.Literal{text = p.s.token_value, token_flags = flags})
	scan_jsx_text(p)
	return finish(p, n, pos)
}

parse_jsx_child :: proc(p: ^Parser, opening_tag: ^Node, tok: Kind) -> ^Node {
	#partial switch tok {
	case .End_Of_File:
		// If we hit EOF, issue the error at the tag that lacks the closing
		// element rather than at the end of the file.
		if opening_tag.kind == .Jsx_Opening_Fragment {
			error_at_range(p, opening_tag, diag.JSX_fragment_has_no_corresponding_closing_tag)
		} else {
			// cover only 'Foo.Bar' in < Foo.Bar >
			tag := jsx_tag_name(opening_tag)
			start := min(scanner.skip_trivia(p.s.text, tag.pos), tag.end)
			error_at(p, start, tag.end - start, diag.JSX_element_0_has_no_corresponding_closing_tag, text_of_node(p, tag))
		}
		return nil
	case .Less_Than_Slash_Token, .Conflict_Marker_Trivia:
		return nil
	case .Jsx_Text, .Jsx_Text_All_White_Spaces:
		return parse_jsx_text(p)
	case .Open_Brace_Token:
		return parse_jsx_expression(p, false)
	case .Less_Than_Token:
		return parse_jsx_element_or_self_closing_element_or_fragment(p, false, -1, opening_tag)
	}
	return nil
}

parse_jsx_children :: proc(p: ^Parser, opening_tag: ^Node) -> ^Node_List {
	b := builder_make(p)
	list_pos := node_pos(p)
	saved := p.parsing_context
	p.parsing_context += {.Jsx_Children}
	for {
		child := parse_jsx_child(p, opening_tag, re_scan_jsx_token(p))
		if child == nil { break }
		push(&b, child)
		if opening_tag.kind == .Jsx_Opening_Element && child.kind == .Jsx_Element {
			c := child.data.(ast.Jsx_Element)
			if !tag_names_are_equivalent(jsx_tag_name(c.opening), jsx_tag_name(c.closing)) &&
			   tag_names_are_equivalent(jsx_tag_name(opening_tag), jsx_tag_name(c.closing)) {
				// stop after parsing a mismatched child like <div>...(<span></div>) in order to reattach the </div> higher
				break
			}
		}
	}
	p.parsing_context = saved
	return make_list(p, b.nodes[:], list_pos)
}

parse_jsx_attributes :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	properties := parse_list(p, .Jsx_Attributes, parse_jsx_attribute)
	return finish(p, new_node(p, .Jsx_Attributes, ast.List_Node{list = properties}), pos)
}

parse_jsx_opening_or_self_closing_element_or_opening_fragment :: proc(p: ^Parser, in_expression_context: bool) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Less_Than_Token)
	if token(p) == .Greater_Than_Token {
		// See below for explanation of scan_jsx_text
		scan_jsx_text(p)
		return finish(p, new_node(p, .Jsx_Opening_Fragment), pos)
	}
	tag_name := parse_jsx_element_name(p)
	type_arguments: ^Node_List
	if !in_context(p, .JavaScript_File) { type_arguments = try_parse_type_arguments(p) }
	attributes := parse_jsx_attributes(p)
	kind: Kind
	if token(p) == .Greater_Than_Token {
		// Closing tag, so scan the immediately-following text with the JSX
		// scanning instead of regular scanning to avoid treating illegal
		// characters (e.g. '#') as immediate scanning errors
		scan_jsx_text(p)
		kind = .Jsx_Opening_Element
	} else {
		parse_expected(p, .Slash_Token)
		if parse_expected(p, .Greater_Than_Token, nil, false) {
			// manually advance the scanner in order to look for jsx text inside jsx
			if in_expression_context {
				next_token(p)
			} else {
				scan_jsx_text(p)
			}
		}
		kind = .Jsx_Self_Closing_Element
	}
	return finish(p, new_node(p, kind, ast.Jsx_Opening{tag_name = tag_name, type_arguments = type_arguments, attributes = attributes}), pos)
}

parse_jsx_element_name :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	// JsxElement can have name in the form of
	//      propertyAccessExpression
	//      primaryExpression in the form of an identifier and "this" keyword
	initial := parse_jsx_tag_name(p)
	if initial.kind == .Jsx_Namespaced_Name {
		// `a:b.c` is invalid syntax; let parse_attribute report "unexpected :"
		return initial
	}
	expression := initial
	for parse_optional(p, .Dot_Token) {
		name := parse_right_side_of_dot(p, true, false, false)
		expression = finish(p, new_node(p, .Property_Access_Expression, ast.Access{expression = expression, name = name}), pos)
	}
	return expression
}

parse_identifier_name_error_on_unicode_escape_sequence :: proc(p: ^Parser) -> ^Node {
	if .Unicode_Escape in p.s.token_flags || .Extended_Unicode_Escape in p.s.token_flags {
		error_at_current_token(p, diag.Unicode_escape_sequence_cannot_appear_here)
	}
	return create_identifier(p, ast.is_identifier_or_keyword(token(p)))
}

parse_jsx_tag_name :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	scan_jsx_identifier(p)
	is_this := token(p) == .This_Keyword
	tag_name := parse_identifier_name_error_on_unicode_escape_sequence(p)
	if parse_optional(p, .Colon_Token) {
		scan_jsx_identifier(p)
		name := parse_identifier_name_error_on_unicode_escape_sequence(p)
		return finish(p, new_node(p, .Jsx_Namespaced_Name, ast.Pair{first = tag_name, second = name}), pos)
	}
	if is_this {
		return finish(p, new_node(p, .This_Keyword), pos)
	}
	return tag_name
}

parse_jsx_expression :: proc(p: ^Parser, in_expression_context: bool) -> ^Node {
	pos := node_pos(p)
	if !parse_expected(p, .Open_Brace_Token) { return nil }
	dot_dot_dot: ^Node
	expression: ^Node
	if token(p) != .Close_Brace_Token {
		if !in_expression_context {
			dot_dot_dot = parse_optional_token(p, .Dot_Dot_Dot_Token)
		}
		// Only an AssignmentExpression is valid here per the JSX spec, but
		// we can unambiguously parse a comma sequence and provide a better
		// error message in grammar checking.
		expression = parse_expression(p)
	}
	if in_expression_context {
		parse_expected(p, .Close_Brace_Token)
	} else if parse_expected(p, .Close_Brace_Token, nil, false) {
		scan_jsx_text(p)
	}
	return finish(p, new_node(p, .Jsx_Expression, ast.Pair{first = dot_dot_dot, second = expression}), pos)
}

parse_jsx_attribute :: proc(p: ^Parser) -> ^Node {
	if token(p) == .Open_Brace_Token { return parse_jsx_spread_attribute(p) }
	pos := node_pos(p)
	name := parse_jsx_attribute_name(p)
	initializer := parse_jsx_attribute_value(p)
	return finish(p, new_node(p, .Jsx_Attribute, ast.Pair{first = name, second = initializer}), pos)
}

parse_jsx_attribute_value :: proc(p: ^Parser) -> ^Node {
	if token(p) == .Equals_Token {
		if scan_jsx_attribute_value(p) == .String_Literal {
			return parse_literal_node(p)
		}
		if token(p) == .Open_Brace_Token {
			return parse_jsx_expression(p, true)
		}
		if token(p) == .Less_Than_Token {
			return parse_jsx_element_or_self_closing_element_or_fragment(p, true)
		}
		error_at_current_token(p, diag.or_JSX_element_expected)
	}
	return nil
}

parse_jsx_attribute_name :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	scan_jsx_identifier(p)
	attr_name := parse_identifier_name_error_on_unicode_escape_sequence(p)
	if parse_optional(p, .Colon_Token) {
		scan_jsx_identifier(p)
		name := parse_identifier_name_error_on_unicode_escape_sequence(p)
		return finish(p, new_node(p, .Jsx_Namespaced_Name, ast.Pair{first = attr_name, second = name}), pos)
	}
	return attr_name
}

parse_jsx_spread_attribute :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Open_Brace_Token)
	parse_expected(p, .Dot_Dot_Dot_Token)
	expression := parse_expression(p)
	parse_expected(p, .Close_Brace_Token)
	return finish(p, new_node(p, .Jsx_Spread_Attribute, ast.Single{child = expression}), pos)
}

parse_jsx_closing_element :: proc(p: ^Parser, open: ^Node, in_expression_context: bool) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Less_Than_Slash_Token)
	tag_name := parse_jsx_element_name(p)
	if parse_expected(p, .Greater_Than_Token, nil, false) {
		// manually advance the scanner in order to look for jsx text inside jsx
		if in_expression_context || !tag_names_are_equivalent(jsx_tag_name(open), tag_name) {
			next_token(p)
		} else {
			scan_jsx_text(p)
		}
	}
	return finish(p, new_node(p, .Jsx_Closing_Element, ast.Single{child = tag_name}), pos)
}

parse_jsx_closing_fragment :: proc(p: ^Parser, in_expression_context: bool) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Less_Than_Slash_Token)
	if parse_expected(p, .Greater_Than_Token, diag.Expected_corresponding_closing_tag_for_JSX_fragment, false) {
		// manually advance the scanner in order to look for jsx text inside jsx
		if in_expression_context {
			next_token(p)
		} else {
			scan_jsx_text(p)
		}
	}
	return finish(p, new_node(p, .Jsx_Closing_Fragment), pos)
}
