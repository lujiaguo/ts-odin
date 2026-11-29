package parser

// JSDoc comment parsing: a port of TypeScript's JSDocParser
// (parser.ts, namespace JSDocParser). Comments are parsed after the main
// parse, for JS files only (tsc's JSDocParsingMode.ParseForTypeErrors),
// and attached to node.jsdoc of the nodes TypeScript calls withJSDoc on.
// Comment text is kept as a plain string; {@link} parts are flattened.

import "core:strings"

import "../ast"
import diag "../diagnostics"
import "../scanner"

JSDoc_State :: enum u8 { Beginning_Of_Line, Saw_Asterisk, Saving_Comments, Saving_Backticks }

Property_Like_Parse :: enum u8 { Property, Parameter, Callback_Parameter }
Property_Like_Parses :: bit_set[Property_Like_Parse; u8]

// ---------------------------------------------------------------------------
// Attaching

// can_have_jsdoc_from_parser: the node kinds whose parse functions call
// withJSDoc.
can_have_jsdoc_from_parser :: proc(k: Kind) -> bool {
	#partial switch k {
	case .End_Of_File, .Parameter, .Call_Signature, .Construct_Signature, .Index_Signature,
	     .Property_Signature, .Method_Signature, .Named_Tuple_Member, .Function_Type, .Constructor_Type,
	     .Arrow_Function, .Parenthesized_Expression, .Spread_Assignment, .Property_Assignment,
	     .Shorthand_Property_Assignment, .Function_Expression, .Block, .Empty_Statement, .If_Statement,
	     .Do_Statement, .While_Statement, .For_Statement, .For_In_Statement, .For_Of_Statement,
	     .Break_Statement, .Continue_Statement, .Return_Statement, .With_Statement, .Case_Clause,
	     .Switch_Statement, .Throw_Statement, .Try_Statement, .Debugger_Statement, .Expression_Statement,
	     .Labeled_Statement, .Variable_Declaration, .Variable_Statement, .Function_Declaration,
	     .Constructor, .Method_Declaration, .Property_Declaration, .Get_Accessor, .Set_Accessor,
	     .Class_Static_Block_Declaration, .Semicolon_Class_Element, .Class_Declaration, .Class_Expression,
	     .Interface_Declaration, .Type_Alias_Declaration, .Enum_Declaration, .Enum_Member,
	     .Module_Declaration, .Namespace_Export_Declaration, .Import_Declaration,
	     .Import_Equals_Declaration, .Export_Specifier, .Export_Declaration, .Export_Assignment:
		return true
	}
	return false
}

// get_jsdoc_comment_ranges: TS getJSDocCommentRanges.
get_jsdoc_comment_ranges :: proc(n: ^Node, text: string, allocator := context.allocator) -> [dynamic]scanner.Comment_Range {
	ranges: [dynamic]scanner.Comment_Range
	#partial switch n.kind {
	case .Parameter, .Type_Parameter, .Function_Expression, .Arrow_Function, .Parenthesized_Expression,
	     .Variable_Declaration, .Export_Specifier:
		ranges = scanner.get_trailing_comment_ranges(text, n.pos, allocator)
		leading := scanner.get_leading_comment_ranges(text, n.pos, context.temp_allocator)
		append(&ranges, ..leading[:])
	case:
		ranges = scanner.get_leading_comment_ranges(text, n.pos, allocator)
	}
	out := make([dynamic]scanner.Comment_Range, 0, len(ranges), allocator)
	for r in ranges {
		if r.end <= n.end && r.pos + 3 < len(text) && text[r.pos + 1] == '*' && text[r.pos + 2] == '*' && text[r.pos + 3] != '/' {
			append(&out, r)
		}
	}
	return out
}

// attach_jsdoc_comments walks the tree and parses the JSDoc comments of
// every node that can have them.
attach_jsdoc_comments :: proc(p: ^Parser, root: ^Node) {
	walk :: proc(n: ^Node, user: rawptr) -> bool {
		p := (^Parser)(user)
		skip := false
		#partial switch n.kind {
		case .Expression_Statement:
			// parseExpressionOrLabeledStatement: a statement starting with `(`
			// leaves the comment to the parenthesized expression
			start := scanner.skip_trivia(p.file.text, n.pos)
			skip = start < len(p.file.text) && p.file.text[start] == '('
		case .Parameter:
			// the parameter of `x => ...` is created without JSDoc
			skip = n in p.simple_arrow_parameters
		}
		if !skip && can_have_jsdoc_from_parser(n.kind) && n.pos >= 0 {
			ranges := get_jsdoc_comment_ranges(n, p.file.text, context.temp_allocator)
			if len(ranges) > 0 {
				docs := make([dynamic]^Node, 0, len(ranges), p.allocator)
				// the parser's context when the node was finished
				saved_ctx := p.context_flags
				p.context_flags = context_flags_of_node(n.flags)
				defer p.context_flags = saved_ctx
				for r in ranges {
					if p.jsdoc_see_or_link_only && !contains_see_or_link(p.file.text[r.pos:r.end]) { continue }
					if d := parse_jsdoc_comment(p, n, r.pos, r.end - r.pos); d != nil {
						append(&docs, d)
					}
				}
				if len(docs) > 0 { n.jsdoc = docs[:] }
				if p.has_deprecated_tag {
					p.has_deprecated_tag = false
					n.flags += {.Deprecated}
				}
			}
		}
		ast.for_each_child(n, walk, p)
		return false
	}
	walk(root, p)
}

context_flags_of_node :: proc(f: ast.Node_Flags) -> Context_Flags {
	@(static, rodata) table := [Context_Flag]ast.Node_Flag{
		.Disallow_In = .Disallow_In_Context,
		.Yield = .Yield_Context,
		.Decorator = .Decorator_Context,
		.Await = .Await_Context,
		.Disallow_Conditional_Types = .Disallow_Conditional_Types_Context,
		.Ambient = .Ambient,
		.JavaScript_File = .JavaScript_File,
		.In_With_Statement = .In_With_Statement,
		.JSDoc = .JSDoc,
	}
	r: Context_Flags
	for cf in Context_Flag {
		if table[cf] in f { r += {cf} }
	}
	return r
}

// parse_jsdoc_comment: TS parseJSDocComment. Parse errors go to the file's
// jsdoc_diagnostics (reported only when the file is checked).
parse_jsdoc_comment :: proc(p: ^Parser, parent: ^Node, start, length: int) -> ^Node {
	save_tok := p.tok
	save_state := p.s.state
	save_diag := len(p.file.diagnostics)
	save_err := p.parse_error_before_next_finished_node
	saved_ctx := p.context_flags
	p.context_flags += {.JSDoc}
	comment := parse_jsdoc_comment_worker(p, start, length)
	p.context_flags = saved_ctx
	if comment != nil { comment.parent = parent }
	if .JavaScript_File in p.context_flags {
		for i in save_diag ..< len(p.file.diagnostics) {
			append(&p.file.jsdoc_diagnostics, p.file.diagnostics[i])
		}
	}
	resize(&p.file.diagnostics, save_diag)
	p.tok = save_tok
	p.s.state = save_state
	p.parse_error_before_next_finished_node = save_err
	return comment
}

is_jsdoc_like_text :: proc(text: string, start: int) -> bool {
	return start + 3 < len(text) && text[start + 1] == '*' && text[start + 2] == '*' && text[start + 3] != '/'
}

// ---------------------------------------------------------------------------
// Tokens

next_token_jsdoc :: proc(p: ^Parser) -> Kind {
	p.tok = scanner.scan_jsdoc_token(&p.s)
	return p.tok
}

next_jsdoc_comment_text_token :: proc(p: ^Parser, in_backticks: bool) -> Kind {
	p.tok = scanner.scan_jsdoc_comment_text_token(&p.s, in_backticks)
	return p.tok
}

parse_optional_jsdoc :: proc(p: ^Parser, k: Kind) -> bool {
	if p.tok == k {
		next_token_jsdoc(p)
		return true
	}
	return false
}

parse_expected_jsdoc :: proc(p: ^Parser, k: Kind) -> bool {
	if p.tok == k {
		next_token_jsdoc(p)
		return true
	}
	error_at_current_token(p, diag._0_expected, ast.token_text(k))
	return false
}

parse_expected_token_jsdoc :: proc(p: ^Parser, k: Kind) -> ^Node {
	if p.tok == k {
		pos := node_pos(p)
		next_token_jsdoc(p)
		return finish(p, new_node(p, k), pos)
	}
	return create_missing_node(p, k, false, diag._0_expected, ast.token_text(k))
}

@(private = "file")
tok_text :: proc(p: ^Parser) -> string { return p.s.text[p.s.token_start:p.s.pos] }

// js_slice: String.prototype.slice(start) with a possibly negative start.
@(private = "file")
js_slice :: proc(s: string, start: int) -> string {
	i := start
	if i < 0 { i = max(0, len(s) + i) }
	if i >= len(s) { return "" }
	return s[i:]
}

@(private = "file")
join :: proc(p: ^Parser, parts: []string) -> string {
	return strings.concatenate(parts, p.allocator)
}

@(private = "file")
remove_leading_newlines :: proc(comments: ^[dynamic]string) {
	n := 0
	for n < len(comments) && (comments[n] == "\n" || comments[n] == "\r") { n += 1 }
	if n > 0 { remove_range(comments, 0, n) }
}

@(private = "file")
remove_trailing_whitespace :: proc(comments: ^[dynamic]string) {
	for len(comments) > 0 {
		last := comments[len(comments) - 1]
		trimmed := strings.trim_right_space(last)
		if trimmed == "" {
			pop(comments)
		} else if len(trimmed) < len(last) {
			comments[len(comments) - 1] = trimmed
			break
		} else {
			break
		}
	}
}

// ---------------------------------------------------------------------------
// Comments

@(private = "file")
Comment_Builder :: struct {
	comments:   [dynamic]string,
	indent:     int,
	margin:     int,
	has_margin: bool,
}

@(private = "file")
push_comment :: proc(b: ^Comment_Builder, text: string) {
	if !b.has_margin || b.margin == 0 {
		b.margin = b.indent
		b.has_margin = true
	}
	append(&b.comments, text)
	b.indent += len(text)
}

parse_jsdoc_comment_worker :: proc(p: ^Parser, start, length: int) -> ^Node {
	content := p.s.text
	end := start + length
	if !is_jsdoc_like_text(content, start) { return nil }

	saved_tags := p.jsdoc_tags
	p.jsdoc_tags = make([dynamic]^Node, p.allocator)
	defer p.jsdoc_tags = saved_tags
	saved_links := p.jsdoc_links
	p.jsdoc_links = nil
	defer p.jsdoc_links = saved_links
	saved_pc := p.parsing_context
	p.parsing_context += {.JSDoc_Comment}

	// + 3 for leading /**, - 5 in total for /** */
	saved_end := p.s.end
	p.s.end = start + 3 + max(0, length - 5)
	scanner.reset_token_state(&p.s, start + 3)

	b := Comment_Builder{comments = make([dynamic]string, p.allocator)}
	state := JSDoc_State.Saw_Asterisk
	nl := strings.last_index_byte(content[:start + 1], '\n')
	b.indent = start - (nl + 1) + 4
	comments_pos := -1
	link_text := false

	next_token_jsdoc(p)
	for parse_optional_jsdoc(p, .Whitespace_Trivia) {}
	if parse_optional_jsdoc(p, .New_Line_Trivia) {
		state = .Beginning_Of_Line
		b.indent = 0
	}
	loop: for {
		#partial switch p.tok {
		case .At_Token:
			remove_trailing_whitespace(&b.comments)
			if comments_pos <= 0 { comments_pos = node_pos(p) }
			add_jsdoc_tag(p, parse_jsdoc_tag(p, b.indent))
			state = .Beginning_Of_Line
			b.has_margin = false
		case .New_Line_Trivia:
			append(&b.comments, tok_text(p))
			state = .Beginning_Of_Line
			b.indent = 0
		case .Asterisk_Token:
			asterisk := tok_text(p)
			if state == .Saw_Asterisk {
				state = .Saving_Comments
				push_comment(&b, asterisk)
			} else {
				state = .Saw_Asterisk
				b.indent += len(asterisk)
			}
		case .Whitespace_Trivia:
			ws := tok_text(p)
			if b.has_margin && b.indent + len(ws) > b.margin {
				append(&b.comments, js_slice(ws, b.margin - b.indent))
			}
			b.indent += len(ws)
		case .End_Of_File:
			break loop
		case .JSDoc_Comment_Text_Token:
			state = .Saving_Comments
			push_comment(&b, p.s.token_value)
		case .Open_Brace_Token:
			state = .Saving_Comments
			link_start := p.s.pos - 1
			if link_end, ok := parse_jsdoc_link(p, link_start); ok {
				if !link_text { remove_leading_newlines(&b.comments) }
				append(&b.comments, content[link_start:link_end])
				link_text = true
			} else {
				push_comment(&b, tok_text(p))
			}
		case:
			state = .Saving_Comments
			push_comment(&b, tok_text(p))
		}
		if state == .Saving_Comments {
			next_jsdoc_comment_text_token(p, false)
		} else {
			next_token_jsdoc(p)
		}
	}
	trimmed := strings.trim_right_space(join(p, b.comments[:]))

	tags: ^Node_List
	if len(p.jsdoc_tags) > 0 {
		first := p.jsdoc_tags[0]
		last := p.jsdoc_tags[len(p.jsdoc_tags) - 1]
		tags = make_list(p, p.jsdoc_tags[:], first.pos, last.end)
	}
	n := finish(p, new_node(p, .JSDoc, ast.JSDoc_Data{comment = trimmed, tags = tags, links = p.jsdoc_links[:]}), start, end)
	for l in p.jsdoc_links {
		l.parent = n
		ast.set_parent_pointers(l)
	}

	p.s.end = saved_end
	p.parsing_context = saved_pc
	return n
}

@(private = "file")
add_jsdoc_tag :: proc(p: ^Parser, tag: ^Node) {
	if tag == nil { return }
	append(&p.jsdoc_tags, tag)
}

is_next_nonwhitespace_token_end_of_file :: proc(p: ^Parser) -> bool {
	for {
		next_token_jsdoc(p)
		if p.tok == .End_Of_File { return true }
		if !(p.tok == .Whitespace_Trivia || p.tok == .New_Line_Trivia) { return false }
	}
}

skip_jsdoc_whitespace :: proc(p: ^Parser) {
	if p.tok == .Whitespace_Trivia || p.tok == .New_Line_Trivia {
		if look_ahead(p, is_next_nonwhitespace_token_end_of_file) { return }
	}
	for p.tok == .Whitespace_Trivia || p.tok == .New_Line_Trivia {
		next_token_jsdoc(p)
	}
}

skip_whitespace_or_asterisk :: proc(p: ^Parser) -> string {
	if p.tok == .Whitespace_Trivia || p.tok == .New_Line_Trivia {
		if look_ahead(p, is_next_nonwhitespace_token_end_of_file) { return "" }
	}
	preceding_line_break := .Preceding_Line_Break in p.s.token_flags
	seen_line_break := false
	indent_start := -1
	indent_end := -1
	for (preceding_line_break && p.tok == .Asterisk_Token) || p.tok == .Whitespace_Trivia || p.tok == .New_Line_Trivia {
		if indent_start < 0 { indent_start = p.s.token_start }
		indent_end = p.s.pos
		if p.tok == .New_Line_Trivia {
			preceding_line_break = true
			seen_line_break = true
			indent_start = -1
		} else if p.tok == .Asterisk_Token {
			preceding_line_break = false
		}
		next_token_jsdoc(p)
	}
	if !seen_line_break || indent_start < 0 { return "" }
	return p.s.text[indent_start:indent_end]
}

parse_trailing_tag_comments :: proc(p: ^Parser, pos, end, margin: int, indent_text: string) -> string {
	margin := margin
	// some tags, like typedef and callback, have already parsed their comments earlier
	if indent_text == "" { margin += end - pos }
	return parse_tag_comments(p, margin, js_slice(indent_text, margin), true)
}

parse_tag_comments :: proc(p: ^Parser, indent: int, initial_margin := "", has_initial_margin := false) -> string {
	b := Comment_Builder{comments = make([dynamic]string, p.allocator), indent = indent}
	state := JSDoc_State.Beginning_Of_Line
	if has_initial_margin {
		// jump straight to saving comments if there is some initial indentation
		if initial_margin != "" { push_comment(&b, initial_margin) }
		state = .Saw_Asterisk
	}
	tok := p.tok
	loop: for {
		#partial switch tok {
		case .New_Line_Trivia:
			state = .Beginning_Of_Line
			// don't use push_comment here because we want to keep the margin unchanged
			append(&b.comments, tok_text(p))
			b.indent = 0
		case .At_Token:
			scanner.reset_token_state(&p.s, p.s.pos - 1)
			break loop
		case .End_Of_File:
			break loop
		case .Whitespace_Trivia:
			ws := tok_text(p)
			// if the whitespace crosses the margin, take only the whitespace that passes the margin
			if b.has_margin && b.indent + len(ws) > b.margin {
				append(&b.comments, js_slice(ws, b.margin - b.indent))
				state = .Saving_Comments
			}
			b.indent += len(ws)
		case .Open_Brace_Token:
			state = .Saving_Comments
			link_start := p.s.pos - 1
			if link_end, ok := parse_jsdoc_link(p, link_start); ok {
				append(&b.comments, p.s.text[link_start:link_end])
			} else {
				push_comment(&b, tok_text(p))
			}
		case .Backtick_Token:
			state = state == .Saving_Backticks ? .Saving_Comments : .Saving_Backticks
			push_comment(&b, tok_text(p))
		case .JSDoc_Comment_Text_Token:
			if state != .Saving_Backticks { state = .Saving_Comments }
			push_comment(&b, p.s.token_value)
		case .Asterisk_Token:
			if state == .Beginning_Of_Line {
				// leading asterisks start recording on the *next* (non-whitespace) token
				state = .Saw_Asterisk
				b.indent += 1
			} else {
				state = .Saving_Comments
				push_comment(&b, tok_text(p))
			}
		case:
			if state != .Saving_Backticks { state = .Saving_Comments }
			push_comment(&b, tok_text(p))
		}
		if state == .Saving_Comments || state == .Saving_Backticks {
			tok = next_jsdoc_comment_text_token(p, state == .Saving_Backticks)
		} else {
			tok = next_token_jsdoc(p)
		}
	}
	remove_leading_newlines(&b.comments)
	return strings.trim_right_space(join(p, b.comments[:]))
}

// parse_jsdoc_link: TS parseJSDocLink. The link is not kept as a node; the
// end of its text is returned.
parse_jsdoc_link :: proc(p: ^Parser, start: int) -> (end: int, ok: bool) {
	m := mark(p)
	if parse_jsdoc_link_prefix(p) == "" {
		rewind(p, m)
		return 0, false
	}
	next_token_jsdoc(p) // start at token after link, then skip any whitespace
	skip_jsdoc_whitespace(p)
	if name := parse_jsdoc_link_name(p); name != nil {
		if p.jsdoc_links == nil { p.jsdoc_links = make([dynamic]^Node, p.allocator) }
		append(&p.jsdoc_links, name)
	}
	for p.tok != .Close_Brace_Token && p.tok != .New_Line_Trivia && p.tok != .End_Of_File {
		next_token_jsdoc(p)
	}
	return p.s.pos, true
}

parse_jsdoc_link_name :: proc(p: ^Parser) -> ^Node {
	if !ast.is_identifier_or_keyword(p.tok) { return nil }
	pos := node_pos(p)
	name := parse_identifier_name(p)
	for parse_optional(p, .Dot_Token) {
		right: ^Node
		if p.tok == .Private_Identifier {
			right = create_missing_node(p, .Identifier, false)
		} else {
			right = parse_identifier_name(p)
		}
		name = finish(p, new_node(p, .Qualified_Name, ast.Pair{first = name, second = right}), pos)
	}
	for p.tok == .Private_Identifier {
		right := parse_member_name_after_hash(p)
		name = finish(p, new_node(p, .JSDoc_Member_Name, ast.Pair{first = name, second = right}), pos)
	}
	return name
}

// `#id` scanned as a private identifier: rescanned as `#` `id` in TS.
@(private = "file")
parse_member_name_after_hash :: proc(p: ^Parser) -> ^Node {
	start := p.s.token_start + 1
	text := p.s.token_value
	if len(text) > 0 && text[0] == '#' { text = text[1:] }
	end := p.s.pos
	next_token(p)
	return finish(p, new_node(p, .Identifier, ast.Identifier{text = text}), start, end)
}

look_ahead_jsdoc_link_prefix :: proc(p: ^Parser) -> bool {
	return parse_jsdoc_link_prefix(p) != ""
}

parse_jsdoc_link_prefix :: proc(p: ^Parser) -> string {
	skip_whitespace_or_asterisk(p)
	if p.tok == .Open_Brace_Token && next_token_jsdoc(p) == .At_Token && ast.is_identifier_or_keyword(next_token_jsdoc(p)) {
		kind := p.s.token_value
		if is_jsdoc_link_tag(kind) { return kind }
	}
	return ""
}

is_jsdoc_link_tag :: proc(kind: string) -> bool {
	return kind == "link" || kind == "linkcode" || kind == "linkplain"
}

// ---------------------------------------------------------------------------
// Tags

@(private = "file")
new_tag :: proc(p: ^Parser, kind: Kind, tag: ast.JSDoc_Tag, start: int, end := -1) -> ^Node {
	return finish(p, new_node(p, kind, tag), start, end)
}

parse_jsdoc_tag :: proc(p: ^Parser, margin: int) -> ^Node {
	start := p.s.token_start
	next_token_jsdoc(p)

	tag_name := parse_jsdoc_identifier_name(p)
	indent_text := skip_whitespace_or_asterisk(p)

	simple :: proc(p: ^Parser, kind: Kind, start: int, tag_name: ^Node, margin: int, indent_text: string) -> ^Node {
		comment := parse_trailing_tag_comments(p, start, node_pos(p), margin, indent_text)
		return new_tag(p, kind, {tag_name = tag_name, comment = comment}, start)
	}

	switch ast.identifier_text(tag_name) {
	case "author":
		return parse_author_tag(p, start, tag_name, margin, indent_text)
	case "implements":
		return parse_augments_or_implements_tag(p, .JSDoc_Implements_Tag, start, tag_name, margin, indent_text)
	case "augments", "extends":
		return parse_augments_or_implements_tag(p, .JSDoc_Augments_Tag, start, tag_name, margin, indent_text)
	case "class", "constructor":
		return simple(p, .JSDoc_Class_Tag, start, tag_name, margin, indent_text)
	case "public":
		return simple(p, .JSDoc_Public_Tag, start, tag_name, margin, indent_text)
	case "private":
		return simple(p, .JSDoc_Private_Tag, start, tag_name, margin, indent_text)
	case "protected":
		return simple(p, .JSDoc_Protected_Tag, start, tag_name, margin, indent_text)
	case "readonly":
		return simple(p, .JSDoc_Readonly_Tag, start, tag_name, margin, indent_text)
	case "override":
		return simple(p, .JSDoc_Override_Tag, start, tag_name, margin, indent_text)
	case "deprecated":
		p.has_deprecated_tag = true
		return simple(p, .JSDoc_Deprecated_Tag, start, tag_name, margin, indent_text)
	case "this":
		return parse_this_or_enum_tag(p, .JSDoc_This_Tag, start, tag_name, margin, indent_text)
	case "enum":
		return parse_this_or_enum_tag(p, .JSDoc_Enum_Tag, start, tag_name, margin, indent_text)
	case "arg", "argument", "param":
		return parse_parameter_or_property_tag(p, start, tag_name, {.Parameter}, margin)
	case "return", "returns":
		return parse_return_tag(p, start, tag_name, margin, indent_text)
	case "template":
		return parse_template_tag(p, start, tag_name, margin, indent_text)
	case "type":
		return parse_type_tag(p, start, tag_name, margin, indent_text, true)
	case "typedef":
		return parse_typedef_tag(p, start, tag_name, margin, indent_text)
	case "callback":
		return parse_callback_tag(p, start, tag_name, margin, indent_text)
	case "overload":
		return parse_overload_tag(p, start, tag_name, margin, indent_text)
	case "satisfies":
		te := parse_jsdoc_type_expression(p, false)
		comment := parse_trailing_tag_comments(p, start, node_pos(p), margin, indent_text)
		return new_tag(p, .JSDoc_Satisfies_Tag, {tag_name = tag_name, type_expression = te, comment = comment}, start)
	case "see":
		return parse_see_tag(p, start, tag_name, margin, indent_text)
	case "exception", "throws":
		te := try_parse_jsdoc_type_expression(p)
		comment := parse_trailing_tag_comments(p, start, node_pos(p), margin, indent_text)
		return new_tag(p, .JSDoc_Throws_Tag, {tag_name = tag_name, type_expression = te, comment = comment}, start)
	case "import":
		return parse_import_tag(p, start, tag_name, margin, indent_text)
	}
	return simple(p, .JSDoc_Unknown_Tag, start, tag_name, margin, indent_text)
}

try_parse_jsdoc_type_expression :: proc(p: ^Parser) -> ^Node {
	skip_whitespace_or_asterisk(p)
	return p.tok == .Open_Brace_Token ? parse_jsdoc_type_expression(p, false) : nil
}

// parse_jsdoc_type_expression: TS parseJSDocTypeExpression.
parse_jsdoc_type_expression :: proc(p: ^Parser, may_omit_braces: bool) -> ^Node {
	pos := node_pos(p)
	has_brace := may_omit_braces ? parse_optional(p, .Open_Brace_Token) : parse_expected(p, .Open_Brace_Token)
	saved := p.context_flags
	p.context_flags += {.JSDoc}
	type := parse_jsdoc_type(p)
	p.context_flags = saved
	if !may_omit_braces || has_brace {
		parse_expected_jsdoc(p, .Close_Brace_Token)
	}
	n := finish(p, new_node(p, .JSDoc_Type_Expression, ast.Single{child = type}), pos)
	ast.set_parent_pointers(n)
	return n
}

parse_jsdoc_name_reference :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	has_brace := parse_optional(p, .Open_Brace_Token)
	p2 := node_pos(p)
	entity := parse_entity_name(p, false)
	for p.tok == .Private_Identifier {
		right := parse_member_name_after_hash(p)
		entity = finish(p, new_node(p, .JSDoc_Member_Name, ast.Pair{first = entity, second = right}), p2)
	}
	if has_brace { parse_expected_jsdoc(p, .Close_Brace_Token) }
	return finish(p, new_node(p, .JSDoc_Name_Reference, ast.Single{child = entity}), pos)
}

parse_bracket_name_in_property_and_param_tag :: proc(p: ^Parser) -> (name: ^Node, is_bracketed: bool) {
	// Looking for something like '[foo]', 'foo', '[foo.bar]' or 'foo.bar'
	is_bracketed = parse_optional_jsdoc(p, .Open_Bracket_Token)
	if is_bracketed { skip_jsdoc_whitespace(p) }
	// a markdown-quoted name: `arg` is not legal jsdoc, but occurs in the wild
	is_backquoted := parse_optional_jsdoc(p, .Backtick_Token)
	name = parse_jsdoc_entity_name(p)
	if is_backquoted { parse_expected_token_jsdoc(p, .Backtick_Token) }
	if is_bracketed {
		skip_jsdoc_whitespace(p)
		// May have an optional default, e.g. '[foo = 42]'
		if parse_optional_token(p, .Equals_Token) != nil {
			parse_expression(p)
		}
		parse_expected(p, .Close_Bracket_Token)
	}
	return
}

is_object_or_object_array_type_reference :: proc(n: ^Node) -> bool {
	if n == nil { return false }
	#partial switch n.kind {
	case .Object_Keyword:
		return true
	case .Array_Type:
		return is_object_or_object_array_type_reference(n.data.(ast.Single).child)
	case .Type_Reference:
		d := n.data.(ast.Type_Reference)
		return d.name != nil && d.name.kind == .Identifier && ast.identifier_text(d.name) == "Object" && d.type_arguments == nil
	}
	return false
}

type_expression_type :: proc(te: ^Node) -> ^Node {
	if te == nil || te.kind != .JSDoc_Type_Expression { return nil }
	return te.data.(ast.Single).child
}

parse_parameter_or_property_tag :: proc(p: ^Parser, start: int, tag_name: ^Node, target: Property_Like_Parses, indent: int) -> ^Node {
	type_expression := try_parse_jsdoc_type_expression(p)
	is_name_first := type_expression == nil
	skip_whitespace_or_asterisk(p)

	name, is_bracketed := parse_bracket_name_in_property_and_param_tag(p)
	indent_text := skip_whitespace_or_asterisk(p)

	if is_name_first && !look_ahead(p, look_ahead_jsdoc_link_prefix) {
		type_expression = try_parse_jsdoc_type_expression(p)
	}

	comment := parse_trailing_tag_comments(p, start, node_pos(p), indent, indent_text)

	if nested := parse_nested_type_literal(p, type_expression, name, target, indent); nested != nil {
		type_expression = nested
		is_name_first = true
	}
	kind: Kind = target == {.Property} ? .JSDoc_Property_Tag : .JSDoc_Parameter_Tag
	return new_tag(p, kind, {
		tag_name = tag_name, name = name, is_bracketed = is_bracketed, type_expression = type_expression,
		is_name_first = is_name_first, comment = comment,
	}, start)
}

@(private = "file")
try_parse_child_parameter_or_property_tag :: proc(p: ^Parser, target: Property_Like_Parses, indent: int, name: ^Node = nil) -> ^Node {
	m := mark(p)
	r := parse_child_parameter_or_property_tag(p, target, indent, name)
	if r == nil { rewind(p, m) }
	return r
}

parse_nested_type_literal :: proc(p: ^Parser, type_expression: ^Node, name: ^Node, target: Property_Like_Parses, indent: int) -> ^Node {
	type := type_expression_type(type_expression)
	if type == nil || !is_object_or_object_array_type_reference(type) { return nil }
	pos := node_pos(p)
	children := make([dynamic]^Node, p.allocator)
	for {
		child := try_parse_child_parameter_or_property_tag(p, target, indent, name)
		if child == nil { break }
		if child.kind == .JSDoc_Parameter_Tag || child.kind == .JSDoc_Property_Tag {
			append(&children, child)
		} else if child.kind == .JSDoc_Template_Tag {
			error_at_range(p, child.data.(ast.JSDoc_Tag).tag_name, diag.A_JSDoc_template_tag_may_not_follow_a_typedef_callback_or_overload_tag)
		}
	}
	if len(children) == 0 { return nil }
	list := make_list(p, children[:], pos)
	literal := finish(p, new_node(p, .JSDoc_Type_Literal, ast.JSDoc_Type_Literal_Data{property_tags = list, is_array_type = type.kind == .Array_Type}), pos)
	return finish(p, new_node(p, .JSDoc_Type_Expression, ast.Single{child = literal}), pos)
}

@(private = "file")
has_tag_of_kind :: proc(p: ^Parser, kind: Kind) -> bool {
	for t in p.jsdoc_tags {
		if t.kind == kind { return true }
	}
	return false
}

parse_return_tag :: proc(p: ^Parser, start: int, tag_name: ^Node, indent: int, indent_text: string) -> ^Node {
	if has_tag_of_kind(p, .JSDoc_Return_Tag) {
		error_at(p, tag_name.pos, p.s.token_start - tag_name.pos, diag._0_tag_already_specified, ast.identifier_text(tag_name))
	}
	te := try_parse_jsdoc_type_expression(p)
	comment := parse_trailing_tag_comments(p, start, node_pos(p), indent, indent_text)
	return new_tag(p, .JSDoc_Return_Tag, {tag_name = tag_name, type_expression = te, comment = comment}, start)
}

parse_type_tag :: proc(p: ^Parser, start: int, tag_name: ^Node, indent := 0, indent_text := "", with_comments := false) -> ^Node {
	if has_tag_of_kind(p, .JSDoc_Type_Tag) {
		error_at(p, tag_name.pos, p.s.token_start - tag_name.pos, diag._0_tag_already_specified, ast.identifier_text(tag_name))
	}
	te := parse_jsdoc_type_expression(p, true)
	comment := with_comments ? parse_trailing_tag_comments(p, start, node_pos(p), indent, indent_text) : ""
	return new_tag(p, .JSDoc_Type_Tag, {tag_name = tag_name, type_expression = te, comment = comment}, start)
}

@(private = "file")
see_tag_is_link :: proc(p: ^Parser) -> bool {
	return next_token_jsdoc(p) == .At_Token && ast.is_identifier_or_keyword(next_token_jsdoc(p)) && is_jsdoc_link_tag(p.s.token_value)
}

parse_see_tag :: proc(p: ^Parser, start: int, tag_name: ^Node, indent: int, indent_text: string) -> ^Node {
	is_markdown_or_jsdoc_link := p.tok == .Open_Bracket_Token || look_ahead(p, see_tag_is_link)
	name_expression := is_markdown_or_jsdoc_link ? nil : parse_jsdoc_name_reference(p)
	comment := parse_trailing_tag_comments(p, start, node_pos(p), indent, indent_text)
	return new_tag(p, .JSDoc_See_Tag, {tag_name = tag_name, name = name_expression, comment = comment}, start)
}

parse_author_tag :: proc(p: ^Parser, start: int, tag_name: ^Node, indent: int, indent_text: string) -> ^Node {
	// author name and email
	parts := make([dynamic]string, p.allocator)
	in_email := false
	tok := p.tok
	for tok != .End_Of_File && tok != .New_Line_Trivia {
		if tok == .Less_Than_Token {
			in_email = true
		} else if tok == .At_Token && !in_email {
			break
		} else if tok == .Greater_Than_Token && in_email {
			append(&parts, tok_text(p))
			scanner.reset_token_state(&p.s, p.s.pos)
			break
		}
		append(&parts, tok_text(p))
		tok = next_token_jsdoc(p)
	}
	text_only := join(p, parts[:])
	comment_end := p.s.full_start
	comments := parse_trailing_tag_comments(p, start, comment_end, indent, indent_text)
	return new_tag(p, .JSDoc_Author_Tag, {tag_name = tag_name, comment = strings.concatenate({text_only, comments}, p.allocator)}, start)
}

parse_augments_or_implements_tag :: proc(p: ^Parser, kind: Kind, start: int, tag_name: ^Node, margin: int, indent_text: string) -> ^Node {
	class_name := parse_expression_with_type_arguments_for_augments(p)
	comment := parse_trailing_tag_comments(p, start, node_pos(p), margin, indent_text)
	return new_tag(p, kind, {tag_name = tag_name, class_ = class_name, comment = comment}, start)
}

parse_expression_with_type_arguments_for_augments :: proc(p: ^Parser) -> ^Node {
	used_brace := parse_optional(p, .Open_Brace_Token)
	pos := node_pos(p)
	expression := parse_property_access_entity_name_expression(p)
	scanner.set_skip_jsdoc_leading_asterisks(&p.s, true)
	type_arguments := try_parse_type_arguments(p)
	scanner.set_skip_jsdoc_leading_asterisks(&p.s, false)
	res := finish(p, new_node(p, .Expression_With_Type_Arguments, ast.Type_Reference{name = expression, type_arguments = type_arguments}), pos)
	if used_brace {
		skip_jsdoc_whitespace(p)
		parse_expected(p, .Close_Brace_Token)
	}
	return res
}

parse_property_access_entity_name_expression :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	n := parse_jsdoc_identifier_name(p)
	for parse_optional(p, .Dot_Token) {
		name := parse_jsdoc_identifier_name(p)
		n = finish(p, new_node(p, .Property_Access_Expression, ast.Access{expression = n, name = name}), pos)
	}
	return n
}

parse_this_or_enum_tag :: proc(p: ^Parser, kind: Kind, start: int, tag_name: ^Node, margin: int, indent_text: string) -> ^Node {
	te := parse_jsdoc_type_expression(p, true)
	skip_jsdoc_whitespace(p)
	comment := parse_trailing_tag_comments(p, start, node_pos(p), margin, indent_text)
	return new_tag(p, kind, {tag_name = tag_name, type_expression = te, comment = comment}, start)
}

parse_import_tag :: proc(p: ^Parser, start: int, tag_name: ^Node, margin: int, indent_text: string) -> ^Node {
	after_import_tag_pos := p.s.full_start
	identifier: ^Node
	if is_identifier(p) { identifier = parse_identifier(p) }
	import_clause: ^Node
	if identifier != nil || p.tok == .Asterisk_Token || p.tok == .Open_Brace_Token {
		import_clause = parse_import_clause(p, identifier, after_import_tag_pos, true, false, true)
		parse_expected(p, .From_Keyword)
	}
	module_specifier := parse_module_specifier(p)
	attributes := try_parse_import_attributes(p)
	comment := parse_trailing_tag_comments(p, start, node_pos(p), margin, indent_text)
	return new_tag(p, .JSDoc_Import_Tag, {
		tag_name = tag_name, import_clause = import_clause, module_specifier = module_specifier,
		attributes = attributes, comment = comment,
	}, start)
}

parse_typedef_tag :: proc(p: ^Parser, start: int, tag_name: ^Node, indent: int, indent_text: string) -> ^Node {
	type_expression := try_parse_jsdoc_type_expression(p)
	skip_whitespace_or_asterisk(p)

	full_name := parse_jsdoc_type_name_with_namespace(p, false)
	skip_jsdoc_whitespace(p)
	comment := parse_tag_comments(p, indent)

	end := -1
	if type_expression == nil || is_object_or_object_array_type_reference(type_expression_type(type_expression)) {
		child_type_tag: ^Node
		property_tags := make([dynamic]^Node, p.allocator)
		has_children := false
		for {
			child := try_parse_child_parameter_or_property_tag(p, {.Property}, indent)
			if child == nil || child.kind == .JSDoc_Template_Tag { break }
			has_children = true
			if child.kind == .JSDoc_Type_Tag {
				if child_type_tag != nil {
					error_at_current_token(p, diag.A_JSDoc_typedef_comment_may_not_contain_multiple_type_tags)
					break
				}
				child_type_tag = child
			} else {
				append(&property_tags, child)
			}
		}
		if has_children {
			is_array_type := type_expression != nil && type_expression_type(type_expression).kind == .Array_Type
			child_te := child_type_tag != nil ? child_type_tag.data.(ast.JSDoc_Tag).type_expression : nil
			if child_te != nil && !is_object_or_object_array_type_reference(type_expression_type(child_te)) {
				type_expression = child_te
			} else {
				list: ^Node_List
				if len(property_tags) > 0 { list = make_list(p, property_tags[:], property_tags[0].pos, property_tags[len(property_tags) - 1].end) }
				type_expression = finish(p, new_node(p, .JSDoc_Type_Literal, ast.JSDoc_Type_Literal_Data{property_tags = list, is_array_type = is_array_type}), start)
			}
			end = type_expression.end
		}
	}

	// Only include the characters between the name end and the next token if a comment was actually parsed out - otherwise it's just whitespace
	if end >= 0 || comment != "" {
		end = node_pos(p)
	} else {
		end = full_name != nil ? full_name.end : type_expression != nil ? type_expression.end : tag_name.end
	}
	if comment == "" {
		comment = parse_trailing_tag_comments(p, start, end, indent, indent_text)
	}
	return new_tag(p, .JSDoc_Typedef_Tag, {tag_name = tag_name, type_expression = type_expression, full_name = full_name, name = jsdoc_type_alias_name(full_name), comment = comment}, start, end)
}

// jsdoc_type_alias_name: TS getJSDocTypeAliasName.
jsdoc_type_alias_name :: proc(full_name: ^Node) -> ^Node {
	n := full_name
	for n != nil {
		if n.kind == .Identifier { return n }
		d := n.data.(ast.Declaration)
		if d.body == nil { return d.name }
		n = d.body
	}
	return nil
}

parse_jsdoc_type_name_with_namespace :: proc(p: ^Parser, nested: bool) -> ^Node {
	start := p.s.token_start
	if !ast.is_identifier_or_keyword(p.tok) { return nil }
	name := parse_jsdoc_identifier_name(p)
	if parse_optional(p, .Dot_Token) {
		body := parse_jsdoc_type_name_with_namespace(p, true)
		n := new_node(p, .Module_Declaration, ast.Declaration{name = name, body = body})
		if nested { n.flags += {.Nested_Namespace} }
		return finish(p, n, start)
	}
	// IdentifierIsInJSDocNamespace shares its bit with HasAsyncFunctions
	if nested { name.flags += {.Has_Async_Functions} }
	return name
}

parse_callback_tag_parameters :: proc(p: ^Parser, indent: int) -> ^Node_List {
	pos := node_pos(p)
	parameters := make([dynamic]^Node, p.allocator)
	for {
		child := try_parse_child_parameter_or_property_tag(p, {.Callback_Parameter}, indent)
		if child == nil { break }
		if child.kind == .JSDoc_Template_Tag {
			error_at_range(p, child.data.(ast.JSDoc_Tag).tag_name, diag.A_JSDoc_template_tag_may_not_follow_a_typedef_callback_or_overload_tag)
			break
		}
		append(&parameters, child)
	}
	return make_list(p, parameters[:], pos)
}

parse_jsdoc_signature :: proc(p: ^Parser, start, indent: int) -> ^Node {
	parameters := parse_callback_tag_parameters(p, indent)
	return_tag: ^Node
	{
		m := mark(p)
		if parse_optional_jsdoc(p, .At_Token) {
			tag := parse_jsdoc_tag(p, indent)
			if tag != nil && tag.kind == .JSDoc_Return_Tag { return_tag = tag }
		}
		if return_tag == nil { rewind(p, m) }
	}
	return finish(p, new_node(p, .JSDoc_Signature, ast.Function_Like{parameters = parameters, type = return_tag}), start)
}

parse_callback_tag :: proc(p: ^Parser, start: int, tag_name: ^Node, indent: int, indent_text: string) -> ^Node {
	full_name := parse_jsdoc_type_name_with_namespace(p, false)
	skip_jsdoc_whitespace(p)
	comment := parse_tag_comments(p, indent)
	type_expression := parse_jsdoc_signature(p, start, indent)
	if comment == "" {
		comment = parse_trailing_tag_comments(p, start, node_pos(p), indent, indent_text)
	}
	end := comment != "" ? node_pos(p) : type_expression.end
	return new_tag(p, .JSDoc_Callback_Tag, {tag_name = tag_name, type_expression = type_expression, full_name = full_name, name = jsdoc_type_alias_name(full_name), comment = comment}, start, end)
}

parse_overload_tag :: proc(p: ^Parser, start: int, tag_name: ^Node, indent: int, indent_text: string) -> ^Node {
	skip_jsdoc_whitespace(p)
	comment := parse_tag_comments(p, indent)
	type_expression := parse_jsdoc_signature(p, start, indent)
	if comment == "" {
		comment = parse_trailing_tag_comments(p, start, node_pos(p), indent, indent_text)
	}
	end := comment != "" ? node_pos(p) : type_expression.end
	return new_tag(p, .JSDoc_Overload_Tag, {tag_name = tag_name, type_expression = type_expression, comment = comment}, start, end)
}

@(private = "file")
escaped_texts_equal :: proc(a, b: ^Node) -> bool {
	a, b := a, b
	for a.kind != .Identifier || b.kind != .Identifier {
		if a.kind != .Identifier && b.kind != .Identifier {
			ad := a.data.(ast.Pair)
			bd := b.data.(ast.Pair)
			if ast.identifier_text(ad.second) == ast.identifier_text(bd.second) {
				a = ad.first
				b = bd.first
				continue
			}
		}
		return false
	}
	return ast.identifier_text(a) == ast.identifier_text(b)
}

parse_child_parameter_or_property_tag :: proc(p: ^Parser, target: Property_Like_Parses, indent: int, name: ^Node) -> ^Node {
	can_parse_tag := true
	seen_asterisk := false
	for {
		#partial switch next_token_jsdoc(p) {
		case .At_Token:
			if can_parse_tag {
				child := try_parse_child_tag(p, target, indent)
				if child != nil && (child.kind == .JSDoc_Parameter_Tag || child.kind == .JSDoc_Property_Tag) && name != nil {
					child_name := child.data.(ast.JSDoc_Tag).name
					if child_name.kind == .Identifier || !escaped_texts_equal(name, child_name.data.(ast.Pair).first) {
						return nil
					}
				}
				return child
			}
			seen_asterisk = false
		case .New_Line_Trivia:
			can_parse_tag = true
			seen_asterisk = false
		case .Asterisk_Token:
			if seen_asterisk { can_parse_tag = false }
			seen_asterisk = true
		case .Identifier:
			can_parse_tag = false
		case .End_Of_File:
			return nil
		}
	}
}

try_parse_child_tag :: proc(p: ^Parser, target: Property_Like_Parses, indent: int) -> ^Node {
	start := p.s.full_start
	next_token_jsdoc(p)

	tag_name := parse_jsdoc_identifier_name(p)
	indent_text := skip_whitespace_or_asterisk(p)
	t: Property_Like_Parses
	switch ast.identifier_text(tag_name) {
	case "type":
		return target == {.Property} ? parse_type_tag(p, start, tag_name) : nil
	case "prop", "property":
		t = {.Property}
	case "arg", "argument", "param":
		t = {.Parameter, .Callback_Parameter}
	case "template":
		return parse_template_tag(p, start, tag_name, indent, indent_text)
	case "this":
		return parse_this_or_enum_tag(p, .JSDoc_This_Tag, start, tag_name, indent, indent_text)
	case:
		return nil
	}
	if target & t == {} { return nil }
	return parse_parameter_or_property_tag(p, start, tag_name, target, indent)
}

parse_template_tag_type_parameter :: proc(p: ^Parser) -> ^Node {
	type_parameter_pos := node_pos(p)
	is_bracketed := parse_optional_jsdoc(p, .Open_Bracket_Token)
	if is_bracketed { skip_jsdoc_whitespace(p) }

	modifiers := parse_modifiers(p, false, true)
	name := parse_jsdoc_identifier_name(p, diag.Unexpected_token_A_type_parameter_name_was_expected_without_curly_braces)
	default_type: ^Node
	if is_bracketed {
		skip_jsdoc_whitespace(p)
		parse_expected(p, .Equals_Token)
		saved := p.context_flags
		p.context_flags += {.JSDoc}
		default_type = parse_jsdoc_type(p)
		p.context_flags = saved
		parse_expected(p, .Close_Bracket_Token)
	}
	if name.pos == name.end && name.pos >= 0 { return nil }
	return finish(p, new_node(p, .Type_Parameter, ast.Type_Parameter{modifiers = modifiers, name = name, default_ = default_type}), type_parameter_pos)
}

parse_template_tag_type_parameters :: proc(p: ^Parser) -> ^Node_List {
	pos := node_pos(p)
	type_parameters := make([dynamic]^Node, p.allocator)
	for {
		skip_jsdoc_whitespace(p)
		if n := parse_template_tag_type_parameter(p); n != nil {
			append(&type_parameters, n)
		}
		skip_whitespace_or_asterisk(p)
		if !parse_optional_jsdoc(p, .Comma_Token) { break }
	}
	return make_list(p, type_parameters[:], pos)
}

parse_template_tag :: proc(p: ^Parser, start: int, tag_name: ^Node, indent: int, indent_text: string) -> ^Node {
	// @template T,U,V  or  @template {Constraint} T
	constraint := p.tok == .Open_Brace_Token ? parse_jsdoc_type_expression(p, false) : nil
	type_parameters := parse_template_tag_type_parameters(p)
	comment := parse_trailing_tag_comments(p, start, node_pos(p), indent, indent_text)
	return new_tag(p, .JSDoc_Template_Tag, {tag_name = tag_name, constraint = constraint, type_parameters = type_parameters, comment = comment}, start)
}

parse_jsdoc_entity_name :: proc(p: ^Parser) -> ^Node {
	entity := parse_jsdoc_identifier_name(p)
	if parse_optional(p, .Open_Bracket_Token) {
		parse_expected(p, .Close_Bracket_Token)
		// Note that y[] is accepted as an entity name, but the postfix brackets are not saved for checking.
	}
	for parse_optional(p, .Dot_Token) {
		name := parse_jsdoc_identifier_name(p)
		if parse_optional(p, .Open_Bracket_Token) {
			parse_expected(p, .Close_Bracket_Token)
		}
		entity = finish(p, new_node(p, .Qualified_Name, ast.Pair{first = entity, second = name}), entity.pos)
	}
	return entity
}

parse_jsdoc_identifier_name :: proc(p: ^Parser, message: Maybe(diag.Message) = nil) -> ^Node {
	if !ast.is_identifier_or_keyword(p.tok) {
		m, has := message.?
		return create_missing_node(p, .Identifier, !has, has ? m : diag.Identifier_expected)
	}
	start := p.s.token_start
	end := p.s.pos
	original := p.tok
	text := p.s.token_value
	n := new_node(p, .Identifier, ast.Identifier{text = text, original_keyword = original == .Identifier ? .Unknown : original})
	finish(p, n, start, end)
	next_token_jsdoc(p)
	return n
}

// contains_see_or_link: TS jsDocSeeOrLink, /@(?:see|link)/i.
contains_see_or_link :: proc(text: string) -> bool {
	for i := 0; i < len(text); i += 1 {
		if text[i] != '@' || i + 4 > len(text) { continue }
		a, b2, c := text[i+1] | 0x20, text[i+2] | 0x20, text[i+3] | 0x20
		if a == 's' && b2 == 'e' && c == 'e' { return true }
		if a == 'l' && b2 == 'i' && c == 'n' && i + 5 <= len(text) && text[i+4] | 0x20 == 'k' { return true }
	}
	return false
}
