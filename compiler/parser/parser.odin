// Package parser is a port of TypeScript's parser (src/compiler/parser.ts).
// The structure and procedure names follow the original closely so the two
// can be read side by side.
package parser

import "core:mem"
import "core:mem/virtual"
import "core:strings"

import "../ast"
import diag "../diagnostics"
import "../scanner"

Kind :: ast.Kind
Node :: ast.Node
Node_List :: ast.Node_List

Context_Flag :: enum u8 {
	Disallow_In,
	Yield,
	Decorator,
	Await,
	Disallow_Conditional_Types,
	Ambient,
	JavaScript_File,
	In_With_Statement,
	JSDoc,
}
Context_Flags :: bit_set[Context_Flag; u16]

Parsing_Context :: enum u8 {
	Source_Elements,
	Block_Statements,
	Switch_Clauses,
	Switch_Clause_Statements,
	Type_Members,
	Class_Members,
	Enum_Members,
	Heritage_Clause_Element,
	Variable_Declarations,
	Object_Binding_Elements,
	Array_Binding_Elements,
	Argument_Expressions,
	Object_Literal_Members,
	Jsx_Attributes,
	Jsx_Children,
	Array_Literal_Members,
	Parameters,
	JSDoc_Parameters,
	Rest_Properties,
	Type_Parameters,
	Type_Arguments,
	Tuple_Element_Types,
	Heritage_Clauses,
	Import_Or_Export_Specifiers,
	Import_Attributes,
	JSDoc_Comment,
}
Parsing_Contexts :: bit_set[Parsing_Context; u32]

Tristate :: enum u8 { False, True, Unknown }

Signature_Flag :: enum u8 { Yield, Await, Type, Ignore_Missing_Open_Brace, JSDoc }
Signature_Flags :: bit_set[Signature_Flag; u8]

Parser :: struct {
	file:              ^ast.Source_File,
	s:                 scanner.Scanner,
	tok:               Kind,
	context_flags:     Context_Flags,
	parsing_context:   Parsing_Contexts,
	allocator:         mem.Allocator,
	top_level:         bool,
	not_parenthesized_arrow: map[int]struct{},
	node_count:        int,
	parse_error_before_next_finished_node: bool,
	// NodeFlags for the Source_File: the initial context plus
	// Possibly_Contains_Dynamic_Import / Possibly_Contains_Import_Meta.
	source_flags: ast.Node_Flags,
	// JSDoc parsing: the tags of the comment being parsed
	jsdoc_tags: [dynamic]^Node,
	jsdoc_links: [dynamic]^Node,
	// jsdoc_see_or_link_only: in TS files only JSDoc comments containing
	// @see or @link are parsed (TS JSDocParsingMode.ParseForTypeErrors).
	jsdoc_see_or_link_only: bool,
	has_deprecated_tag: bool,
	simple_arrow_parameters: map[^Node]struct{},
}

// Mark captures everything speculative parsing has to undo.
Mark :: struct {
	scan:          scanner.State,
	tok:           Kind,
	diag_len:      int,
	context_flags: Context_Flags,
	parse_error_before_next_finished_node: bool,
}

// parse_source_file parses `text` into a new Source_File. The text is
// borrowed and must outlive the result; free it with ast.source_file_destroy.
parse_source_file :: proc(file_name: string, text: string, language_version := 99) -> ^ast.Source_File {
	file := new(ast.Source_File)
	file.file_name = file_name
	file.text = text
	file.is_js = strings.has_suffix(file_name, ".js") || strings.has_suffix(file_name, ".jsx") ||
		strings.has_suffix(file_name, ".mjs") || strings.has_suffix(file_name, ".cjs")
	file.is_declaration_file = is_declaration_file_name(file_name)
	file.is_json = strings.has_suffix(file_name, ".json")
	if file.is_json { file.is_declaration_file = false }
	_ = virtual.arena_init_growing(&file.arena)
	allocator := virtual.arena_allocator(&file.arena)
	file.diagnostics = make([dynamic]diag.Diagnostic, allocator)
	file.jsdoc_diagnostics = make([dynamic]diag.Diagnostic, allocator)

	p: Parser
	p.file = file
	p.allocator = allocator
	p.top_level = true
	p.not_parenthesized_arrow = make(map[int]struct{}, allocator)
	p.simple_arrow_parameters = make(map[^Node]struct{}, allocator)
	variant := scanner.Language_Variant.Standard
	if file.is_js || strings.has_suffix(file_name, ".tsx") {
		variant = .JSX
	}
	if file.is_js { p.context_flags += {.JavaScript_File} }
	if file.is_json { p.context_flags += {.JavaScript_File} }
	if file.is_declaration_file { p.context_flags += {.Ambient} }
	scanner.init(&p.s, text, true, variant, allocator)
	p.s.language_version = language_version
	p.s.on_error = scan_error
	p.s.on_error_user = &p

	next_token(&p)
	file.root = file.is_json ? parse_json_text_worker(&p) : parse_source_file_worker(&p)
	if file.is_js {
		ast.jsdoc_clear_cache()
		attach_jsdoc_comments(&p, file.root)
	} else if !file.is_json && contains_see_or_link(file.text) {
		ast.jsdoc_clear_cache()
		p.jsdoc_see_or_link_only = true
		attach_jsdoc_comments(&p, file.root)
	}
	process_pragmas(&p)
	file.comment_directives = p.s.comment_directives
	file.node_count = p.node_count
	ast.set_parent_pointers(file.root)
	return file
}

@(private)
scan_error :: proc(user: rawptr, message: diag.Message, start, length: int, arg: string) {
	p := (^Parser)(user)
	error_at(p, start, length, message, strings.clone(arg, p.allocator))
}

// parse_json_text_worker: TS parseJsonText.
parse_json_text_worker :: proc(p: ^Parser) -> ^Node {
	p.source_flags += context_node_flags(p.context_flags)
	p.source_flags += {.Json_File}
	pos := node_pos(p)
	statements: ^Node_List
	eof: ^Node
	if p.s.token == .End_Of_File {
		statements = make_list(p, nil, pos, pos)
		eof = parse_token_node(p)
	} else {
		expressions := make([dynamic]^Node, p.allocator)
		for p.s.token != .End_Of_File {
			expression: ^Node
			#partial switch p.s.token {
			case .Open_Bracket_Token:
				expression = parse_array_literal_expression(p)
			case .True_Keyword, .False_Keyword, .Null_Keyword:
				expression = parse_token_node(p)
			case .Minus_Token:
				if look_ahead(p, proc(p: ^Parser) -> bool { return next_token(p) == .Numeric_Literal && next_token(p) != .Colon_Token }) {
					expression = parse_prefix_unary_expression(p)
				} else {
					expression = parse_object_literal_expression(p)
				}
			case .Numeric_Literal, .String_Literal:
				if look_ahead(p, proc(p: ^Parser) -> bool { return next_token(p) != .Colon_Token }) {
					expression = parse_literal_node(p)
				} else {
					expression = parse_object_literal_expression(p)
				}
			case:
				expression = parse_object_literal_expression(p)
			}
			append(&expressions, expression)
			if len(expressions) == 1 && p.s.token != .End_Of_File {
				error_at_current_token(p, diag.Unexpected_token)
			}
		}
		expression: ^Node
		if len(expressions) > 1 {
			list := make_list(p, expressions[:], pos)
			expression = finish(p, new_node(p, .Array_Literal_Expression, ast.List_Node{list = list}), pos)
		} else {
			expression = expressions[0]
		}
		statement := finish(p, new_node(p, .Expression_Statement, ast.Single{child = expression}), pos)
		one := make([]^Node, 1, p.allocator)
		one[0] = statement
		statements = make_list(p, one, pos)
		eof = parse_expected_token(p, .End_Of_File, diag.Unexpected_token)
	}
	n := new_node(p, .Source_File, ast.Source_File_Data{statements = statements, end_of_file_token = eof, file = p.file})
	n.pos = 0
	n.end = len(p.file.text)
	n.flags = p.source_flags
	return n
}

parse_source_file_worker :: proc(p: ^Parser) -> ^Node {
	p.source_flags += context_node_flags(p.context_flags)
	statements := parse_list(p, .Source_Elements, parse_statement)
	eof := parse_token_node(p)
	if !p.file.is_declaration_file && is_probably_external_module(statements) {
		statements = reparse_top_level_await(p, statements)
	}
	p.file.external_module_indicator = external_module_indicator(statements)
	n := new_node(p, .Source_File, ast.Source_File_Data{statements = statements, end_of_file_token = eof, file = p.file})
	n.pos = 0
	n.end = len(p.file.text)
	n.flags = p.source_flags
	return n
}

// ---------------------------------------------------------------------------
// Tokens

token :: #force_inline proc(p: ^Parser) -> Kind { return p.tok }

next_token :: proc(p: ^Parser) -> Kind {
	// a keyword written with escapes, e.g. `v\u0061r`
	if ast.is_keyword(p.tok) && (.Unicode_Escape in p.s.token_flags || .Extended_Unicode_Escape in p.s.token_flags) {
		error_at(p, p.s.token_start, p.s.pos - p.s.token_start, diag.Keywords_cannot_contain_escape_characters)
	}
	return next_token_without_check(p)
}

next_token_without_check :: proc(p: ^Parser) -> Kind {
	p.tok = scanner.scan(&p.s)
	return p.tok
}

node_pos :: #force_inline proc(p: ^Parser) -> int { return p.s.full_start }

has_preceding_line_break :: #force_inline proc(p: ^Parser) -> bool {
	return .Preceding_Line_Break in p.s.token_flags
}

re_scan_greater_token :: proc(p: ^Parser) -> Kind {
	p.tok = scanner.re_scan_greater_token(&p.s)
	return p.tok
}
re_scan_slash_token :: proc(p: ^Parser) -> Kind {
	p.tok = scanner.re_scan_slash_token(&p.s)
	return p.tok
}
re_scan_template_token :: proc(p: ^Parser, is_tagged: bool) -> Kind {
	p.tok = scanner.re_scan_template_token(&p.s, is_tagged)
	return p.tok
}
re_scan_less_than_token :: proc(p: ^Parser) -> Kind {
	p.tok = scanner.re_scan_less_than_token(&p.s)
	return p.tok
}

// ---------------------------------------------------------------------------
// Speculation

mark :: proc(p: ^Parser) -> Mark {
	return Mark{p.s.state, p.tok, len(p.file.diagnostics), p.context_flags, p.parse_error_before_next_finished_node}
}

rewind :: proc(p: ^Parser, m: Mark) {
	p.s.state = m.scan
	p.tok = m.tok
	resize(&p.file.diagnostics, m.diag_len)
	p.context_flags = m.context_flags
	p.parse_error_before_next_finished_node = m.parse_error_before_next_finished_node
}

look_ahead :: proc(p: ^Parser, f: proc(p: ^Parser) -> bool) -> bool {
	m := mark(p)
	r := f(p)
	rewind(p, m)
	return r
}

look_ahead_kind :: proc(p: ^Parser, f: proc(p: ^Parser) -> Kind) -> Kind {
	m := mark(p)
	r := f(p)
	rewind(p, m)
	return r
}

look_ahead_tristate :: proc(p: ^Parser, f: proc(p: ^Parser) -> Tristate) -> Tristate {
	m := mark(p)
	r := f(p)
	rewind(p, m)
	return r
}

// try_parse keeps the parser's progress only if `f` returns a non-nil node.
try_parse_node :: proc(p: ^Parser, f: proc(p: ^Parser) -> ^Node) -> ^Node {
	m := mark(p)
	r := f(p)
	if r == nil { rewind(p, m) }
	return r
}

try_parse_list :: proc(p: ^Parser, f: proc(p: ^Parser) -> ^Node_List) -> ^Node_List {
	m := mark(p)
	r := f(p)
	if r == nil { rewind(p, m) }
	return r
}

try_parse_bool :: proc(p: ^Parser, f: proc(p: ^Parser) -> bool) -> bool {
	m := mark(p)
	r := f(p)
	if !r { rewind(p, m) }
	return r
}

// ---------------------------------------------------------------------------
// Context

in_context :: #force_inline proc(p: ^Parser, f: Context_Flag) -> bool { return f in p.context_flags }

set_context :: #force_inline proc(p: ^Parser, f: Context_Flag, on: bool) {
	if on { p.context_flags += {f} } else { p.context_flags -= {f} }
}

// with_context runs `f` with `add` set and `remove` cleared, then restores.
with_context :: proc(p: ^Parser, add, remove: Context_Flags, f: proc(p: ^Parser) -> ^Node) -> ^Node {
	saved := p.context_flags
	p.context_flags = (p.context_flags | add) - remove
	r := f(p)
	p.context_flags = saved
	return r
}

allow_in_and :: proc(p: ^Parser, f: proc(p: ^Parser) -> ^Node) -> ^Node {
	return with_context(p, {}, {.Disallow_In}, f)
}

disallow_in_and :: proc(p: ^Parser, f: proc(p: ^Parser) -> ^Node) -> ^Node {
	return with_context(p, {.Disallow_In}, {}, f)
}

allow_conditional_types_and :: proc(p: ^Parser, f: proc(p: ^Parser) -> ^Node) -> ^Node {
	return with_context(p, {}, {.Disallow_Conditional_Types}, f)
}

disallow_conditional_types_and :: proc(p: ^Parser, f: proc(p: ^Parser) -> ^Node) -> ^Node {
	return with_context(p, {.Disallow_Conditional_Types}, {}, f)
}

// ---------------------------------------------------------------------------
// Diagnostics

error_at :: proc(p: ^Parser, start, length: int, message: diag.Message, arg := "") {
	diags := &p.file.diagnostics
	if len(diags) == 0 || diags[len(diags) - 1].start != start {
		append(diags, diag.Diagnostic{message = message, start = start, length = length, args = {0 = arg}})
	}
	// Mark that we've encountered an error. We'll set an appropriate bit on
	// the next node we finish.
	p.parse_error_before_next_finished_node = true
}

error_at_range :: proc(p: ^Parser, n: ^Node, message: diag.Message, arg := "") {
	error_at(p, n.pos, n.end - n.pos, message, arg)
}

error_at_current_token :: proc(p: ^Parser, message: diag.Message, arg := "") {
	error_at(p, p.s.token_start, p.s.pos - p.s.token_start, message, arg)
}

// ---------------------------------------------------------------------------
// Node construction

new_node :: proc(p: ^Parser, kind: Kind, data: ast.Node_Data = nil) -> ^Node {
	n := new(Node, p.allocator)
	n.kind = kind
	n.data = data
	n.pos = -1
	n.end = -1
	p.node_count += 1
	return n
}

// finish sets the node's range: from `pos` to the full start of the current
// token (i.e. the end of the previous token).
finish :: proc(p: ^Parser, n: ^Node, pos: int, end := -1) -> ^Node {
	n.pos = pos
	n.end = end < 0 ? p.s.full_start : end
	n.flags += context_node_flags(p.context_flags)
	if p.parse_error_before_next_finished_node {
		p.parse_error_before_next_finished_node = false
		n.flags += {.This_Node_Has_Error}
	}
	return n
}

// context_node_flags maps parser context flags to the NodeFlags that
// finishNode adds to every node.
context_node_flags :: #force_inline proc(c: Context_Flags) -> ast.Node_Flags {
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
	r: ast.Node_Flags
	for f in c { r += {table[f]} }
	return r
}

make_list :: proc(p: ^Parser, nodes: []^Node, pos: int, end := -1, has_trailing_comma := false) -> ^Node_List {
	l := new(Node_List, p.allocator)
	l.pos = pos
	l.end = end < 0 ? p.s.full_start : end
	l.nodes = nodes
	l.has_trailing_comma = has_trailing_comma
	return l
}

create_missing_list :: proc(p: ^Parser) -> ^Node_List {
	l := make_list(p, nil, node_pos(p))
	l.is_missing = true
	return l
}

is_missing_list :: proc(l: ^Node_List) -> bool {
	return l != nil && l.is_missing
}

// A list built incrementally while parsing.
Builder :: struct {
	nodes: [dynamic]^Node,
}

builder_make :: proc(p: ^Parser) -> Builder {
	return Builder{nodes = make([dynamic]^Node, 0, 4, p.allocator)}
}

push :: #force_inline proc(b: ^Builder, n: ^Node) { append(&b.nodes, n) }

// ---------------------------------------------------------------------------
// Expecting tokens

parse_expected :: proc(p: ^Parser, kind: Kind, message: Maybe(diag.Message) = nil, should_advance := true) -> bool {
	if token(p) == kind {
		if should_advance { next_token(p) }
		return true
	}
	if m, ok := message.?; ok {
		error_at_current_token(p, m)
	} else {
		error_at_current_token(p, diag._0_expected, ast.token_text(kind))
	}
	return false
}

parse_expected_matching_brackets :: proc(p: ^Parser, open, close: Kind, open_parsed: bool, open_pos: int) {
	if token(p) == close {
		next_token(p)
		return
	}
	error_at_current_token(p, diag._0_expected, ast.token_text(close))
}

parse_optional :: proc(p: ^Parser, kind: Kind) -> bool {
	if token(p) == kind {
		next_token(p)
		return true
	}
	return false
}

parse_optional_token :: proc(p: ^Parser, kind: Kind) -> ^Node {
	if token(p) == kind { return parse_token_node(p) }
	return nil
}

parse_expected_token :: proc(p: ^Parser, kind: Kind, message: Maybe(diag.Message) = nil, arg := "") -> ^Node {
	if n := parse_optional_token(p, kind); n != nil { return n }
	if m, ok := message.?; ok {
		return create_missing_node(p, kind, false, m, arg)
	}
	return create_missing_node(p, kind, false, diag._0_expected, ast.token_text(kind))
}

parse_token_node :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	kind := token(p)
	next_token(p)
	return finish(p, new_node(p, kind), pos)
}

can_parse_semicolon :: proc(p: ^Parser) -> bool {
	if token(p) == .Semicolon_Token { return true }
	return token(p) == .Close_Brace_Token || token(p) == .End_Of_File || has_preceding_line_break(p)
}

try_parse_semicolon :: proc(p: ^Parser) -> bool {
	if !can_parse_semicolon(p) { return false }
	if token(p) == .Semicolon_Token { next_token(p) }
	return true
}

parse_semicolon :: proc(p: ^Parser) -> bool {
	return try_parse_semicolon(p) || parse_expected(p, .Semicolon_Token)
}

create_missing_node :: proc(p: ^Parser, kind: Kind, report_at_current_position: bool, message: Maybe(diag.Message) = nil, arg := "") -> ^Node {
	if report_at_current_position {
		if m, ok := message.?; ok { error_at(p, p.s.full_start, 0, m, arg) }
	} else if m, ok := message.?; ok {
		error_at_current_token(p, m, arg)
	}
	pos := node_pos(p)
	n: ^Node
	#partial switch kind {
	case .Identifier:
		n = new_node(p, .Identifier, ast.Identifier{})
	case .Numeric_Literal, .String_Literal, .No_Substitution_Template_Literal, .Template_Head, .Template_Middle, .Template_Tail:
		n = new_node(p, kind, ast.Literal{})
	case .Missing_Declaration:
		n = new_node(p, .Missing_Declaration, ast.Declaration{})
	case:
		n = new_node(p, kind)
	}
	return finish(p, n, pos)
}

// ---------------------------------------------------------------------------
// Identifiers

is_binding_identifier :: proc(p: ^Parser) -> bool {
	if token(p) == .Identifier { return true }
	return token(p) > ast.LAST_RESERVED_WORD
}

is_identifier :: proc(p: ^Parser) -> bool {
	if token(p) == .Identifier { return true }
	if token(p) == .Yield_Keyword && in_context(p, .Yield) { return false }
	if token(p) == .Await_Keyword && in_context(p, .Await) { return false }
	return token(p) > ast.LAST_RESERVED_WORD
}

create_identifier :: proc(p: ^Parser, is_ident: bool, message: Maybe(diag.Message) = nil, private_identifier_message: Maybe(diag.Message) = nil) -> ^Node {
	if is_ident {
		pos := .Preceding_JSDoc_Leading_Asterisks in p.s.token_flags ? p.s.token_start : node_pos(p)
		original := token(p)
		text := p.s.token_value
		// TypeScript's IdentifierHasExtendedUnicodeEscape shares the Contains_This bit
		extended := .Extended_Unicode_Escape in p.s.token_flags
		next_token_without_check(p)
		n := finish(p, new_node(p, .Identifier, ast.Identifier{text = text, original_keyword = original == .Identifier ? .Unknown : original}), pos)
		if extended { n.flags += {.Contains_This} }
		return n
	}
	if token(p) == .Private_Identifier {
		error_at_current_token(p, private_identifier_message.? or_else diag.Private_identifiers_are_not_allowed_outside_class_bodies)
		return create_identifier(p, true)
	}
	report_at_current := token(p) == .End_Of_File
	arg := strings.clone(scanner.token_text(&p.s), p.allocator)
	if m, ok := message.?; ok {
		return create_missing_node(p, .Identifier, report_at_current, m, arg)
	}
	if ast.is_reserved_word(token(p)) {
		return create_missing_node(p, .Identifier, report_at_current, diag.Identifier_expected_0_is_a_reserved_word_that_cannot_be_used_here, arg)
	}
	return create_missing_node(p, .Identifier, report_at_current, diag.Identifier_expected)
}

parse_binding_identifier :: proc(p: ^Parser, private_identifier_message: Maybe(diag.Message) = nil) -> ^Node {
	return create_identifier(p, is_binding_identifier(p), nil, private_identifier_message)
}

parse_identifier :: proc(p: ^Parser, message: Maybe(diag.Message) = nil, private_identifier_message: Maybe(diag.Message) = nil) -> ^Node {
	return create_identifier(p, is_identifier(p), message, private_identifier_message)
}

parse_identifier_name :: proc(p: ^Parser, message: Maybe(diag.Message) = nil) -> ^Node {
	return create_identifier(p, ast.is_identifier_or_keyword(token(p)), message)
}

parse_identifier_proc :: proc(p: ^Parser) -> ^Node { return parse_identifier(p) }
parse_identifier_name_proc :: proc(p: ^Parser) -> ^Node { return parse_identifier_name(p) }

parse_optional_binding_identifier :: proc(p: ^Parser) -> ^Node {
	return is_binding_identifier(p) ? parse_binding_identifier(p) : nil
}

parse_private_identifier :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	n := new_node(p, .Private_Identifier, ast.Literal{text = p.s.token_value})
	next_token(p)
	return finish(p, n, pos)
}

is_literal_property_name :: proc(p: ^Parser) -> bool {
	t := token(p)
	return ast.is_identifier_or_keyword(t) || t == .String_Literal || t == .Numeric_Literal || t == .Big_Int_Literal
}

parse_property_name_worker :: proc(p: ^Parser, allow_computed: bool) -> ^Node {
	#partial switch token(p) {
	case .String_Literal, .Numeric_Literal, .Big_Int_Literal:
		return parse_literal_node(p)
	case .Open_Bracket_Token:
		if allow_computed { return parse_computed_property_name(p) }
	case .Private_Identifier:
		return parse_private_identifier(p)
	}
	return parse_identifier_name(p)
}

parse_property_name :: proc(p: ^Parser) -> ^Node {
	return parse_property_name_worker(p, true)
}

parse_computed_property_name :: proc(p: ^Parser) -> ^Node {
	pos := node_pos(p)
	parse_expected(p, .Open_Bracket_Token)
	expression := allow_in_and(p, parse_expression)
	parse_expected(p, .Close_Bracket_Token)
	return finish(p, new_node(p, .Computed_Property_Name, ast.Single{child = expression}), pos)
}

// ---------------------------------------------------------------------------
// Literals

parse_literal_node :: proc(p: ^Parser) -> ^Node {
	return parse_literal_like_node(p, token(p))
}

parse_literal_like_node :: proc(p: ^Parser, kind: Kind) -> ^Node {
	pos := node_pos(p)
	lit := ast.Literal{text = p.s.token_value, token_flags = transmute(u32)p.s.token_flags}
	if ast.is_template_literal_token(kind) {
		lit.raw = template_raw_text(p, kind)
	}
	if kind == .String_Literal {
		start := p.s.token_start
		lit.single_quote = start < len(p.s.text) && p.s.text[start] == '\''
	}
	n := new_node(p, kind, lit)
	next_token(p)
	return finish(p, n, pos)
}

@(private)
template_raw_text :: proc(p: ^Parser, kind: Kind) -> string {
	text := scanner.token_text(&p.s)
	unterminated := .Unterminated in p.s.token_flags
	start := 1 // leading ` or }
	end := len(text)
	if !unterminated {
		end -= (kind == .No_Substitution_Template_Literal || kind == .Template_Tail) ? 1 : 2
	}
	if end < start { return "" }
	return text[start:end]
}

// ---------------------------------------------------------------------------
// Lists

parse_list :: proc(p: ^Parser, kind: Parsing_Context, parse_element: proc(p: ^Parser) -> ^Node) -> ^Node_List {
	saved := p.parsing_context
	p.parsing_context += {kind}
	b := builder_make(p)
	list_pos := node_pos(p)
	for !is_list_terminator(p, kind) {
		if is_list_element(p, kind, false) {
			push(&b, parse_element(p))
			continue
		}
		if abort_parsing_list_or_move_to_next_token(p, kind) { break }
	}
	p.parsing_context = saved
	return make_list(p, b.nodes[:], list_pos)
}

// parse_delimited_list returns nil if `parse_element` returns nil (used
// while speculatively parsing arrow function parameters).
parse_delimited_list :: proc(p: ^Parser, kind: Parsing_Context, parse_element: proc(p: ^Parser) -> ^Node, consider_semicolon_as_delimiter := false) -> ^Node_List {
	saved := p.parsing_context
	p.parsing_context += {kind}
	b := builder_make(p)
	list_pos := node_pos(p)
	comma_start := -1
	for {
		if is_list_element(p, kind, false) {
			start_pos := p.s.full_start
			result := parse_element(p)
			if result == nil {
				p.parsing_context = saved
				return nil
			}
			push(&b, result)
			comma_start = p.s.token_start
			if parse_optional(p, .Comma_Token) { continue }
			comma_start = -1
			if is_list_terminator(p, kind) { break }
			if kind == .Enum_Members {
				parse_expected(p, .Comma_Token, diag.An_enum_member_name_must_be_followed_by_a_or)
			} else {
				parse_expected(p, .Comma_Token)
			}
			if consider_semicolon_as_delimiter && token(p) == .Semicolon_Token && !has_preceding_line_break(p) {
				next_token(p)
			}
			if start_pos == p.s.full_start {
				next_token(p)
			}
			continue
		}
		if is_list_terminator(p, kind) { break }
		if abort_parsing_list_or_move_to_next_token(p, kind) { break }
	}
	p.parsing_context = saved
	return make_list(p, b.nodes[:], list_pos, -1, comma_start >= 0)
}

parse_bracketed_list :: proc(p: ^Parser, kind: Parsing_Context, parse_element: proc(p: ^Parser) -> ^Node, open, close: Kind) -> ^Node_List {
	if parse_expected(p, open) {
		result := parse_delimited_list(p, kind, parse_element)
		parse_expected(p, close)
		return result
	}
	return create_missing_list(p)
}

abort_parsing_list_or_move_to_next_token :: proc(p: ^Parser, kind: Parsing_Context) -> bool {
	parsing_context_errors(p, kind)
	if is_in_some_parsing_context(p) { return true }
	next_token(p)
	return false
}

is_in_some_parsing_context :: proc(p: ^Parser) -> bool {
	for kind in Parsing_Context {
		if kind in p.parsing_context {
			if is_list_element(p, kind, true) || is_list_terminator(p, kind) { return true }
		}
	}
	return false
}

parsing_context_errors :: proc(p: ^Parser, kind: Parsing_Context) {
	switch kind {
	case .Source_Elements:
		if token(p) == .Default_Keyword {
			error_at_current_token(p, diag._0_expected, "export")
		} else {
			error_at_current_token(p, diag.Declaration_or_statement_expected)
		}
	case .Block_Statements: error_at_current_token(p, diag.Declaration_or_statement_expected)
	case .Switch_Clauses: error_at_current_token(p, diag.case_or_default_expected)
	case .Switch_Clause_Statements: error_at_current_token(p, diag.Statement_expected)
	case .Rest_Properties, .Type_Members: error_at_current_token(p, diag.Property_or_signature_expected)
	case .Class_Members: error_at_current_token(p, diag.Unexpected_token_A_constructor_method_accessor_or_property_was_expected)
	case .Enum_Members: error_at_current_token(p, diag.Enum_member_expected)
	case .Heritage_Clause_Element: error_at_current_token(p, diag.Expression_expected)
	case .Variable_Declarations:
		if ast.is_keyword(token(p)) {
			error_at_current_token(p, diag._0_is_not_allowed_as_a_variable_declaration_name, ast.token_text(token(p)))
		} else {
			error_at_current_token(p, diag.Variable_declaration_expected)
		}
	case .Object_Binding_Elements: error_at_current_token(p, diag.Property_destructuring_pattern_expected)
	case .Array_Binding_Elements: error_at_current_token(p, diag.Array_element_destructuring_pattern_expected)
	case .Argument_Expressions: error_at_current_token(p, diag.Argument_expression_expected)
	case .Object_Literal_Members: error_at_current_token(p, diag.Property_assignment_expected)
	case .Array_Literal_Members: error_at_current_token(p, diag.Expression_or_comma_expected)
	case .JSDoc_Parameters: error_at_current_token(p, diag.Parameter_declaration_expected)
	case .Parameters:
		if ast.is_keyword(token(p)) {
			error_at_current_token(p, diag._0_is_not_allowed_as_a_parameter_name, ast.token_text(token(p)))
		} else {
			error_at_current_token(p, diag.Parameter_declaration_expected)
		}
	case .Type_Parameters: error_at_current_token(p, diag.Type_parameter_declaration_expected)
	case .Type_Arguments: error_at_current_token(p, diag.Type_argument_expected)
	case .Tuple_Element_Types: error_at_current_token(p, diag.Type_expected)
	case .Heritage_Clauses: error_at_current_token(p, diag.Unexpected_token_expected)
	case .Import_Or_Export_Specifiers:
		if token(p) == .From_Keyword {
			error_at_current_token(p, diag._0_expected, "}")
		} else {
			error_at_current_token(p, diag.Identifier_expected)
		}
	case .Import_Attributes: error_at_current_token(p, diag.Identifier_or_string_literal_expected)
	case .Jsx_Attributes, .Jsx_Children, .JSDoc_Comment: error_at_current_token(p, diag.Identifier_expected)
	}
}

is_list_element :: proc(p: ^Parser, kind: Parsing_Context, in_error_recovery: bool) -> bool {
	switch kind {
	case .Source_Elements, .Block_Statements, .Switch_Clause_Statements:
		return !(token(p) == .Semicolon_Token && in_error_recovery) && is_start_of_statement(p)
	case .Switch_Clauses:
		return token(p) == .Case_Keyword || token(p) == .Default_Keyword
	case .Type_Members:
		return look_ahead(p, is_type_member_start)
	case .Class_Members:
		return look_ahead(p, is_class_member_start) || (token(p) == .Semicolon_Token && !in_error_recovery)
	case .Enum_Members:
		return token(p) == .Open_Bracket_Token || is_literal_property_name(p)
	case .Object_Literal_Members:
		#partial switch token(p) {
		case .Open_Bracket_Token, .Asterisk_Token, .Dot_Dot_Dot_Token, .Dot_Token:
			return true
		}
		return is_literal_property_name(p)
	case .Rest_Properties:
		return is_literal_property_name(p)
	case .Object_Binding_Elements:
		return token(p) == .Open_Bracket_Token || token(p) == .Dot_Dot_Dot_Token || is_literal_property_name(p)
	case .Import_Attributes:
		return ast.is_identifier_or_keyword(token(p)) || token(p) == .String_Literal
	case .Heritage_Clause_Element:
		if token(p) == .Open_Brace_Token {
			return look_ahead(p, is_valid_heritage_clause_object_literal)
		}
		if !in_error_recovery {
			return is_start_of_left_hand_side_expression(p) && !is_heritage_clause_extends_or_implements_keyword(p)
		}
		return is_identifier(p) && !is_heritage_clause_extends_or_implements_keyword(p)
	case .Variable_Declarations:
		return is_binding_identifier_or_private_identifier_or_pattern(p)
	case .Array_Binding_Elements:
		return token(p) == .Comma_Token || token(p) == .Dot_Dot_Dot_Token || is_binding_identifier_or_private_identifier_or_pattern(p)
	case .Type_Parameters:
		return token(p) == .In_Keyword || token(p) == .Const_Keyword || is_identifier(p)
	case .Array_Literal_Members:
		if token(p) == .Comma_Token || token(p) == .Dot_Token { return true }
		return token(p) == .Dot_Dot_Dot_Token || is_start_of_expression(p)
	case .Argument_Expressions:
		return token(p) == .Dot_Dot_Dot_Token || is_start_of_expression(p)
	case .Parameters:
		return is_start_of_parameter(p, false)
	case .JSDoc_Parameters:
		return is_start_of_parameter(p, true)
	case .Type_Arguments, .Tuple_Element_Types:
		return token(p) == .Comma_Token || is_start_of_type(p)
	case .Heritage_Clauses:
		return is_heritage_clause(p)
	case .Import_Or_Export_Specifiers:
		if token(p) == .From_Keyword && look_ahead(p, next_token_is_string_literal) { return false }
		if token(p) == .String_Literal { return true }
		return ast.is_identifier_or_keyword(token(p))
	case .Jsx_Attributes:
		return ast.is_identifier_or_keyword(token(p)) || token(p) == .Open_Brace_Token
	case .Jsx_Children, .JSDoc_Comment:
		return true
	}
	return false
}

is_list_terminator :: proc(p: ^Parser, kind: Parsing_Context) -> bool {
	if token(p) == .End_Of_File { return true }
	t := token(p)
	#partial switch kind {
	case .Jsx_Attributes:
		return t == .Greater_Than_Token || t == .Slash_Token
	case .Jsx_Children:
		return t == .Less_Than_Token && look_ahead(p, next_token_is_slash)
	case .Block_Statements, .Switch_Clauses, .Type_Members, .Class_Members, .Enum_Members,
	     .Object_Literal_Members, .Object_Binding_Elements, .Import_Or_Export_Specifiers, .Import_Attributes:
		return t == .Close_Brace_Token
	case .Switch_Clause_Statements:
		return t == .Close_Brace_Token || t == .Case_Keyword || t == .Default_Keyword
	case .Heritage_Clause_Element:
		return t == .Open_Brace_Token || t == .Extends_Keyword || t == .Implements_Keyword
	case .Variable_Declarations:
		return is_variable_declarator_list_terminator(p)
	case .Type_Parameters:
		return t == .Greater_Than_Token || t == .Open_Paren_Token || t == .Open_Brace_Token ||
			t == .Extends_Keyword || t == .Implements_Keyword
	case .Argument_Expressions:
		return t == .Close_Paren_Token || t == .Semicolon_Token
	case .Array_Literal_Members, .Tuple_Element_Types, .Array_Binding_Elements:
		return t == .Close_Bracket_Token
	case .JSDoc_Parameters, .Parameters, .Rest_Properties:
		return t == .Close_Paren_Token || t == .Close_Bracket_Token
	case .Type_Arguments:
		return t != .Comma_Token
	case .Heritage_Clauses:
		return t == .Open_Brace_Token || t == .Close_Brace_Token
	}
	return false
}

is_variable_declarator_list_terminator :: proc(p: ^Parser) -> bool {
	if can_parse_semicolon(p) { return true }
	if is_in_or_of_keyword(token(p)) { return true }
	if token(p) == .Equals_Greater_Than_Token { return true }
	return false
}

is_in_or_of_keyword :: proc(t: Kind) -> bool {
	return t == .In_Keyword || t == .Of_Keyword
}

is_valid_heritage_clause_object_literal :: proc(p: ^Parser) -> bool {
	if next_token(p) == .Close_Brace_Token {
		n := next_token(p)
		return n == .Comma_Token || n == .Open_Brace_Token || n == .Extends_Keyword || n == .Implements_Keyword
	}
	return true
}

is_heritage_clause_extends_or_implements_keyword :: proc(p: ^Parser) -> bool {
	if token(p) == .Implements_Keyword || token(p) == .Extends_Keyword {
		return look_ahead(p, next_token_is_start_of_expression)
	}
	return false
}

// ---------------------------------------------------------------------------
// Small look-ahead helpers (each advances; call through look_ahead).

next_token_is_start_of_expression :: proc(p: ^Parser) -> bool { next_token(p); return is_start_of_expression(p) }
next_token_is_start_of_type :: proc(p: ^Parser) -> bool { next_token(p); return is_start_of_type(p) }
next_token_is_string_literal :: proc(p: ^Parser) -> bool { return next_token(p) == .String_Literal }
next_token_is_open_paren :: proc(p: ^Parser) -> bool { return next_token(p) == .Open_Paren_Token }
next_token_is_open_brace :: proc(p: ^Parser) -> bool { return next_token(p) == .Open_Brace_Token }
next_token_is_dot :: proc(p: ^Parser) -> bool { return next_token(p) == .Dot_Token }
next_token_is_new_keyword :: proc(p: ^Parser) -> bool { return next_token(p) == .New_Keyword }
next_token_is_identifier :: proc(p: ^Parser) -> bool { next_token(p); return is_identifier(p) }
next_token_is_numeric_or_big_int_literal :: proc(p: ^Parser) -> bool {
	next_token(p)
	return token(p) == .Numeric_Literal || token(p) == .Big_Int_Literal
}
next_token_is_open_paren_or_less_than :: proc(p: ^Parser) -> bool {
	next_token(p)
	return token(p) == .Open_Paren_Token || token(p) == .Less_Than_Token
}
next_token_is_open_paren_or_less_than_or_dot :: proc(p: ^Parser) -> bool {
	#partial switch next_token(p) {
	case .Open_Paren_Token, .Less_Than_Token, .Dot_Token: return true
	}
	return false
}
next_token_is_identifier_or_keyword :: proc(p: ^Parser) -> bool {
	next_token(p)
	return ast.is_identifier_or_keyword(token(p))
}
next_token_is_identifier_or_keyword_on_same_line :: proc(p: ^Parser) -> bool {
	next_token(p)
	return ast.is_identifier_or_keyword(token(p)) && !has_preceding_line_break(p)
}
next_token_is_identifier_on_same_line :: proc(p: ^Parser) -> bool {
	next_token(p)
	return !has_preceding_line_break(p) && is_identifier(p)
}
next_token_is_identifier_or_string_literal_on_same_line :: proc(p: ^Parser) -> bool {
	next_token(p)
	return !has_preceding_line_break(p) && (is_identifier(p) || token(p) == .String_Literal)
}
next_token_is_function_keyword_on_same_line :: proc(p: ^Parser) -> bool {
	next_token(p)
	return token(p) == .Function_Keyword && !has_preceding_line_break(p)
}
next_token_is_class_keyword_on_same_line :: proc(p: ^Parser) -> bool {
	next_token(p)
	return token(p) == .Class_Keyword && !has_preceding_line_break(p)
}
next_token_is_identifier_or_keyword_or_literal_on_same_line :: proc(p: ^Parser) -> bool {
	next_token(p)
	t := token(p)
	return (ast.is_identifier_or_keyword(t) || t == .Numeric_Literal || t == .Big_Int_Literal || t == .String_Literal) &&
		!has_preceding_line_break(p)
}
next_token_is_identifier_or_keyword_or_open_bracket_or_template :: proc(p: ^Parser) -> bool {
	next_token(p)
	t := token(p)
	return ast.is_identifier_or_keyword(t) || t == .Open_Bracket_Token || is_template_start_of_tagged_template(p)
}
next_token_is_binding_identifier_or_start_of_destructuring :: proc(p: ^Parser) -> bool {
	next_token(p)
	return is_binding_identifier(p) || token(p) == .Open_Brace_Token || token(p) == .Open_Bracket_Token
}
next_token_is_binding_identifier_or_start_of_destructuring_on_same_line_impl :: proc(p: ^Parser, disallow_of: bool) -> bool {
	next_token(p)
	if disallow_of && token(p) == .Of_Keyword {
		// `using of = x` / `using of;` / `using of: T` still declare a variable named `of`.
		return look_ahead(p, proc(p: ^Parser) -> bool {
			next_token(p)
			return token(p) == .Equals_Token || token(p) == .Semicolon_Token || token(p) == .Colon_Token
		})
	}
	return (is_binding_identifier(p) || token(p) == .Open_Brace_Token) && !has_preceding_line_break(p)
}
next_token_is_binding_identifier_or_start_of_destructuring_on_same_line_disallow_of :: proc(p: ^Parser) -> bool {
	return next_token_is_binding_identifier_or_start_of_destructuring_on_same_line_impl(p, true)
}
next_is_using_keyword_then_binding_identifier_or_start_of_object_destructuring_on_same_line :: proc(p: ^Parser) -> bool {
	if next_token(p) == .Using_Keyword {
		return next_token_is_binding_identifier_or_start_of_destructuring_on_same_line_impl(p, false)
	}
	return false
}

is_template_start_of_tagged_template :: proc(p: ^Parser) -> bool {
	return token(p) == .No_Substitution_Template_Literal || token(p) == .Template_Head
}

// ---------------------------------------------------------------------------
// Top-level await
//
// Statements are first parsed as if `await` were an identifier. If the file
// turns out to be a module, statements that used `await` as an identifier
// are parsed again in an await context (TypeScript's reparseTopLevelAwait).

is_probably_external_module :: proc(statements: ^Node_List) -> bool {
	return external_module_indicator(statements) != nil
}

// external_module_indicator mirrors TypeScript's isFileProbablyExternalModule:
// the first import/export statement, else the first `import.meta`.
external_module_indicator :: proc(statements: ^Node_List) -> ^Node {
	for s in statements.nodes {
		#partial switch s.kind {
		case .Import_Declaration, .Export_Assignment, .Export_Declaration:
			return s
		case .Import_Equals_Declaration:
			if d := s.data.(ast.Declaration); d.body != nil && d.body.kind == .External_Module_Reference { return s }
		}
		if ast.has_modifier(s, .Export_Keyword) { return s }
	}
	for s in statements.nodes {
		if m := find_import_meta(s); m != nil { return m }
	}
	return nil
}

@(private)
find_import_meta :: proc(n: ^Node) -> ^Node {
	found: ^Node
	visit :: proc(n: ^Node, user: rawptr) -> bool {
		if n.kind == .Meta_Property {
			d := n.data.(ast.Single)
			if d.op == .Import_Keyword && ast.identifier_text(d.child) == "meta" {
				(^^Node)(user)^ = n
				return true
			}
		}
		return ast.for_each_child(n, visit, user)
	}
	visit(n, &found)
	return found
}

// Mirrors TransformFlags.ContainsPossibleTopLevelAwait: an `await`
// identifier outside any function, module or type.
// contains_possible_top_level_await mirrors TypeScript's
// TransformFlags.ContainsPossibleTopLevelAwait propagation (nodeFactory.ts):
// an `await` identifier anywhere except identifier *names*, function
// bodies, types and declarations that are always parsed in an await context.
contains_possible_top_level_await :: proc(n: ^Node) -> bool {
	return tla_visit(n, nil)
}

@(private)
tla_node :: proc(n: ^Node) -> bool {
	return n != nil && tla_visit(n, nil)
}

@(private)
tla_list :: proc(l: ^Node_List) -> bool {
	if l == nil { return false }
	for n in l.nodes { if tla_visit(n, nil) { return true } }
	return false
}

// propagateNameFlags: an identifier used as a name may be `await`.
@(private)
tla_name :: proc(n: ^Node) -> bool {
	return n != nil && n.kind != .Identifier && tla_visit(n, nil)
}

@(private)
tla_visit :: proc(n: ^Node, _: rawptr) -> bool {
	if n.kind >= ast.FIRST_TYPE_NODE && n.kind <= ast.LAST_TYPE_NODE { return false }
	if n.kind >= .JSDoc_All_Type && n.kind <= .JSDoc_Variadic_Type { return false }
	#partial switch n.kind {
	case .Identifier:
		return n.data.(ast.Identifier).original_keyword == .Await_Keyword
	case .Function_Declaration, .Function_Expression, .Arrow_Function, .Method_Declaration,
	     .Constructor, .Get_Accessor, .Set_Accessor:
		d := n.data.(ast.Function_Like)
		if n.kind != .Arrow_Function && (d.body == nil || ast.has_modifier(n, .Declare_Keyword)) { return false }
		// the body never counts
		return tla_list(d.modifiers) || tla_name(d.name) || tla_list(d.parameters)
	case .Class_Static_Block_Declaration:
		return tla_node(n.data.(ast.Function_Like).body)
	case .Parameter:
		d := n.data.(ast.Variable_Like)
		if d.name != nil && d.name.kind == .Identifier && ast.identifier_text(d.name) == "this" { return false }
		return tla_list(d.modifiers) || tla_name(d.name) || tla_node(d.initializer)
	case .Variable_Declaration, .Property_Assignment:
		d := n.data.(ast.Variable_Like)
		return tla_name(d.name) || tla_node(d.initializer)
	case .Property_Declaration:
		d := n.data.(ast.Variable_Like)
		return tla_list(d.modifiers) || tla_name(d.name) || tla_node(d.initializer)
	case .Shorthand_Property_Assignment:
		d := n.data.(ast.Variable_Like)
		return tla_node(d.initializer)
	case .Binding_Element:
		d := n.data.(ast.Variable_Like)
		return tla_name(d.property_name) || tla_name(d.name) || tla_node(d.initializer)
	case .Class_Declaration, .Class_Expression:
		if ast.has_modifier(n, .Declare_Keyword) { return false }
		d := n.data.(ast.Class_Like)
		return tla_list(d.modifiers) || tla_name(d.name) || tla_list(d.heritage_clauses) || tla_list(d.members)
	case .Property_Access_Expression:
		d := n.data.(ast.Access)
		return tla_node(d.expression) || tla_name(d.name)
	case .Qualified_Name:
		return tla_node(n.data.(ast.Pair).first)
	case .Enum_Declaration, .Module_Declaration, .Import_Declaration, .Import_Equals_Declaration,
	     .Export_Declaration, .Export_Assignment, .Namespace_Export_Declaration,
	     .Interface_Declaration, .Type_Alias_Declaration, .Type_Parameter,
	     .Method_Signature, .Property_Signature, .Index_Signature, .Call_Signature,
	     .Construct_Signature:
		return false
	}
	// Ambient declarations are TypeScript-only.
	if ast.has_modifier(n, .Declare_Keyword) { return false }
	return ast.for_each_child(n, tla_visit, nil)
}

reparse_top_level_await :: proc(p: ^Parser, original: ^Node_List) -> ^Node_List {
	stmts := original.nodes
	find_with :: proc(stmts: []^Node, start: int) -> int {
		for i in start ..< len(stmts) {
			if contains_possible_top_level_await(stmts[i]) { return i }
		}
		return -1
	}
	find_without :: proc(stmts: []^Node, start: int) -> int {
		for i in start ..< len(stmts) {
			if !contains_possible_top_level_await(stmts[i]) { return i }
		}
		return -1
	}

	start := find_with(stmts, 0)
	if start < 0 { return original }

	saved_diags := p.file.diagnostics
	p.file.diagnostics = make([dynamic]diag.Diagnostic, p.allocator)
	copy_diags :: proc(p: ^Parser, saved: []diag.Diagnostic, from_pos: int, to_pos: int) {
		for d in saved {
			if d.start >= from_pos && (to_pos < 0 || d.start < to_pos) {
				append(&p.file.diagnostics, d)
			}
		}
	}

	b := builder_make(p)
	pos := 0
	for start != -1 {
		prev_statement := stmts[pos]
		next_statement := stmts[start]
		for i in pos ..< start { push(&b, stmts[i]) }
		pos = find_without(stmts, start)
		copy_diags(p, saved_diags[:], prev_statement.pos, next_statement.pos)

		m := mark(p)
		p.context_flags += {.Await}
		scanner.reset_token_state(&p.s, next_statement.pos)
		next_token(p)
		for token(p) != .End_Of_File {
			start_pos := p.s.full_start
			statement := parse_statement(p)
			push(&b, statement)
			if start_pos == p.s.full_start { next_token(p) }
			if pos >= 0 {
				non_await_statement := stmts[pos]
				if statement.end == non_await_statement.pos {
					// done reparsing this section
					break
				}
				if statement.end > non_await_statement.pos {
					// we ate into the next statement, so we must reparse it.
					pos = find_without(stmts, pos + 1)
				}
			}
		}
		// Keep the new diagnostics; restore everything else.
		new_diags := p.file.diagnostics
		rewind(p, m)
		p.file.diagnostics = new_diags

		start = pos >= 0 ? find_with(stmts, pos) : -1
	}
	if pos >= 0 {
		prev_statement := stmts[pos]
		for i in pos ..< len(stmts) { push(&b, stmts[i]) }
		copy_diags(p, saved_diags[:], prev_statement.pos, -1)
	}
	return make_list(p, b.nodes[:], original.pos, original.end)
}

// TS isDeclarationFileName: a .d.ts/.d.mts/.d.cts file, or a .ts file whose
// base name contains ".d." (arbitrary-extension declarations like foo.d.html.ts).
is_declaration_file_name :: proc(file_name: string) -> bool {
	if strings.has_suffix(file_name, ".d.ts") || strings.has_suffix(file_name, ".d.mts") || strings.has_suffix(file_name, ".d.cts") {
		return true
	}
	if strings.has_suffix(file_name, ".ts") {
		base := file_name
		if i := strings.last_index_any(base, "/\\"); i >= 0 { base = base[i + 1:] }
		return strings.contains(base, ".d.")
	}
	return false
}
