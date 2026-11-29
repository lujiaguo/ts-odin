// Source-text utilities shared by the binder and checker: text of nodes,
// error spans and diagnostics (TypeScript's utilities.ts).
package utils

import "core:strings"

import "../ast"
import "../scanner"
import diag "../diagnostics"

Text_Span :: struct {
	start, length: int,
}

language_variant :: proc(f: ^ast.Source_File) -> scanner.Language_Variant {
	if f.is_js || strings.has_suffix(f.file_name, ".tsx") { return .JSX }
	return .Standard
}

// get_token_pos_of_node: start of the node's first token (after trivia).
get_token_pos_of_node :: proc(f: ^ast.Source_File, n: ^ast.Node) -> int {
	if ast.node_is_missing(n) { return n.pos }
	return scanner.skip_trivia(f.text, n.pos)
}

// get_text_of_node: source text of the node without leading trivia.
get_text_of_node :: proc(f: ^ast.Source_File, n: ^ast.Node) -> string {
	if ast.node_is_missing(n) { return "" }
	start := scanner.skip_trivia(f.text, n.pos)
	if start > n.end { return "" }
	return f.text[start:n.end]
}

// declaration_name_to_string: "(Missing)" for an absent or empty name.
declaration_name_to_string :: proc(f: ^ast.Source_File, name: ^ast.Node) -> string {
	if name == nil || name.end - name.pos == 0 { return "(Missing)" }
	return get_text_of_node(f, name)
}

get_span_of_token_at_position :: proc(f: ^ast.Source_File, pos: int) -> Text_Span {
	s: scanner.Scanner
	scanner.init(&s, f.text, true, language_variant(f), context.temp_allocator)
	scanner.set_text(&s, f.text, pos)
	scanner.scan(&s)
	start := s.token_start
	return {start, s.pos - start}
}

is_line_break :: proc(c: rune) -> bool {
	return c == '\n' || c == '\r' || c == 0x2028 || c == 0x2029
}

// compute_line_starts: byte offsets of the start of each line.
compute_line_starts :: proc(text: string, allocator := context.allocator) -> [dynamic]int {
	starts := make([dynamic]int, allocator)
	append(&starts, 0)
	i := 0
	for i < len(text) {
		c := text[i]
		switch c {
		case '\r':
			i += 1
			if i < len(text) && text[i] == '\n' { i += 1 }
			append(&starts, i)
			continue
		case '\n':
			i += 1
			append(&starts, i)
			continue
		case 0xE2:
			// U+2028 / U+2029 are E2 80 A8 / E2 80 A9
			if i + 2 < len(text) && text[i + 1] == 0x80 && (text[i + 2] == 0xA8 || text[i + 2] == 0xA9) {
				i += 3
				append(&starts, i)
				continue
			}
		}
		i += 1
	}
	return starts
}

line_of_position :: proc(starts: []int, pos: int) -> int {
	lo, hi := 0, len(starts) - 1
	for lo < hi {
		mid := (lo + hi + 1) / 2
		if starts[mid] <= pos { lo = mid } else { hi = mid - 1 }
	}
	return lo
}

@(private)
byte_is_line_break_end :: proc(text: string, pos: int) -> (is_break: bool, width: int) {
	if pos < 0 || pos >= len(text) { return false, 0 }
	c := text[pos]
	if c == '\n' || c == '\r' { return true, 1 }
	if (c == 0xA8 || c == 0xA9) && pos >= 2 && text[pos - 1] == 0x80 && text[pos - 2] == 0xE2 { return true, 3 }
	return false, 0
}

// get_end_line_position: position of the last character of `line`.
get_end_line_position :: proc(text: string, starts: []int, line: int) -> int {
	if line + 1 == len(starts) { return len(text) - 1 }
	start := starts[line]
	pos := starts[line + 1] - 1
	for start <= pos {
		br, w := byte_is_line_break_end(text, pos)
		if !br { break }
		pos -= w
	}
	return pos
}

get_error_span_for_node :: proc(f: ^ast.Source_File, node: ^ast.Node) -> Text_Span {
	error_node := node
	#partial switch node.kind {
	case .Source_File:
		pos := scanner.skip_trivia(f.text, 0)
		if pos == len(f.text) { return {0, 0} }
		return get_span_of_token_at_position(f, pos)
	case .Variable_Declaration, .Binding_Element, .Class_Declaration, .Class_Expression,
	     .Interface_Declaration, .Module_Declaration, .Enum_Declaration, .Enum_Member,
	     .Function_Declaration, .Function_Expression, .Method_Declaration, .Get_Accessor,
	     .Set_Accessor, .Type_Alias_Declaration, .Property_Declaration, .Property_Signature,
	     .Namespace_Import:
		error_node = ast.node_name(node)
	case .Arrow_Function:
		pos := scanner.skip_trivia(f.text, node.pos)
		body := node.data.(ast.Function_Like).body
		if body != nil && body.kind == .Block {
			starts := compute_line_starts(f.text, context.temp_allocator)
			start_line := line_of_position(starts[:], body.pos)
			end_line := line_of_position(starts[:], body.end)
			if start_line < end_line {
				return {pos, get_end_line_position(f.text, starts[:], start_line) - pos + 1}
			}
		}
		return {pos, node.end - pos}
	case .Case_Clause, .Default_Clause:
		start := scanner.skip_trivia(f.text, node.pos)
		stmts := node.data.(ast.Case_Clause).statements
		end := ast.list_len(stmts) > 0 ? stmts.nodes[0].pos : node.end
		return {start, end - start}
	case .Return_Statement, .Yield_Expression:
		pos := scanner.skip_trivia(f.text, node.pos)
		return get_span_of_token_at_position(f, pos)
	case .Satisfies_Expression:
		pos := scanner.skip_trivia(f.text, node.data.(ast.Pair).first.end)
		return get_span_of_token_at_position(f, pos)
	case .JSDoc_Satisfies_Tag:
		pos := scanner.skip_trivia(f.text, node.data.(ast.JSDoc_Tag).tag_name.pos)
		return get_span_of_token_at_position(f, pos)
	case .Constructor:
		start := scanner.skip_trivia(f.text, node.pos)
		s: scanner.Scanner
		scanner.init(&s, f.text, true, language_variant(f), context.temp_allocator)
		scanner.set_text(&s, f.text, start)
		tok := scanner.scan(&s)
		for tok != .Constructor_Keyword && tok != .End_Of_File { tok = scanner.scan(&s) }
		return {start, s.pos - start}
	}
	if error_node == nil {
		return get_span_of_token_at_position(f, node.pos)
	}
	is_missing := ast.node_is_missing(error_node)
	pos := is_missing || node.kind == .Jsx_Text ? error_node.pos : scanner.skip_trivia(f.text, error_node.pos)
	return {pos, error_node.end - pos}
}

create_file_diagnostic :: proc(start, length: int, message: diag.Message, args: ..string) -> diag.Diagnostic {
	d := diag.Diagnostic{message = message, start = start, length = length}
	for a, i in args { if i < len(d.args) { d.args[i] = a } }
	return d
}

create_diagnostic_for_node :: proc(f: ^ast.Source_File, node: ^ast.Node, message: diag.Message, args: ..string) -> diag.Diagnostic {
	span := get_error_span_for_node(f, node)
	return create_file_diagnostic(span.start, span.length, message, ..args)
}
