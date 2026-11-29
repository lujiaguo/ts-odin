// Package scanner is a port of TypeScript's scanner (src/compiler/scanner.ts).
//
// Positions are UTF-8 byte offsets into the source text, as in the
// official Go port (typescript-go), rather than UTF-16 code unit offsets.
package scanner

import "core:math"
import "core:mem"
import "core:mem/virtual"
import "core:strconv"
import "core:strings"
import "core:unicode/utf8"

import "../ast"
import diag "../diagnostics"
import "../jsnum"

Language_Variant :: enum u8 {
	Standard,
	JSX,
}

Token_Flag :: enum u8 {
	Preceding_Line_Break,
	Preceding_JSDoc_Comment,
	Unterminated,
	Extended_Unicode_Escape,
	Scientific,
	Octal,
	Hex_Specifier,
	Binary_Specifier,
	Octal_Specifier,
	Contains_Separator,
	Unicode_Escape,
	Contains_Invalid_Escape,
	Contains_Leading_Zero,
	Contains_Invalid_Separator,
	Hex_Escape,
	Precedes_JSX_Text,
	Preceding_JSDoc_Leading_Asterisks,
}
Token_Flags :: bit_set[Token_Flag; u32]

NUMERIC_LITERAL_FLAGS :: Token_Flags{
	.Scientific, .Octal, .Contains_Leading_Zero, .Hex_Specifier,
	.Binary_Specifier, .Octal_Specifier, .Contains_Separator,
	.Contains_Invalid_Separator,
}

TEMPLATE_LITERAL_LIKE_FLAGS :: Token_Flags{.Contains_Invalid_Escape}

Error_Callback :: #type proc(user: rawptr, message: diag.Message, start, length: int, arg: string)

// State is the part of the scanner that changes while scanning. It can be
// saved and restored to implement speculative scanning (look_ahead).
State :: struct {
	pos:         int,
	full_start:  int, // start of the token including leading trivia
	token_start: int, // start of the token text
	token:       ast.Kind,
	token_value: string,
	token_flags: Token_Flags,
}

Scanner :: struct {
	using state:      State,
	text:             string,
	end:              int,
	skip_trivia:      bool,
	language_variant: Language_Variant,
	// core.Script_Target ordinal; only used for regex flag checks
	language_version: int,

	// Diagnostics are appended here unless `on_error` is set.
	diagnostics: [dynamic]diag.Diagnostic,
	on_error:    Error_Callback,
	on_error_user: rawptr,

	// Owns cooked token values (escaped strings, normalised numbers) and
	// the diagnostics array. Freed by `destroy`.
	arena:     virtual.Arena,
	owns_arena: bool,
	allocator: mem.Allocator,
	builder:   strings.Builder,

	// `// @ts-ignore` / `// @ts-expect-error` comments seen so far
	comment_directives: [dynamic]ast.Comment_Directive,
	// > 0 while scanning a type inside a JSDoc comment: a `*` at the start
	// of a line is decoration (setSkipJsDocLeadingAsterisks)
	skip_jsdoc_leading_asterisks: int,
}

// init prepares `s` to scan `text`. Token values are allocated from
// `allocator` if given (the caller then owns them), otherwise from an arena
// owned by the scanner and freed by `destroy`.
init :: proc(s: ^Scanner, text: string, skip_trivia := true, variant := Language_Variant.Standard, allocator: mem.Allocator = {}) {
	s^ = {}
	if allocator.procedure != nil {
		s.allocator = allocator
	} else {
		_ = virtual.arena_init_growing(&s.arena)
		s.allocator = virtual.arena_allocator(&s.arena)
		s.owns_arena = true
	}
	s.text = text
	s.end = len(text)
	s.skip_trivia = skip_trivia
	s.language_variant = variant
	s.language_version = 99
	s.diagnostics = make([dynamic]diag.Diagnostic, s.allocator)
	s.builder = strings.builder_make(s.allocator)
}

destroy :: proc(s: ^Scanner) {
	if s.owns_arena { virtual.arena_destroy(&s.arena) }
	s^ = {}
}

// set_text resets the scanner onto a new range of text, keeping its arena.
set_text :: proc(s: ^Scanner, text: string, start := 0, length := -1) {
	s.text = text
	s.end = length < 0 ? len(text) : start + length
	reset_token_state(s, start)
}

reset_token_state :: proc(s: ^Scanner, pos: int) {
	s.pos = pos
	s.full_start = pos
	s.token_start = pos
	s.token = .Unknown
	s.token_value = ""
	s.token_flags = {}
}

save_state :: proc(s: ^Scanner) -> State {
	return s.state
}

restore_state :: proc(s: ^Scanner, st: State) {
	s.state = st
}

// look_ahead runs `callback` and always restores the scanner afterwards.
look_ahead :: proc(s: ^Scanner, callback: proc(s: ^Scanner) -> $T) -> T {
	saved := s.state
	saved_diags := len(s.diagnostics)
	result := callback(s)
	s.state = saved
	resize(&s.diagnostics, saved_diags)
	return result
}

// try_scan runs `callback` and restores the scanner only if it returns a
// zero value.
try_scan :: proc(s: ^Scanner, callback: proc(s: ^Scanner) -> $T) -> T {
	saved := s.state
	saved_diags := len(s.diagnostics)
	result := callback(s)
	if result == {} {
		s.state = saved
		resize(&s.diagnostics, saved_diags)
	}
	return result
}

token_text :: proc(s: ^Scanner) -> string {
	return s.text[s.token_start:s.pos]
}

token_end :: proc(s: ^Scanner) -> int {
	return s.pos
}

has_preceding_line_break :: proc(s: ^Scanner) -> bool {
	return .Preceding_Line_Break in s.token_flags
}

is_identifier :: proc(s: ^Scanner) -> bool {
	return s.token == .Identifier || s.token > ast.LAST_RESERVED_WORD
}

is_reserved_word :: proc(s: ^Scanner) -> bool {
	return ast.is_reserved_word(s.token)
}

is_unterminated :: proc(s: ^Scanner) -> bool {
	return .Unterminated in s.token_flags
}

@(private)
error :: proc(s: ^Scanner, message: diag.Message, at := -1, length := 0, arg := "") {
	start := at < 0 ? s.pos : at
	if s.on_error != nil {
		s.on_error(s.on_error_user, message, start, length, arg)
	} else {
		append(&s.diagnostics, diag.Diagnostic{message = message, start = start, length = length, args = {0 = arg}})
	}
}

// char_at decodes the code point at `pos`, returning -1 past the end.
@(private)
char_at :: #force_inline proc(s: ^Scanner, pos: int) -> (ch: rune, size: int) {
	if pos >= s.end || pos < 0 { return -1, 0 }
	b := s.text[pos]
	if b < utf8.RUNE_SELF { return rune(b), 1 }
	return utf8.decode_rune_in_string(s.text[pos:s.end])
}

@(private)
byte_at :: #force_inline proc(s: ^Scanner, pos: int) -> rune {
	if pos >= len(s.text) || pos < 0 { return -1 }
	return rune(s.text[pos])
}

@(private)
intern :: proc(s: ^Scanner, str: string) -> string {
	return strings.clone(str, s.allocator)
}

@(private)
builder_take :: proc(s: ^Scanner) -> string {
	str := intern(s, strings.to_string(s.builder))
	strings.builder_reset(&s.builder)
	return str
}

// scan advances to the next token and returns its kind.
scan :: proc(s: ^Scanner) -> ast.Kind {
	s.full_start = s.pos
	s.token_flags = {}

	for {
		s.token_start = s.pos
		if s.pos >= s.end {
			s.token = .End_Of_File
			return s.token
		}

		ch, size := char_at(s, s.pos)

		if s.pos == 0 && ch == '#' && byte_at(s, 1) == '!' {
			// Shebang: only valid at the very start of the file.
			s.pos = scan_shebang_trivia(s, s.pos)
			if s.skip_trivia { continue }
			s.token = .Shebang_Trivia
			return s.token
		}

		switch ch {
		case '\n', '\r':
			s.token_flags += {.Preceding_Line_Break}
			if s.skip_trivia {
				s.pos += 1
				continue
			}
			if ch == '\r' && byte_at(s, s.pos + 1) == '\n' {
				s.pos += 2
			} else {
				s.pos += 1
			}
			s.token = .New_Line_Trivia
			return s.token

		case '\t', '\v', '\f', ' ':
			if s.skip_trivia {
				s.pos += 1
				continue
			}
			for s.pos < s.end {
				c, sz := char_at(s, s.pos)
				if !is_white_space_single_line(c) { break }
				s.pos += sz
			}
			s.token = .Whitespace_Trivia
			return s.token

		case '!':
			if byte_at(s, s.pos + 1) == '=' {
				if byte_at(s, s.pos + 2) == '=' {
					return finish(s, 3, .Exclamation_Equals_Equals_Token)
				}
				return finish(s, 2, .Exclamation_Equals_Token)
			}
			return finish(s, 1, .Exclamation_Token)

		case '"', '\'':
			s.token_value = scan_string(s)
			s.token = .String_Literal
			return s.token

		case '`':
			return scan_template_and_set_token(s, false)

		case '%':
			if byte_at(s, s.pos + 1) == '=' { return finish(s, 2, .Percent_Equals_Token) }
			return finish(s, 1, .Percent_Token)

		case '&':
			next := byte_at(s, s.pos + 1)
			if next == '&' {
				if byte_at(s, s.pos + 2) == '=' { return finish(s, 3, .Ampersand_Ampersand_Equals_Token) }
				return finish(s, 2, .Ampersand_Ampersand_Token)
			}
			if next == '=' { return finish(s, 2, .Ampersand_Equals_Token) }
			return finish(s, 1, .Ampersand_Token)

		case '(': return finish(s, 1, .Open_Paren_Token)
		case ')': return finish(s, 1, .Close_Paren_Token)

		case '*':
			next := byte_at(s, s.pos + 1)
			if next == '=' { return finish(s, 2, .Asterisk_Equals_Token) }
			if next == '*' {
				if byte_at(s, s.pos + 2) == '=' { return finish(s, 3, .Asterisk_Asterisk_Equals_Token) }
				return finish(s, 2, .Asterisk_Asterisk_Token)
			}
			s.pos += 1
			if s.skip_jsdoc_leading_asterisks > 0 && .Preceding_JSDoc_Leading_Asterisks not_in s.token_flags && .Preceding_Line_Break in s.token_flags {
				// decoration at the start of a JSDoc comment line
				s.token_flags += {.Preceding_JSDoc_Leading_Asterisks}
				continue
			}
			if .Preceding_JSDoc_Comment in s.token_flags {
				// TypeScript drops the JSDoc flag on a stray '*' after a doc comment.
				s.token_flags -= {.Preceding_JSDoc_Comment}
			}
			s.token = .Asterisk_Token
			return s.token

		case '+':
			next := byte_at(s, s.pos + 1)
			if next == '+' { return finish(s, 2, .Plus_Plus_Token) }
			if next == '=' { return finish(s, 2, .Plus_Equals_Token) }
			return finish(s, 1, .Plus_Token)

		case ',': return finish(s, 1, .Comma_Token)

		case '-':
			next := byte_at(s, s.pos + 1)
			if next == '-' { return finish(s, 2, .Minus_Minus_Token) }
			if next == '=' { return finish(s, 2, .Minus_Equals_Token) }
			return finish(s, 1, .Minus_Token)

		case '.':
			if is_digit(byte_at(s, s.pos + 1)) {
				s.token = scan_number(s)
				return s.token
			}
			if byte_at(s, s.pos + 1) == '.' && byte_at(s, s.pos + 2) == '.' {
				return finish(s, 3, .Dot_Dot_Dot_Token)
			}
			return finish(s, 1, .Dot_Token)

		case '/':
			next := byte_at(s, s.pos + 1)
			if next == '/' {
				s.pos += 2
				for s.pos < s.end {
					c, sz := char_at(s, s.pos)
					if is_line_break(c) { break }
					s.pos += sz
				}
				append_if_comment_directive(s, s.token_start, false)
				if s.skip_trivia { continue }
				s.token = .Single_Line_Comment_Trivia
				return s.token
			}
			if next == '*' {
				is_jsdoc := byte_at(s, s.pos + 2) == '*' && byte_at(s, s.pos + 3) != '/'
				s.pos += 2
				comment_closed := false
				last_line_start := s.token_start
				for s.pos < s.end {
					c, sz := char_at(s, s.pos)
					if c == '*' && byte_at(s, s.pos + 1) == '/' {
						s.pos += 2
						comment_closed = true
						break
					}
					s.pos += sz
					if is_line_break(c) {
						last_line_start = s.pos
						s.token_flags += {.Preceding_Line_Break}
					}
				}
				append_if_comment_directive(s, last_line_start, true)
				if is_jsdoc {
					s.token_flags += {.Preceding_JSDoc_Comment}
				}
				if !comment_closed {
					error(s, diag.Asterisk_Slash_expected)
				}
				if s.skip_trivia { continue }
				if !comment_closed {
					s.token_flags += {.Unterminated}
				}
				s.token = .Multi_Line_Comment_Trivia
				return s.token
			}
			if next == '=' { return finish(s, 2, .Slash_Equals_Token) }
			return finish(s, 1, .Slash_Token)

		case '0':
			next := byte_at(s, s.pos + 1)
			if s.pos + 2 < s.end && (next == 'x' || next == 'X') {
				return scan_radix_number(s, 16, .Hex_Specifier, diag.Hexadecimal_digit_expected, "0x")
			}
			if s.pos + 2 < s.end && (next == 'b' || next == 'B') {
				return scan_radix_number(s, 2, .Binary_Specifier, diag.Binary_digit_expected, "0b")
			}
			if s.pos + 2 < s.end && (next == 'o' || next == 'O') {
				return scan_radix_number(s, 8, .Octal_Specifier, diag.Octal_digit_expected, "0o")
			}
			s.token = scan_number(s)
			return s.token

		case '1' ..= '9':
			s.token = scan_number(s)
			return s.token

		case ':': return finish(s, 1, .Colon_Token)
		case ';': return finish(s, 1, .Semicolon_Token)

		case '<':
			if is_conflict_marker_trivia(s, s.pos) {
				s.pos = scan_conflict_marker_trivia(s, s.pos)
				if s.skip_trivia { continue }
				s.token = .Conflict_Marker_Trivia
				return s.token
			}
			next := byte_at(s, s.pos + 1)
			if next == '<' {
				if byte_at(s, s.pos + 2) == '=' { return finish(s, 3, .Less_Than_Less_Than_Equals_Token) }
				return finish(s, 2, .Less_Than_Less_Than_Token)
			}
			if next == '=' { return finish(s, 2, .Less_Than_Equals_Token) }
			if s.language_variant == .JSX && next == '/' && byte_at(s, s.pos + 2) != '*' {
				return finish(s, 2, .Less_Than_Slash_Token)
			}
			return finish(s, 1, .Less_Than_Token)

		case '=':
			if is_conflict_marker_trivia(s, s.pos) {
				s.pos = scan_conflict_marker_trivia(s, s.pos)
				if s.skip_trivia { continue }
				s.token = .Conflict_Marker_Trivia
				return s.token
			}
			next := byte_at(s, s.pos + 1)
			if next == '=' {
				if byte_at(s, s.pos + 2) == '=' { return finish(s, 3, .Equals_Equals_Equals_Token) }
				return finish(s, 2, .Equals_Equals_Token)
			}
			if next == '>' { return finish(s, 2, .Equals_Greater_Than_Token) }
			return finish(s, 1, .Equals_Token)

		case '>':
			if is_conflict_marker_trivia(s, s.pos) {
				s.pos = scan_conflict_marker_trivia(s, s.pos)
				if s.skip_trivia { continue }
				s.token = .Conflict_Marker_Trivia
				return s.token
			}
			// '>' is always scanned alone; the parser calls re_scan_greater_token
			// where '>>', '>=' etc. are allowed (so `a<b<c>>` works for generics).
			return finish(s, 1, .Greater_Than_Token)

		case '?':
			next := byte_at(s, s.pos + 1)
			if next == '.' && !is_digit(byte_at(s, s.pos + 2)) {
				return finish(s, 2, .Question_Dot_Token)
			}
			if next == '?' {
				if byte_at(s, s.pos + 2) == '=' { return finish(s, 3, .Question_Question_Equals_Token) }
				return finish(s, 2, .Question_Question_Token)
			}
			return finish(s, 1, .Question_Token)

		case '[': return finish(s, 1, .Open_Bracket_Token)
		case ']': return finish(s, 1, .Close_Bracket_Token)

		case '^':
			if byte_at(s, s.pos + 1) == '=' { return finish(s, 2, .Caret_Equals_Token) }
			return finish(s, 1, .Caret_Token)

		case '{': return finish(s, 1, .Open_Brace_Token)

		case '|':
			if is_conflict_marker_trivia(s, s.pos) {
				s.pos = scan_conflict_marker_trivia(s, s.pos)
				if s.skip_trivia { continue }
				s.token = .Conflict_Marker_Trivia
				return s.token
			}
			next := byte_at(s, s.pos + 1)
			if next == '|' {
				if byte_at(s, s.pos + 2) == '=' { return finish(s, 3, .Bar_Bar_Equals_Token) }
				return finish(s, 2, .Bar_Bar_Token)
			}
			if next == '=' { return finish(s, 2, .Bar_Equals_Token) }
			return finish(s, 1, .Bar_Token)

		case '}': return finish(s, 1, .Close_Brace_Token)
		case '~': return finish(s, 1, .Tilde_Token)
		case '@': return finish(s, 1, .At_Token)

		case '\\':
			cp := peek_unicode_escape(s)
			if cp >= 0 && is_identifier_start_v(cp, s.language_version) {
				s.token = scan_identifier(s)
				return s.token
			}
			error(s, diag.Invalid_character)
			s.pos += 1
			s.token = .Unknown
			return s.token

		case '#':
			if s.pos != 0 && byte_at(s, s.pos + 1) == '!' {
				error(s, diag.can_only_be_used_at_the_start_of_a_file, s.pos, 2)
				s.pos += 1
				s.token = .Unknown
				return s.token
			}
			after, _ := char_at(s, s.pos + 1)
			if after == '\\' {
				s.pos += 1
				cp := peek_unicode_escape(s)
				if cp >= 0 && is_identifier_start_v(cp, s.language_version) {
					scan_identifier(s)
					s.token_value = intern(s, strings.concatenate({"#", s.token_value}, context.temp_allocator))
					s.token = .Private_Identifier
					return s.token
				}
				// not an escaped identifier: report the '#' itself
				error(s, diag.Invalid_character, s.pos - 1, 1)
				s.token_value = "#"
				s.token = .Private_Identifier
				return s.token
			}
			if after >= 0 && is_identifier_start_v(after, s.language_version) {
				s.pos += 1
				scan_identifier(s)
				// Keep the '#' as part of the value, as TypeScript does.
				if .Unicode_Escape in s.token_flags {
					s.token_value = intern(s, strings.concatenate({"#", s.token_value}, context.temp_allocator))
				} else {
					s.token_value = s.text[s.token_start:s.pos]
				}
			} else {
				s.token_value = "#"
				s.pos += 1
				error(s, diag.Invalid_character, s.pos - 1, 1)
			}
			s.token = .Private_Identifier
			return s.token

		case:
			if ch == 0xFFFD {
				// U+FFFD (also what invalid UTF-8 decodes to)
				error(s, diag.File_appears_to_be_binary, 0, 0)
				s.pos = s.end
				s.token = .Non_Text_File_Marker_Trivia
				return s.token
			}
			if is_identifier_start_v(ch, s.language_version) {
				s.token = scan_identifier(s)
				return s.token
			}
			if is_white_space_single_line(ch) {
				s.pos += size
				if s.skip_trivia { continue }
				for s.pos < s.end {
					c, sz := char_at(s, s.pos)
					if !is_white_space_single_line(c) { break }
					s.pos += sz
				}
				s.token = .Whitespace_Trivia
				return s.token
			}
			if is_line_break(ch) {
				s.token_flags += {.Preceding_Line_Break}
				s.pos += size
				if s.skip_trivia { continue }
				s.token = .New_Line_Trivia
				return s.token
			}
			error(s, diag.Invalid_character, s.pos, size)
			s.pos += size
			s.token = .Unknown
			return s.token
		}
	}
}

@(private)
finish :: #force_inline proc(s: ^Scanner, length: int, kind: ast.Kind) -> ast.Kind {
	s.pos += length
	s.token = kind
	return kind
}

@(private)
scan_shebang_trivia :: proc(s: ^Scanner, start: int) -> int {
	pos := start + 2
	for pos < s.end {
		c, sz := char_at(s, pos)
		if is_line_break(c) { break }
		pos += sz
	}
	return pos
}

// ---------------------------------------------------------------------------
// Conflict markers (<<<<<<<, |||||||, =======, >>>>>>>)

MERGE_CONFLICT_MARKER_LENGTH :: 7

@(private)
is_conflict_marker_trivia :: proc(s: ^Scanner, pos: int) -> bool {
	// Must be at the start of a line.
	if pos > 0 && !is_line_break(byte_at(s, pos - 1)) { return false }
	if pos + MERGE_CONFLICT_MARKER_LENGTH >= s.end + 1 { return false }
	ch := s.text[pos]
	for i in 0 ..< MERGE_CONFLICT_MARKER_LENGTH {
		if pos + i >= s.end || s.text[pos + i] != ch { return false }
	}
	return ch == '=' || byte_at(s, pos + MERGE_CONFLICT_MARKER_LENGTH) == ' '
}

@(private)
scan_conflict_marker_trivia :: proc(s: ^Scanner, start: int) -> int {
	error(s, diag.Merge_conflict_marker_encountered, start, MERGE_CONFLICT_MARKER_LENGTH)
	pos := start
	ch := s.text[pos]
	if ch == '<' || ch == '>' {
		for pos < s.end && !is_line_break(byte_at(s, pos)) { pos += 1 }
	} else {
		// '=======' or '|||||||': skip to the next '=======' or '>>>>>>>'.
		for pos < s.end {
			c := s.text[pos]
			if (c == '=' || c == '>') && c != ch && is_conflict_marker_trivia(s, pos) { break }
			pos += 1
		}
	}
	return pos
}

// ---------------------------------------------------------------------------
// Identifiers

// peek_unicode_escape decodes a `\uXXXX` or `\u{X...}` escape at s.pos
// without consuming it. Returns -1 if there is no valid escape.
@(private)
peek_unicode_escape :: proc(s: ^Scanner) -> rune {
	if byte_at(s, s.pos) != '\\' || byte_at(s, s.pos + 1) != 'u' { return -1 }
	saved := s.state
	saved_diags := len(s.diagnostics)
	cp := scan_identifier_escape(s)
	s.state = saved
	resize(&s.diagnostics, saved_diags)
	return cp
}

// Consumes `\uXXXX` or `\u{...}` at s.pos and returns the code point, or
// -1 (with s.pos advanced past what was examined) if malformed.
@(private)
scan_identifier_escape :: proc(s: ^Scanner) -> rune {
	s.pos += 2 // \u
	if byte_at(s, s.pos) == '{' {
		s.pos += 1
		value, ok := scan_hex_digits(s, 1, true)
		if !ok || byte_at(s, s.pos) != '}' { return -1 }
		s.pos += 1
		if value > 0x10FFFF { return -1 }
		s.token_flags += {.Extended_Unicode_Escape}
		return rune(value)
	}
	value, ok := scan_exact_hex_digits(s, 4)
	if !ok { return -1 }
	return rune(value)
}

@(private)
scan_identifier :: proc(s: ^Scanner) -> ast.Kind {
	start := s.pos
	strings.builder_reset(&s.builder)
	has_escape := false
	chunk_start := s.pos
	first := true

	for s.pos < s.end {
		ch, size := char_at(s, s.pos)
		ok := first ? is_identifier_start_v(ch, s.language_version) : is_identifier_part_v(ch, s.language_version)
		if ok {
			s.pos += size
		} else if ch == '\\' {
			esc_start := s.pos
			strings.write_string(&s.builder, s.text[chunk_start:s.pos])
			cp := scan_identifier_escape(s)
			valid := cp >= 0 && (first ? is_identifier_start_v(cp, s.language_version) : is_identifier_part_v(cp, s.language_version))
			if !valid {
				s.pos = esc_start
				if first {
					// Caller guaranteed a valid start; defensive.
					s.pos += 1
				}
				break
			}
			has_escape = true
			s.token_flags += {.Unicode_Escape}
			strings.write_rune(&s.builder, cp)
			chunk_start = s.pos
		} else {
			break
		}
		first = false
	}

	if has_escape {
		strings.write_string(&s.builder, s.text[chunk_start:s.pos])
		s.token_value = builder_take(s)
	} else {
		strings.builder_reset(&s.builder)
		s.token_value = s.text[start:s.pos]
	}
	return identifier_token(s)
}

@(private)
identifier_token :: proc(s: ^Scanner) -> ast.Kind {
	// Reserved words are between 2 and 11 characters long and start with a
	// lowercase letter.
	v := s.token_value
	if len(v) >= 2 && len(v) <= 12 && v[0] >= 'a' && v[0] <= 'z' {
		if kw, ok := ast.keyword_from_text(v); ok {
			s.token = kw
			return kw
		}
	}
	s.token = .Identifier
	return .Identifier
}

// ---------------------------------------------------------------------------
// Numbers

// Scans digits with numeric separators (TypeScript's scanNumberFragment).
// Returns the digits without separators (temp-allocated when needed).
@(private)
scan_number_fragment :: proc(s: ^Scanner) -> string {
	start := s.pos
	allow_separator := false
	is_previous_separator := false
	has_separator := false
	strings.builder_reset(&s.builder)
	for s.pos < s.end {
		ch := byte_at(s, s.pos)
		if ch == '_' {
			s.token_flags += {.Contains_Separator}
			if allow_separator {
				allow_separator = false
				is_previous_separator = true
				strings.write_string(&s.builder, s.text[start:s.pos])
				has_separator = true
			} else {
				s.token_flags += {.Contains_Invalid_Separator}
				if is_previous_separator {
					error(s, diag.Multiple_consecutive_numeric_separators_are_not_permitted, s.pos, 1)
				} else {
					error(s, diag.Numeric_separators_are_not_allowed_here, s.pos, 1)
				}
			}
			s.pos += 1
			start = s.pos
			continue
		}
		if is_digit(ch) {
			allow_separator = true
			is_previous_separator = false
			s.pos += 1
			continue
		}
		break
	}
	if byte_at(s, s.pos - 1) == '_' {
		s.token_flags += {.Contains_Invalid_Separator}
		error(s, diag.Numeric_separators_are_not_allowed_here, s.pos - 1, 1)
	}
	if !has_separator { return s.text[start:s.pos] }
	strings.write_string(&s.builder, s.text[start:s.pos])
	return strings.clone(strings.to_string(s.builder), context.temp_allocator)
}

// Scans decimal digits without separators; reports whether all are octal.
@(private)
scan_digits :: proc(s: ^Scanner) -> (digits: string, is_octal: bool) {
	start := s.pos
	is_octal = true
	for is_digit(byte_at(s, s.pos)) {
		if !is_octal_digit(byte_at(s, s.pos)) { is_octal = false }
		s.pos += 1
	}
	return s.text[start:s.pos], is_octal
}

@(private)
number_value :: proc(s: ^Scanner, v: f64) -> string {
	return jsnum.to_string(v, s.allocator)
}

// scan_number mirrors TypeScript's scanNumber, including its token values
// (`"" + +text`) and error recovery.
@(private)
scan_number :: proc(s: ^Scanner) -> ast.Kind {
	start := s.pos
	main_fragment: string
	if byte_at(s, s.pos) == '0' {
		s.pos += 1
		if byte_at(s, s.pos) == '_' {
			s.token_flags += {.Contains_Separator, .Contains_Invalid_Separator}
			error(s, diag.Numeric_separators_are_not_allowed_here, s.pos, 1)
			s.pos -= 1
			main_fragment = scan_number_fragment(s)
		} else {
			digits, is_octal := scan_digits(s)
			if !is_octal {
				// NonOctalDecimalIntegerLiteral, e.g. `089`
				s.token_flags += {.Contains_Leading_Zero}
				main_fragment = jsnum.to_string(jsnum.parse_decimal(digits), context.temp_allocator)
			} else if len(digits) == 0 {
				main_fragment = "0"
			} else {
				// LegacyOctalIntegerLiteral
				value := jsnum.parse_radix(digits, 8)
				s.token_value = number_value(s, value)
				s.token_flags += {.Octal}
				with_minus := s.token == .Minus_Token
				octal := jsnum.to_radix_string(value, 8, context.temp_allocator)
				literal := strings.concatenate({with_minus ? "-" : "", "0o", octal}, context.temp_allocator)
				err_start := with_minus ? start - 1 : start
				error(s, diag.Octal_literals_are_not_allowed_Use_the_syntax_0, err_start, s.pos - err_start, literal)
				return .Numeric_Literal
			}
		}
	} else {
		main_fragment = scan_number_fragment(s)
	}

	decimal_fragment: string
	has_decimal := false
	scientific_fragment: string
	if byte_at(s, s.pos) == '.' {
		s.pos += 1
		decimal_fragment = scan_number_fragment(s)
		has_decimal = true
	}
	end := s.pos
	if c := byte_at(s, s.pos); c == 'E' || c == 'e' {
		s.pos += 1
		s.token_flags += {.Scientific}
		if c2 := byte_at(s, s.pos); c2 == '+' || c2 == '-' { s.pos += 1 }
		pre_numeric_part := s.pos
		final_fragment := scan_number_fragment(s)
		if len(final_fragment) == 0 {
			error(s, diag.Digit_expected)
		} else {
			scientific_fragment = strings.concatenate({s.text[end:pre_numeric_part], final_fragment}, context.temp_allocator)
			end = s.pos
		}
	}

	result: string
	if .Contains_Separator in s.token_flags {
		result = main_fragment
		if len(decimal_fragment) > 0 {
			result = strings.concatenate({result, ".", decimal_fragment}, context.temp_allocator)
		}
		if len(scientific_fragment) > 0 {
			result = strings.concatenate({result, scientific_fragment}, context.temp_allocator)
		}
	} else {
		result = s.text[start:end]
	}

	if .Contains_Leading_Zero in s.token_flags {
		error(s, diag.Decimals_with_leading_zeros_are_not_allowed, start, end - start)
		s.token_value = number_value(s, js_to_number(result))
		return .Numeric_Literal
	}

	if has_decimal || .Scientific in s.token_flags {
		check_for_identifier_start_after_numeric_literal(s, start, !has_decimal && .Scientific in s.token_flags)
		s.token_value = number_value(s, js_to_number(result))
		return .Numeric_Literal
	}
	s.token_value = result
	kind := check_big_int_suffix(s)
	check_for_identifier_start_after_numeric_literal(s, start, false)
	return kind
}

// js_to_number is JavaScript's ToNumber for the decimal literal texts the
// scanner produces (digits, '.', exponent; possibly "1e" or "1.").
@(private)
js_to_number :: proc(text: string) -> f64 {
	t := text
	// ToNumber("1e") is NaN; scan_number only builds such text when the
	// exponent digits are missing, in which case `end` excluded them.
	if len(t) > 0 && (t[len(t) - 1] == 'e' || t[len(t) - 1] == 'E' || t[len(t) - 1] == '+' || t[len(t) - 1] == '-') {
		return math.nan_f64()
	}
	return jsnum.parse_decimal(t)
}

@(private)
check_big_int_suffix :: proc(s: ^Scanner) -> ast.Kind {
	if byte_at(s, s.pos) == 'n' {
		if .Binary_Specifier in s.token_flags || .Octal_Specifier in s.token_flags {
			base := .Binary_Specifier in s.token_flags ? 2 : 8
			dec := jsnum.radix_to_decimal(s.token_value[2:], base, context.temp_allocator)
			s.token_value = strings.concatenate({dec, "n"}, s.allocator)
		} else {
			s.token_value = strings.concatenate({s.token_value, "n"}, s.allocator)
		}
		s.pos += 1
		return .Big_Int_Literal
	}
	v: f64
	if .Binary_Specifier in s.token_flags {
		v = jsnum.parse_radix(s.token_value[2:], 2)
	} else if .Octal_Specifier in s.token_flags {
		v = jsnum.parse_radix(s.token_value[2:], 8)
	} else if .Hex_Specifier in s.token_flags {
		v = jsnum.parse_radix(s.token_value[2:], 16)
	} else {
		v = jsnum.parse_decimal(s.token_value)
	}
	s.token_value = number_value(s, v)
	return .Numeric_Literal
}

@(private)
scan_radix_number :: proc(s: ^Scanner, base: int, flag: Token_Flag, expected: diag.Message, prefix: string) -> ast.Kind {
	s.pos += 2
	strings.builder_reset(&s.builder)
	strings.write_string(&s.builder, prefix)
	separator_allowed := false
	is_previous_separator := false
	for {
		ch := byte_at(s, s.pos)
		if ch == '_' {
			s.token_flags += {.Contains_Separator}
			if separator_allowed {
				separator_allowed = false
				is_previous_separator = true
			} else if is_previous_separator {
				error(s, diag.Multiple_consecutive_numeric_separators_are_not_permitted, s.pos, 1)
			} else {
				error(s, diag.Numeric_separators_are_not_allowed_here, s.pos, 1)
			}
			s.pos += 1
			continue
		}
		separator_allowed = true
		v := hex_value(ch)
		if v < 0 || v >= base { break }
		c := u8(ch)
		if c >= 'A' && c <= 'F' { c += 'a' - 'A' } // TypeScript lowercases hex digits
		strings.write_byte(&s.builder, c)
		s.pos += 1
		is_previous_separator = false
	}
	if byte_at(s, s.pos - 1) == '_' {
		error(s, diag.Numeric_separators_are_not_allowed_here, s.pos - 1, 1)
	}
	if strings.builder_len(s.builder) == len(prefix) {
		error(s, expected)
		strings.write_byte(&s.builder, '0')
	}
	s.token_value = strings.clone(strings.to_string(s.builder), context.temp_allocator)
	strings.builder_reset(&s.builder)
	s.token_flags += {flag}
	s.token = check_big_int_suffix(s)
	return s.token
}

@(private)
check_for_identifier_start_after_numeric_literal :: proc(s: ^Scanner, numeric_start: int, is_scientific: bool) {
	ch, _ := char_at(s, s.pos)
	if ch < 0 || !is_identifier_start_v(ch, s.language_version) { return }
	identifier_start := s.pos
	saved_value := s.token_value
	saved_flags := s.token_flags
	saved_token := s.token
	scan_identifier(s)
	length := s.pos - identifier_start
	s.token_value = saved_value
	s.token_flags = saved_flags
	s.token = saved_token
	if length == 1 && s.text[identifier_start] == 'n' {
		if is_scientific {
			error(s, diag.A_bigint_literal_cannot_use_exponential_notation, numeric_start, identifier_start - numeric_start + 1)
		} else {
			error(s, diag.A_bigint_literal_must_be_an_integer, numeric_start, identifier_start - numeric_start + 1)
		}
		return
	}
	error(s, diag.An_identifier_or_keyword_cannot_immediately_follow_a_numeric_literal, identifier_start, length)
	s.pos = identifier_start
}

// ---------------------------------------------------------------------------
// Strings and escapes

@(private)
scan_string :: proc(s: ^Scanner, jsx_attribute_string := false) -> string {
	quote := s.text[s.pos]
	s.pos += 1
	strings.builder_reset(&s.builder)
	start := s.pos
	for {
		if s.pos >= s.end {
			strings.write_string(&s.builder, s.text[start:s.pos])
			s.token_flags += {.Unterminated}
			error(s, diag.Unterminated_string_literal)
			break
		}
		ch, size := char_at(s, s.pos)
		if ch == rune(quote) {
			strings.write_string(&s.builder, s.text[start:s.pos])
			s.pos += 1
			break
		}
		if ch == '\\' && !jsx_attribute_string {
			strings.write_string(&s.builder, s.text[start:s.pos])
			scan_escape_sequence(s, {.String, .Report_Errors})
			start = s.pos
			continue
		}
		if (ch == '\n' || ch == '\r') && !jsx_attribute_string {
			// U+2028/U+2029 are allowed in string literals since ES2019.
			strings.write_string(&s.builder, s.text[start:s.pos])
			s.token_flags += {.Unterminated}
			error(s, diag.Unterminated_string_literal)
			break
		}
		s.pos += size
	}
	return builder_take(s)
}

// Scans an escape sequence starting at the backslash and writes its cooked
// value to the builder. In templates (`is_template`), invalid escapes set
// Contains_Invalid_Escape instead of reporting when `should_emit_invalid_escape_error`
// is false (tagged templates allow them).
Escape_Flag :: enum {
	String,
	Report_Errors,
	Regular_Expression,
	Annex_B,
	Any_Unicode_Mode,
	Atom_Escape,
}
Escape_Flags :: bit_set[Escape_Flag]

@(private)
report_invalid_escape_errors :: #force_inline proc(flags: Escape_Flags) -> bool {
	return .Regular_Expression in flags || .Report_Errors in flags
}

// scan_escape_sequence mirrors TypeScript's scanEscapeSequence; the cooked
// value is appended to s.builder.
@(private)
scan_escape_sequence :: proc(s: ^Scanner, flags: Escape_Flags) {
	start := s.pos
	s.pos += 1 // backslash
	if s.pos >= s.end {
		error(s, diag.Unexpected_end_of_text)
		return
	}
	ch, size := char_at(s, s.pos)
	s.pos += size
	switch ch {
	case '0' ..= '7':
		if ch == '0' && (s.pos >= s.end || !is_digit(byte_at(s, s.pos))) {
			strings.write_byte(&s.builder, 0)
			return
		}
		// '\1', '\17', '\177' (and '\01', '\011')
		if ch <= '3' && s.pos < s.end && is_octal_digit(byte_at(s, s.pos)) { s.pos += 1 }
		// '\4', '\47' but not '\477'
		if s.pos < s.end && is_octal_digit(byte_at(s, s.pos)) { s.pos += 1 }
		s.token_flags += {.Contains_Invalid_Escape}
		if report_invalid_escape_errors(flags) {
			code, _ := strconv.parse_u64_of_base(s.text[start + 1:s.pos], 8)
			hex_buf: [8]u8
			hex := strconv.write_uint(hex_buf[:], code, 16)
			syntax := strings.concatenate({"\\x", len(hex) < 2 ? "0" : "", hex}, context.temp_allocator)
			if .Regular_Expression in flags && .Atom_Escape not_in flags && ch != '0' {
				error(s, diag.Octal_escape_sequences_and_backreferences_are_not_allowed_in_a_character_class_If_this_was_intended_as_an_escape_sequence_use_the_syntax_0_instead, start, s.pos - start, syntax)
			} else {
				error(s, diag.Octal_escape_sequences_are_not_allowed_Use_the_syntax_0, start, s.pos - start, syntax)
			}
			strings.write_rune(&s.builder, rune(code))
			return
		}
		strings.write_string(&s.builder, s.text[start:s.pos])
		return
	case '8', '9':
		s.token_flags += {.Contains_Invalid_Escape}
		if report_invalid_escape_errors(flags) {
			if .Regular_Expression in flags && .Atom_Escape not_in flags {
				error(s, diag.Decimal_escape_sequences_and_backreferences_are_not_allowed_in_a_character_class, start, s.pos - start)
			} else {
				error(s, diag.Escape_sequence_0_is_not_allowed, start, s.pos - start, s.text[start:s.pos])
			}
			strings.write_rune(&s.builder, ch)
			return
		}
		strings.write_string(&s.builder, s.text[start:s.pos])
		return
	case 'b': strings.write_byte(&s.builder, '\b')
	case 't': strings.write_byte(&s.builder, '\t')
	case 'n': strings.write_byte(&s.builder, '\n')
	case 'v': strings.write_byte(&s.builder, '\v')
	case 'f': strings.write_byte(&s.builder, '\f')
	case 'r': strings.write_byte(&s.builder, '\r')
	case '\'': strings.write_byte(&s.builder, '\'')
	case '"': strings.write_byte(&s.builder, '"')
	case 'u':
		if s.pos < s.end && byte_at(s, s.pos) == '{' {
			// '\u{DDDDDD}'
			s.pos -= 2
			scan_extended_unicode_escape(s, report_invalid_escape_errors(flags))
			if .String not_in flags && .Any_Unicode_Mode not_in flags {
				s.token_flags += {.Contains_Invalid_Escape}
				if report_invalid_escape_errors(flags) {
					error(s, diag.Unicode_escape_sequences_are_only_available_when_the_Unicode_u_flag_or_the_Unicode_Sets_v_flag_is_set, start, s.pos - start)
				}
			}
			return
		}
		// '\uDDDD'
		for ; s.pos < start + 6; s.pos += 1 {
			if !(s.pos < s.end && is_hex_digit(byte_at(s, s.pos))) {
				s.token_flags += {.Contains_Invalid_Escape}
				if report_invalid_escape_errors(flags) {
					error(s, diag.Hexadecimal_digit_expected)
				}
				strings.write_string(&s.builder, s.text[start:s.pos])
				return
			}
		}
		s.token_flags += {.Unicode_Escape}
		value, _ := strconv.parse_u64_of_base(s.text[start + 2:s.pos], 16)
		// A surrogate pair written as two \u escapes becomes one code point
		// (UTF-8 cannot hold the halves separately).
		if value >= 0xD800 && value <= 0xDBFF && !(.Regular_Expression in flags && .Any_Unicode_Mode not_in flags) && s.pos + 6 <= s.end && s.text[s.pos] == '\\' && s.text[s.pos + 1] == 'u' {
			all_hex := true
			for i in 2 ..< 6 {
				if !is_hex_digit(rune(s.text[s.pos + i])) { all_hex = false; break }
			}
			if all_hex {
				low, _ := strconv.parse_u64_of_base(s.text[s.pos + 2:s.pos + 6], 16)
				if low >= 0xDC00 && low <= 0xDFFF {
					// TypeScript keeps the two UTF-16 halves; UTF-8 needs them joined.
					s.pos += 6
					cp := 0x10000 + ((value - 0xD800) << 10) + (low - 0xDC00)
					strings.write_rune(&s.builder, rune(cp))
					return
				}
			}
		}
		write_code_point(s, rune(value))
		return
	case 'x':
		// '\xDD'
		for ; s.pos < start + 4; s.pos += 1 {
			if !(s.pos < s.end && is_hex_digit(byte_at(s, s.pos))) {
				s.token_flags += {.Contains_Invalid_Escape}
				if report_invalid_escape_errors(flags) {
					error(s, diag.Hexadecimal_digit_expected)
				}
				strings.write_string(&s.builder, s.text[start:s.pos])
				return
			}
		}
		s.token_flags += {.Hex_Escape}
		value, _ := strconv.parse_u64_of_base(s.text[start + 2:s.pos], 16)
		strings.write_rune(&s.builder, rune(value))
		return
	case '\r':
		// Line continuation.
		if s.pos < s.end && byte_at(s, s.pos) == '\n' { s.pos += 1 }
		return
	case '\n', 0x2028, 0x2029:
		return
	case:
		if .Any_Unicode_Mode in flags || (.Regular_Expression in flags && .Annex_B not_in flags && is_identifier_part_v(ch, s.language_version)) {
			error(s, diag.This_character_cannot_be_escaped_in_a_regular_expression, s.pos - size - 1, size + 1)
		}
		strings.write_rune(&s.builder, ch)
	}
}

// scan_extended_unicode_escape scans '\u{...}' at s.pos (TypeScript's
// scanExtendedUnicodeEscape), appending the cooked value to s.builder.
@(private)
scan_extended_unicode_escape :: proc(s: ^Scanner, should_emit_invalid_escape_error: bool) {
	start := s.pos
	s.pos += 3
	escaped_start := s.pos
	digits_start := s.pos
	for s.pos < s.end && is_hex_digit(byte_at(s, s.pos)) { s.pos += 1 }
	escaped_value: i64 = -1
	if s.pos > digits_start {
		v, ok := strconv.parse_i64_of_base(s.text[digits_start:s.pos], 16)
		escaped_value = ok ? v : 0x7FFFFFFFFFFFFFFF
	}
	is_invalid := false
	if escaped_value < 0 {
		if should_emit_invalid_escape_error { error(s, diag.Hexadecimal_digit_expected) }
		is_invalid = true
	} else if escaped_value > 0x10FFFF {
		if should_emit_invalid_escape_error {
			error(s, diag.An_extended_Unicode_escape_value_must_be_between_0x0_and_0x10FFFF_inclusive, escaped_start, s.pos - escaped_start)
		}
		is_invalid = true
	}
	if s.pos >= s.end {
		if should_emit_invalid_escape_error { error(s, diag.Unexpected_end_of_text) }
		is_invalid = true
	} else if byte_at(s, s.pos) == '}' {
		s.pos += 1
	} else {
		if should_emit_invalid_escape_error { error(s, diag.Unterminated_Unicode_escape_sequence) }
		is_invalid = true
	}
	if is_invalid {
		s.token_flags += {.Contains_Invalid_Escape}
		strings.write_string(&s.builder, s.text[start:s.pos])
		return
	}
	s.token_flags += {.Extended_Unicode_Escape}
	write_code_point(s, rune(escaped_value))
}

// Lone surrogates can't be represented in UTF-8; they are stored WTF-8
// encoded (3 bytes, ED A0..BF xx) so the emitter can escape them back.
@(private)
write_code_point :: proc(s: ^Scanner, cp: rune) {
	if cp >= 0xD800 && cp <= 0xDFFF {
		strings.write_byte(&s.builder, u8(0xE0 | (cp >> 12)))
		strings.write_byte(&s.builder, u8(0x80 | ((cp >> 6) & 0x3F)))
		strings.write_byte(&s.builder, u8(0x80 | (cp & 0x3F)))
	} else {
		strings.write_rune(&s.builder, cp)
	}
}

@(private)
scan_exact_hex_digits :: proc(s: ^Scanner, count: int) -> (value: int, ok: bool) {
	for i in 0 ..< count {
		v := hex_value(byte_at(s, s.pos))
		if v < 0 { return 0, false }
		value = value * 16 + v
		s.pos += 1
		_ = i
	}
	return value, true
}

@(private)
scan_hex_digits :: proc(s: ^Scanner, min_count: int, scan_as_many_as_possible: bool) -> (value: int, ok: bool) {
	count := 0
	for {
		v := hex_value(byte_at(s, s.pos))
		if v < 0 { break }
		if value <= 0x10FFFF { value = value * 16 + v }
		s.pos += 1
		count += 1
		if !scan_as_many_as_possible && count >= min_count { break }
	}
	return value, count >= min_count
}

// ---------------------------------------------------------------------------
// Templates

@(private)
scan_template_and_set_token :: proc(s: ^Scanner, should_emit_invalid_escape_error: bool) -> ast.Kind {
	started_with_backtick := s.text[s.pos] == '`'
	s.pos += 1
	start := s.pos
	strings.builder_reset(&s.builder)
	kind: ast.Kind

	for {
		if s.pos >= s.end {
			strings.write_string(&s.builder, s.text[start:s.pos])
			s.token_flags += {.Unterminated}
			error(s, diag.Unterminated_template_literal)
			kind = started_with_backtick ? .No_Substitution_Template_Literal : .Template_Tail
			break
		}
		ch := s.text[s.pos]
		if ch == '`' {
			strings.write_string(&s.builder, s.text[start:s.pos])
			s.pos += 1
			kind = started_with_backtick ? .No_Substitution_Template_Literal : .Template_Tail
			break
		}
		if ch == '$' && byte_at(s, s.pos + 1) == '{' {
			strings.write_string(&s.builder, s.text[start:s.pos])
			s.pos += 2
			kind = started_with_backtick ? .Template_Head : .Template_Middle
			break
		}
		if ch == '\\' {
			strings.write_string(&s.builder, s.text[start:s.pos])
			scan_escape_sequence(s, should_emit_invalid_escape_error ? {.String, .Report_Errors} : {.String})
			start = s.pos
			continue
		}
		// <CR><LF> and <CR> are normalised to <LF> in template values.
		if ch == '\r' {
			strings.write_string(&s.builder, s.text[start:s.pos])
			s.pos += 1
			if byte_at(s, s.pos) == '\n' { s.pos += 1 }
			strings.write_byte(&s.builder, '\n')
			start = s.pos
			continue
		}
		s.pos += 1
	}

	s.token_value = builder_take(s)
	s.token = kind
	return kind
}

// ---------------------------------------------------------------------------
// Re-scanning: the parser calls these when context changes how a token
// should be read.

// re_scan_greater_token combines `>` with following characters into
// `>=`, `>>`, `>>=`, `>>>` or `>>>=`.
re_scan_greater_token :: proc(s: ^Scanner) -> ast.Kind {
	if s.token != .Greater_Than_Token { return s.token }
	switch byte_at(s, s.pos) {
	case '>':
		if byte_at(s, s.pos + 1) == '>' {
			if byte_at(s, s.pos + 2) == '=' {
				return finish(s, 3, .Greater_Than_Greater_Than_Greater_Than_Equals_Token)
			}
			return finish(s, 2, .Greater_Than_Greater_Than_Greater_Than_Token)
		}
		if byte_at(s, s.pos + 1) == '=' {
			return finish(s, 2, .Greater_Than_Greater_Than_Equals_Token)
		}
		return finish(s, 1, .Greater_Than_Greater_Than_Token)
	case '=':
		return finish(s, 1, .Greater_Than_Equals_Token)
	}
	return s.token
}

// re_scan_slash_token re-reads a `/` or `/=` token as a regular expression
// literal when the parser expects an expression.
re_scan_slash_token :: proc(s: ^Scanner, report_errors := false) -> ast.Kind {
	if s.token != .Slash_Token && s.token != .Slash_Equals_Token { return s.token }
	// Quickly get to the end of regex such that we know the flags
	start_of_body := s.token_start + 1
	p := start_of_body
	in_escape := false
	// No nested character classes in this first pass (see TypeScript).
	in_character_class := false
	named_capture_groups := false
	for {
		// If we reach the end of a file, or hit a newline, then this is an
		// unterminated regex.
		ch, size := char_at(s, p)
		if ch < 0 || is_line_break(ch) {
			s.token_flags += {.Unterminated}
			break
		}
		if in_escape {
			in_escape = false
		} else if ch == '/' && !in_character_class {
			break
		} else if ch == '[' {
			in_character_class = true
		} else if ch == '\\' {
			in_escape = true
		} else if ch == ']' {
			in_character_class = false
		} else if !in_character_class && ch == '(' && p + 2 < s.end && s.text[p + 1] == '?' && s.text[p + 2] == '<' &&
		   (p + 3 >= s.end || (s.text[p + 3] != '=' && s.text[p + 3] != '!')) {
			named_capture_groups = true
		}
		p += size
	}
	end_of_body := p
	if .Unterminated in s.token_flags {
		// Search for the nearest unbalanced bracket for better recovery.
		p = start_of_body
		in_escape = false
		character_class_depth := 0
		in_decimal_quantifier := false
		group_depth := 0
		scan: for p < end_of_body {
			ch := s.text[p]
			if in_escape {
				in_escape = false
			} else if ch == '\\' {
				in_escape = true
			} else if ch == '[' {
				character_class_depth += 1
			} else if ch == ']' && character_class_depth > 0 {
				character_class_depth -= 1
			} else if character_class_depth == 0 {
				if ch == '{' {
					in_decimal_quantifier = true
				} else if ch == '}' && in_decimal_quantifier {
					in_decimal_quantifier = false
				} else if !in_decimal_quantifier {
					if ch == '(' {
						group_depth += 1
					} else if ch == ')' && group_depth > 0 {
						group_depth -= 1
					} else if ch == ')' || ch == ']' || ch == '}' {
						// unbalanced bracket outside a character class: end of regex
						break scan
					}
				}
			}
			p += 1
		}
		// Whitespaces and semicolons at the end are not likely to be part of the regex
		for p > 0 {
			last, size := utf8.decode_last_rune_in_string(s.text[:p])
			if !(is_white_space_like(last) || last == ';') { break }
			p -= size
		}
		error(s, diag.Unterminated_regular_expression_literal, s.token_start, p - s.token_start)
	} else {
		// Consume the slash character, then the flags.
		s.pos = p + 1
		flags := scan_regular_expression_flags(s, report_errors)
		p = s.pos
		if report_errors {
			save_end, save_pos, save_token_start := s.end, s.pos, s.token_start
			save_token, save_value, save_flags := s.token, s.token_value, s.token_flags
			s.pos = start_of_body
			s.end = end_of_body
			scan_regular_expression_worker(s, flags, true, named_capture_groups)
			s.end, s.pos, s.token_start = save_end, save_pos, save_token_start
			s.token, s.token_value, s.token_flags = save_token, save_value, save_flags
		}
	}
	s.pos = p
	s.token_value = s.text[s.token_start:s.pos]
	s.token = .Regular_Expression_Literal
	return s.token
}

// re_scan_template_token continues a template after the `}` that closes a
// substitution, producing Template_Middle or Template_Tail.
re_scan_template_token :: proc(s: ^Scanner, is_tagged_template: bool) -> ast.Kind {
	s.pos = s.token_start
	return scan_template_and_set_token(s, !is_tagged_template)
}

// re_scan_less_than_token turns `<<` back into `<` (for type arguments).
re_scan_less_than_token :: proc(s: ^Scanner) -> ast.Kind {
	if s.token == .Less_Than_Less_Than_Token {
		s.pos = s.token_start + 1
		s.token = .Less_Than_Token
	}
	return s.token
}

// re_scan_question_token splits `??` or `?.` back into `?`.
re_scan_question_token :: proc(s: ^Scanner) -> ast.Kind {
	assert(s.token == .Question_Question_Token || s.token == .Question_Dot_Token)
	s.pos = s.token_start + 1
	s.token = .Question_Token
	return s.token
}

// re_scan_asterisk_equals_token splits `*=` into `*` (for `a*=b` generator
// edge cases in the parser).
re_scan_asterisk_equals_token :: proc(s: ^Scanner) -> ast.Kind {
	assert(s.token == .Asterisk_Equals_Token)
	s.pos = s.token_start + 1
	s.token = .Equals_Token
	return s.token
}

// scan_range scans `length` bytes of the current text starting at `start`,
// then restores the scanner, like TypeScript's scanRange.
scan_range :: proc(s: ^Scanner, start, length: int, callback: proc(s: ^Scanner) -> $T) -> T {
	saved_end := s.end
	saved := s.state
	saved_diags := len(s.diagnostics)
	s.end = start + length
	reset_token_state(s, start)
	result := callback(s)
	s.end = saved_end
	s.state = saved
	resize(&s.diagnostics, saved_diags)
	return result
}

// ---------------------------------------------------------------------------
// JSX

// scan_jsx_token scans JSX children: text, `<`, `</` or `{`.
scan_jsx_token :: proc(s: ^Scanner, allow_multiline_jsx_text := true) -> ast.Kind {
	s.full_start = s.pos
	s.token_start = s.pos
	if s.pos >= s.end {
		s.token = .End_Of_File
		return s.token
	}
	c := s.text[s.pos]
	if c == '<' {
		if byte_at(s, s.pos + 1) == '/' {
			s.pos += 2
			s.token = .Less_Than_Slash_Token
			return s.token
		}
		s.pos += 1
		s.token = .Less_Than_Token
		return s.token
	}
	if c == '{' {
		s.pos += 1
		s.token = .Open_Brace_Token
		return s.token
	}
	// First non-whitespace character on this line; 0 means only whitespace
	// so far (leading whitespace wanted), -1 means whitespace then a newline.
	first_non_whitespace := 0
	for s.pos < s.end {
		ch, size := char_at(s, s.pos)
		if ch == '{' { break }
		if ch == '<' {
			if is_conflict_marker_trivia(s, s.pos) {
				s.pos = scan_conflict_marker_trivia(s, s.pos)
				s.token = .Conflict_Marker_Trivia
				return s.token
			}
			break
		}
		if ch == '>' {
			error(s, diag.Unexpected_token_Did_you_mean_or_gt, s.pos, 1)
		}
		if ch == '}' {
			error(s, diag.Unexpected_token_Did_you_mean_or_rbrace, s.pos, 1)
		}
		if is_line_break(ch) && first_non_whitespace == 0 {
			first_non_whitespace = -1
		} else if !allow_multiline_jsx_text && is_line_break(ch) && first_non_whitespace > 0 {
			// Stop JsxText on each line during formatting.
			break
		} else if !is_white_space_like(ch) {
			first_non_whitespace = s.pos
		}
		s.pos += size
	}
	s.token_value = s.text[s.full_start:s.pos]
	s.token = first_non_whitespace == -1 ? .Jsx_Text_All_White_Spaces : .Jsx_Text
	return s.token
}

re_scan_jsx_token :: proc(s: ^Scanner, allow_multiline_jsx_text := true) -> ast.Kind {
	s.pos = s.full_start
	s.token_start = s.full_start
	return scan_jsx_token(s, allow_multiline_jsx_text)
}

// scan_jsx_identifier extends an identifier or keyword token with `-` and
// identifier parts (JSX names allow dashes). It mutates the current token
// without moving to a new one.
scan_jsx_identifier :: proc(s: ^Scanner) -> ast.Kind {
	if !ast.is_identifier_or_keyword(s.token) { return s.token }
	b := strings.builder_make(context.temp_allocator)
	strings.write_string(&b, s.token_value)
	for s.pos < s.end {
		if s.text[s.pos] == '-' {
			strings.write_byte(&b, '-')
			s.pos += 1
			continue
		}
		old_pos := s.pos
		scan_identifier_parts(s, &b)
		if s.pos == old_pos { break }
	}
	s.token_value = intern(s, strings.to_string(b))
	return identifier_token(s)
}

// scan_identifier_parts appends identifier part characters (and unicode
// escapes that decode to them) at s.pos to `b`.
@(private)
scan_identifier_parts :: proc(s: ^Scanner, b: ^strings.Builder) {
	for s.pos < s.end {
		ch, size := char_at(s, s.pos)
		if is_identifier_part_v(ch, s.language_version) {
			strings.write_string(b, s.text[s.pos:s.pos + size])
			s.pos += size
			continue
		}
		if ch == '\\' && byte_at(s, s.pos + 1) == 'u' {
			esc_start := s.pos
			cp := scan_identifier_escape(s)
			if cp >= 0 && is_identifier_part_v(cp, s.language_version) {
				s.token_flags += {.Unicode_Escape}
				strings.write_rune(b, cp)
				continue
			}
			s.pos = esc_start
		}
		break
	}
}

scan_jsx_attribute_value :: proc(s: ^Scanner) -> ast.Kind {
	s.full_start = s.pos
	c := byte_at(s, s.pos)
	if c == '"' || c == '\'' {
		s.token_value = scan_string(s, true)
		s.token = .String_Literal
		return s.token
	}
	// If this scans anything other than `{`, it's a parse error.
	return scan(s)
}

re_scan_jsx_attribute_value :: proc(s: ^Scanner) -> ast.Kind {
	s.pos = s.full_start
	s.token_start = s.full_start
	return scan_jsx_attribute_value(s)
}

// append_if_comment_directive: TS appendIfCommentDirective. The comment text
// from line_start to s.pos, with leading whitespace trimmed, must match
// /^\/\/\/?\s*@(ts-expect-error|ts-ignore)/ (single line) or
// /^(?:\/|\*)*\s*@(ts-expect-error|ts-ignore)/ (multi-line).
@(private)
append_if_comment_directive :: proc(s: ^Scanner, line_start: int, multi_line: bool) {
	text := s.text[line_start:s.pos]
	i := skip_js_white_space(text, 0)
	if multi_line {
		for i < len(text) && (text[i] == '/' || text[i] == '*') { i += 1 }
	} else {
		if !(i + 1 < len(text) && text[i] == '/' && text[i + 1] == '/') { return }
		i += 2
		if i < len(text) && text[i] == '/' { i += 1 }
	}
	i = skip_js_white_space(text, i)
	if i >= len(text) || text[i] != '@' { return }
	rest := text[i + 1:]
	kind: ast.Comment_Directive_Kind
	if strings.has_prefix(rest, "ts-expect-error") {
		kind = .Expect_Error
	} else if strings.has_prefix(rest, "ts-ignore") {
		kind = .Ignore
	} else {
		return
	}
	if n := len(s.comment_directives); n > 0 && s.comment_directives[n - 1].pos == line_start { return }
	if s.comment_directives == nil { s.comment_directives = make([dynamic]ast.Comment_Directive, s.allocator) }
	append(&s.comment_directives, ast.Comment_Directive{line_start, s.pos, kind})
}

// skip_js_white_space skips characters matched by JavaScript's \s.
skip_js_white_space :: proc(text: string, pos: int) -> int {
	pos := pos
	for pos < len(text) {
		c, size := decode(text, pos)
		if !(is_white_space_like(c) || c == 0xfeff) { break }
		pos += size
	}
	return pos
}

// ---------------------------------------------------------------------------
// JSDoc

set_skip_jsdoc_leading_asterisks :: proc(s: ^Scanner, skip: bool) {
	s.skip_jsdoc_leading_asterisks += skip ? 1 : -1
}

// scan_jsdoc_comment_text_token: text up to a line break, a backtick, `{`
// or a `@` that can start a tag.
scan_jsdoc_comment_text_token :: proc(s: ^Scanner, in_backticks: bool) -> ast.Kind {
	s.full_start = s.pos
	s.token_start = s.pos
	s.token_flags = {}
	if s.pos >= s.end {
		s.token = .End_Of_File
		return s.token
	}
	for s.pos < s.end {
		ch, size := char_at(s, s.pos)
		if is_line_break(ch) || ch == '`' { break }
		if !in_backticks {
			if ch == '{' { break }
			if ch == '@' && s.pos - 1 >= 0 && is_white_space_single_line(rune(s.text[s.pos - 1])) {
				next, _ := char_at(s, s.pos + 1)
				if !(s.pos + 1 < s.end && is_white_space_like(next)) { break }
			}
		}
		s.pos += size
	}
	if s.pos == s.token_start { return scan_jsdoc_token(s) }
	s.token_value = s.text[s.token_start:s.pos]
	s.token = .JSDoc_Comment_Text_Token
	return s.token
}

scan_jsdoc_token :: proc(s: ^Scanner) -> ast.Kind {
	s.full_start = s.pos
	s.token_start = s.pos
	s.token_flags = {}
	if s.pos >= s.end {
		s.token = .End_Of_File
		return s.token
	}
	ch, size := char_at(s, s.pos)
	s.pos += size
	set :: proc(s: ^Scanner, k: ast.Kind) -> ast.Kind { s.token = k; return k }
	switch ch {
	case '\t', '\v', '\f', ' ':
		for s.pos < s.end && is_white_space_single_line(rune(s.text[s.pos])) { s.pos += 1 }
		return set(s, .Whitespace_Trivia)
	case '@': return set(s, .At_Token)
	case '\r', '\n':
		if ch == '\r' && byte_at(s, s.pos) == '\n' { s.pos += 1 }
		s.token_flags += {.Preceding_Line_Break}
		return set(s, .New_Line_Trivia)
	case '*': return set(s, .Asterisk_Token)
	case '{': return set(s, .Open_Brace_Token)
	case '}': return set(s, .Close_Brace_Token)
	case '[': return set(s, .Open_Bracket_Token)
	case ']': return set(s, .Close_Bracket_Token)
	case '(': return set(s, .Open_Paren_Token)
	case ')': return set(s, .Close_Paren_Token)
	case '<': return set(s, .Less_Than_Token)
	case '>': return set(s, .Greater_Than_Token)
	case '=': return set(s, .Equals_Token)
	case ',': return set(s, .Comma_Token)
	case '.': return set(s, .Dot_Token)
	case '`': return set(s, .Backtick_Token)
	case '#': return set(s, .Hash_Token)
	case '\\':
		s.pos -= 1
		cp := peek_unicode_escape(s)
		if cp >= 0 && is_identifier_start_v(cp, s.language_version) {
			b := strings.builder_make(context.temp_allocator)
			_ = scan_identifier_escape(s)
			strings.write_rune(&b, cp)
			s.token_flags += {.Unicode_Escape}
			scan_identifier_parts(s, &b)
			s.token_value = intern(s, strings.to_string(b))
			return identifier_token(s)
		}
		s.pos += 1
		return set(s, .Unknown)
	}
	if is_identifier_start_v(ch, s.language_version) {
		for s.pos < s.end {
			c, sz := char_at(s, s.pos)
			if !(is_identifier_part_v(c, s.language_version) || c == '-') { break }
			s.pos += sz
		}
		s.token_value = s.text[s.token_start:s.pos]
		if byte_at(s, s.pos) == '\\' {
			b := strings.builder_make(context.temp_allocator)
			strings.write_string(&b, s.token_value)
			scan_identifier_parts(s, &b)
			s.token_value = intern(s, strings.to_string(b))
		}
		return identifier_token(s)
	}
	return set(s, .Unknown)
}
