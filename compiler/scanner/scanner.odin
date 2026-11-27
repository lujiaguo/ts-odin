// Package scanner is a port of TypeScript's scanner (src/compiler/scanner.ts).
//
// Positions are UTF-8 byte offsets into the source text, as in the
// official Go port (typescript-go), rather than UTF-16 code unit offsets.
package scanner

import "core:mem"
import "core:mem/virtual"
import "core:strconv"
import "core:strings"
import "core:unicode/utf8"

import "../ast"
import diag "../diagnostics"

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
}
Token_Flags :: bit_set[Token_Flag; u32]

NUMERIC_LITERAL_FLAGS :: Token_Flags{
	.Scientific, .Octal, .Contains_Leading_Zero, .Hex_Specifier,
	.Binary_Specifier, .Octal_Specifier, .Contains_Separator,
	.Contains_Invalid_Separator,
}

TEMPLATE_LITERAL_LIKE_FLAGS :: Token_Flags{.Contains_Invalid_Escape}

Error_Callback :: #type proc(user: rawptr, message: diag.Message, start, length: int)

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
error :: proc(s: ^Scanner, message: diag.Message, at := -1, length := 0) {
	start := at < 0 ? s.pos : at
	if s.on_error != nil {
		s.on_error(s.on_error_user, message, start, length)
	} else {
		append(&s.diagnostics, diag.Diagnostic{message = message, start = start, length = length})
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
	if pos >= s.end || pos < 0 { return -1 }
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
				if s.skip_trivia { continue }
				s.token = .Single_Line_Comment_Trivia
				return s.token
			}
			if next == '*' {
				is_jsdoc := byte_at(s, s.pos + 2) == '*' && byte_at(s, s.pos + 3) != '/'
				s.pos += 2
				comment_closed := false
				for s.pos < s.end {
					c, sz := char_at(s, s.pos)
					if c == '*' && byte_at(s, s.pos + 1) == '/' {
						s.pos += 2
						comment_closed = true
						break
					}
					if is_line_break(c) {
						s.token_flags += {.Preceding_Line_Break}
					}
					s.pos += sz
				}
				if is_jsdoc {
					s.token_flags += {.Preceding_JSDoc_Comment}
				}
				if !comment_closed {
					error(s, diag.Asterisk_Slash_Expected)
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
			if next == 'x' || next == 'X' {
				return scan_radix_number(s, 16, .Hex_Specifier, diag.Hexadecimal_Digit_Expected)
			}
			if next == 'b' || next == 'B' {
				return scan_radix_number(s, 2, .Binary_Specifier, diag.Binary_Digit_Expected)
			}
			if next == 'o' || next == 'O' {
				return scan_radix_number(s, 8, .Octal_Specifier, diag.Octal_Digit_Expected)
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
			if cp >= 0 && is_identifier_start(cp) {
				s.token = scan_identifier(s)
				return s.token
			}
			error(s, diag.Invalid_Character, s.pos, 1)
			s.pos += 1
			s.token = .Unknown
			return s.token

		case '#':
			if s.pos != 0 && byte_at(s, s.pos + 1) == '!' {
				error(s, diag.Hash_Bang_Only_At_Start_Of_File, s.pos, 2)
				s.pos += 1
				s.token = .Unknown
				return s.token
			}
			after, _ := char_at(s, s.pos + 1)
			if after == '\\' {
				s.pos += 1
				cp := peek_unicode_escape(s)
				if cp >= 0 && is_identifier_start(cp) {
					scan_identifier(s)
					s.token_value = intern(s, strings.concatenate({"#", s.token_value}, context.temp_allocator))
					s.token = .Private_Identifier
					return s.token
				}
				error(s, diag.Invalid_Character, s.pos, 1)
				s.token_value = "#"
				s.token = .Private_Identifier
				return s.token
			}
			if after >= 0 && is_identifier_start(after) {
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
				error(s, diag.Invalid_Character, s.pos - 1, 1)
			}
			s.token = .Private_Identifier
			return s.token

		case:
			if is_identifier_start(ch) {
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
			error(s, diag.Invalid_Character, s.pos, size)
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
	error(s, diag.Merge_Conflict_Marker_Encountered, start, MERGE_CONFLICT_MARKER_LENGTH)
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
		ok := first ? is_identifier_start(ch) : is_identifier_part(ch)
		if ok {
			s.pos += size
		} else if ch == '\\' {
			esc_start := s.pos
			strings.write_string(&s.builder, s.text[chunk_start:s.pos])
			cp := scan_identifier_escape(s)
			valid := cp >= 0 && (first ? is_identifier_start(cp) : is_identifier_part(cp))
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

// Scans digits with numeric separators. Writes the digits (without '_')
// to the builder.
@(private)
scan_number_fragment :: proc(s: ^Scanner) {
	allow_separator := false
	is_previous_separator := false
	for s.pos < s.end {
		ch := byte_at(s, s.pos)
		if ch == '_' {
			s.token_flags += {.Contains_Separator}
			if allow_separator {
				allow_separator = false
				is_previous_separator = true
			} else {
				s.token_flags += {.Contains_Invalid_Separator}
				if is_previous_separator {
					error(s, diag.Multiple_Consecutive_Numeric_Separators, s.pos, 1)
				} else {
					error(s, diag.Numeric_Separators_Not_Allowed_Here, s.pos, 1)
				}
			}
			s.pos += 1
			continue
		}
		if is_digit(ch) {
			allow_separator = true
			is_previous_separator = false
			strings.write_byte(&s.builder, u8(ch))
			s.pos += 1
			continue
		}
		break
	}
	if byte_at(s, s.pos - 1) == '_' {
		s.token_flags += {.Contains_Invalid_Separator}
		error(s, diag.Numeric_Separators_Not_Allowed_Here, s.pos - 1, 1)
	}
}

@(private)
scan_number :: proc(s: ^Scanner) -> ast.Kind {
	start := s.pos
	strings.builder_reset(&s.builder)

	if byte_at(s, s.pos) == '0' && is_digit(byte_at(s, s.pos + 1)) {
		// Legacy octal (`017`) or decimal with a leading zero (`089`).
		s.pos += 1
		all_octal := true
		p := s.pos
		for is_digit(byte_at(s, p)) {
			if !is_octal_digit(byte_at(s, p)) { all_octal = false }
			p += 1
		}
		if all_octal && byte_at(s, p) != '_' {
			s.token_flags += {.Octal}
			s.pos = p
			text := s.text[start + 1:s.pos]
			value, _ := strconv.parse_u64_of_base(text, 8)
			s.token_value = u64_to_string(s, value)
			check_for_identifier_start_after_numeric_literal(s, start, false)
			return .Numeric_Literal
		}
		s.token_flags += {.Contains_Leading_Zero}
		s.pos = start
	}

	scan_number_fragment(s)
	is_scientific := false
	has_fraction := false

	if byte_at(s, s.pos) == '.' {
		s.pos += 1
		has_fraction = true
		strings.write_byte(&s.builder, '.')
		scan_number_fragment(s)
	}

	end := s.pos
	if c := byte_at(s, s.pos); c == 'E' || c == 'e' {
		s.pos += 1
		strings.write_byte(&s.builder, 'e')
		s.token_flags += {.Scientific}
		is_scientific = true
		if c2 := byte_at(s, s.pos); c2 == '+' || c2 == '-' {
			strings.write_byte(&s.builder, u8(c2))
			s.pos += 1
		}
		pre := s.pos
		scan_number_fragment(s)
		if s.pos == pre {
			error(s, diag.Digit_Expected)
		}
		end = s.pos
	}
	_ = end

	if .Contains_Leading_Zero in s.token_flags && (has_fraction || is_scientific) {
		// e.g. `08.5`; tsc reports this but still produces a literal.
		error(s, diag.Decimals_With_Leading_Zeros_Not_Allowed, start, s.pos - start)
	}

	digits := strings.to_string(s.builder)
	if !has_fraction && !is_scientific && byte_at(s, s.pos) == 'n' {
		s.pos += 1
		s.token_value = intern(s, strings.concatenate({strip_leading_zeros(digits), "n"}, context.temp_allocator))
		strings.builder_reset(&s.builder)
		check_for_identifier_start_after_numeric_literal(s, start, false)
		return .Big_Int_Literal
	}

	s.token_value = normalize_decimal(s, digits)
	strings.builder_reset(&s.builder)
	check_for_identifier_start_after_numeric_literal(s, start, is_scientific)
	return .Numeric_Literal
}

@(private)
scan_radix_number :: proc(s: ^Scanner, base: int, flag: Token_Flag, expected: diag.Message) -> ast.Kind {
	start := s.pos
	s.pos += 2
	strings.builder_reset(&s.builder)
	allow_separator := false
	is_previous_separator := false
	for s.pos < s.end {
		ch := byte_at(s, s.pos)
		if ch == '_' {
			s.token_flags += {.Contains_Separator}
			if allow_separator {
				allow_separator = false
				is_previous_separator = true
			} else {
				s.token_flags += {.Contains_Invalid_Separator}
				if is_previous_separator {
					error(s, diag.Multiple_Consecutive_Numeric_Separators, s.pos, 1)
				} else {
					error(s, diag.Numeric_Separators_Not_Allowed_Here, s.pos, 1)
				}
			}
			s.pos += 1
			continue
		}
		v := hex_value(ch)
		if v < 0 || v >= base { break }
		allow_separator = true
		is_previous_separator = false
		strings.write_byte(&s.builder, u8(ch))
		s.pos += 1
	}
	if byte_at(s, s.pos - 1) == '_' {
		error(s, diag.Numeric_Separators_Not_Allowed_Here, s.pos - 1, 1)
	}
	s.token_flags += {flag}
	digits := strings.to_string(s.builder)
	if len(digits) == 0 {
		error(s, expected)
		s.token_value = "0"
	} else {
		value, ok := strconv.parse_u64_of_base(digits, base)
		if ok {
			s.token_value = u64_to_string(s, value)
		} else {
			// Out of u64 range. TODO: JS double / arbitrary-precision bigint conversion.
			s.token_value = intern(s, s.text[start:s.pos])
		}
	}
	strings.builder_reset(&s.builder)

	if byte_at(s, s.pos) == 'n' {
		s.pos += 1
		s.token_value = intern(s, strings.concatenate({s.token_value, "n"}, context.temp_allocator))
		s.token = .Big_Int_Literal
	} else {
		s.token = .Numeric_Literal
	}
	check_for_identifier_start_after_numeric_literal(s, start, false)
	return s.token
}

@(private)
check_for_identifier_start_after_numeric_literal :: proc(s: ^Scanner, numeric_start: int, is_scientific: bool) {
	ch, _ := char_at(s, s.pos)
	if ch < 0 || !is_identifier_start(ch) { return }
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
			error(s, diag.Identifier_Or_Keyword_Cannot_Follow_Numeric_Literal, numeric_start, identifier_start - numeric_start + 1)
		} else {
			error(s, diag.Identifier_Or_Keyword_Cannot_Follow_Numeric_Literal, identifier_start, length)
		}
		return
	}
	error(s, diag.Identifier_Or_Keyword_Cannot_Follow_Numeric_Literal, identifier_start, length)
	s.pos = identifier_start
}

@(private)
strip_leading_zeros :: proc(digits: string) -> string {
	i := 0
	for i < len(digits) - 1 && digits[i] == '0' { i += 1 }
	return digits[i:]
}

@(private)
u64_to_string :: proc(s: ^Scanner, value: u64) -> string {
	buf: [32]u8
	return intern(s, strconv.write_uint(buf[:], value, 10))
}

// normalize_decimal produces the token value for a decimal literal. For
// plain integers that fit in 2^53 it matches JavaScript's Number#toString;
// fractions and exponents are kept as written (minus separators).
// TODO: full ECMAScript Number::toString for all doubles.
@(private)
normalize_decimal :: proc(s: ^Scanner, digits: string) -> string {
	is_integer := true
	for c in transmute([]u8)digits {
		if c < '0' || c > '9' { is_integer = false; break }
	}
	if is_integer && len(digits) <= 15 {
		value, _ := strconv.parse_u64_of_base(digits, 10)
		return u64_to_string(s, value)
	}
	return intern(s, digits)
}

// ---------------------------------------------------------------------------
// Strings and escapes

@(private)
scan_string :: proc(s: ^Scanner) -> string {
	quote := s.text[s.pos]
	s.pos += 1
	strings.builder_reset(&s.builder)
	start := s.pos
	for {
		if s.pos >= s.end {
			strings.write_string(&s.builder, s.text[start:s.pos])
			s.token_flags += {.Unterminated}
			error(s, diag.Unterminated_String_Literal)
			break
		}
		ch, size := char_at(s, s.pos)
		if ch == rune(quote) {
			strings.write_string(&s.builder, s.text[start:s.pos])
			s.pos += 1
			break
		}
		if ch == '\\' {
			strings.write_string(&s.builder, s.text[start:s.pos])
			scan_escape_sequence(s, false, true)
			start = s.pos
			continue
		}
		if (ch == '\n' || ch == '\r') {
			// U+2028/U+2029 are allowed in string literals since ES2019.
			strings.write_string(&s.builder, s.text[start:s.pos])
			s.token_flags += {.Unterminated}
			error(s, diag.Unterminated_String_Literal)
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
@(private)
scan_escape_sequence :: proc(s: ^Scanner, is_template: bool, should_emit_invalid_escape_error: bool) {
	start := s.pos
	s.pos += 1 // backslash
	if s.pos >= s.end {
		error(s, diag.Unexpected_End_Of_Text)
		return
	}
	ch, size := char_at(s, s.pos)
	s.pos += size
	switch ch {
	case '0':
		// `\0` not followed by a digit is the NUL character.
		if !is_digit(byte_at(s, s.pos)) {
			strings.write_byte(&s.builder, 0)
			return
		}
		fallthrough
	case '1' ..= '7':
		// Legacy octal escape: up to three digits, value <= 0o377.
		if ch <= '3' && is_octal_digit(byte_at(s, s.pos)) { s.pos += 1 }
		if is_octal_digit(byte_at(s, s.pos)) && s.pos - start < 4 { s.pos += 1 }
		s.token_flags += {.Contains_Invalid_Escape}
		if is_template {
			if should_emit_invalid_escape_error {
				error(s, diag.Octal_Digit_Expected, start, s.pos - start)
			}
			strings.write_string(&s.builder, s.text[start:s.pos])
			return
		}
		value, _ := strconv.parse_u64_of_base(s.text[start + 1:s.pos], 8)
		strings.write_rune(&s.builder, rune(value))
		return
	case '8', '9':
		s.token_flags += {.Contains_Invalid_Escape}
		if is_template {
			strings.write_string(&s.builder, s.text[start:s.pos])
			return
		}
		strings.write_rune(&s.builder, ch)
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
		if byte_at(s, s.pos) == '{' {
			s.pos += 1
			esc_start := s.pos
			value, ok := scan_hex_digits(s, 1, true)
			if !ok {
				s.token_flags += {.Contains_Invalid_Escape}
				if should_emit_invalid_escape_error {
					error(s, diag.Hexadecimal_Digit_Expected)
				}
				if is_template { strings.write_string(&s.builder, s.text[start:s.pos]) }
				return
			}
			if value > 0x10FFFF {
				s.token_flags += {.Contains_Invalid_Escape}
				if should_emit_invalid_escape_error {
					error(s, diag.Extended_Unicode_Escape_Out_Of_Range, esc_start, s.pos - esc_start)
				}
				if byte_at(s, s.pos) == '}' { s.pos += 1 }
				if is_template { strings.write_string(&s.builder, s.text[start:s.pos]) }
				return
			}
			if byte_at(s, s.pos) != '}' {
				s.token_flags += {.Contains_Invalid_Escape}
				if should_emit_invalid_escape_error {
					error(s, diag.Unterminated_Unicode_Escape_Sequence)
				}
				if is_template { strings.write_string(&s.builder, s.text[start:s.pos]) }
				return
			}
			s.pos += 1
			s.token_flags += {.Extended_Unicode_Escape}
			write_code_point(s, rune(value))
			return
		}
		value, ok := scan_exact_hex_digits(s, 4)
		if !ok {
			s.token_flags += {.Contains_Invalid_Escape}
			if should_emit_invalid_escape_error {
				error(s, diag.Hexadecimal_Digit_Expected)
			}
			if is_template { strings.write_string(&s.builder, s.text[start:s.pos]) }
			return
		}
		s.token_flags += {.Unicode_Escape}
		// Combine a surrogate pair written as two \u escapes.
		if value >= 0xD800 && value <= 0xDBFF && byte_at(s, s.pos) == '\\' && byte_at(s, s.pos + 1) == 'u' {
			saved := s.pos
			s.pos += 2
			low, ok2 := scan_exact_hex_digits(s, 4)
			if ok2 && low >= 0xDC00 && low <= 0xDFFF {
				cp := 0x10000 + ((value - 0xD800) << 10) + (low - 0xDC00)
				strings.write_rune(&s.builder, rune(cp))
				return
			}
			s.pos = saved
		}
		write_code_point(s, rune(value))
		return
	case 'x':
		value, ok := scan_exact_hex_digits(s, 2)
		if !ok {
			s.token_flags += {.Contains_Invalid_Escape}
			if should_emit_invalid_escape_error {
				error(s, diag.Hexadecimal_Digit_Expected)
			}
			if is_template { strings.write_string(&s.builder, s.text[start:s.pos]) }
			return
		}
		s.token_flags += {.Hex_Escape}
		strings.write_rune(&s.builder, rune(value))
		return
	case '\r':
		// Line continuation.
		if byte_at(s, s.pos) == '\n' { s.pos += 1 }
		return
	case '\n', 0x2028, 0x2029:
		return
	case:
		strings.write_rune(&s.builder, ch)
	}
}

// Lone surrogates can't be represented in UTF-8; emit U+FFFD like Go does.
@(private)
write_code_point :: proc(s: ^Scanner, cp: rune) {
	if cp >= 0xD800 && cp <= 0xDFFF {
		strings.write_rune(&s.builder, utf8.RUNE_ERROR)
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
			error(s, diag.Unterminated_Template_Literal)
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
			scan_escape_sequence(s, true, should_emit_invalid_escape_error)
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
re_scan_slash_token :: proc(s: ^Scanner) -> ast.Kind {
	if s.token != .Slash_Token && s.token != .Slash_Equals_Token { return s.token }
	p := s.token_start + 1
	in_escape := false
	in_character_class := false
	for {
		if p >= s.end {
			s.token_flags += {.Unterminated}
			error(s, diag.Unterminated_Regular_Expression_Literal, s.token_start, p - s.token_start)
			break
		}
		ch, size := char_at(s, p)
		if is_line_break(ch) {
			s.token_flags += {.Unterminated}
			error(s, diag.Unterminated_Regular_Expression_Literal, s.token_start, p - s.token_start)
			break
		}
		if in_escape {
			in_escape = false
		} else if ch == '/' && !in_character_class {
			p += 1
			break
		} else if ch == '[' {
			in_character_class = true
		} else if ch == '\\' {
			in_escape = true
		} else if ch == ']' {
			in_character_class = false
		}
		p += size
	}
	if .Unterminated not_in s.token_flags {
		// Flags.
		for p < s.end {
			ch, size := char_at(s, p)
			if !is_identifier_part(ch) { break }
			p += size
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
