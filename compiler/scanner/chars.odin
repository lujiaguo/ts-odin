package scanner

import "core:unicode/utf8"

is_line_break :: proc "contextless" (ch: rune) -> bool {
	// ES2015 11.3 Line Terminators
	return ch == '\n' || ch == '\r' || ch == 0x2028 || ch == 0x2029
}

// Whitespace that does not terminate a line (ES2015 11.2 plus a few
// characters TypeScript also treats as whitespace).
is_white_space_single_line :: proc "contextless" (ch: rune) -> bool {
	switch ch {
	case ' ', '\t', '\v', '\f',
	     0x0085, // next line
	     0x00A0, // no-break space
	     0x1680, // ogham space mark
	     0x2000 ..= 0x200B, // en quad .. zero width space
	     0x202F, // narrow no-break space
	     0x205F, // medium mathematical space
	     0x3000, // ideographic space
	     0xFEFF: // byte order mark
		return true
	}
	return false
}

is_white_space_like :: proc "contextless" (ch: rune) -> bool {
	return is_white_space_single_line(ch) || is_line_break(ch)
}

is_digit :: proc "contextless" (ch: rune) -> bool {
	return ch >= '0' && ch <= '9'
}

is_octal_digit :: proc "contextless" (ch: rune) -> bool {
	return ch >= '0' && ch <= '7'
}

is_hex_digit :: proc "contextless" (ch: rune) -> bool {
	return is_digit(ch) || (ch >= 'a' && ch <= 'f') || (ch >= 'A' && ch <= 'F')
}

is_ascii_letter :: proc "contextless" (ch: rune) -> bool {
	return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z')
}

is_word_character :: proc "contextless" (ch: rune) -> bool {
	return is_ascii_letter(ch) || is_digit(ch) || ch == '_'
}

hex_value :: proc "contextless" (ch: rune) -> int {
	switch ch {
	case '0' ..= '9': return int(ch - '0')
	case 'a' ..= 'f': return int(ch - 'a' + 10)
	case 'A' ..= 'F': return int(ch - 'A' + 10)
	}
	return -1
}

// Unicode ID_Start / ID_Continue, using the same tables as TypeScript.
is_unicode_identifier_start :: proc "contextless" (ch: rune) -> bool {
	return lookup_in_unicode_map(ch, UNICODE_ID_START[:])
}

is_unicode_identifier_part :: proc "contextless" (ch: rune) -> bool {
	return lookup_in_unicode_map(ch, UNICODE_ID_PART[:])
}

@(private)
lookup_in_unicode_map :: proc "contextless" (code: rune, m: []rune) -> bool {
	// Bail out quickly if it couldn't possibly be in the map.
	if code < m[0] { return false }
	// Perform binary search in one of the Unicode range maps
	lo := 0
	hi := len(m)
	for lo + 1 < hi {
		mid := lo + (hi - lo) / 2
		// mid has to be even to catch a range's beginning
		mid -= mid % 2
		if m[mid] <= code && code <= m[mid + 1] { return true }
		if code < m[mid] {
			hi = mid
		} else {
			lo = mid + 2
		}
	}
	return false
}

is_identifier_start :: proc(ch: rune) -> bool {
	return is_ascii_letter(ch) || ch == '$' || ch == '_' ||
		(ch > 0x7F && is_unicode_identifier_start(ch))
}

is_identifier_part :: proc(ch: rune) -> bool {
	return is_word_character(ch) || ch == '$' ||
		(ch > 0x7F && is_unicode_identifier_part(ch))
}

// is_identifier_text reports whether `name` is a valid identifier (keywords
// included, since they are lexically identifiers).
is_identifier_text :: proc(name: string) -> bool {
	if len(name) == 0 { return false }
	first := true
	for ch in name {
		if first {
			if !is_identifier_start(ch) { return false }
			first = false
		} else if !is_identifier_part(ch) {
			return false
		}
	}
	return true
}

// skip_trivia returns the position of the first non-trivia character at or
// after `pos` (TypeScript's skipTrivia, without JSDoc handling).
skip_trivia :: proc(text: string, pos: int, stop_after_line_break := false, stop_at_comments := false) -> int {
	if pos < 0 { return pos } // synthesized position
	pos := pos
	can_consume_star := false
	for pos < len(text) {
		c := text[pos]
		switch c {
		case '\r':
			if pos + 1 < len(text) && text[pos + 1] == '\n' { pos += 1 }
			fallthrough
		case '\n':
			pos += 1
			if stop_after_line_break { return pos }
			can_consume_star = false
			continue
		case '\t', '\v', '\f', ' ':
			pos += 1
			continue
		case '/':
			if stop_at_comments { return pos }
			if pos + 1 < len(text) && text[pos + 1] == '/' {
				pos += 2
				for pos < len(text) {
					ch, size := decode(text, pos)
					if is_line_break(ch) { break }
					pos += size
				}
				can_consume_star = false
				continue
			}
			if pos + 1 < len(text) && text[pos + 1] == '*' {
				pos += 2
				for pos < len(text) {
					if text[pos] == '*' && pos + 1 < len(text) && text[pos + 1] == '/' {
						pos += 2
						break
					}
					pos += 1
				}
				can_consume_star = false
				continue
			}
		case '<', '|', '=', '>':
			if is_conflict_marker_at(text, pos) {
				pos = skip_conflict_marker_at(text, pos)
				can_consume_star = false
				continue
			}
		case '#':
			if pos == 0 && pos + 1 < len(text) && text[pos + 1] == '!' {
				for pos < len(text) {
					ch, size := decode(text, pos)
					if is_line_break(ch) { break }
					pos += size
				}
				can_consume_star = false
				continue
			}
		case '*':
			if can_consume_star {
				pos += 1
				can_consume_star = false
				continue
			}
		case:
			if c > 0x7F {
				ch, size := decode(text, pos)
				if is_white_space_like(ch) {
					pos += size
					continue
				}
			}
		}
		return pos
	}
	return pos
}

decode :: proc(text: string, pos: int) -> (rune, int) {
	if text[pos] < 0x80 { return rune(text[pos]), 1 }
	return utf8.decode_rune_in_string(text[pos:])
}

@(private)
is_conflict_marker_at :: proc(text: string, pos: int) -> bool {
	MERGE_CONFLICT_MARKER_LENGTH :: 7
	if pos > 0 && !is_line_break(rune(text[pos - 1])) { return false }
	if pos + MERGE_CONFLICT_MARKER_LENGTH >= len(text) { return false }
	ch := text[pos]
	for i in 0 ..< MERGE_CONFLICT_MARKER_LENGTH {
		if text[pos + i] != ch { return false }
	}
	return ch == '=' || text[pos + MERGE_CONFLICT_MARKER_LENGTH] == ' '
}

@(private)
skip_conflict_marker_at :: proc(text: string, pos: int) -> int {
	pos := pos
	ch := text[pos]
	if ch == '<' || ch == '>' {
		for pos < len(text) && !is_line_break(rune(text[pos])) { pos += 1 }
	} else {
		// '|||||||' or '=======': skip to the next '=======' or '>>>>>>>'
		for pos < len(text) {
			c := text[pos]
			if (c == '=' || c == '>') && c != ch && is_conflict_marker_at(text, pos) { break }
			pos += 1
		}
	}
	return pos
}

// is_identifier_start_v / is_identifier_part_v: TS isIdentifierStart/Part
// with a language version (a core.Script_Target ordinal); below ES2015 the
// ES5 tables apply.
is_identifier_start_v :: proc(ch: rune, language_version: int) -> bool {
	if language_version >= 2 { return is_identifier_start(ch) }
	return is_ascii_letter(ch) || ch == '$' || ch == '_' ||
		(ch > 0x7F && lookup_in_unicode_map(ch, UNICODE_ES5_IDENTIFIER_START[:]))
}

is_identifier_part_v :: proc(ch: rune, language_version: int) -> bool {
	if language_version >= 2 { return is_identifier_part(ch) }
	return is_word_character(ch) || ch == '$' ||
		(ch > 0x7F && lookup_in_unicode_map(ch, UNICODE_ES5_IDENTIFIER_PART[:]))
}
