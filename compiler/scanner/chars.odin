package scanner

import "core:unicode"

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

// Approximates Unicode ID_Start using Odin's general category tables.
is_unicode_identifier_start :: proc(ch: rune) -> bool {
	return unicode.is_letter(ch) || is_letter_number(ch)
}

// Approximates Unicode ID_Continue.
is_unicode_identifier_part :: proc(ch: rune) -> bool {
	return is_unicode_identifier_start(ch) ||
		unicode.is_digit(ch) ||
		unicode.is_nonspacing_mark(ch) ||
		unicode.is_spacing_mark(ch) ||
		ch == 0x200C || ch == 0x200D || // ZWNJ, ZWJ
		is_connector_punctuation(ch)
}

@(private)
is_letter_number :: proc "contextless" (ch: rune) -> bool {
	// Nl: Roman numerals and a handful of historic scripts.
	switch ch {
	case 0x16EE ..= 0x16F0, 0x2160 ..= 0x2188, 0x3007, 0x3021 ..= 0x3029,
	     0x3038 ..= 0x303A, 0xA6E6 ..= 0xA6EF, 0x10140 ..= 0x10174, 0x10341,
	     0x1034A, 0x103D1 ..= 0x103D5, 0x12400 ..= 0x1246E:
		return true
	}
	return false
}

@(private)
is_connector_punctuation :: proc "contextless" (ch: rune) -> bool {
	// Pc, excluding '_' which is handled on the ASCII fast path.
	switch ch {
	case '_', 0x203F, 0x2040, 0x2054, 0xFE33, 0xFE34, 0xFE4D ..= 0xFE4F, 0xFF3F:
		return true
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
