package scanner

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
