package config

import "core:strconv"
import "core:strings"
import "core:unicode/utf8"

// A small JSONC reader for tsconfig.json: comments and trailing commas are
// allowed (as in TypeScript's parseJsonText), and every value keeps its
// byte range so diagnostics can point into the file.

Json_Kind :: enum u8 { Null, Bool, Number, String, Array, Object }

Json_Member :: struct {
	key:            string,
	key_pos, key_end: int,
	value:          ^Json_Value,
}

Json_Value :: struct {
	kind:     Json_Kind,
	pos, end: int,
	b:        bool,
	n:        f64,
	s:        string,
	items:    [dynamic]^Json_Value,
	members:  [dynamic]Json_Member,
}

Json_Error :: struct {
	pos, length: int,
	message:     string, // "'{0}' expected." style text, already formatted
	code:        int,
}

@(private = "file")
Json_Parser :: struct {
	text:   string,
	pos:    int,
	errors: ^[dynamic]Json_Error,
}

parse_json :: proc(text: string, errors: ^[dynamic]Json_Error) -> ^Json_Value {
	p := Json_Parser{text = text, errors = errors}
	// skip a UTF-8 byte order mark
	if strings.has_prefix(text, "\xef\xbb\xbf") { p.pos = 3 }
	skip_trivia(&p)
	if p.pos >= len(text) {
		v := new(Json_Value)
		v.kind = .Object
		return v
	}
	v := parse_value(&p)
	skip_trivia(&p)
	if p.pos < len(text) {
		json_error(&p, p.pos, 1, 1012, "Unexpected token.")
	}
	return v
}

json_get :: proc(v: ^Json_Value, key: string) -> (^Json_Member, bool) {
	if v == nil || v.kind != .Object { return nil, false }
	// the last occurrence wins, as with JSON.parse
	for i := len(v.members) - 1; i >= 0; i -= 1 {
		if v.members[i].key == key { return &v.members[i], true }
	}
	return nil, false
}

@(private = "file")
json_error :: proc(p: ^Json_Parser, pos, length, code: int, message: string) {
	if len(p.errors) > 0 && p.errors[len(p.errors) - 1].pos == pos { return }
	append(p.errors, Json_Error{pos = pos, length = length, code = code, message = message})
}

@(private = "file")
skip_trivia :: proc(p: ^Json_Parser) {
	for p.pos < len(p.text) {
		c := p.text[p.pos]
		switch c {
		case ' ', '\t', '\r', '\n', '\v', '\f':
			p.pos += 1
		case '/':
			if p.pos + 1 < len(p.text) && p.text[p.pos + 1] == '/' {
				for p.pos < len(p.text) && p.text[p.pos] != '\n' { p.pos += 1 }
			} else if p.pos + 1 < len(p.text) && p.text[p.pos + 1] == '*' {
				end := strings.index(p.text[p.pos + 2:], "*/")
				if end < 0 {
					json_error(p, len(p.text), 0, 1010, "'*/' expected.")
					p.pos = len(p.text)
				} else {
					p.pos += 2 + end + 2
				}
			} else {
				return
			}
		case:
			if c >= 0x80 {
				r, size := utf8.decode_rune_in_string(p.text[p.pos:])
				if r == 0xa0 || r == 0xfeff || r == 0x2028 || r == 0x2029 || (r >= 0x2000 && r <= 0x200b) || r == 0x3000 {
					p.pos += size
					continue
				}
			}
			return
		}
	}
}

@(private = "file")
parse_value :: proc(p: ^Json_Parser) -> ^Json_Value {
	v := new(Json_Value)
	v.pos = p.pos
	if p.pos >= len(p.text) {
		json_error(p, p.pos, 0, 1109, "Expression expected.")
		v.end = p.pos
		return v
	}
	c := p.text[p.pos]
	switch {
	case c == '{':
		v.kind = .Object
		p.pos += 1
		for {
			skip_trivia(p)
			if p.pos >= len(p.text) { json_error(p, p.pos, 0, 1005, "'}' expected."); break }
			if p.text[p.pos] == '}' { p.pos += 1; break }
			key_pos := p.pos
			key: string
			if p.text[p.pos] == '"' || p.text[p.pos] == '\'' {
				key = parse_string(p)
			} else {
				// TypeScript accepts identifier keys with an error
				start := p.pos
				for p.pos < len(p.text) && is_word_char(p.text[p.pos]) { p.pos += 1 }
				if p.pos == start {
					json_error(p, p.pos, 1, 1136, "Property assignment expected.")
					p.pos += 1
					continue
				}
				key = p.text[start:p.pos]
				json_error(p, start, p.pos - start, 1327, "String literal with double quotes expected.")
			}
			key_end := p.pos
			skip_trivia(p)
			if p.pos < len(p.text) && p.text[p.pos] == ':' {
				p.pos += 1
			} else {
				json_error(p, p.pos, 1, 1005, "':' expected.")
			}
			skip_trivia(p)
			value := parse_value(p)
			append(&v.members, Json_Member{key = key, key_pos = key_pos, key_end = key_end, value = value})
			skip_trivia(p)
			if p.pos < len(p.text) && p.text[p.pos] == ',' {
				p.pos += 1
			} else if p.pos < len(p.text) && p.text[p.pos] != '}' {
				json_error(p, p.pos, 1, 1005, "',' expected.")
			}
		}
	case c == '[':
		v.kind = .Array
		p.pos += 1
		for {
			skip_trivia(p)
			if p.pos >= len(p.text) { json_error(p, p.pos, 0, 1005, "']' expected."); break }
			if p.text[p.pos] == ']' { p.pos += 1; break }
			append(&v.items, parse_value(p))
			skip_trivia(p)
			if p.pos < len(p.text) && p.text[p.pos] == ',' {
				p.pos += 1
			} else if p.pos < len(p.text) && p.text[p.pos] != ']' {
				json_error(p, p.pos, 1, 1005, "',' expected.")
			}
		}
	case c == '"' || c == '\'':
		v.kind = .String
		if c == '\'' { json_error(p, p.pos, 1, 1327, "String literal with double quotes expected.") }
		v.s = parse_string(p)
	case c == '-' || (c >= '0' && c <= '9'):
		v.kind = .Number
		start := p.pos
		p.pos += 1
		for p.pos < len(p.text) && (is_word_char(p.text[p.pos]) || p.text[p.pos] == '.' || ((p.text[p.pos] == '+' || p.text[p.pos] == '-') && (p.text[p.pos - 1] == 'e' || p.text[p.pos - 1] == 'E'))) { p.pos += 1 }
		n, ok := strconv.parse_f64(p.text[start:p.pos])
		if !ok { json_error(p, start, p.pos - start, 1109, "Expression expected.") }
		v.n = n
	case is_word_char(c):
		start := p.pos
		for p.pos < len(p.text) && is_word_char(p.text[p.pos]) { p.pos += 1 }
		switch p.text[start:p.pos] {
		case "true": v.kind = .Bool; v.b = true
		case "false": v.kind = .Bool
		case "null": v.kind = .Null
		case: json_error(p, start, p.pos - start, 1109, "Expression expected.")
		}
	case:
		json_error(p, p.pos, 1, 1109, "Expression expected.")
		p.pos += 1
	}
	v.end = p.pos
	return v
}

@(private = "file")
is_word_char :: proc(c: u8) -> bool {
	return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '_' || c == '$'
}

@(private = "file")
parse_string :: proc(p: ^Json_Parser) -> string {
	quote := p.text[p.pos]
	start := p.pos
	p.pos += 1
	b := strings.builder_make()
	for {
		if p.pos >= len(p.text) || p.text[p.pos] == '\n' {
			json_error(p, start, p.pos - start, 1002, "Unterminated string literal.")
			break
		}
		c := p.text[p.pos]
		if c == quote { p.pos += 1; break }
		if c == '\\' && p.pos + 1 < len(p.text) {
			e := p.text[p.pos + 1]
			p.pos += 2
			switch e {
			case 'n': strings.write_byte(&b, '\n')
			case 't': strings.write_byte(&b, '\t')
			case 'r': strings.write_byte(&b, '\r')
			case 'b': strings.write_byte(&b, '\b')
			case 'f': strings.write_byte(&b, '\f')
			case 'v': strings.write_byte(&b, '\v')
			case '0': strings.write_byte(&b, 0)
			case 'u':
				if p.pos + 4 <= len(p.text) {
					if n, ok := strconv.parse_int(p.text[p.pos:p.pos + 4], 16); ok {
						p.pos += 4
						r := rune(n)
						// surrogate pair
						if r >= 0xd800 && r <= 0xdbff && p.pos + 6 <= len(p.text) && p.text[p.pos] == '\\' && p.text[p.pos + 1] == 'u' {
							if lo, ok2 := strconv.parse_int(p.text[p.pos + 2:p.pos + 6], 16); ok2 && lo >= 0xdc00 && lo <= 0xdfff {
								p.pos += 6
								r = 0x10000 + ((r - 0xd800) << 10) + (rune(lo) - 0xdc00)
							}
						}
						strings.write_rune(&b, r)
					}
				}
			case '\r':
				if p.pos < len(p.text) && p.text[p.pos] == '\n' { p.pos += 1 }
			case '\n':
			case: strings.write_byte(&b, e)
			}
			continue
		}
		strings.write_byte(&b, c)
		p.pos += 1
	}
	return strings.to_string(b)
}
