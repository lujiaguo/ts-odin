package scanner

// Comment_Range: TypeScript's CommentRange. kind is .Single_Line_Comment
// or .Multi_Line_Comment (as Token_Kind values from the scanner).
Comment_Range :: struct {
	pos, end:            int,
	multi_line:          bool,
	has_trailing_newline: bool,
}

// shebang_length: length of a leading `#!...` line (TS getShebang), or 0.
shebang_length :: proc(text: string) -> int {
	if len(text) < 2 || text[0] != '#' || text[1] != '!' { return 0 }
	pos := 2
	for pos < len(text) {
		ch, size := decode(text, pos)
		if is_line_break(ch) { break }
		pos += size
	}
	return pos
}

// iterate_comment_ranges is TS iterateCommentRanges in non-reducing
// "collect all" form: appends each comment range to out.
@(private)
collect_comment_ranges :: proc(text: string, pos: int, trailing: bool, out: ^[dynamic]Comment_Range) {
	pos := pos
	pending: Comment_Range
	has_pending := false
	collecting := trailing
	if pos == 0 {
		collecting = true
		pos = shebang_length(text)
	}
	scan: for pos >= 0 && pos < len(text) {
		ch := rune(text[pos])
		switch ch {
		case '\r', '\n':
			if ch == '\r' && pos + 1 < len(text) && text[pos + 1] == '\n' { pos += 1 }
			pos += 1
			if trailing { break scan }
			collecting = true
			if has_pending { pending.has_trailing_newline = true }
			continue
		case '\t', '\v', '\f', ' ':
			pos += 1
			continue
		case '/':
			next: u8 = pos + 1 < len(text) ? text[pos + 1] : 0
			has_trailing_newline := false
			if next == '/' || next == '*' {
				start := pos
				pos += 2
				if next == '/' {
					for pos < len(text) {
						c, size := decode(text, pos)
						if is_line_break(c) { has_trailing_newline = true; break }
						pos += size
					}
				} else {
					for pos < len(text) {
						if text[pos] == '*' && pos + 1 < len(text) && text[pos + 1] == '/' { pos += 2; break }
						pos += 1
					}
				}
				if collecting {
					if has_pending { append(out, pending) }
					pending = {start, pos, next == '*', has_trailing_newline}
					has_pending = true
				}
				continue
			}
			break scan
		case:
			if ch > 0x7f {
				c, size := decode(text, pos)
				if is_white_space_like(c) {
					if has_pending && is_line_break(c) { pending.has_trailing_newline = true }
					pos += size
					continue
				}
			}
			break scan
		}
	}
	if has_pending { append(out, pending) }
}

get_leading_comment_ranges :: proc(text: string, pos: int, allocator := context.allocator) -> [dynamic]Comment_Range {
	out := make([dynamic]Comment_Range, allocator)
	collect_comment_ranges(text, pos, false, &out)
	return out
}

get_trailing_comment_ranges :: proc(text: string, pos: int, allocator := context.allocator) -> [dynamic]Comment_Range {
	out := make([dynamic]Comment_Range, allocator)
	collect_comment_ranges(text, pos, true, &out)
	return out
}
