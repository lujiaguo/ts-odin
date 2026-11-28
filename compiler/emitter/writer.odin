package emitter

// Text_Writer: TypeScript's createTextWriter (utilities.ts), optionally with
// the trailing-semicolon deferral of getTrailingSemicolonDeferringWriter.

import "core:strings"
import "core:unicode/utf8"

import "../scanner"

INDENT_SIZE :: 4

Text_Writer :: struct {
	output:               strings.Builder,
	indent:               int,
	line_start:           bool,
	line_count:           int,
	line_pos:             int,
	has_trailing_comment_: bool,
	new_line:             string,
	defer_semicolons:     bool,
	pending_semicolon:    bool,
}

writer_init :: proc(w: ^Text_Writer, new_line: string, allocator := context.allocator) {
	w.output = strings.builder_make(allocator)
	w.new_line = new_line
	writer_reset(w)
}

writer_reset :: proc(w: ^Text_Writer) {
	strings.builder_reset(&w.output)
	w.indent = 0
	w.line_start = true
	w.line_count = 0
	w.line_pos = 0
	w.has_trailing_comment_ = false
	w.pending_semicolon = false
}

writer_text :: proc(w: ^Text_Writer) -> string {
	return strings.to_string(w.output)
}

get_indent_string :: proc(level: int) -> string {
	@(static) cache: [dynamic]string
	if len(cache) == 0 {
		append(&cache, "")
		append(&cache, "    ")
	}
	for len(cache) <= level {
		append(&cache, strings.concatenate({cache[len(cache) - 1], cache[1]}))
	}
	return cache[level]
}

@(private = "file")
update_line_count_and_pos_for :: proc(w: ^Text_Writer, s: string) {
	// TS computeLineStarts(s): line breaks are \r\n, \r, \n, LS, PS, NEL
	count := 0
	last_start := 0
	i := 0
	for i < len(s) {
		c := s[i]
		if c == '\r' {
			if i + 1 < len(s) && s[i + 1] == '\n' { i += 1 }
			i += 1
			count += 1
			last_start = i
		} else if c == '\n' {
			i += 1
			count += 1
			last_start = i
		} else if c == 0xE2 && i + 2 < len(s) && s[i + 1] == 0x80 && (s[i + 2] == 0xA8 || s[i + 2] == 0xA9) {
			i += 3
			count += 1
			last_start = i
		} else if c == 0xC2 && i + 1 < len(s) && s[i + 1] == 0x85 {
			i += 2
			count += 1
			last_start = i
		} else {
			i += 1
		}
	}
	if count > 0 {
		w.line_count += count
		out_len := strings.builder_len(w.output)
		w.line_pos = out_len - len(s) + last_start
		w.line_start = w.line_pos - out_len == 0
	} else {
		w.line_start = false
	}
}

@(private = "file")
write_text :: proc(w: ^Text_Writer, s: string) {
	if len(s) > 0 {
		if w.line_start {
			strings.write_string(&w.output, get_indent_string(w.indent))
			w.line_start = false
		}
		strings.write_string(&w.output, s)
		update_line_count_and_pos_for(w, s)
	}
}

@(private = "file")
commit_pending_semicolon :: proc(w: ^Text_Writer) {
	if w.pending_semicolon {
		w.pending_semicolon = false
		writer_write(w, ";")
	}
}

writer_write :: proc(w: ^Text_Writer, s: string) {
	if w.defer_semicolons { commit_pending_semicolon(w) }
	if len(s) > 0 { w.has_trailing_comment_ = false }
	write_text(w, s)
}

writer_write_comment :: proc(w: ^Text_Writer, s: string) {
	if w.defer_semicolons { commit_pending_semicolon(w) }
	if len(s) > 0 { w.has_trailing_comment_ = true }
	write_text(w, s)
}

writer_raw_write :: proc(w: ^Text_Writer, s: string) {
	strings.write_string(&w.output, s)
	update_line_count_and_pos_for(w, s)
	w.has_trailing_comment_ = false
}

writer_write_literal :: proc(w: ^Text_Writer, s: string) {
	if len(s) > 0 { writer_write(w, s) }
}

writer_write_trailing_semicolon :: proc(w: ^Text_Writer) {
	if w.defer_semicolons {
		w.pending_semicolon = true
	} else {
		writer_write(w, ";")
	}
}

writer_write_line :: proc(w: ^Text_Writer, force := false) {
	if w.defer_semicolons { commit_pending_semicolon(w) }
	if !w.line_start || force {
		strings.write_string(&w.output, w.new_line)
		w.line_count += 1
		w.line_pos = strings.builder_len(w.output)
		w.line_start = true
		w.has_trailing_comment_ = false
	}
}

writer_increase_indent :: proc(w: ^Text_Writer) { w.indent += 1 }
writer_decrease_indent :: proc(w: ^Text_Writer) { w.indent -= 1 }

writer_text_pos :: proc(w: ^Text_Writer) -> int { return strings.builder_len(w.output) }

writer_column :: proc(w: ^Text_Writer) -> int {
	return w.line_start ? w.indent * INDENT_SIZE : strings.builder_len(w.output) - w.line_pos
}

writer_has_trailing_comment :: proc(w: ^Text_Writer) -> bool { return w.has_trailing_comment_ }

writer_has_trailing_whitespace :: proc(w: ^Text_Writer) -> bool {
	s := strings.to_string(w.output)
	if len(s) == 0 { return false }
	c := s[len(s) - 1]
	if c < 0x80 { return scanner.is_white_space_like(rune(c)) }
	// a multi-byte trailing character: decode the last rune
	i := len(s) - 1
	for i > 0 && s[i] & 0xC0 == 0x80 { i -= 1 }
	r, _ := utf8.decode_rune_in_string(s[i:])
	return scanner.is_white_space_like(r)
}
