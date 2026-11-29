package scanner

// Regular expression grammar checking: TypeScript's scanner.ts
// reScanSlashToken(reportErrors) flag checks and scanRegularExpressionWorker.
// Positions are byte offsets; in non-Unicode mode a "character" is a whole
// code point rather than a UTF-16 unit.

import "core:strconv"
import "core:strings"
import "core:unicode/utf8"

import diag "../diagnostics"

Regex_Flag :: enum u8 {
	Has_Indices,  // d
	Global,       // g
	Ignore_Case,  // i
	Multiline,    // m
	Dot_All,      // s
	Unicode,      // u
	Unicode_Sets, // v
	Sticky,       // y
}
Regex_Flags :: bit_set[Regex_Flag; u8]

REGEX_ANY_UNICODE_MODE :: Regex_Flags{.Unicode, .Unicode_Sets}
REGEX_MODIFIERS :: Regex_Flags{.Ignore_Case, .Multiline, .Dot_All}

regex_flag_of :: proc(ch: rune) -> (Regex_Flag, bool) {
	switch ch {
	case 'd': return .Has_Indices, true
	case 'g': return .Global, true
	case 'i': return .Ignore_Case, true
	case 'm': return .Multiline, true
	case 's': return .Dot_All, true
	case 'u': return .Unicode, true
	case 'v': return .Unicode_Sets, true
	case 'y': return .Sticky, true
	}
	return .Global, false
}

// script target ordinals (core.Script_Target) for flag availability
@(private = "file")
TARGET_ES2015 :: 2
@(private = "file")
TARGET_ES2018 :: 5
@(private = "file")
TARGET_ES2022 :: 9
@(private = "file")
TARGET_ES2024 :: 11

@(private = "file")
target_name :: proc(t: int) -> string {
	switch t {
	case TARGET_ES2015: return "es6"
	case TARGET_ES2018: return "es2018"
	case TARGET_ES2022: return "es2022"
	case TARGET_ES2024: return "es2024"
	}
	return "esnext"
}

@(private = "file")
check_regex_flag_availability :: proc(s: ^Scanner, flag: Regex_Flag, size: int) {
	available_from := 0
	#partial switch flag {
	case .Has_Indices: available_from = TARGET_ES2022
	case .Dot_All: available_from = TARGET_ES2018
	case .Unicode, .Sticky: available_from = TARGET_ES2015
	case .Unicode_Sets: available_from = TARGET_ES2024
	}
	if available_from != 0 && s.language_version < available_from {
		error(s, diag.This_regular_expression_flag_is_only_available_when_targeting_0_or_later, s.pos, size, target_name(available_from))
	}
}

// check_regular_expression_flags: the flag loop of reScanSlashToken with
// reportErrors. `start` is just after the closing slash.
@(private)
scan_regular_expression_flags :: proc(s: ^Scanner, report_errors: bool) -> Regex_Flags {
	flags: Regex_Flags
	for s.pos < s.end {
		ch, size := char_at(s, s.pos)
		if !is_identifier_part(ch) { break }
		if report_errors {
			flag, ok := regex_flag_of(ch)
			if !ok {
				error(s, diag.Unknown_regular_expression_flag, s.pos, size)
			} else if flag in flags {
				error(s, diag.Duplicate_regular_expression_flag, s.pos, size)
			} else if (flags + {flag}) & REGEX_ANY_UNICODE_MODE == REGEX_ANY_UNICODE_MODE {
				error(s, diag.The_Unicode_u_flag_and_the_Unicode_Sets_v_flag_cannot_be_set_simultaneously, s.pos, size)
			} else {
				flags += {flag}
				check_regex_flag_availability(s, flag, size)
			}
		}
		s.pos += size
	}
	return flags
}

@(private = "file")
Text_Range_Name :: struct {
	pos, end: int,
	name:     string,
}

@(private = "file")
Text_Range_Value :: struct {
	pos, end: int,
	value:    int,
}

@(private = "file")
Class_Set_Expression_Type :: enum { Unknown, Class_Union, Class_Intersection, Class_Subtraction }

@(private = "file")
Regex_Worker :: struct {
	s:                              ^Scanner,
	unicode_sets_mode:              bool,
	any_unicode_mode:               bool,
	any_unicode_mode_or_non_annex_b: bool,
	annex_b:                        bool,
	named_capture_groups:           bool,
	may_contain_strings:            bool,
	number_of_capturing_groups:     int,
	group_specifiers:               map[string]struct{},
	has_group_specifiers:           bool,
	group_name_references:          [dynamic]Text_Range_Name,
	decimal_escapes:                [dynamic]Text_Range_Value,
	scope_stack:                    [dynamic]^map[string]struct{},
	top_scope:                      ^map[string]struct{},
}

@(private = "file")
ch_at :: #force_inline proc(w: ^Regex_Worker, pos: int) -> rune {
	ch, _ := char_at(w.s, pos)
	return ch
}

@(private = "file")
rune_str :: proc(ch: rune) -> string {
	b, n := utf8.encode_rune(ch)
	return strings.clone(string(b[:n]), context.temp_allocator)
}

// scan_regular_expression_worker: TS scanRegularExpressionWorker over
// s.pos ..< s.end (the regex body).
@(private)
scan_regular_expression_worker :: proc(s: ^Scanner, flags: Regex_Flags, annex_b, named_capture_groups: bool) {
	w := Regex_Worker{s = s}
	w.unicode_sets_mode = .Unicode_Sets in flags
	w.any_unicode_mode = flags & REGEX_ANY_UNICODE_MODE != {}
	w.any_unicode_mode_or_non_annex_b = w.any_unicode_mode || !annex_b
	w.annex_b = annex_b
	w.named_capture_groups = named_capture_groups
	w.group_specifiers = make(map[string]struct{}, context.temp_allocator)
	w.group_name_references = make([dynamic]Text_Range_Name, context.temp_allocator)
	w.decimal_escapes = make([dynamic]Text_Range_Value, context.temp_allocator)
	w.scope_stack = make([dynamic]^map[string]struct{}, context.temp_allocator)

	rx_scan_disjunction(&w, false)

	for reference in w.group_name_references {
		if reference.name not_in w.group_specifiers {
			error(s, diag.There_is_no_capturing_group_named_0_in_this_regular_expression, reference.pos, reference.end - reference.pos, reference.name)
			if w.has_group_specifiers {
				names := make([dynamic]string, context.temp_allocator)
				for k in w.group_specifiers { append(&names, k) }
				if suggestion, ok := get_spelling_suggestion(reference.name, names[:]); ok {
					error(s, diag.Did_you_mean_0, reference.pos, reference.end - reference.pos, suggestion)
				}
			}
		}
	}
	for escape in w.decimal_escapes {
		if escape.value > w.number_of_capturing_groups {
			if w.number_of_capturing_groups > 0 {
				buf: [32]u8
				error(s, diag.This_backreference_refers_to_a_group_that_does_not_exist_There_are_only_0_capturing_groups_in_this_regular_expression, escape.pos, escape.end - escape.pos, strings.clone(strconv.write_int(buf[:], i64(w.number_of_capturing_groups), 10), context.temp_allocator))
			} else {
				error(s, diag.This_backreference_refers_to_a_group_that_does_not_exist_There_are_no_capturing_groups_in_this_regular_expression, escape.pos, escape.end - escape.pos)
			}
		}
	}
}

@(private = "file")
rx_scan_disjunction :: proc(w: ^Regex_Worker, is_in_group: bool) {
	s := w.s
	for {
		append(&w.scope_stack, w.top_scope)
		w.top_scope = nil
		rx_scan_alternative(w, is_in_group)
		w.top_scope = pop(&w.scope_stack)
		if ch_at(w, s.pos) != '|' { return }
		s.pos += 1
	}
}

@(private = "file")
rx_scan_digits :: proc(w: ^Regex_Worker) -> string {
	d, _ := scan_digits(w.s)
	return d
}

@(private = "file")
rx_scan_alternative :: proc(w: ^Regex_Worker, is_in_group: bool) {
	s := w.s
	is_previous_term_quantifiable := false
	for {
		start := s.pos
		ch := ch_at(w, s.pos)
		quantifier := false
		switch ch {
		case -1:
			return
		case '^', '$':
			s.pos += 1
			is_previous_term_quantifiable = false
		case '\\':
			s.pos += 1
			switch ch_at(w, s.pos) {
			case 'b', 'B':
				s.pos += 1
				is_previous_term_quantifiable = false
			case:
				rx_scan_atom_escape(w)
				is_previous_term_quantifiable = true
			}
		case '(':
			s.pos += 1
			if ch_at(w, s.pos) == '?' {
				s.pos += 1
				switch ch_at(w, s.pos) {
				case '=', '!':
					s.pos += 1
					is_previous_term_quantifiable = !w.any_unicode_mode_or_non_annex_b
				case '<':
					group_name_start := s.pos
					s.pos += 1
					switch ch_at(w, s.pos) {
					case '=', '!':
						s.pos += 1
						is_previous_term_quantifiable = false
					case:
						rx_scan_group_name(w, false)
						rx_scan_expected_char(w, '>')
						if s.language_version < TARGET_ES2018 {
							error(s, diag.Named_capturing_groups_are_only_available_when_targeting_ES2018_or_later, group_name_start, s.pos - group_name_start)
						}
						w.number_of_capturing_groups += 1
						is_previous_term_quantifiable = true
					}
				case:
					mod_start := s.pos
					set_flags := rx_scan_pattern_modifiers(w, {})
					if ch_at(w, s.pos) == '-' {
						s.pos += 1
						rx_scan_pattern_modifiers(w, set_flags)
						if s.pos == mod_start + 1 {
							error(s, diag.Subpattern_flags_must_be_present_when_there_is_a_minus_sign, mod_start, s.pos - mod_start)
						}
					}
					rx_scan_expected_char(w, ':')
					is_previous_term_quantifiable = true
				}
			} else {
				w.number_of_capturing_groups += 1
				is_previous_term_quantifiable = true
			}
			rx_scan_disjunction(w, true)
			rx_scan_expected_char(w, ')')
		case '{':
			s.pos += 1
			digits_start := s.pos
			min_s := rx_scan_digits(w)
			if !w.any_unicode_mode_or_non_annex_b && min_s == "" {
				is_previous_term_quantifiable = true
				break
			}
			if ch_at(w, s.pos) == ',' {
				s.pos += 1
				max_s := rx_scan_digits(w)
				if min_s == "" {
					if max_s != "" || ch_at(w, s.pos) == '}' {
						error(s, diag.Incomplete_quantifier_Digit_expected, digits_start, 0)
					} else {
						error(s, diag.Unexpected_0_Did_you_mean_to_escape_it_with_backslash, start, 1, rune_str(ch))
						is_previous_term_quantifiable = true
						break
					}
				} else if max_s != "" && parse_int_js(min_s) > parse_int_js(max_s) && (w.any_unicode_mode_or_non_annex_b || ch_at(w, s.pos) == '}') {
					error(s, diag.Numbers_out_of_order_in_quantifier, digits_start, s.pos - digits_start)
				}
			} else if min_s == "" {
				if w.any_unicode_mode_or_non_annex_b {
					error(s, diag.Unexpected_0_Did_you_mean_to_escape_it_with_backslash, start, 1, rune_str(ch))
				}
				is_previous_term_quantifiable = true
				break
			}
			if ch_at(w, s.pos) != '}' {
				if w.any_unicode_mode_or_non_annex_b {
					error(s, diag._0_expected, s.pos, 0, "}")
					s.pos -= 1
				} else {
					is_previous_term_quantifiable = true
					break
				}
			}
			quantifier = true
		case '*', '+', '?':
			quantifier = true
		case '.':
			s.pos += 1
			is_previous_term_quantifiable = true
		case '[':
			s.pos += 1
			if w.unicode_sets_mode {
				rx_scan_class_set_expression(w)
			} else {
				rx_scan_class_ranges(w)
			}
			rx_scan_expected_char(w, ']')
			is_previous_term_quantifiable = true
		case ')', ']', '}':
			if ch == ')' && is_in_group { return }
			if w.any_unicode_mode_or_non_annex_b || ch == ')' {
				error(s, diag.Unexpected_0_Did_you_mean_to_escape_it_with_backslash, s.pos, 1, rune_str(ch))
			}
			s.pos += 1
			is_previous_term_quantifiable = true
		case '/', '|':
			return
		case:
			rx_scan_source_character(w)
			is_previous_term_quantifiable = true
		}
		if quantifier {
			// falls through from '{' (TS) or '*', '+', '?'
			s.pos += 1
			if ch_at(w, s.pos) == '?' { s.pos += 1 }
			if !is_previous_term_quantifiable {
				error(s, diag.There_is_nothing_available_for_repetition, start, s.pos - start)
			}
			is_previous_term_quantifiable = false
		}
	}
}

@(private = "file")
parse_int_js :: proc(s: string) -> f64 {
	v, _ := strconv.parse_f64(s)
	return v
}

@(private = "file")
rx_scan_pattern_modifiers :: proc(w: ^Regex_Worker, curr_flags_in: Regex_Flags) -> Regex_Flags {
	s := w.s
	curr_flags := curr_flags_in
	for s.pos < s.end {
		ch, size := char_at(s, s.pos)
		if !is_identifier_part(ch) { break }
		flag, ok := regex_flag_of(ch)
		if !ok {
			error(s, diag.Unknown_regular_expression_flag, s.pos, size)
		} else if flag in curr_flags {
			error(s, diag.Duplicate_regular_expression_flag, s.pos, size)
		} else if flag not_in REGEX_MODIFIERS {
			error(s, diag.This_regular_expression_flag_cannot_be_toggled_within_a_subpattern, s.pos, size)
		} else {
			curr_flags += {flag}
			check_regex_flag_availability(s, flag, size)
		}
		s.pos += size
	}
	return curr_flags
}

@(private = "file")
rx_scan_atom_escape :: proc(w: ^Regex_Worker) {
	s := w.s
	switch ch_at(w, s.pos) {
	case 'k':
		s.pos += 1
		if ch_at(w, s.pos) == '<' {
			s.pos += 1
			rx_scan_group_name(w, true)
			rx_scan_expected_char(w, '>')
		} else if w.any_unicode_mode_or_non_annex_b || w.named_capture_groups {
			error(s, diag.k_must_be_followed_by_a_capturing_group_name_enclosed_in_angle_brackets, s.pos - 2, 2)
		}
		return
	case 'q':
		if w.unicode_sets_mode {
			s.pos += 1
			error(s, diag.q_is_only_available_inside_character_class, s.pos - 2, 2)
			return
		}
	}
	if rx_scan_character_class_escape(w) { return }
	if rx_scan_decimal_escape(w) { return }
	rx_scan_character_escape(w, true)
}

@(private = "file")
rx_scan_decimal_escape :: proc(w: ^Regex_Worker) -> bool {
	s := w.s
	ch := ch_at(w, s.pos)
	if ch >= '1' && ch <= '9' {
		start := s.pos
		d := rx_scan_digits(w)
		append(&w.decimal_escapes, Text_Range_Value{start, s.pos, int(parse_int_js(d))})
		return true
	}
	return false
}

// rx_scan_character_escape returns the cooked character (as a string).
@(private = "file")
rx_scan_character_escape :: proc(w: ^Regex_Worker, atom_escape: bool) -> string {
	s := w.s
	ch := ch_at(w, s.pos)
	switch ch {
	case -1:
		error(s, diag.Undetermined_character_escape, s.pos - 1, 1)
		return "\\"
	case 'c':
		s.pos += 1
		ch = ch_at(w, s.pos)
		if is_ascii_letter(ch) {
			s.pos += 1
			return rune_str(ch & 0x1f)
		}
		if w.any_unicode_mode_or_non_annex_b {
			error(s, diag.c_must_be_followed_by_an_ASCII_letter, s.pos - 2, 2)
		} else if atom_escape {
			s.pos -= 1
			return "\\"
		}
		return ch < 0 ? "" : rune_str(ch)
	case '^', '$', '/', '\\', '.', '*', '+', '?', '(', ')', '[', ']', '{', '}', '|':
		s.pos += 1
		return rune_str(ch)
	}
	s.pos -= 1
	flags := Escape_Flags{.Regular_Expression}
	if w.annex_b { flags += {.Annex_B} }
	if w.any_unicode_mode { flags += {.Any_Unicode_Mode} }
	if atom_escape { flags += {.Atom_Escape} }
	strings.builder_reset(&s.builder)
	scan_escape_sequence(s, flags)
	return strings.clone(strings.to_string(s.builder), context.temp_allocator)
}

@(private = "file")
is_ascii_letter :: proc(ch: rune) -> bool {
	return ch >= 'A' && ch <= 'Z' || ch >= 'a' && ch <= 'z'
}

@(private = "file")
is_word_character :: proc(ch: rune) -> bool {
	return is_ascii_letter(ch) || is_digit(ch) || ch == '_'
}

@(private = "file")
rx_scan_group_name :: proc(w: ^Regex_Worker, is_reference: bool) {
	s := w.s
	s.token_start = s.pos
	first, _ := char_at(s, s.pos)
	if is_identifier_start(first) || first == '\\' {
		scan_identifier(s)
	} else {
		s.token_value = ""
	}
	name := strings.clone(s.token_value, context.temp_allocator)
	if s.pos == s.token_start {
		error(s, diag.Expected_a_capturing_group_name)
	} else if is_reference {
		append(&w.group_name_references, Text_Range_Name{s.token_start, s.pos, name})
	} else if rx_scope_has(w, name) {
		error(s, diag.Named_capturing_groups_with_the_same_name_must_be_mutually_exclusive_to_each_other, s.token_start, s.pos - s.token_start)
	} else {
		if w.top_scope == nil {
			w.top_scope = new(map[string]struct{}, context.temp_allocator)
			w.top_scope^ = make(map[string]struct{}, context.temp_allocator)
		}
		w.top_scope[name] = {}
		w.group_specifiers[name] = {}
		w.has_group_specifiers = true
	}
}

@(private = "file")
rx_scope_has :: proc(w: ^Regex_Worker, name: string) -> bool {
	if w.top_scope != nil && name in w.top_scope { return true }
	for g in w.scope_stack {
		if g != nil && name in g { return true }
	}
	return false
}

@(private = "file")
is_class_content_exit :: proc(w: ^Regex_Worker, ch: rune) -> bool {
	return ch == ']' || ch == -1 || w.s.pos >= w.s.end
}

@(private = "file")
first_code_point :: proc(s: string) -> (rune, int) {
	if len(s) == 0 { return -1, 0 }
	if len(s) >= 3 && s[0] == 0xED && s[1] >= 0xA0 {
		// a WTF-8 encoded lone surrogate
		return rune(s[0] & 0x0F) << 12 | rune(s[1] & 0x3F) << 6 | rune(s[2] & 0x3F), 3
	}
	return utf8.decode_rune_in_string(s)
}

@(private = "file")
wtf8_unit :: proc(cp: rune) -> string {
	b := make([]u8, 3, context.temp_allocator)
	b[0] = u8(0xE0 | (cp >> 12))
	b[1] = u8(0x80 | ((cp >> 6) & 0x3F))
	b[2] = u8(0x80 | (cp & 0x3F))
	return string(b)
}

@(private = "file")
rx_scan_class_ranges :: proc(w: ^Regex_Worker) {
	s := w.s
	if ch_at(w, s.pos) == '^' { s.pos += 1 }
	for {
		ch := ch_at(w, s.pos)
		if is_class_content_exit(w, ch) { return }
		min_start := s.pos
		min_character := rx_scan_class_atom(w)
		if ch_at(w, s.pos) == '-' {
			s.pos += 1
			ch = ch_at(w, s.pos)
			if is_class_content_exit(w, ch) { return }
			if min_character == "" && w.any_unicode_mode_or_non_annex_b {
				error(s, diag.A_character_class_range_must_not_be_bounded_by_another_character_class, min_start, s.pos - 1 - min_start)
			}
			max_start := s.pos
			max_character := rx_scan_class_atom(w)
			if max_character == "" && w.any_unicode_mode_or_non_annex_b {
				error(s, diag.A_character_class_range_must_not_be_bounded_by_another_character_class, max_start, s.pos - max_start)
				continue
			}
			if min_character == "" || max_character == "" { continue }
			min_value, min_size := first_code_point(min_character)
			max_value, max_size := first_code_point(max_character)
			if len(min_character) == min_size && len(max_character) == max_size && min_value > max_value {
				error(s, diag.Range_out_of_order_in_character_class, min_start, s.pos - min_start)
			}
		}
	}
}

@(private = "file")
two_at :: proc(w: ^Regex_Worker) -> string {
	s := w.s
	if s.pos + 2 <= s.end { return s.text[s.pos:s.pos + 2] }
	return ""
}

@(private = "file")
rx_scan_class_set_expression :: proc(w: ^Regex_Worker) {
	s := w.s
	is_character_complement := false
	if ch_at(w, s.pos) == '^' {
		s.pos += 1
		is_character_complement = true
	}
	expression_may_contain_strings := false
	ch := ch_at(w, s.pos)
	if is_class_content_exit(w, ch) { return }
	start := s.pos
	operand: string
	switch two_at(w) {
	case "--", "&&":
		error(s, diag.Expected_a_class_set_operand)
		w.may_contain_strings = false
	case:
		operand = rx_scan_class_set_operand(w)
	}
	switch ch_at(w, s.pos) {
	case '-':
		if ch_at(w, s.pos + 1) == '-' {
			if is_character_complement && w.may_contain_strings {
				error(s, diag.Anything_that_would_possibly_match_more_than_a_single_character_is_invalid_inside_a_negated_character_class, start, s.pos - start)
			}
			expression_may_contain_strings = w.may_contain_strings
			rx_scan_class_set_sub_expression(w, .Class_Subtraction)
			w.may_contain_strings = !is_character_complement && expression_may_contain_strings
			return
		}
	case '&':
		if ch_at(w, s.pos + 1) == '&' {
			rx_scan_class_set_sub_expression(w, .Class_Intersection)
			if is_character_complement && w.may_contain_strings {
				error(s, diag.Anything_that_would_possibly_match_more_than_a_single_character_is_invalid_inside_a_negated_character_class, start, s.pos - start)
			}
			expression_may_contain_strings = w.may_contain_strings
			w.may_contain_strings = !is_character_complement && expression_may_contain_strings
			return
		} else {
			error(s, diag.Unexpected_0_Did_you_mean_to_escape_it_with_backslash, s.pos, 1, rune_str(ch))
		}
	case:
		if is_character_complement && w.may_contain_strings {
			error(s, diag.Anything_that_would_possibly_match_more_than_a_single_character_is_invalid_inside_a_negated_character_class, start, s.pos - start)
		}
		expression_may_contain_strings = w.may_contain_strings
	}
	loop: for {
		ch = ch_at(w, s.pos)
		if ch == -1 { break }
		switch ch {
		case '-':
			s.pos += 1
			ch = ch_at(w, s.pos)
			if is_class_content_exit(w, ch) {
				w.may_contain_strings = !is_character_complement && expression_may_contain_strings
				return
			}
			if ch == '-' {
				s.pos += 1
				error(s, diag.Operators_must_not_be_mixed_within_a_character_class_Wrap_it_in_a_nested_class_instead, s.pos - 2, 2)
				start = s.pos - 2
				operand = s.text[start:s.pos]
				continue loop
			} else {
				if operand == "" {
					error(s, diag.A_character_class_range_must_not_be_bounded_by_another_character_class, start, s.pos - 1 - start)
				}
				second_start := s.pos
				second_operand := rx_scan_class_set_operand(w)
				if is_character_complement && w.may_contain_strings {
					error(s, diag.Anything_that_would_possibly_match_more_than_a_single_character_is_invalid_inside_a_negated_character_class, second_start, s.pos - second_start)
				}
				expression_may_contain_strings ||= w.may_contain_strings
				if second_operand == "" {
					error(s, diag.A_character_class_range_must_not_be_bounded_by_another_character_class, second_start, s.pos - second_start)
					break
				}
				if operand == "" { break }
				min_value, min_size := first_code_point(operand)
				max_value, max_size := first_code_point(second_operand)
				if len(operand) == min_size && len(second_operand) == max_size && min_value > max_value {
					error(s, diag.Range_out_of_order_in_character_class, start, s.pos - start)
				}
			}
		case '&':
			start = s.pos
			s.pos += 1
			if ch_at(w, s.pos) == '&' {
				s.pos += 1
				error(s, diag.Operators_must_not_be_mixed_within_a_character_class_Wrap_it_in_a_nested_class_instead, s.pos - 2, 2)
				if ch_at(w, s.pos) == '&' {
					error(s, diag.Unexpected_0_Did_you_mean_to_escape_it_with_backslash, s.pos, 1, rune_str(ch))
					s.pos += 1
				}
			} else {
				error(s, diag.Unexpected_0_Did_you_mean_to_escape_it_with_backslash, s.pos - 1, 1, rune_str(ch))
			}
			operand = s.text[start:s.pos]
			continue loop
		}
		if is_class_content_exit(w, ch_at(w, s.pos)) { break }
		start = s.pos
		switch two_at(w) {
		case "--", "&&":
			error(s, diag.Operators_must_not_be_mixed_within_a_character_class_Wrap_it_in_a_nested_class_instead, s.pos, 2)
			s.pos += 2
			operand = s.text[start:s.pos]
		case:
			operand = rx_scan_class_set_operand(w)
		}
	}
	w.may_contain_strings = !is_character_complement && expression_may_contain_strings
}

@(private = "file")
rx_scan_class_set_sub_expression :: proc(w: ^Regex_Worker, expression_type: Class_Set_Expression_Type) {
	s := w.s
	expression_may_contain_strings := w.may_contain_strings
	for {
		ch := ch_at(w, s.pos)
		if is_class_content_exit(w, ch) { break }
		switch ch {
		case '-':
			s.pos += 1
			if ch_at(w, s.pos) == '-' {
				s.pos += 1
				if expression_type != .Class_Subtraction {
					error(s, diag.Operators_must_not_be_mixed_within_a_character_class_Wrap_it_in_a_nested_class_instead, s.pos - 2, 2)
				}
			} else {
				error(s, diag.Operators_must_not_be_mixed_within_a_character_class_Wrap_it_in_a_nested_class_instead, s.pos - 1, 1)
			}
		case '&':
			s.pos += 1
			if ch_at(w, s.pos) == '&' {
				s.pos += 1
				if expression_type != .Class_Intersection {
					error(s, diag.Operators_must_not_be_mixed_within_a_character_class_Wrap_it_in_a_nested_class_instead, s.pos - 2, 2)
				}
				if ch_at(w, s.pos) == '&' {
					error(s, diag.Unexpected_0_Did_you_mean_to_escape_it_with_backslash, s.pos, 1, rune_str(ch))
					s.pos += 1
				}
			} else {
				error(s, diag.Unexpected_0_Did_you_mean_to_escape_it_with_backslash, s.pos - 1, 1, rune_str(ch))
			}
		case:
			#partial switch expression_type {
			case .Class_Subtraction: error(s, diag._0_expected, s.pos, 0, "--")
			case .Class_Intersection: error(s, diag._0_expected, s.pos, 0, "&&")
			}
		}
		ch = ch_at(w, s.pos)
		if is_class_content_exit(w, ch) {
			error(s, diag.Expected_a_class_set_operand)
			break
		}
		rx_scan_class_set_operand(w)
		expression_may_contain_strings = expression_may_contain_strings && w.may_contain_strings
	}
	w.may_contain_strings = expression_may_contain_strings
}

@(private = "file")
rx_scan_class_set_operand :: proc(w: ^Regex_Worker) -> string {
	s := w.s
	w.may_contain_strings = false
	switch ch_at(w, s.pos) {
	case -1:
		return ""
	case '[':
		s.pos += 1
		rx_scan_class_set_expression(w)
		rx_scan_expected_char(w, ']')
		return ""
	case '\\':
		s.pos += 1
		if rx_scan_character_class_escape(w) { return "" }
		if ch_at(w, s.pos) == 'q' {
			s.pos += 1
			if ch_at(w, s.pos) == '{' {
				s.pos += 1
				rx_scan_class_string_disjunction_contents(w)
				rx_scan_expected_char(w, '}')
				return ""
			}
			error(s, diag.q_must_be_followed_by_string_alternatives_enclosed_in_braces, s.pos - 2, 2)
			return "q"
		}
		s.pos -= 1
	}
	return rx_scan_class_set_character(w)
}

@(private = "file")
rx_scan_class_string_disjunction_contents :: proc(w: ^Regex_Worker) {
	s := w.s
	character_count := 0
	for {
		switch ch_at(w, s.pos) {
		case -1:
			return
		case '}':
			if character_count != 1 { w.may_contain_strings = true }
			return
		case '|':
			if character_count != 1 { w.may_contain_strings = true }
			s.pos += 1
			character_count = 0
		case:
			rx_scan_class_set_character(w)
			character_count += 1
		}
	}
}

@(private = "file")
rx_scan_class_set_character :: proc(w: ^Regex_Worker) -> string {
	s := w.s
	ch := ch_at(w, s.pos)
	if ch == -1 { return "" }
	if ch == '\\' {
		s.pos += 1
		ch2 := ch_at(w, s.pos)
		switch ch2 {
		case 'b':
			s.pos += 1
			return "\b"
		case '&', '-', '!', '#', '%', ',', ':', ';', '<', '=', '>', '@', '`', '~':
			s.pos += 1
			return rune_str(ch2)
		}
		return rx_scan_character_escape(w, false)
	} else if ch == ch_at(w, s.pos + 1) {
		switch ch {
		case '&', '!', '#', '%', '*', '+', ',', '.', ':', ';', '<', '=', '>', '?', '@', '`', '~':
			error(s, diag.A_character_class_must_not_contain_a_reserved_double_punctuator_Did_you_mean_to_escape_it_with_backslash, s.pos, 2)
			s.pos += 2
			return s.text[s.pos - 2:s.pos]
		}
	}
	switch ch {
	case '/', '(', ')', '[', ']', '{', '}', '-', '|':
		error(s, diag.Unexpected_0_Did_you_mean_to_escape_it_with_backslash, s.pos, 1, rune_str(ch))
		s.pos += 1
		return rune_str(ch)
	}
	return rx_scan_source_character(w)
}

@(private = "file")
rx_scan_class_atom :: proc(w: ^Regex_Worker) -> string {
	s := w.s
	if ch_at(w, s.pos) == '\\' {
		s.pos += 1
		ch := ch_at(w, s.pos)
		switch ch {
		case 'b':
			s.pos += 1
			return "\b"
		case '-':
			s.pos += 1
			return "-"
		}
		if rx_scan_character_class_escape(w) { return "" }
		return rx_scan_character_escape(w, false)
	}
	return rx_scan_source_character(w)
}

@(private = "file")
contains_str :: proc(list: []string, s: string) -> bool {
	for x in list { if x == s { return true } }
	return false
}

@(private = "file")
non_binary_property_canonical :: proc(name: string) -> (string, bool) {
	switch name {
	case "General_Category", "gc": return "General_Category", true
	case "Script", "sc": return "Script", true
	case "Script_Extensions", "scx": return "Script_Extensions", true
	}
	return "", false
}

@(private = "file")
rx_scan_character_class_escape :: proc(w: ^Regex_Worker) -> bool {
	s := w.s
	is_character_complement := false
	start := s.pos - 1
	ch := ch_at(w, s.pos)
	switch ch {
	case 'd', 'D', 's', 'S', 'w', 'W':
		s.pos += 1
		return true
	case 'P', 'p':
		is_character_complement = ch == 'P'
		s.pos += 1
		if ch_at(w, s.pos) == '{' {
			s.pos += 1
			property_name_or_value_start := s.pos
			property_name_or_value := rx_scan_word_characters(w)
			if ch_at(w, s.pos) == '=' {
				property_name, has_name := non_binary_property_canonical(property_name_or_value)
				if s.pos == property_name_or_value_start {
					error(s, diag.Expected_a_Unicode_property_name)
				} else if !has_name {
					error(s, diag.Unknown_Unicode_property_name, property_name_or_value_start, s.pos - property_name_or_value_start)
					if suggestion, ok := get_spelling_suggestion(property_name_or_value, {"General_Category", "gc", "Script", "sc", "Script_Extensions", "scx"}); ok {
						error(s, diag.Did_you_mean_0, property_name_or_value_start, s.pos - property_name_or_value_start, suggestion)
					}
				}
				s.pos += 1
				property_value_start := s.pos
				property_value := rx_scan_word_characters(w)
				if s.pos == property_value_start {
					error(s, diag.Expected_a_Unicode_property_value)
				} else if has_name {
					values := property_name == "General_Category" ? GENERAL_CATEGORY_VALUES[:] : SCRIPT_VALUES[:]
					if !contains_str(values, property_value) {
						error(s, diag.Unknown_Unicode_property_value, property_value_start, s.pos - property_value_start)
						if suggestion, ok := get_spelling_suggestion(property_value, values); ok {
							error(s, diag.Did_you_mean_0, property_value_start, s.pos - property_value_start, suggestion)
						}
					}
				}
			} else {
				if s.pos == property_name_or_value_start {
					error(s, diag.Expected_a_Unicode_property_name_or_value)
				} else if contains_str(BINARY_UNICODE_PROPERTIES_OF_STRINGS[:], property_name_or_value) {
					if !w.unicode_sets_mode {
						error(s, diag.Any_Unicode_property_that_would_possibly_match_more_than_a_single_character_is_only_available_when_the_Unicode_Sets_v_flag_is_set, property_name_or_value_start, s.pos - property_name_or_value_start)
					} else if is_character_complement {
						error(s, diag.Anything_that_would_possibly_match_more_than_a_single_character_is_invalid_inside_a_negated_character_class, property_name_or_value_start, s.pos - property_name_or_value_start)
					} else {
						w.may_contain_strings = true
					}
				} else if !contains_str(GENERAL_CATEGORY_VALUES[:], property_name_or_value) && !contains_str(BINARY_UNICODE_PROPERTIES[:], property_name_or_value) {
					error(s, diag.Unknown_Unicode_property_name_or_value, property_name_or_value_start, s.pos - property_name_or_value_start)
					all := make([dynamic]string, context.temp_allocator)
					append(&all, ..GENERAL_CATEGORY_VALUES[:])
					append(&all, ..BINARY_UNICODE_PROPERTIES[:])
					append(&all, ..BINARY_UNICODE_PROPERTIES_OF_STRINGS[:])
					if suggestion, ok := get_spelling_suggestion(property_name_or_value, all[:]); ok {
						error(s, diag.Did_you_mean_0, property_name_or_value_start, s.pos - property_name_or_value_start, suggestion)
					}
				}
			}
			rx_scan_expected_char(w, '}')
			if !w.any_unicode_mode {
				error(s, diag.Unicode_property_value_expressions_are_only_available_when_the_Unicode_u_flag_or_the_Unicode_Sets_v_flag_is_set, start, s.pos - start)
			}
		} else if w.any_unicode_mode_or_non_annex_b {
			error(s, diag._0_must_be_followed_by_a_Unicode_property_value_expression_enclosed_in_braces, s.pos - 2, 2, rune_str(ch))
		} else {
			s.pos -= 1
			return false
		}
		return true
	}
	return false
}

@(private = "file")
rx_scan_word_characters :: proc(w: ^Regex_Worker) -> string {
	s := w.s
	start := s.pos
	for {
		ch := ch_at(w, s.pos)
		if ch == -1 || !is_word_character(ch) { break }
		s.pos += 1
	}
	return s.text[start:s.pos]
}

@(private = "file")
rx_scan_source_character :: proc(w: ^Regex_Worker) -> string {
	s := w.s
	if !w.any_unicode_mode && s.pos < s.end {
		// outside unicode mode an astral character is two UTF-16 units: its
		// high half spans the first two UTF-8 bytes, its low half the rest
		if s.text[s.pos] >= 0xF0 {
			cp, _ := utf8.decode_rune_in_string(s.text[s.pos:])
			s.pos += 2
			return wtf8_unit(0xD800 + ((cp - 0x10000) >> 10))
		}
		if s.pos >= 2 && s.text[s.pos - 2] >= 0xF0 && s.text[s.pos] & 0xC0 == 0x80 {
			cp, _ := utf8.decode_rune_in_string(s.text[s.pos - 2:])
			s.pos += 2
			return wtf8_unit(0xDC00 + ((cp - 0x10000) & 0x3FF))
		}
	}
	_, size := char_at(s, s.pos)
	s.pos += size
	return size > 0 ? s.text[s.pos - size:s.pos] : ""
}

@(private = "file")
rx_scan_expected_char :: proc(w: ^Regex_Worker, ch: rune) {
	s := w.s
	if ch_at(w, s.pos) == ch {
		s.pos += 1
	} else {
		error(s, diag._0_expected, s.pos, 0, rune_str(ch))
	}
}

// ---------------------------------------------------------------------------
// Spelling suggestions (TS getSpellingSuggestion), shared with the parser.

get_spelling_suggestion :: proc(name: string, candidates: []string) -> (string, bool) {
	name_runes := to_runes(name)
	n := len(name_runes)
	maximum_length_difference := max(2, int(f64(n) * 0.34))
	best_distance := f64(int(f64(n) * 0.4) + 1)
	best := ""
	found := false
	for candidate in candidates {
		c := to_runes(candidate)
		if abs(len(c) - n) > maximum_length_difference { continue }
		if candidate == name { continue }
		if len(c) < 3 && strings.to_lower(candidate, context.temp_allocator) != strings.to_lower(name, context.temp_allocator) { continue }
		distance, ok := levenshtein_with_max(name_runes, c, best_distance - 0.1)
		if !ok { continue }
		best_distance = distance
		best = candidate
		found = true
	}
	return best, found
}

@(private = "file")
to_runes :: proc(s: string) -> []rune {
	out := make([dynamic]rune, 0, len(s), context.temp_allocator)
	for r in s { append(&out, r) }
	return out[:]
}

@(private = "file")
to_lower_rune :: proc(r: rune) -> rune {
	if r >= 'A' && r <= 'Z' { return r + 32 }
	return r
}

@(private = "file")
levenshtein_with_max :: proc(s1, s2: []rune, max_distance: f64) -> (f64, bool) {
	previous := make([]f64, len(s2) + 1, context.temp_allocator)
	current := make([]f64, len(s2) + 1, context.temp_allocator)
	big := max_distance + 0.01
	for i in 0 ..= len(s2) { previous[i] = f64(i) }
	for i in 1 ..= len(s1) {
		c1 := s1[i - 1]
		min_j := f64(i) > max_distance ? int(ceil_f(f64(i) - max_distance)) : 1
		max_j := f64(len(s2)) > max_distance + f64(i) ? int(floor_f(max_distance + f64(i))) : len(s2)
		current[0] = f64(i)
		col_min := f64(i)
		for j in 1 ..< min_j { current[j] = big }
		for j in min_j ..= max_j {
			substitution := to_lower_rune(c1) == to_lower_rune(s2[j - 1]) ? previous[j - 1] + 0.1 : previous[j - 1] + 2
			dist := c1 == s2[j - 1] ? previous[j - 1] : min(previous[j] + 1, current[j - 1] + 1, substitution)
			current[j] = dist
			col_min = min(col_min, dist)
		}
		for j in max_j + 1 ..= len(s2) { current[j] = big }
		if col_min > max_distance { return 0, false }
		previous, current = current, previous
	}
	res := previous[len(s2)]
	return res, res <= max_distance
}

@(private = "file")
ceil_f :: proc(x: f64) -> f64 {
	i := f64(int(x))
	return i < x ? i + 1 : i
}

@(private = "file")
floor_f :: proc(x: f64) -> f64 {
	i := f64(int(x))
	return i > x ? i - 1 : i
}
