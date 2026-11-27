package scanner

import "core:testing"

import "../ast"
import diag "../diagnostics"

Tok :: struct {
	kind:  ast.Kind,
	text:  string,
	value: string,
}

// Scans `src` fully; the returned tokens borrow from the scanner, so the
// caller destroys `s` when done.
@(private = "file")
scan_all :: proc(s: ^Scanner, src: string, skip_trivia := true) -> [dynamic]Tok {
	init(s, src, skip_trivia)
	toks := make([dynamic]Tok, s.allocator)
	for {
		k := scan(s)
		if k == .End_Of_File { break }
		append(&toks, Tok{k, token_text(s), s.token_value})
	}
	return toks
}

@(private = "file")
expect_kinds :: proc(t: ^testing.T, src: string, kinds: ..ast.Kind, loc := #caller_location) {
	s: Scanner
	defer destroy(&s)
	toks := scan_all(&s, src)
	if !testing.expectf(t, len(toks) == len(kinds), "%q: expected %d tokens, got %d: %v", src, len(kinds), len(toks), toks, loc = loc) {
		return
	}
	for tok, i in toks {
		testing.expectf(t, tok.kind == kinds[i], "%q token %d: expected %v, got %v (%q)", src, i, kinds[i], tok.kind, tok.text, loc = loc)
	}
	testing.expectf(t, len(s.diagnostics) == 0, "%q: unexpected diagnostics %v", src, s.diagnostics, loc = loc)
}

@(private = "file")
expect_single :: proc(t: ^testing.T, src: string, kind: ast.Kind, value: string, loc := #caller_location) {
	s: Scanner
	defer destroy(&s)
	init(&s, src)
	k := scan(&s)
	testing.expectf(t, k == kind, "%q: expected %v, got %v", src, kind, k, loc = loc)
	testing.expectf(t, s.token_value == value, "%q: expected value %q, got %q", src, value, s.token_value, loc = loc)
	testing.expectf(t, scan(&s) == .End_Of_File, "%q: expected a single token", src, loc = loc)
	testing.expectf(t, len(s.diagnostics) == 0, "%q: unexpected diagnostics %v", src, s.diagnostics, loc = loc)
}

@(private = "file")
expect_error :: proc(t: ^testing.T, src: string, code: int, loc := #caller_location) {
	s: Scanner
	defer destroy(&s)
	scan_all(&s, src)
	found := false
	for d in s.diagnostics {
		if d.message.code == code { found = true }
	}
	testing.expectf(t, found, "%q: expected diagnostic TS%d, got %v", src, code, s.diagnostics, loc = loc)
}

@(test)
test_punctuation :: proc(t: ^testing.T) {
	expect_kinds(t, "{ } ( ) [ ] . ... ; , ?. < > <= >= == != === !== =>",
		.Open_Brace_Token, .Close_Brace_Token, .Open_Paren_Token, .Close_Paren_Token,
		.Open_Bracket_Token, .Close_Bracket_Token, .Dot_Token, .Dot_Dot_Dot_Token,
		.Semicolon_Token, .Comma_Token, .Question_Dot_Token, .Less_Than_Token,
		.Greater_Than_Token, .Less_Than_Equals_Token, .Greater_Than_Token, .Equals_Token,
		.Equals_Equals_Token, .Exclamation_Equals_Token, .Equals_Equals_Equals_Token,
		.Exclamation_Equals_Equals_Token, .Equals_Greater_Than_Token)
	expect_kinds(t, "+ - * ** / % ++ -- << & | ^ ! ~ && || ? : @ ??",
		.Plus_Token, .Minus_Token, .Asterisk_Token, .Asterisk_Asterisk_Token, .Slash_Token,
		.Percent_Token, .Plus_Plus_Token, .Minus_Minus_Token, .Less_Than_Less_Than_Token,
		.Ampersand_Token, .Bar_Token, .Caret_Token, .Exclamation_Token, .Tilde_Token,
		.Ampersand_Ampersand_Token, .Bar_Bar_Token, .Question_Token, .Colon_Token,
		.At_Token, .Question_Question_Token)
	expect_kinds(t, "= += -= *= **= /= %= <<= &= |= ||= &&= ??= ^=",
		.Equals_Token, .Plus_Equals_Token, .Minus_Equals_Token, .Asterisk_Equals_Token,
		.Asterisk_Asterisk_Equals_Token, .Slash_Equals_Token, .Percent_Equals_Token,
		.Less_Than_Less_Than_Equals_Token, .Ampersand_Equals_Token, .Bar_Equals_Token,
		.Bar_Bar_Equals_Token, .Ampersand_Ampersand_Equals_Token,
		.Question_Question_Equals_Token, .Caret_Equals_Token)
}

@(test)
test_question_dot_before_digit :: proc(t: ^testing.T) {
	// `a?.5:b` is a conditional, not optional chaining.
	expect_kinds(t, "a?.5:b", .Identifier, .Question_Token, .Numeric_Literal, .Colon_Token, .Identifier)
}

@(test)
test_greater_than_is_scanned_alone :: proc(t: ^testing.T) {
	expect_kinds(t, ">>", .Greater_Than_Token, .Greater_Than_Token)

	cases := [?]struct{src: string, kind: ast.Kind}{
		{">", .Greater_Than_Token},
		{">=", .Greater_Than_Equals_Token},
		{">>", .Greater_Than_Greater_Than_Token},
		{">>=", .Greater_Than_Greater_Than_Equals_Token},
		{">>>", .Greater_Than_Greater_Than_Greater_Than_Token},
		{">>>=", .Greater_Than_Greater_Than_Greater_Than_Equals_Token},
	}
	for c in cases {
		s: Scanner
		init(&s, c.src)
		scan(&s)
		k := re_scan_greater_token(&s)
		testing.expectf(t, k == c.kind, "%q: expected %v, got %v", c.src, c.kind, k)
		testing.expect_value(t, token_text(&s), c.src)
		destroy(&s)
	}
}

@(test)
test_keywords_and_identifiers :: proc(t: ^testing.T) {
	expect_kinds(t, "const x = class extends Y implements Z {}",
		.Const_Keyword, .Identifier, .Equals_Token, .Class_Keyword, .Extends_Keyword,
		.Identifier, .Implements_Keyword, .Identifier, .Open_Brace_Token, .Close_Brace_Token)
	expect_kinds(t, "type T = keyof typeof x satisfies unknown",
		.Type_Keyword, .Identifier, .Equals_Token, .Key_Of_Keyword, .Type_Of_Keyword,
		.Identifier, .Satisfies_Keyword, .Unknown_Keyword)
	expect_kinds(t, "constructor instanceof $foo _bar Const", .Constructor_Keyword,
		.Instance_Of_Keyword, .Identifier, .Identifier, .Identifier)
	expect_single(t, "café", .Identifier, "café")
	expect_single(t, "变量", .Identifier, "变量")
}

@(test)
test_every_keyword_round_trips :: proc(t: ^testing.T) {
	for k in ast.FIRST_KEYWORD ..= ast.LAST_KEYWORD {
		text := ast.token_text(k)
		testing.expectf(t, text != "", "%v has no text", k)
		got, ok := ast.keyword_from_text(text)
		testing.expectf(t, ok && got == k, "%q maps to %v, want %v", text, got, k)
	}
}

@(test)
test_unicode_escape_identifier :: proc(t: ^testing.T) {
	expect_single(t, `abc`, .Identifier, "abc")
	expect_single(t, `a\u{62}c`, .Identifier, "abc")
	// An escaped keyword still scans as the keyword; the parser reports it.
	expect_single(t, `var`, .Var_Keyword, "var")
}

@(test)
test_private_identifier :: proc(t: ^testing.T) {
	expect_single(t, "#foo", .Private_Identifier, "#foo")
	expect_kinds(t, "this.#x", .This_Keyword, .Dot_Token, .Private_Identifier)
	expect_error(t, "# x", diag.Invalid_character.code)
}

@(test)
test_numbers :: proc(t: ^testing.T) {
	expect_single(t, "0", .Numeric_Literal, "0")
	expect_single(t, "123", .Numeric_Literal, "123")
	expect_single(t, "1_000_000", .Numeric_Literal, "1000000")
	expect_single(t, "1.5", .Numeric_Literal, "1.5")
	expect_single(t, ".5", .Numeric_Literal, "0.5")
	expect_single(t, "1e10", .Numeric_Literal, "10000000000")
	expect_single(t, "1E-7", .Numeric_Literal, "1e-7")
	expect_single(t, "1.50", .Numeric_Literal, "1.5")
	expect_single(t, "1e21", .Numeric_Literal, "1e+21")
	expect_single(t, "0.1e-6", .Numeric_Literal, "1e-7")
	expect_single(t, "9007199254740993", .Numeric_Literal, "9007199254740992")
	expect_single(t, "0x1fffffffffffff1", .Numeric_Literal, "144115188075855860")
	expect_single(t, "0xFF", .Numeric_Literal, "255")
	expect_single(t, "0b1010", .Numeric_Literal, "10")
	expect_single(t, "0o17", .Numeric_Literal, "15")
	expect_single(t, "123n", .Big_Int_Literal, "123n")
	expect_single(t, "0x1Fn", .Big_Int_Literal, "0x1fn")
	expect_single(t, "0b101n", .Big_Int_Literal, "5n")
	expect_single(t, "0o777777777777777777777n", .Big_Int_Literal, "9223372036854775807n")
}

@(test)
test_number_flags :: proc(t: ^testing.T) {
	s: Scanner
	defer destroy(&s)
	init(&s, "0o17 0x1 1_0 089")
	scan(&s); testing.expect(t, .Octal_Specifier in s.token_flags)
	scan(&s); testing.expect(t, .Hex_Specifier in s.token_flags)
	scan(&s); testing.expect(t, .Contains_Separator in s.token_flags)
	scan(&s); testing.expect(t, .Contains_Leading_Zero in s.token_flags)
	testing.expect_value(t, len(s.diagnostics), 1) // 089: decimals with leading zeros
}

@(test)
test_number_errors :: proc(t: ^testing.T) {
	expect_error(t, "1__0", diag.Multiple_consecutive_numeric_separators_are_not_permitted.code)
	expect_error(t, "1_", diag.Numeric_separators_are_not_allowed_here.code)
	expect_error(t, "0x;", diag.Hexadecimal_digit_expected.code)
	expect_error(t, "017", diag.Octal_literals_are_not_allowed_Use_the_syntax_0.code)
	expect_error(t, "1.5n", diag.A_bigint_literal_must_be_an_integer.code)
	expect_error(t, "1e5n", diag.A_bigint_literal_cannot_use_exponential_notation.code)
	expect_error(t, "0b2", diag.Binary_digit_expected.code)
	expect_error(t, "1e", diag.Digit_expected.code)
	expect_error(t, "3in[x]", diag.An_identifier_or_keyword_cannot_immediately_follow_a_numeric_literal.code)
}

@(test)
test_strings :: proc(t: ^testing.T) {
	expect_single(t, `"hello"`, .String_Literal, "hello")
	expect_single(t, `'it'`, .String_Literal, "it")
	expect_single(t, `"a\nb\tc"`, .String_Literal, "a\nb\tc")
	expect_single(t, `"\x41B\u{43}"`, .String_Literal, "ABC")
	expect_single(t, `"😀"`, .String_Literal, "😀")
	expect_single(t, `"\u{1F600}"`, .String_Literal, "😀")
	expect_single(t, `"\'\"\\"`, .String_Literal, "'\"\\")
	expect_single(t, "\"a\\\nb\"", .String_Literal, "ab")
	expect_single(t, `"\0"`, .String_Literal, "\x00")
	expect_error(t, `"\101"`, diag.Octal_escape_sequences_are_not_allowed_Use_the_syntax_0.code)
	expect_single(t, `"中文"`, .String_Literal, "中文")
}

@(test)
test_string_errors :: proc(t: ^testing.T) {
	expect_error(t, `"abc`, diag.Unterminated_string_literal.code)
	expect_error(t, "\"abc\nd\"", diag.Unterminated_string_literal.code)
	expect_error(t, `"\u{110000}"`, diag.An_extended_Unicode_escape_value_must_be_between_0x0_and_0x10FFFF_inclusive.code)
	expect_error(t, `"\u{41"`, diag.Unterminated_Unicode_escape_sequence.code)
	expect_error(t, `"\xZ"`, diag.Hexadecimal_digit_expected.code)
}

@(test)
test_template_literals :: proc(t: ^testing.T) {
	expect_single(t, "`plain`", .No_Substitution_Template_Literal, "plain")
	expect_single(t, "`a\r\nb`", .No_Substitution_Template_Literal, "a\nb")

	s: Scanner
	defer destroy(&s)
	init(&s, "`a${x}b${y}c`")
	testing.expect_value(t, scan(&s), ast.Kind.Template_Head)
	testing.expect_value(t, s.token_value, "a")
	testing.expect_value(t, scan(&s), ast.Kind.Identifier)
	testing.expect_value(t, scan(&s), ast.Kind.Close_Brace_Token)
	testing.expect_value(t, re_scan_template_token(&s, false), ast.Kind.Template_Middle)
	testing.expect_value(t, s.token_value, "b")
	testing.expect_value(t, scan(&s), ast.Kind.Identifier)
	testing.expect_value(t, scan(&s), ast.Kind.Close_Brace_Token)
	testing.expect_value(t, re_scan_template_token(&s, false), ast.Kind.Template_Tail)
	testing.expect_value(t, s.token_value, "c")
	testing.expect_value(t, scan(&s), ast.Kind.End_Of_File)
	testing.expect_value(t, len(s.diagnostics), 0)
}

@(test)
test_tagged_template_invalid_escape :: proc(t: ^testing.T) {
	s: Scanner
	defer destroy(&s)
	// Untagged: `\u` without digits is an error.
	init(&s, "`\\u`")
	scan(&s)
	testing.expect(t, .Contains_Invalid_Escape in s.token_flags)
	testing.expect_value(t, len(s.diagnostics), 0) // scan() is lenient; parser rescans

	// Rescanning as untagged reports the error.
	re_scan_template_token(&s, false)
	testing.expect_value(t, len(s.diagnostics), 1)
}

@(test)
test_unterminated_template :: proc(t: ^testing.T) {
	expect_error(t, "`abc", diag.Unterminated_template_literal.code)
}

@(test)
test_regex_rescan :: proc(t: ^testing.T) {
	cases := [?]struct{src, want: string}{
		{`/abc/`, `/abc/`},
		{`/a\/b/gi`, `/a\/b/gi`},
		{`/[/]+/u`, `/[/]+/u`},
		{`/=x/`, `/=x/`},
	}
	for c in cases {
		s: Scanner
		init(&s, c.src)
		scan(&s)
		k := re_scan_slash_token(&s)
		testing.expectf(t, k == .Regular_Expression_Literal, "%q: got %v", c.src, k)
		testing.expect_value(t, s.token_value, c.want)
		testing.expect_value(t, scan(&s), ast.Kind.End_Of_File)
		destroy(&s)
	}
	expect_error_regex :: proc(t: ^testing.T, src: string) {
		s: Scanner
		defer destroy(&s)
		init(&s, src)
		scan(&s)
		re_scan_slash_token(&s)
		testing.expect(t, .Unterminated in s.token_flags)
		testing.expect_value(t, len(s.diagnostics), 1)
	}
	expect_error_regex(t, "/abc")
	expect_error_regex(t, "/abc\n/")
}

@(test)
test_comments_and_trivia :: proc(t: ^testing.T) {
	expect_kinds(t, "a // comment\nb /* block */ c", .Identifier, .Identifier, .Identifier)

	s: Scanner
	defer destroy(&s)
	toks := scan_all(&s, "#!/usr/bin/env node\na /* x */\n// y\n", false)
	kinds := [?]ast.Kind{
		.Shebang_Trivia, .New_Line_Trivia, .Identifier, .Whitespace_Trivia,
		.Multi_Line_Comment_Trivia, .New_Line_Trivia, .Single_Line_Comment_Trivia,
		.New_Line_Trivia,
	}
	if testing.expect_value(t, len(toks), len(kinds)) {
		for tok, i in toks {
			testing.expectf(t, tok.kind == kinds[i], "token %d: %v want %v", i, tok.kind, kinds[i])
		}
	}
	expect_error(t, "/* never closed", diag.Asterisk_Slash_expected.code)
}

@(test)
test_preceding_line_break :: proc(t: ^testing.T) {
	s: Scanner
	defer destroy(&s)
	init(&s, "a\nb /*\n*/ c d")
	scan(&s); testing.expect(t, !has_preceding_line_break(&s))
	scan(&s); testing.expect(t, has_preceding_line_break(&s))
	scan(&s); testing.expect(t, has_preceding_line_break(&s)) // via multi-line comment
	scan(&s); testing.expect(t, !has_preceding_line_break(&s))
}

@(test)
test_jsdoc_flag :: proc(t: ^testing.T) {
	s: Scanner
	defer destroy(&s)
	init(&s, "/** doc */ a /**/ b")
	scan(&s); testing.expect(t, .Preceding_JSDoc_Comment in s.token_flags)
	scan(&s); testing.expect(t, .Preceding_JSDoc_Comment not_in s.token_flags)
}

@(test)
test_conflict_markers :: proc(t: ^testing.T) {
	src := "<<<<<<< HEAD\na\n=======\nb\n>>>>>>> branch\n"
	expect_error(t, src, diag.Merge_conflict_marker_encountered.code)
	s: Scanner
	defer destroy(&s)
	toks := scan_all(&s, src)
	// The '=======' section up to '>>>>>>>' is skipped, so only `a` survives.
	testing.expect_value(t, len(toks), 1)
	if len(toks) == 1 { testing.expect_value(t, toks[0].text, "a") }
}

@(test)
test_invalid_character :: proc(t: ^testing.T) {
	expect_error(t, "a ¬ b", diag.Invalid_character.code)
	expect_error(t, "x #!y", diag.can_only_be_used_at_the_start_of_a_file.code)
}

@(test)
test_jsx_less_than_slash :: proc(t: ^testing.T) {
	s: Scanner
	defer destroy(&s)
	init(&s, "</div>", variant = .JSX)
	testing.expect_value(t, scan(&s), ast.Kind.Less_Than_Slash_Token)
	destroy(&s)
	init(&s, "</div>")
	testing.expect_value(t, scan(&s), ast.Kind.Less_Than_Token)
}

@(test)
test_look_ahead_restores_state :: proc(t: ^testing.T) {
	s: Scanner
	defer destroy(&s)
	init(&s, "a b c")
	scan(&s)
	next := look_ahead(&s, proc(s: ^Scanner) -> ast.Kind {
		scan(s)
		return scan(s)
	})
	testing.expect_value(t, next, ast.Kind.Identifier)
	testing.expect_value(t, token_text(&s), "a")
	scan(&s)
	testing.expect_value(t, token_text(&s), "b")
}

@(test)
test_positions_are_byte_offsets :: proc(t: ^testing.T) {
	s: Scanner
	defer destroy(&s)
	init(&s, "  変数 = 1")
	scan(&s)
	testing.expect_value(t, s.full_start, 0)
	testing.expect_value(t, s.token_start, 2)
	testing.expect_value(t, s.pos, 2 + len("変数"))
}
