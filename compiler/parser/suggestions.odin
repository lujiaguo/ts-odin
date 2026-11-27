package parser

import "core:strings"
import "core:unicode"

import "../ast"
import diag "../diagnostics"
import "../scanner"

// Keywords (longer than two characters) offered as spelling suggestions, in
// TypeScript's textToKeywordObj order (ties go to the first).
@(private)
VIABLE_KEYWORD_SUGGESTIONS := [?]string{
	"abstract", "accessor", "any", "asserts", "assert", "bigint", "boolean", "break", "case", "catch",
	"class", "continue", "const", "constructor", "debugger", "declare", "default", "defer", "delete",
	"else", "enum", "export", "extends", "false", "finally", "for", "from", "function", "get",
	"implements", "import", "infer", "instanceof", "interface", "intrinsic", "keyof", "let", "module",
	"namespace", "never", "new", "null", "number", "object", "package", "private", "protected",
	"public", "override", "out", "readonly", "require", "global", "return", "satisfies", "set",
	"static", "string", "super", "switch", "symbol", "this", "throw", "true", "try", "type", "typeof",
	"undefined", "unique", "unknown", "using", "var", "void", "while", "with", "yield", "async", "await",
}

// get_spelling_suggestion is TypeScript's getSpellingSuggestion.
get_spelling_suggestion :: proc(name: string, candidates: []string) -> (string, bool) {
	name_runes := utf16_units(name)
	n := len(name_runes)
	maximum_length_difference := max(2, int(f64(n) * 0.34))
	best_distance := f64(int(f64(n) * 0.4) + 1)
	best := ""
	found := false
	for candidate in candidates {
		c := utf16_units(candidate)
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

@(private)
utf16_units :: proc(s: string) -> []rune {
	out := make([dynamic]rune, 0, len(s), context.temp_allocator)
	for r in s { append(&out, r) }
	return out[:]
}

@(private)
levenshtein_with_max :: proc(s1, s2: []rune, max_distance: f64) -> (f64, bool) {
	previous := make([]f64, len(s2) + 1, context.temp_allocator)
	current := make([]f64, len(s2) + 1, context.temp_allocator)
	big := max_distance + 0.01
	for i in 0 ..= len(s2) { previous[i] = f64(i) }
	for i in 1 ..= len(s1) {
		c1 := s1[i - 1]
		min_j := int(f64(i) > max_distance ? ceil(f64(i) - max_distance) : 1)
		max_j := int(f64(len(s2)) > max_distance + f64(i) ? floor(max_distance + f64(i)) : f64(len(s2)))
		current[0] = f64(i)
		col_min := f64(i)
		for j in 1 ..< min_j { current[j] = big }
		for j in min_j ..= max_j {
			substitution := unicode.to_lower(c1) == unicode.to_lower(s2[j - 1]) ? previous[j - 1] + 0.1 : previous[j - 1] + 2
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

@(private)
ceil :: proc(x: f64) -> f64 {
	i := f64(int(x))
	return i < x ? i + 1 : i
}

@(private)
floor :: proc(x: f64) -> f64 {
	i := f64(int(x))
	return i > x ? i - 1 : i
}

@(private)
get_space_suggestion :: proc(expression_text: string) -> (string, bool) {
	for keyword in VIABLE_KEYWORD_SUGGESTIONS {
		if len(expression_text) > len(keyword) + 2 && strings.has_prefix(expression_text, keyword) {
			return strings.concatenate({keyword, " ", expression_text[len(keyword):]}, context.temp_allocator), true
		}
	}
	return "", false
}

// parse_error_for_missing_semicolon_after gives a better message than the
// generic "';' expected" for common mistakes (TypeScript's
// parseErrorForMissingSemicolonAfter).
parse_error_for_missing_semicolon_after :: proc(p: ^Parser, node: ^Node) {
	if node.kind == .Tagged_Template_Expression {
		template := node.data.(ast.Tagged_Template).template
		start := scanner.skip_trivia(p.s.text, template.pos)
		error_at(p, start, template.end - start, diag.Module_declaration_names_may_only_use_or_quoted_strings)
		return
	}
	expression_text := node.kind == .Identifier ? ast.identifier_text(node) : ""
	if expression_text == "" || !scanner.is_identifier_text(expression_text) {
		error_at_current_token(p, diag._0_expected, ";")
		return
	}
	pos := scanner.skip_trivia(p.s.text, node.pos)
	switch expression_text {
	case "const", "let", "var":
		error_at(p, pos, node.end - pos, diag.Variable_declaration_not_allowed_at_this_location)
		return
	case "declare":
		return
	case "interface":
		parse_error_for_invalid_name(p, diag.Interface_name_cannot_be_0, diag.Interface_must_be_given_a_name, .Open_Brace_Token)
		return
	case "is":
		error_at(p, pos, p.s.token_start - pos, diag.A_type_predicate_is_only_allowed_in_return_type_position_for_functions_and_methods)
		return
	case "module", "namespace":
		parse_error_for_invalid_name(p, diag.Namespace_name_cannot_be_0, diag.Namespace_must_be_given_a_name, .Open_Brace_Token)
		return
	case "type":
		parse_error_for_invalid_name(p, diag.Type_alias_name_cannot_be_0, diag.Type_alias_must_be_given_a_name, .Equals_Token)
		return
	}
	suggestion, ok := get_spelling_suggestion(expression_text, VIABLE_KEYWORD_SUGGESTIONS[:])
	if !ok { suggestion, ok = get_space_suggestion(expression_text) }
	if ok {
		error_at(p, pos, node.end - pos, diag.Unknown_keyword_or_identifier_Did_you_mean_0, strings.clone(suggestion, p.allocator))
		return
	}
	if token(p) == .Unknown { return }
	error_at(p, pos, node.end - pos, diag.Unexpected_keyword_or_identifier)
}

@(private)
parse_error_for_invalid_name :: proc(p: ^Parser, name_diagnostic, blank_diagnostic: diag.Message, token_if_blank_name: Kind) {
	if token(p) == token_if_blank_name {
		error_at_current_token(p, blank_diagnostic)
	} else {
		error_at_current_token(p, name_diagnostic, strings.clone(p.s.token_value, p.allocator))
	}
}
