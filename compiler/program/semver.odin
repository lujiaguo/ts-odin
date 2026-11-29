package program

import "core:strconv"
import "core:strings"

// A port of TS semver.ts (Version / VersionRange), used for package.json
// "typesVersions" and "types@<range>" export conditions.

TS_VERSION :: "5.9.3"

Version :: struct {
	major, minor, patch: int,
	prerelease:          []string,
}

Comparator :: struct {
	op:      string, // "<" | "<=" | ">" | ">=" | "="
	operand: Version,
}

@(private = "file")
is_digits :: proc(s: string) -> bool {
	if len(s) == 0 { return false }
	for ch in transmute([]u8)s { if ch < '0' || ch > '9' { return false } }
	return true
}

// numeric part: 0 | [1-9]\d*
@(private = "file")
is_numeric_identifier :: proc(s: string) -> bool {
	return is_digits(s) && (s == "0" || s[0] != '0')
}

@(private = "file")
is_ident_chars :: proc(s: string, allow_dot: bool) -> bool {
	if len(s) == 0 { return false }
	for ch in transmute([]u8)s {
		ok := ch >= '0' && ch <= '9' || ch >= 'a' && ch <= 'z' || ch >= 'A' && ch <= 'Z' || ch == '-' || allow_dot && ch == '.'
		if !ok { return false }
	}
	return true
}

@(private = "file")
is_wildcard :: proc(part: string) -> bool { return part == "*" || part == "x" || part == "X" }

// split_version_text: "<a>.<b>.<c>-<pre>+<build>" into its pieces (any of
// the trailing parts may be missing). Returns false on a malformed shape.
@(private = "file")
split_version_text :: proc(text: string, allow_wildcards: bool) -> (major, minor, patch, pre, build: string, ok: bool) {
	rest := text
	if i := strings.index_byte(rest, '+'); i >= 0 { build = rest[i + 1:]; rest = rest[:i]; if build == "" { return } }
	parts: [3]string
	n := 0
	// the prerelease starts at the first '-' after the third numeric part
	for n < 3 {
		end := 0
		for end < len(rest) && rest[end] != '.' && rest[end] != '-' { end += 1 }
		parts[n] = rest[:end]
		n += 1
		rest = rest[end:]
		if len(rest) == 0 { break }
		if rest[0] == '-' {
			if n != 3 { return }
			pre = rest[1:]
			if pre == "" { return }
			rest = ""
			break
		}
		rest = rest[1:] // '.'
		if n == 3 { return }
		if len(rest) == 0 { return }
	}
	if len(rest) > 0 { return }
	if build != "" && n != 3 { return }
	for i in 0 ..< n {
		p := parts[i]
		if allow_wildcards && len(p) == 1 && (is_wildcard(p) || p == "0") { continue }
		if !is_numeric_identifier(p) { return }
	}
	return parts[0], parts[1], parts[2], pre, build, true
}

@(private = "file")
prerelease_valid :: proc(pre: string) -> bool {
	for part in strings.split(pre, ".", context.temp_allocator) {
		if part == "" { return false }
		if is_digits(part) { if !is_numeric_identifier(part) { return false }; continue }
		if !is_ident_chars(part, false) { return false }
	}
	return true
}

@(private = "file")
build_valid :: proc(build: string) -> bool {
	for part in strings.split(build, ".", context.temp_allocator) {
		if !is_ident_chars(part, false) { return false }
	}
	return true
}

version_try_parse :: proc(text: string) -> (Version, bool) {
	major, minor, patch, pre, build, ok := split_version_text(text, false)
	if !ok { return {}, false }
	if pre != "" && !prerelease_valid(pre) { return {}, false }
	if build != "" && !build_valid(build) { return {}, false }
	v: Version
	v.major, _ = strconv.parse_int(major)
	if minor != "" { v.minor, _ = strconv.parse_int(minor) }
	if patch != "" { v.patch, _ = strconv.parse_int(patch) }
	if pre != "" { v.prerelease = strings.split(pre, ".") }
	return v, true
}

@(private = "file")
compare_int :: proc(a, b: int) -> int { return a < b ? -1 : a > b ? 1 : 0 }

@(private = "file")
compare_prerelease :: proc(left, right: []string) -> int {
	if len(left) == 0 { return len(right) == 0 ? 0 : 1 }
	if len(right) == 0 { return -1 }
	for i in 0 ..< min(len(left), len(right)) {
		l, r := left[i], right[i]
		if l == r { continue }
		ln, rn := is_numeric_identifier(l), is_numeric_identifier(r)
		if ln || rn {
			if ln != rn { return ln ? -1 : 1 }
			a, _ := strconv.parse_int(l)
			b, _ := strconv.parse_int(r)
			if c := compare_int(a, b); c != 0 { return c }
		} else {
			if c := strings.compare(l, r); c != 0 { return c < 0 ? -1 : 1 }
		}
	}
	return compare_int(len(left), len(right))
}

version_compare :: proc(a, b: Version) -> int {
	if c := compare_int(a.major, b.major); c != 0 { return c }
	if c := compare_int(a.minor, b.minor); c != 0 { return c }
	if c := compare_int(a.patch, b.patch); c != 0 { return c }
	return compare_prerelease(a.prerelease, b.prerelease)
}

@(private = "file")
version_increment :: proc(v: Version, field: enum { Major, Minor, Patch }) -> Version {
	switch field {
	case .Major: return {v.major + 1, 0, 0, nil}
	case .Minor: return {v.major, v.minor + 1, 0, nil}
	case .Patch: return {v.major, v.minor, v.patch + 1, nil}
	}
	return v
}

@(private = "file")
with_prerelease_zero :: proc(v: Version) -> Version {
	r := v
	r.prerelease = []string{"0"}
	return r
}

Partial :: struct {
	version:             Version,
	major, minor, patch: string,
}

@(private = "file")
parse_partial :: proc(text: string) -> (Partial, bool) {
	major, minor, patch, pre, build, ok := split_version_text(text, true)
	if !ok { return {}, false }
	if pre != "" && !is_ident_chars(pre, true) { return {}, false }
	if build != "" && !is_ident_chars(build, true) { return {}, false }
	if minor == "" { minor = "*" }
	if patch == "" { patch = "*" }
	v: Version
	if !is_wildcard(major) { v.major, _ = strconv.parse_int(major) }
	if !is_wildcard(major) && !is_wildcard(minor) { v.minor, _ = strconv.parse_int(minor) }
	if !is_wildcard(major) && !is_wildcard(minor) && !is_wildcard(patch) { v.patch, _ = strconv.parse_int(patch) }
	if pre != "" { v.prerelease = strings.split(pre, ".") }
	return {v, major, minor, patch}, true
}

@(private = "file")
parse_hyphen :: proc(left, right: string, comparators: ^[dynamic]Comparator) -> bool {
	l, lok := parse_partial(left)
	if !lok { return false }
	r, rok := parse_partial(right)
	if !rok { return false }
	if !is_wildcard(l.major) { append(comparators, Comparator{">=", l.version}) }
	if !is_wildcard(r.major) {
		if is_wildcard(r.minor) {
			append(comparators, Comparator{"<", version_increment(r.version, .Major)})
		} else if is_wildcard(r.patch) {
			append(comparators, Comparator{"<", version_increment(r.version, .Minor)})
		} else {
			append(comparators, Comparator{"<=", r.version})
		}
	}
	return true
}

@(private = "file")
parse_comparator :: proc(op, text: string, comparators: ^[dynamic]Comparator) -> bool {
	r, ok := parse_partial(text)
	if !ok { return false }
	v := r.version
	if !is_wildcard(r.major) {
		switch op {
		case "~":
			append(comparators, Comparator{">=", v})
			append(comparators, Comparator{"<", version_increment(v, is_wildcard(r.minor) ? .Major : .Minor)})
		case "^":
			append(comparators, Comparator{">=", v})
			field := v.major > 0 || is_wildcard(r.minor) ? 0 : v.minor > 0 || is_wildcard(r.patch) ? 1 : 2
			append(comparators, Comparator{"<", version_increment(v, field == 0 ? .Major : field == 1 ? .Minor : .Patch)})
		case "<", ">=":
			append(comparators, Comparator{op, is_wildcard(r.minor) || is_wildcard(r.patch) ? with_prerelease_zero(v) : v})
		case "<=", ">":
			nop := op == "<=" ? "<" : ">="
			if is_wildcard(r.minor) {
				append(comparators, Comparator{nop, with_prerelease_zero(version_increment(v, .Major))})
			} else if is_wildcard(r.patch) {
				append(comparators, Comparator{nop, with_prerelease_zero(version_increment(v, .Minor))})
			} else {
				append(comparators, Comparator{op, v})
			}
		case "=", "":
			if is_wildcard(r.minor) || is_wildcard(r.patch) {
				append(comparators, Comparator{">=", with_prerelease_zero(v)})
				append(comparators, Comparator{"<", with_prerelease_zero(version_increment(v, is_wildcard(r.minor) ? .Major : .Minor))})
			} else {
				append(comparators, Comparator{"=", v})
			}
		case:
			return false
		}
	} else if op == "<" || op == ">" {
		append(comparators, Comparator{"<", Version{0, 0, 0, []string{"0"}}})
	}
	return true
}

@(private = "file")
is_range_word :: proc(s: string) -> bool {
	if len(s) == 0 { return false }
	for ch in transmute([]u8)s {
		ok := ch >= '0' && ch <= '9' || ch >= 'a' && ch <= 'z' || ch >= 'A' && ch <= 'Z' || ch == '-' || ch == '+' || ch == '.' || ch == '*'
		if !ok { return false }
	}
	return true
}

// version_range_try_parse: TS parseRange (alternatives of comparator sets).
version_range_try_parse :: proc(text: string) -> ([][]Comparator, bool) {
	alternatives := make([dynamic][]Comparator)
	for range_ in strings.split(strings.trim_space(text), "||") {
		if range_ == "" { continue }
		comparators := make([dynamic]Comparator)
		r := strings.trim_space(range_)
		// hyphen range: "a - b"
		handled := false
		if i := strings.index(r, " - "); i >= 0 {
			left := strings.trim_space(r[:i])
			right := strings.trim_space(r[i + 3:])
			if is_range_word(left) && is_range_word(right) {
				if !parse_hyphen(left, right, &comparators) { return nil, false }
				handled = true
			}
		}
		if !handled {
			for simple in strings.fields(r) {
				s := strings.trim_space(simple)
				op := ""
				if strings.has_prefix(s, "<=") || strings.has_prefix(s, ">=") {
					op = s[:2]
				} else if len(s) > 0 && strings.index_byte("~^<>=", s[0]) >= 0 {
					op = s[:1]
				}
				word := strings.trim_left_space(s[len(op):])
				if !is_range_word(word) || !parse_comparator(op, word, &comparators) { return nil, false }
			}
		}
		append(&alternatives, comparators[:])
	}
	return alternatives[:], true
}

@(private = "file")
test_comparator :: proc(v: Version, op: string, operand: Version) -> bool {
	cmp := version_compare(v, operand)
	switch op {
	case "<": return cmp < 0
	case "<=": return cmp <= 0
	case ">": return cmp > 0
	case ">=": return cmp >= 0
	case "=": return cmp == 0
	}
	return false
}

version_range_test :: proc(alternatives: [][]Comparator, v: Version) -> bool {
	if len(alternatives) == 0 { return true }
	outer: for alt in alternatives {
		for c in alt {
			if !test_comparator(v, c.op, c.operand) { continue outer }
		}
		return true
	}
	return false
}

// version_range_matches_compiler: VersionRange.tryParse(key)?.test(version).
version_range_matches_compiler :: proc(text: string) -> (matches: bool, valid: bool) {
	r, ok := version_range_try_parse(text)
	if !ok { return false, false }
	v, _ := version_try_parse(TS_VERSION)
	return version_range_test(r, v), true
}
