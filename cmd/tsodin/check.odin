package main

// `tsodin test <libdir> <file>`: type-checks a conformance-style test file
// and prints its diagnostics in the format of tools/ref_check.js.

import "core:fmt"
import "core:os"
import "core:path/slashpath"
import "core:slice"
import "core:strings"

import "../../compiler/ast"
import "../../compiler/checker"
import "../../compiler/core"
import "../../compiler/program"
import "../../compiler/utils"
import diag "../../compiler/diagnostics"

Test_Unit :: struct {
	name, content: string,
}

Test_Host :: struct {
	files:  map[string]string,
	dirs:   map[string]struct{},
	libdir: string,
}

@(private="file")
parse_directive :: proc(line: string) -> (key, value: string, ok: bool) {
	// /^\/\/\s*@(\w+)\s*:\s*(.*)$/
	s := line
	if !strings.has_prefix(s, "//") { return }
	s = strings.trim_left_space(s[2:])
	if !strings.has_prefix(s, "@") { return }
	s = s[1:]
	i := 0
	for i < len(s) && (s[i] == '_' || (s[i] >= 'a' && s[i] <= 'z') || (s[i] >= 'A' && s[i] <= 'Z') || (s[i] >= '0' && s[i] <= '9')) { i += 1 }
	if i == 0 { return }
	key = s[:i]
	s = strings.trim_left_space(s[i:])
	if !strings.has_prefix(s, ":") { return }
	value = strings.trim_space(s[1:])
	return key, value, true
}

parse_test :: proc(file_name, text: string) -> (units: [dynamic]Test_Unit, options: map[string]string) {
	lines := strings.split_lines(text)
	name: Maybe(string)
	content: Maybe(string)
	for raw in lines {
		line := strings.trim_right(raw, "\r")
		if key, value, ok := parse_directive(line); ok {
			k := strings.to_lower(key)
			if k != "filename" { options[k] = value; continue }
			if n, has := name.?; has {
				c, _ := content.?
				append(&units, Test_Unit{n, c})
			}
			name = value
			content = nil
			continue
		}
		if c, has := content.?; has { content = strings.concatenate({c, "\n", line}) } else { content = line }
	}
	n, has := name.?
	if !has { n = slashpath.base(file_name) }
	c, _ := content.?
	append(&units, Test_Unit{n, c})
	return
}

@(private="file")
host_read :: proc(user: rawptr, path: string) -> (string, bool) {
	h := cast(^Test_Host)user
	if t, ok := h.files[path]; ok { return t, true }
	if strings.has_prefix(path, "/.lib/") {
		data, ok := os.read_entire_file(strings.concatenate({h.libdir, "/", path[6:]}))
		if ok { return string(data), true }
	}
	return "", false
}

@(private="file")
host_exists :: proc(user: rawptr, path: string) -> bool {
	_, ok := host_read(user, path)
	return ok
}

@(private="file")
host_dir_exists :: proc(user: rawptr, path: string) -> bool {
	h := cast(^Test_Host)user
	d := strings.trim_right(path, "/")
	if d == "" { d = "/" }
	if d in h.dirs { return true }
	return strings.has_prefix(path, "/.lib")
}

host_get_directories :: proc(user: rawptr, path: string) -> []string {
	// the reference harness host's getDirectories returns [] (no automatic
	// type directive inclusion)
	if true { return nil }
	h := cast(^Test_Host)user
	base := strings.trim_right(path, "/")
	out := make([dynamic]string)
	for d in h.dirs {
		if len(d) <= len(base) + 1 || !strings.has_prefix(d, base) || d[len(base)] != '/' { continue }
		rest := d[len(base) + 1:]
		if strings.index_byte(rest, '/') >= 0 { continue }
		append(&out, rest)
	}
	slice.sort(out[:])
	return out[:]
}

@(private="file")
escape_message :: proc(s: string) -> string {
	b := strings.builder_make()
	for ch in s {
		switch ch {
		case '\\': strings.write_string(&b, "\\\\")
		case '\n': strings.write_string(&b, "\\n")
		case: strings.write_rune(&b, ch)
		}
	}
	return strings.to_string(b)
}

@(private="file")
is_root_name :: proc(name: string) -> bool {
	for ext in ([]string{".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"}) {
		if strings.has_suffix(name, ext) { return true }
	}
	return false
}

// filter_by_comment_directives: TS getDiagnosticsWithPrecedingDirectives
// plus unused `@ts-expect-error` reports.
@(private="file")
filter_by_comment_directives :: proc(sf: ^ast.Source_File, diags: []^diag.Diagnostic) -> [dynamic]^diag.Diagnostic {
	out := make([dynamic]^diag.Diagnostic)
	if len(sf.comment_directives) == 0 {
		append(&out, ..diags)
		return out
	}
	starts := utils.compute_line_starts(sf.text)
	line_of :: proc(starts: []int, pos: int) -> int {
		lo, hi := 0, len(starts) - 1
		for lo < hi {
			mid := (lo + hi + 1) / 2
			if starts[mid] <= pos { lo = mid } else { hi = mid - 1 }
		}
		return lo
	}
	directive_at := make(map[int]int) // line -> directive index
	used := make([]bool, len(sf.comment_directives))
	for d, i in sf.comment_directives { directive_at[line_of(starts[:], d.pos)] = i }
	for d in diags {
		if !d.has_file { append(&out, d); continue }
		line := line_of(starts[:], d.start) - 1
		suppressed := false
		for line >= 0 {
			if i, ok := directive_at[line]; ok {
				used[i] = true
				suppressed = true
				break
			}
			end := line + 1 < len(starts) ? starts[line + 1] : len(sf.text)
			text := strings.trim_space(sf.text[starts[line]:end])
			if text != "" && !strings.has_prefix(text, "//") { break }
			line -= 1
		}
		if !suppressed { append(&out, d) }
	}
	for d, i in sf.comment_directives {
		if d.kind == .Expect_Error && !used[i] {
			nd := new(diag.Diagnostic)
			nd.message = diag.Unused_ts_expect_error_directive
			nd.start = d.pos
			nd.length = d.end - d.pos
			nd.file = sf
			nd.has_file = true
			append(&out, nd)
		}
	}
	return out
}

load_test_program :: proc(libdir, file_name: string, forced: map[string]string = nil) -> (^program.Program, ^core.Compiler_Options, bool) {
	data, ok := os.read_entire_file(file_name)
	if !ok { return nil, nil, false }
	units, raw_options := parse_test(file_name, string(data))
	for k, v in forced { if v == "" { delete_key(&raw_options, k) } else { raw_options[k] = v } }
	options := new(core.Compiler_Options)
	for k, v in raw_options {
		value := v
		if strings.index_byte(value, ',') >= 0 {
			// lists keep all entries; enum options take the first
			if !core.set_option(options, k, value) {
				value = strings.trim_space(strings.split(value, ",")[0])
				core.set_option(options, k, value)
			}
		} else {
			core.set_option(options, k, value)
		}
	}
	h := new(Test_Host)
	h.libdir = libdir
	h.dirs["/"] = {}
	roots := make([dynamic]string)
	for u in units {
		name := u.name
		if !strings.has_prefix(name, "/") { name = strings.concatenate({"/", name}) }
		name = slashpath.clean(name)
		h.files[name] = u.content
		d := slashpath.dir(name)
		for !(d in h.dirs) {
			h.dirs[d] = {}
			d = slashpath.dir(d)
		}
		if is_root_name(name) { append(&roots, name) }
	}
	host := program.Host{
		read_file = host_read,
		file_exists = host_exists,
		directory_exists = host_dir_exists,
		get_directories = host_get_directories,
		user = h,
		current_directory = "/",
		default_lib_location = "/.lib",
	}
	p := program.create_program(roots[:], options, host)
	if os.get_env("TSODIN_DEBUG") != "" { for f in p.files { fmt.eprintln(f.file_name) } }
	return p, options, true
}

// getSemanticDiagnostics for one file: bind, program and checker
// diagnostics, filtered by `@ts-ignore` / `@ts-expect-error` comments.
collect_semantic_diagnostics :: proc(p: ^program.Program, c: ^checker.Checker, sf: ^ast.Source_File, no_emit: bool) -> [dynamic]^diag.Diagnostic {
	all := make([dynamic]^diag.Diagnostic)
	if !sf.is_declaration_file && checker.is_plain_js_file(sf, c.options.check_js) {
		for &bd in sf.bind_diagnostics {
			if !checker.is_plain_js_error(diag.code(bd)) { continue }
			nd := new(diag.Diagnostic)
			nd^ = bd
			nd.file = sf
			nd.has_file = true
			append(&all, nd)
		}
		for d in checker.get_diagnostics(c, sf) {
			if !checker.is_plain_js_error(diag.code(d^)) { continue }
			if d.skipped_on == "noEmit" && no_emit { continue }
			append(&all, d)
		}
		if pds, ok := p.file_diagnostics[sf]; ok {
			for pd in pds {
				nd := new(diag.Diagnostic)
				nd^ = pd
				append(&all, nd)
			}
		}
		return all
	}
	for &bd in sf.bind_diagnostics {
		nd := new(diag.Diagnostic)
		nd^ = bd
		nd.file = sf
		nd.has_file = true
		append(&all, nd)
	}
	if pds, ok := p.file_diagnostics[sf]; ok {
		for pd in pds {
			nd := new(diag.Diagnostic)
			nd^ = pd
			append(&all, nd)
		}
	}
	for d in checker.get_diagnostics(c, sf) {
		if d.skipped_on == "noEmit" && no_emit { continue }
		append(&all, d)
	}
	if sf.is_js {
		for &jd in sf.jsdoc_diagnostics {
			nd := new(diag.Diagnostic)
			nd^ = jd
			nd.file = sf
			nd.has_file = true
			append(&all, nd)
		}
	}
	return filter_by_comment_directives(sf, all[:])
}

run_test :: proc(libdir, file_name: string) -> string {
	p, options, ok := load_test_program(libdir, file_name)
	if !ok { return fmt.aprintf("crash cannot read %s\n", file_name) }
	c := checker.create_checker(p)

	b := strings.builder_make()
	for &d in p.diagnostics {
		fmt.sbprintf(&b, "- %d %s\n", diag.code(d), escape_message(diag.flatten(d)))
	}
	for d in checker.get_global_diagnostics(c) {
		fmt.sbprintf(&b, "- %d %s\n", diag.code(d^), escape_message(diag.flatten(d^)))
	}
	no_emit := core.is_true(options.no_emit)
	for sf in p.files {
		if strings.has_prefix(sf.file_name, "/.lib/") { continue }
		if checker.skip_type_checking(c, sf) { continue }
		filtered := collect_semantic_diagnostics(p, c, sf, no_emit)
		for d in checker.sort_and_deduplicate(filtered[:]) {
			if !d.has_file {
				fmt.sbprintf(&b, "%s %d undefined NaN %s\n", sf.file_name, diag.code(d^), escape_message(diag.flatten(d^)))
				continue
			}
			fmt.sbprintf(&b, "%s %d %d %d %s\n", sf.file_name, diag.code(d^), d.start, d.length, escape_message(diag.flatten(d^)))
		}
	}
	return strings.to_string(b)
}

