package config

import "core:fmt"
import "core:os"
import "core:slice"
import "core:strings"

import "../ast"
import "../core"
import "../parser"
import "../program"
import diag "../diagnostics"

// commandLineParser.ts: command-line and tsconfig.json parsing into
// Compiler_Options plus the list of root file names.

Parsed_Command_Line :: struct {
	options:      ^core.Compiler_Options,
	file_names:   [dynamic]string,
	errors:       [dynamic]diag.Diagnostic,
	// raw command-line-only switches tsodin handles itself
	set_options:  map[string]bool, // camelCase names given on the command line
}

Config_File :: struct {
	path:        string,
	source:      ^ast.Source_File, // holds the text so diagnostics can be located
	json:        ^Json_Value,
	options:     ^core.Compiler_Options,
	set_options: map[string]bool,
	files:       Maybe([dynamic]string),
	include:     Maybe([dynamic]string),
	exclude:     Maybe([dynamic]string),
	// directory that files/include/exclude are relative to (the config that declared them)
	files_base, include_base, exclude_base: string,
	files_node:  ^Json_Value,
	errors:      [dynamic]diag.Diagnostic,
}

find_option :: proc(name: string) -> (^core.Option_Info, bool) {
	for &info in core.OPTION_INFOS {
		if strings.equal_fold(info.name, name) { return &info, true }
	}
	return nil, false
}

option_suggestion :: proc(name: string) -> (string, bool) {
	names := make([dynamic]string, context.temp_allocator)
	for info in core.OPTION_INFOS { append(&names, info.name) }
	return parser.get_spelling_suggestion(name, names[:])
}

find_short_option :: proc(name: string) -> (^core.Option_Info, bool) {
	for &info in core.OPTION_INFOS {
		if info.short_name != "" && info.short_name == name { return &info, true }
	}
	return nil, false
}

global_error :: proc(errors: ^[dynamic]diag.Diagnostic, message: diag.Message, args: ..string) {
	d := diag.Diagnostic{message = message}
	for a, i in args { if i < len(d.args) { d.args[i] = a } }
	append(errors, d)
}

@(private)
file_error :: proc(errors: ^[dynamic]diag.Diagnostic, file: ^ast.Source_File, pos, end: int, message: diag.Message, args: ..string) {
	d := diag.Diagnostic{message = message, start = pos, length = end - pos, file = file, has_file = true}
	for a, i in args { if i < len(d.args) { d.args[i] = a } }
	append(errors, d)
}

// parseCommandLine
parse_command_line :: proc(args: []string, current_directory: string) -> Parsed_Command_Line {
	r := Parsed_Command_Line{options = new(core.Compiler_Options)}
	i := 0
	for i < len(args) {
		arg := args[i]
		i += 1
		if arg == "" { continue }
		if arg[0] == '@' {
			// response file
			data, ok := os.read_entire_file(program.get_normalized_absolute_path(arg[1:], current_directory))
			if !ok {
				global_error(&r.errors, diag.File_0_not_found, arg[1:])
				continue
			}
			sub := split_response_file(string(data))
			rest := make([dynamic]string)
			append(&rest, ..sub)
			append(&rest, ..args[i:])
			nested := parse_command_line(rest[:], current_directory)
			for k, v in r.set_options { nested.set_options[k] = v }
			return merge_parsed(&r, &nested)
		}
		if arg[0] != '-' {
			append(&r.file_names, arg)
			continue
		}
		name := strings.trim_left(arg, "-")
		info, found := find_short_option(name)
		if !found { info, found = find_option(name) }
		if !found {
			if suggestion, has := option_suggestion(name); has {
				global_error(&r.errors, diag.Unknown_compiler_option_0_Did_you_mean_1, arg, suggestion)
			} else {
				global_error(&r.errors, diag.Unknown_compiler_option_0, arg)
			}
			continue
		}
		if info.tsconfig_only {
			global_error(&r.errors, diag.Option_0_can_only_be_specified_in_tsconfig_json_file_or_set_to_null_on_command_line, info.name)
			if i < len(args) && args[i] == "null" { i += 1 }
			continue
		}
		value: string
		switch info.kind {
		case .Bool:
			value = "true"
			if i < len(args) && (args[i] == "true" || args[i] == "false") {
				value = args[i]
				i += 1
			}
		case .String, .Number, .Enum, .List, .Object:
			if i >= len(args) {
				global_error(&r.errors, diag.Compiler_option_0_expects_an_argument, info.name)
				continue
			}
			value = args[i]
			i += 1
			if value == "null" {
				r.set_options[info.name] = true
				continue
			}
		}
		if info.is_file_path && info.kind == .String {
			value = program.get_normalized_absolute_path(value, current_directory)
		} else if info.is_file_path && info.kind == .List {
			parts := strings.split(value, ",")
			for &part in parts { part = program.get_normalized_absolute_path(strings.trim_space(part), current_directory) }
			value = strings.join(parts, ",")
		}
		if !set_validated_option(r.options, info, value, &r.errors, nil, 0, 0) { continue }
		r.set_options[info.name] = true
	}
	return r
}

@(private)
merge_parsed :: proc(into, from: ^Parsed_Command_Line) -> Parsed_Command_Line {
	append(&into.file_names, ..from.file_names[:])
	append(&into.errors, ..from.errors[:])
	return from^
}

@(private)
split_response_file :: proc(text: string) -> []string {
	out := make([dynamic]string)
	i := 0
	for i < len(text) {
		for i < len(text) && text[i] <= ' ' { i += 1 }
		if i >= len(text) { break }
		start := i
		if text[i] == '"' {
			i += 1
			start = i
			for i < len(text) && text[i] != '"' { i += 1 }
			append(&out, text[start:i])
			i += 1
		} else {
			for i < len(text) && text[i] > ' ' { i += 1 }
			append(&out, text[start:i])
		}
	}
	return out[:]
}

// set_validated_option converts and stores one value, reporting TS5024/6046
// when it does not fit the option's type.
set_validated_option :: proc(o: ^core.Compiler_Options, info: ^core.Option_Info, value: string, errors: ^[dynamic]diag.Diagnostic, file: ^ast.Source_File, pos, end: int) -> bool {
	if core.set_option(o, info.name, value) { return true }
	report :: proc(errors: ^[dynamic]diag.Diagnostic, file: ^ast.Source_File, pos, end: int, message: diag.Message, args: ..string) {
		if file != nil { file_error(errors, file, pos, end, message, ..args) } else { global_error(errors, message, ..args) }
	}
	switch info.kind {
	case .Enum, .List:
		if info.enum_values != "" {
			report(errors, file, pos, end, diag.Argument_for_0_option_must_be_Colon_1, fmt.aprintf("--%s", info.name), info.enum_values)
			return false
		}
	case .Number:
		report(errors, file, pos, end, diag.Compiler_option_0_requires_a_value_of_type_1, info.name, "number")
		return false
	case .Bool:
		report(errors, file, pos, end, diag.Compiler_option_0_requires_a_value_of_type_1, info.name, "boolean")
		return false
	case .String, .Object:
	}
	return true
}

// ---------------------------------------------------------------------------
// tsconfig.json

DEFAULT_INCLUDE :: "**/*"

// read_config_file parses a tsconfig.json (following "extends").
read_config_file :: proc(path: string, current_directory: string) -> ^Config_File {
	visited := make(map[string]bool, 4, context.temp_allocator)
	return read_config_file_worker(path, current_directory, &visited, nil)
}

@(private)
read_config_file_worker :: proc(path: string, current_directory: string, visited: ^map[string]bool, owner_errors: ^[dynamic]diag.Diagnostic) -> ^Config_File {
	cf := new(Config_File)
	cf.path = path
	cf.options = new(core.Compiler_Options)
	base_dir := program.get_directory_path(path)
	cf.files_base, cf.include_base, cf.exclude_base = base_dir, base_dir, base_dir
	data, ok := os.read_entire_file(path)
	if !ok {
		global_error(owner_errors != nil ? owner_errors : &cf.errors, diag.Cannot_read_file_0, path)
		return cf
	}
	text := string(data)
	cf.source = new(ast.Source_File)
	cf.source.file_name = path
	cf.source.text = text
	cf.source.is_json = true
	visited[path] = true
	json_errors := make([dynamic]Json_Error)
	root := parse_json(text, &json_errors)
	cf.json = root
	for e in json_errors {
		append(&cf.errors, diag.Diagnostic{message = {code = e.code, category = .Error, text = e.message}, start = e.pos, length = e.length, file = cf.source, has_file = true})
	}
	if root.kind != .Object {
		file_error(&cf.errors, cf.source, root.pos, root.end, diag.The_root_value_of_a_0_file_must_be_an_object, "tsconfig.json")
		return cf
	}

	// "extends": base configurations are applied first
	if m, has := json_get(root, "extends"); has {
		bases := make([dynamic]^Json_Value, context.temp_allocator)
		if m.value.kind == .String {
			append(&bases, m.value)
		} else if m.value.kind == .Array {
			for item in m.value.items { append(&bases, item) }
		} else {
			file_error(&cf.errors, cf.source, m.value.pos, m.value.end, diag.Compiler_option_0_requires_a_value_of_type_1, "extends", "string or Array")
		}
		for b in bases {
			if b.kind != .String {
				file_error(&cf.errors, cf.source, b.pos, b.end, diag.Compiler_option_0_requires_a_value_of_type_1, "extends", "string")
				continue
			}
			base_path, found := resolve_extends(b.s, base_dir)
			if !found {
				file_error(&cf.errors, cf.source, b.pos, b.end, diag.File_0_not_found, b.s)
				continue
			}
			if base_path in visited {
				file_error(&cf.errors, cf.source, b.pos, b.end, diag.Circularity_detected_while_resolving_configuration_Colon_0, base_path)
				continue
			}
			base := read_config_file_worker(base_path, current_directory, visited, &cf.errors)
			append(&cf.errors, ..base.errors[:])
			apply_base(cf, base)
		}
	}

	if m, has := json_get(root, "compilerOptions"); has {
		if m.value.kind != .Object && m.value.kind != .Null {
			file_error(&cf.errors, cf.source, m.value.pos, m.value.end, diag.Compiler_option_0_requires_a_value_of_type_1, "compilerOptions", "object")
		} else if m.value.kind == .Object {
			convert_compiler_options(cf, m.value, base_dir)
		}
	}
	if m, has := json_get(root, "files"); has {
		if list, ok2 := string_list(cf, m, "files"); ok2 {
			cf.files = list
			cf.files_base = base_dir
			cf.files_node = m.value
		}
	}
	if m, has := json_get(root, "include"); has {
		if list, ok2 := string_list(cf, m, "include"); ok2 { cf.include = list; cf.include_base = base_dir }
	}
	if m, has := json_get(root, "exclude"); has {
		if list, ok2 := string_list(cf, m, "exclude"); ok2 { cf.exclude = list; cf.exclude_base = base_dir }
	} else if m2, has2 := json_get(root, "excludes"); has2 {
		file_error(&cf.errors, cf.source, m2.key_pos, m2.key_end, diag.Unknown_option_excludes_Did_you_mean_exclude)
	}
	return cf
}

@(private)
apply_base :: proc(cf, base: ^Config_File) {
	// options: the base's values, overridden later by this file's
	cf.options^ = base.options^
	for k, v in base.set_options { cf.set_options[k] = v }
	if files, ok := base.files.?; ok { cf.files = files; cf.files_base = base.files_base; cf.files_node = base.files_node }
	if inc, ok := base.include.?; ok { cf.include = inc; cf.include_base = base.include_base }
	if exc, ok := base.exclude.?; ok { cf.exclude = exc; cf.exclude_base = base.exclude_base }
}

@(private)
string_list :: proc(cf: ^Config_File, m: ^Json_Member, name: string) -> (Maybe([dynamic]string), bool) {
	if m.value.kind == .Null { return nil, false }
	if m.value.kind != .Array {
		file_error(&cf.errors, cf.source, m.value.pos, m.value.end, diag.Compiler_option_0_requires_a_value_of_type_1, name, "Array")
		return nil, false
	}
	list := make([dynamic]string)
	for item in m.value.items {
		if item.kind != .String {
			file_error(&cf.errors, cf.source, item.pos, item.end, diag.Compiler_option_0_requires_a_value_of_type_1, name, "string")
			continue
		}
		append(&list, item.s)
	}
	return list, true
}

@(private)
resolve_extends :: proc(name: string, base_dir: string) -> (string, bool) {
	is_file :: proc(p: string) -> bool { return os.exists(p) && !os.is_dir(p) }
	if program.is_rooted(name) || strings.has_prefix(name, "./") || strings.has_prefix(name, "../") || name == "." || name == ".." {
		p := program.get_normalized_absolute_path(name, base_dir)
		if is_file(p) { return p, true }
		if !strings.has_suffix(p, ".json") && is_file(strings.concatenate({p, ".json"})) { return strings.concatenate({p, ".json"}), true }
		return p, false
	}
	// a package: node_modules/<name>[.json] or node_modules/<name>/tsconfig.json
	for dir := base_dir; true; {
		nm := program.combine_paths(dir, "node_modules")
		candidate := program.normalize_path(program.combine_paths(nm, name))
		if is_file(candidate) { return candidate, true }
		if is_file(strings.concatenate({candidate, ".json"})) { return strings.concatenate({candidate, ".json"}), true }
		if is_file(program.combine_paths(candidate, "tsconfig.json")) { return program.combine_paths(candidate, "tsconfig.json"), true }
		parent := program.get_directory_path(dir)
		if parent == dir || parent == "" { break }
		dir = parent
	}
	return "", false
}

@(private)
convert_compiler_options :: proc(cf: ^Config_File, obj: ^Json_Value, base_dir: string) {
	for &m in obj.members {
		info, found := find_option(m.key)
		if !found || info.command_line_only && info.name != "project" {
			if found {
				file_error(&cf.errors, cf.source, m.key_pos, m.key_end, diag.Option_0_can_only_be_specified_on_command_line, m.key)
			} else if suggestion, has := option_suggestion(m.key); has {
				file_error(&cf.errors, cf.source, m.key_pos, m.key_end, diag.Unknown_compiler_option_0_Did_you_mean_1, m.key, suggestion)
			} else {
				file_error(&cf.errors, cf.source, m.key_pos, m.key_end, diag.Unknown_compiler_option_0, m.key)
			}
			continue
		}
		v := m.value
		if v.kind == .Null {
			// null resets an inherited value
			reset_option(cf.options, info)
			delete_key(&cf.set_options, info.name)
			continue
		}
		value: string
		ok := true
		switch info.kind {
		case .Bool:
			if v.kind == .Bool { value = v.b ? "true" : "false" } else { ok = false }
		case .Number:
			if v.kind == .Number { value = fmt.aprintf("%v", int(v.n)) } else { ok = false }
		case .String, .Enum:
			if v.kind == .String { value = v.s } else { ok = false }
			if ok && info.kind == .String && v.s == "" && info.is_file_path {
				file_error(&cf.errors, cf.source, v.pos, v.end, diag.Compiler_option_0_cannot_be_given_an_empty_string, info.name)
				continue
			}
		case .List:
			if v.kind == .Array {
				parts := make([dynamic]string, context.temp_allocator)
				for item in v.items {
					if item.kind != .String {
						file_error(&cf.errors, cf.source, item.pos, item.end, diag.Compiler_option_0_requires_a_value_of_type_1, info.name, "string")
						continue
					}
					s := item.s
					if info.is_file_path { s = program.get_normalized_absolute_path(s, base_dir) }
					append(&parts, s)
				}
				value = strings.join(parts[:], ",")
				if len(parts) == 0 {
					// an empty list still counts as set
					reset_option(cf.options, info)
					cf.set_options[info.name] = true
					continue
				}
			} else {
				ok = false
			}
		case .Object:
			if info.name == "paths" && v.kind == .Object {
				clear(&cf.options.paths)
				for &pm in v.members {
					list := make([dynamic]string)
					if pm.value.kind == .Array {
						for item in pm.value.items {
							if item.kind == .String { append(&list, item.s) } else {
								file_error(&cf.errors, cf.source, item.pos, item.end, diag.Substitution_0_for_pattern_1_has_incorrect_type_expected_string_got_2, "", pm.key, json_type_name(item))
							}
						}
					} else {
						file_error(&cf.errors, cf.source, pm.value.pos, pm.value.end, diag.Substitutions_for_pattern_0_should_be_an_array, pm.key)
					}
					cf.options.paths[pm.key] = list
				}
				cf.options.paths_base_path = base_dir
				cf.set_options[info.name] = true
			}
			continue
		}
		if !ok {
			type_name := info.kind == .Bool ? "boolean" : info.kind == .Number ? "number" : info.kind == .List ? "Array" : "string"
			file_error(&cf.errors, cf.source, v.pos, v.end, diag.Compiler_option_0_requires_a_value_of_type_1, info.name, type_name)
			continue
		}
		if info.is_file_path && info.kind == .String { value = program.get_normalized_absolute_path(value, base_dir) }
		if !set_validated_option(cf.options, info, value, &cf.errors, cf.source, v.pos, v.end) { continue }
		cf.set_options[info.name] = true
	}
}

@(private)
json_type_name :: proc(v: ^Json_Value) -> string {
	switch v.kind {
	case .Null: return "object"
	case .Bool: return "boolean"
	case .Number: return "number"
	case .String: return "string"
	case .Array, .Object: return "object"
	}
	return "object"
}

@(private)
reset_option :: proc(o: ^core.Compiler_Options, info: ^core.Option_Info) {
	core.reset_option(o, snake_name(info.name))
}

// the generator's camelCase -> snake_case mapping
snake_name :: proc(name: string) -> string {
	b := strings.builder_make(context.temp_allocator)
	for i in 0 ..< len(name) {
		c := name[i]
		if c >= 'A' && c <= 'Z' {
			prev_lower := i > 0 && (name[i - 1] >= 'a' && name[i - 1] <= 'z' || name[i - 1] >= '0' && name[i - 1] <= '9')
			next_lower := i + 1 < len(name) && name[i + 1] >= 'a' && name[i + 1] <= 'z'
			prev_upper := i > 0 && name[i - 1] >= 'A' && name[i - 1] <= 'Z'
			if prev_lower || prev_upper && next_lower { strings.write_byte(&b, '_') }
			strings.write_byte(&b, c + 32)
		} else {
			strings.write_byte(&b, c)
		}
	}
	return strings.to_string(b)
}

// ---------------------------------------------------------------------------
// file matching (getFileNamesFromConfigSpecs / matchFiles)

Supported_Extensions :: struct {
	ts: []string,
	js: []string,
}

TS_EXTENSIONS := []string{".ts", ".tsx", ".d.ts", ".cts", ".d.cts", ".mts", ".d.mts"}
JS_EXTENSIONS := []string{".js", ".jsx", ".cjs", ".mjs"}

// get_file_names expands files/include/exclude for a parsed config. The
// config's own directory is the default include base.
get_file_names :: proc(cf: ^Config_File, options: ^core.Compiler_Options) -> [dynamic]string {
	result := make([dynamic]string)
	seen := make(map[string]bool)
	if files, ok := cf.files.?; ok {
		for f in files {
			p := program.get_normalized_absolute_path(f, cf.files_base)
			if !(p in seen) { seen[p] = true; append(&result, p) }
		}
	}
	include, has_include := cf.include.?
	_, has_files := cf.files.?
	if !has_include && !has_files {
		include = make([dynamic]string)
		append(&include, DEFAULT_INCLUDE)
		has_include = true
	}
	if !has_include { return result }

	exclude_patterns := make([dynamic]string)
	if exc, ok := cf.exclude.?; ok {
		for e in exc { append(&exclude_patterns, program.get_normalized_absolute_path(e, cf.exclude_base)) }
	} else {
		base := cf.exclude_base
		for e in ([]string{"node_modules", "bower_components", "jspm_packages"}) { append(&exclude_patterns, program.combine_paths(base, e)) }
		if od, ok := options.out_dir.?; ok && od != "" { append(&exclude_patterns, od) }
		if dd, ok := options.declaration_dir.?; ok && dd != "" { append(&exclude_patterns, dd) }
	}
	allow_js := core.get_allow_js(options)
	extensions := make([dynamic]string, context.temp_allocator)
	append(&extensions, ..TS_EXTENSIONS)
	if allow_js { append(&extensions, ..JS_EXTENSIONS) }
	if core.get_resolve_json_module(options) { append(&extensions, ".json") }

	wildcard := make([dynamic]string)
	for inc in include {
		pattern := program.get_normalized_absolute_path(inc, cf.include_base)
		// a pattern whose last component has no wildcard and no extension is a directory
		last := program.get_base_file_name(pattern)
		if !strings.contains_any(last, "*?") && !program.has_extension(last) {
			pattern = program.combine_paths(pattern, "**/*")
		}
		matches := make([dynamic]string, context.temp_allocator)
		match_pattern(pattern, exclude_patterns[:], extensions[:], &matches)
		for m in matches {
			if m in seen { continue }
			// json files only through explicit "*.json" patterns
			if strings.has_suffix(m, ".json") && !strings.has_suffix(pattern, ".json") { continue }
			seen[m] = true
			append(&wildcard, m)
		}
	}
	// drop files whose name differs only by a lower-priority extension
	// (a.ts beats a.d.ts and a.js)
	priority :: proc(name: string) -> (string, int) {
		for ext, i in ([]string{".ts", ".tsx", ".d.ts", ".mts", ".d.mts", ".cts", ".d.cts", ".js", ".jsx", ".mjs", ".cjs", ".json"}) {
			if strings.has_suffix(name, ext) {
				base := name[:len(name) - len(ext)]
				group := 0
				switch ext {
				case ".ts", ".tsx", ".d.ts": group = 0
				case ".mts", ".d.mts": group = 1
				case ".cts", ".d.cts": group = 2
				case ".js", ".jsx": group = 0
				case ".mjs": group = 1
				case ".cjs": group = 2
				}
				_ = i
				return fmt.aprintf("%s|%d", strings.has_suffix(base, ".d") ? base : base, group), i
			}
		}
		return name, 0
	}
	best := make(map[string]int, len(wildcard), context.temp_allocator)
	for f in wildcard {
		key, rank := priority(f)
		if cur, ok := best[key]; !ok || rank < cur { best[key] = rank }
	}
	for f in wildcard {
		key, rank := priority(f)
		if best[key] == rank { append(&result, f) }
	}
	return result
}

@(private)
match_pattern :: proc(pattern: string, exclude: []string, extensions: []string, out: ^[dynamic]string) {
	// split into a literal base directory and the wildcard components
	parts := strings.split(pattern, "/", context.temp_allocator)
	base_count := 0
	for part, i in parts {
		if strings.contains_any(part, "*?") { break }
		if i == len(parts) - 1 { break }
		base_count = i + 1
	}
	base := strings.join(parts[:base_count], "/")
	if base == "" { base = "/" }
	rest := parts[base_count:]
	walk(base, rest, exclude, extensions, out, 0)
}

@(private)
is_excluded :: proc(path: string, exclude: []string) -> bool {
	for e in exclude {
		if wildcard_path_match(e, path) { return true }
		// excluding a directory excludes everything below it
		if strings.has_prefix(path, e) && len(path) > len(e) && path[len(e)] == '/' && !strings.contains_any(e, "*?") { return true }
		if strings.contains_any(e, "*?") {
			// a wildcard exclude matching a parent directory
			for i := len(path) - 1; i > 0; i -= 1 {
				if path[i] == '/' && wildcard_path_match(e, path[:i]) { return true }
			}
		}
	}
	return false
}

@(private)
wildcard_path_match :: proc(pattern, path: string) -> bool {
	pp := strings.split(pattern, "/", context.temp_allocator)
	sp := strings.split(path, "/", context.temp_allocator)
	return match_components(pp, sp)
}

@(private)
match_components :: proc(pp, sp: []string) -> bool {
	if len(pp) == 0 { return len(sp) == 0 }
	if pp[0] == "**" {
		for i in 0 ..= len(sp) {
			if match_components(pp[1:], sp[i:]) { return true }
			if i < len(sp) && strings.has_prefix(sp[i], ".") { return false }
		}
		return false
	}
	if len(sp) == 0 { return false }
	if !glob_match(pp[0], sp[0]) { return false }
	return match_components(pp[1:], sp[1:])
}

@(private)
glob_match :: proc(pattern, name: string) -> bool {
	if !strings.contains_any(pattern, "*?") { return pattern == name }
	// wildcards never match names starting with '.'
	if strings.has_prefix(name, ".") && !strings.has_prefix(pattern, ".") { return false }
	return glob(pattern, name)
}

@(private)
glob :: proc(p, s: string) -> bool {
	if len(p) == 0 { return len(s) == 0 }
	switch p[0] {
	case '*':
		for i in 0 ..= len(s) {
			if glob(p[1:], s[i:]) { return true }
		}
		return false
	case '?':
		return len(s) > 0 && glob(p[1:], s[1:])
	}
	return len(s) > 0 && p[0] == s[0] && glob(p[1:], s[1:])
}

@(private)
walk :: proc(dir: string, rest: []string, exclude: []string, extensions: []string, out: ^[dynamic]string, depth: int) {
	if depth > 64 || len(rest) == 0 { return }
	fd, err := os.open(dir)
	if err != nil { return }
	entries, rerr := os.read_dir(fd, -1)
	os.close(fd)
	if rerr != nil { return }
	files := make([dynamic]string, context.temp_allocator)
	dirs := make([dynamic]string, context.temp_allocator)
	for e in entries {
		if e.is_dir { append(&dirs, e.name) } else { append(&files, e.name) }
	}
	slice.sort(files[:])
	slice.sort(dirs[:])
	head := rest[0]
	if len(rest) == 1 {
		for name in files {
			if !glob_match(head, name) { continue }
			full := program.combine_paths(dir, name)
			if !has_supported_extension(name, extensions) { continue }
			if is_excluded(full, exclude) { continue }
			append(out, full)
		}
		return
	}
	if head == "**" {
		// "**" matches zero directories here...
		walk(dir, rest[1:], exclude, extensions, out, depth + 1)
		// ...or descends into each (non-dot) directory
		for name in dirs {
			if strings.has_prefix(name, ".") { continue }
			full := program.combine_paths(dir, name)
			if is_excluded(full, exclude) { continue }
			walk(full, rest, exclude, extensions, out, depth + 1)
		}
		return
	}
	for name in dirs {
		if !glob_match(head, name) { continue }
		full := program.combine_paths(dir, name)
		if is_excluded(full, exclude) { continue }
		walk(full, rest[1:], exclude, extensions, out, depth + 1)
	}
}

@(private)
has_supported_extension :: proc(name: string, extensions: []string) -> bool {
	for ext in extensions {
		if strings.has_suffix(name, ext) && len(name) > len(ext) { return true }
	}
	return false
}
