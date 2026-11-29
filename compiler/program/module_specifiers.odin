package program

import "core:strings"

import "../ast"
import "../core"
import "../jsonc"

// Specifier generation from package.json "exports" (TS moduleSpecifiers.ts
// tryGetModuleNameFromExports / tryGetModuleNameFromExportsOrImports).

Exports_Matching_Mode :: enum { Exact, Directory, Pattern }

@(private = "file")
js_extension_for_file :: proc(file_name: string, options: ^core.Compiler_Options) -> string {
	pairs := [][2]string{{".d.mts", ".mjs"}, {".d.cts", ".cjs"}, {".d.ts", ".js"}, {".mts", ".mjs"}, {".cts", ".cjs"}, {".mjs", ".mjs"}, {".cjs", ".cjs"}, {".tsx", ""}, {".ts", ".js"}, {".jsx", ".jsx"}, {".js", ".js"}, {".json", ".json"}}
	for pr in pairs {
		if strings.has_suffix(file_name, pr[0]) {
			if pr[0] == ".tsx" { return (options.jsx.? or_else .None) == .Preserve ? ".jsx" : ".js" }
			return pr[1]
		}
	}
	return ""
}

@(private = "file")
remove_file_extension_for_spec :: proc(path: string) -> string {
	for ext in ([]string{".d.mts", ".d.cts", ".d.ts", ".mts", ".cts", ".mjs", ".cjs", ".tsx", ".ts", ".jsx", ".js", ".json"}) {
		if strings.has_suffix(path, ext) { return path[:len(path) - len(ext)] }
	}
	return path
}

@(private = "file")
replace_first_star :: proc(s, replacement: string) -> string {
	i := strings.index_byte(s, '*')
	if i < 0 { return s }
	return strings.concatenate({s[:i], replacement, s[i + 1:]})
}

@(private = "file")
try_name_from_exports_or_imports :: proc(p: ^Program, target: string, package_directory, package_name: string, exports: ^jsonc.Json_Value, conditions: []string, mode: Exports_Matching_Mode) -> (string, bool) {
	if exports == nil { return "", false }
	#partial switch exports.kind {
	case .String:
		path_or_pattern := normalize_path(combine_paths(package_directory, exports.s, context.temp_allocator))
		swapped := ""
		if has_ts_file_extension(target) {
			if e := js_extension_for_file(target, p.options); e != "" { swapped = strings.concatenate({remove_file_extension_for_spec(target), e}) }
		}
		switch mode {
		case .Exact:
			if swapped != "" && swapped == path_or_pattern || target == path_or_pattern { return package_name, true }
		case .Directory:
			if swapped != "" && contains_path(path_or_pattern, swapped) {
				return normalize_path(combine_paths(combine_paths(package_name, exports.s, context.temp_allocator), get_relative_path_from_directory(path_or_pattern, swapped), context.temp_allocator)), true
			}
			if contains_path(path_or_pattern, target) {
				return normalize_path(combine_paths(combine_paths(package_name, exports.s, context.temp_allocator), get_relative_path_from_directory(path_or_pattern, target), context.temp_allocator)), true
			}
		case .Pattern:
			star := strings.index_byte(path_or_pattern, '*')
			if star < 0 { break }
			leading, trailing := path_or_pattern[:star], path_or_pattern[star + 1:]
			if swapped != "" && strings.has_prefix(swapped, leading) && strings.has_suffix(swapped, trailing) && len(swapped) >= len(leading) + len(trailing) {
				return replace_first_star(package_name, swapped[len(leading):len(swapped) - len(trailing)]), true
			}
			if strings.has_prefix(target, leading) && strings.has_suffix(target, trailing) && len(target) >= len(leading) + len(trailing) {
				return replace_first_star(package_name, target[len(leading):len(target) - len(trailing)]), true
			}
		}
	case .Array:
		for e in exports.items {
			if r, ok := try_name_from_exports_or_imports(p, target, package_directory, package_name, e, conditions, mode); ok { return r, true }
		}
	case .Object:
		for m in exports.members {
			key := m.key
			if key == "default" || slice_contains(conditions, key) || is_applicable_versioned_types_key(conditions, key) {
				if r, ok := try_name_from_exports_or_imports(p, target, package_directory, package_name, m.value, conditions, mode); ok { return r, true }
			}
		}
	}
	return "", false
}

@(private = "file")
all_keys_start_with_dot :: proc(v: ^jsonc.Json_Value) -> bool {
	if len(v.members) == 0 { return false }
	for m in v.members { if !strings.has_prefix(m.key, ".") { return false } }
	return true
}

// try_get_module_name_from_package_exports: for a target file inside
// node_modules whose package.json has "exports", the package specifier those
// exports give it (as seen from importing_file). blocked is true when the
// package has exports that do not expose the file.
try_get_module_name_from_package_exports :: proc(p: ^Program, importing_file: ^ast.Source_File, target: string, override_mode: ast.Resolution_Mode = .None) -> (spec: string, found: bool, blocked: bool) {
	if p == nil || !core.get_resolve_package_json_exports(p.options) { return }
	i := strings.last_index(target, "/node_modules/")
	if i < 0 { return }
	// the top-level node_modules visible from the importing file
	for j := 0; j < len(target); {
		k := strings.index(target[j:], "/node_modules/")
		if k < 0 { break }
		k += j
		if k == 0 || strings.has_prefix(importing_file.file_name, strings.concatenate({target[:k], "/"}, context.temp_allocator)) { i = k; break }
		j = k + 1
	}
	rest := target[i + len("/node_modules/"):]
	seg := strings.index_byte(rest, '/')
	if seg < 0 { return }
	if rest[0] == '@' {
		s2 := strings.index_byte(rest[seg + 1:], '/')
		if s2 < 0 { return }
		seg = seg + 1 + s2
	}
	dir_name := rest[:seg]
	package_root := target[:i + len("/node_modules/") + seg]
	st := Resolution_State{p = p}
	info := get_package_json_info(&st, package_root, false)
	if info == nil || info.contents.json == nil { return }
	exports := json_prop(info.contents.json, "exports")
	if exports == nil || exports.kind == .Null { return }
	package_name := dir_name
	if strings.has_prefix(package_name, "@types/") {
		package_name = package_name[len("@types/"):]
		if k := strings.index(package_name, "__"); k >= 0 { package_name = strings.concatenate({"@", package_name[:k], "/", package_name[k + 2:]}) }
	}
	mode := override_mode != .None ? override_mode : get_default_resolution_mode_for_file(importing_file, p.options)
	conditions := get_conditions(p.options, mode)
	if exports.kind == .Object && all_keys_start_with_dot(exports) {
		for m in exports.members {
			sub := normalize_path(combine_paths(package_name, m.key, context.temp_allocator))
			mm: Exports_Matching_Mode = strings.has_suffix(m.key, "/") ? .Directory : strings.contains(m.key, "*") ? .Pattern : .Exact
			if r, ok := try_name_from_exports_or_imports(p, target, package_root, sub, m.value, conditions, mm); ok { return r, true, false }
		}
	} else if r, ok := try_name_from_exports_or_imports(p, target, package_root, package_name, exports, conditions, .Exact); ok {
		return r, true, false
	}
	return "", false, true
}

// apply_types_versions_to_path: for a file in a node_modules package without
// "exports" whose package.json "typesVersions" maps a path pattern onto it,
// the path the pattern's key gives (TS tryDirectoryWithPackageJson's
// tryGetModuleNameFromPaths step). Returns target unchanged otherwise.
apply_types_versions_to_path :: proc(p: ^Program, target: string) -> string {
	if p == nil { return target }
	i := strings.last_index(target, "/node_modules/")
	if i < 0 { return target }
	rest := target[i + len("/node_modules/"):]
	seg := strings.index_byte(rest, '/')
	if seg < 0 { return target }
	if rest[0] == '@' {
		s2 := strings.index_byte(rest[seg + 1:], '/')
		if s2 < 0 { return target }
		seg = seg + 1 + s2
	}
	package_root := target[:i + len("/node_modules/") + seg]
	st := Resolution_State{p = p}
	info := get_package_json_info(&st, package_root, false)
	if info == nil || info.contents.json == nil { return target }
	if core.get_resolve_package_json_exports(p.options) {
		if e := json_prop(info.contents.json, "exports"); e != nil && e.kind != .Null { return target }
	}
	paths := get_version_paths(info)
	if paths == nil { return target }
	sub := remove_file_extension_for_spec(target[len(package_root) + 1:])
	for m in paths.members {
		if m.value == nil || m.value.kind != .Array { continue }
		for v in m.value.items {
			if v.kind != .String { continue }
			pattern := remove_file_extension_for_spec(v.s)
			star := strings.index_byte(pattern, '*')
			if star < 0 {
				if pattern == sub { return strings.concatenate({package_root, "/", m.key}) }
				continue
			}
			prefix, suffix := pattern[:star], pattern[star + 1:]
			if len(sub) >= len(prefix) + len(suffix) && strings.has_prefix(sub, prefix) && strings.has_suffix(sub, suffix) {
				matched := sub[len(prefix):len(sub) - len(suffix)]
				return strings.concatenate({package_root, "/", replace_first_star(m.key, matched)})
			}
		}
	}
	return target
}
