package program

import "core:encoding/json"
import "core:strings"

import "../core"

// Module resolution (TS moduleNameResolver.ts): classic, node10 and bundler
// resolution of relative and node_modules modules, package.json
// "types"/"typings"/"main", @types and type roots. package.json "exports",
// "imports" and "typesVersions" are not supported yet.

Extensions :: distinct u8
EXT_TypeScript  :: Extensions(1 << 0) // .ts, .tsx, .mts, .cts
EXT_JavaScript  :: Extensions(1 << 1) // .js, .jsx, .mjs, .cjs
EXT_Declaration :: Extensions(1 << 2) // .d.ts, etc.
EXT_Json        :: Extensions(1 << 3)
EXT_Implementation_Files :: EXT_TypeScript | EXT_JavaScript

@(private)
Resolution_State :: struct {
	p:                  ^Program,
	esm_mode:           bool,
	candidate_is_from_package_json_field: bool,
}

@(private)
Path_And_Extension :: struct {
	path: string,
	ext:  string,
	ok:   bool,
}

@(private)
file_exists :: proc(p: ^Program, path: string) -> bool {
	if p.host.file_exists != nil { return p.host.file_exists(p.host.user, path) }
	_, ok := p.host.read_file(p.host.user, path)
	return ok
}

@(private)
directory_probably_exists :: proc(p: ^Program, path: string) -> bool {
	if p.host.directory_exists == nil { return true }
	return p.host.directory_exists(p.host.user, path)
}

@(private)
try_file :: proc(st: ^Resolution_State, file_name: string, only_record_failures: bool) -> (string, bool) {
	if only_record_failures { return "", false }
	if file_exists(st.p, file_name) { return file_name, true }
	return "", false
}

// try_adding_extensions: TS tryAddingExtensions.
@(private)
try_adding_extensions :: proc(st: ^Resolution_State, candidate: string, extensions: Extensions, original_extension: string, only_record_failures: bool) -> Path_And_Extension {
	only_record_failures := only_record_failures
	if !only_record_failures {
		dir := get_directory_path(candidate)
		if dir != "" { only_record_failures = !directory_probably_exists(st.p, dir) }
	}
	try_ext :: proc(st: ^Resolution_State, candidate, ext: string, only: bool) -> Path_And_Extension {
		path := strings.concatenate({candidate, ext})
		if f, ok := try_file(st, path, only); ok { return {f, ext, true} }
		return {}
	}
	r: Path_And_Extension
	switch original_extension {
	case ".mjs", ".mts", ".d.mts":
		if extensions & EXT_TypeScript != 0 { if r = try_ext(st, candidate, ".mts", only_record_failures); r.ok { return r } }
		if extensions & EXT_Declaration != 0 { if r = try_ext(st, candidate, ".d.mts", only_record_failures); r.ok { return r } }
		if extensions & EXT_JavaScript != 0 { if r = try_ext(st, candidate, ".mjs", only_record_failures); r.ok { return r } }
	case ".cjs", ".cts", ".d.cts":
		if extensions & EXT_TypeScript != 0 { if r = try_ext(st, candidate, ".cts", only_record_failures); r.ok { return r } }
		if extensions & EXT_Declaration != 0 { if r = try_ext(st, candidate, ".d.cts", only_record_failures); r.ok { return r } }
		if extensions & EXT_JavaScript != 0 { if r = try_ext(st, candidate, ".cjs", only_record_failures); r.ok { return r } }
	case ".json":
		if extensions & EXT_Declaration != 0 { if r = try_ext(st, candidate, ".d.json.ts", only_record_failures); r.ok { return r } }
		if extensions & EXT_Json != 0 { if r = try_ext(st, candidate, ".json", only_record_failures); r.ok { return r } }
	case ".tsx", ".jsx":
		if extensions & EXT_TypeScript != 0 {
			if r = try_ext(st, candidate, ".tsx", only_record_failures); r.ok { return r }
			if r = try_ext(st, candidate, ".ts", only_record_failures); r.ok { return r }
		}
		if extensions & EXT_Declaration != 0 { if r = try_ext(st, candidate, ".d.ts", only_record_failures); r.ok { return r } }
		if extensions & EXT_JavaScript != 0 {
			if r = try_ext(st, candidate, ".jsx", only_record_failures); r.ok { return r }
			if r = try_ext(st, candidate, ".js", only_record_failures); r.ok { return r }
		}
	case ".ts", ".d.ts", ".js", "":
		if extensions & EXT_TypeScript != 0 {
			if r = try_ext(st, candidate, ".ts", only_record_failures); r.ok { return r }
			if r = try_ext(st, candidate, ".tsx", only_record_failures); r.ok { return r }
		}
		if extensions & EXT_Declaration != 0 { if r = try_ext(st, candidate, ".d.ts", only_record_failures); r.ok { return r } }
		if extensions & EXT_JavaScript != 0 {
			if r = try_ext(st, candidate, ".js", only_record_failures); r.ok { return r }
			if r = try_ext(st, candidate, ".jsx", only_record_failures); r.ok { return r }
		}
	case:
		if extensions & EXT_Declaration != 0 && !is_declaration_file_name(strings.concatenate({candidate, original_extension}, context.temp_allocator)) {
			if r = try_ext(st, candidate, strings.concatenate({".d", original_extension, ".ts"}), only_record_failures); r.ok { return r }
		}
	}
	return {}
}

is_declaration_file_name :: proc(file_name: string) -> bool {
	if strings.has_suffix(file_name, ".d.ts") || strings.has_suffix(file_name, ".d.mts") || strings.has_suffix(file_name, ".d.cts") {
		return true
	}
	if strings.has_suffix(file_name, ".ts") {
		return strings.contains(get_base_file_name(file_name), ".d.")
	}
	return false
}

// remove_extension_for_resolution: TS removeFileExtension over the
// supported extensions, longest first.
@(private)
remove_extension_for_resolution :: proc(path: string) -> string {
	for ext in ([]string{".d.json.ts", ".d.ts", ".d.mts", ".d.cts", ".json", ".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"}) {
		if file_extension_is(path, ext) { return path[:len(path) - len(ext)] }
	}
	// arbitrary declaration extensions: foo.d.html.ts
	if strings.has_suffix(path, ".ts") {
		base := get_base_file_name(path)
		if i := strings.last_index(base, ".d."); i >= 0 {
			return path[:len(path) - len(base) + i]
		}
	}
	return path
}

@(private)
load_module_from_file_no_implicit_extensions :: proc(st: ^Resolution_State, extensions: Extensions, candidate: string, only_record_failures: bool) -> Path_And_Extension {
	filename := get_base_file_name(candidate)
	if strings.index_byte(filename, '.') < 0 { return {} }
	extensionless := remove_extension_for_resolution(candidate)
	if extensionless == candidate {
		extensionless = candidate[:strings.last_index_byte(candidate, '.')]
	}
	extension := candidate[len(extensionless):]
	return try_adding_extensions(st, extensionless, extensions, extension, only_record_failures)
}

@(private)
load_module_from_file :: proc(st: ^Resolution_State, extensions: Extensions, candidate: string, only_record_failures: bool) -> Path_And_Extension {
	if r := load_module_from_file_no_implicit_extensions(st, extensions, candidate, only_record_failures); r.ok { return r }
	if !st.esm_mode {
		if r := try_adding_extensions(st, candidate, extensions, "", only_record_failures); r.ok { return r }
	}
	return {}
}

@(private)
Package_Json :: struct {
	directory: string,
	types:     string,
	typings:   string,
	main:      string,
	type:      string,
	ok:        bool,
}

@(private)
get_package_json_info :: proc(st: ^Resolution_State, directory: string, only_record_failures: bool) -> Package_Json {
	if only_record_failures { return {} }
	path := combine_paths(directory, "package.json")
	text, ok := st.p.host.read_file(st.p.host.user, path)
	if !ok { return {} }
	value, err := json.parse_string(text, .JSON5, false, context.temp_allocator)
	if err != nil { return {directory = directory, ok = true} }
	obj, is_obj := value.(json.Object)
	if !is_obj { return {directory = directory, ok = true} }
	get :: proc(obj: json.Object, key: string) -> string {
		if v, ok := obj[key]; ok {
			if s, is_s := v.(json.String); is_s { return strings.clone(s) }
		}
		return ""
	}
	return {directory, get(obj, "types"), get(obj, "typings"), get(obj, "main"), get(obj, "type"), true}
}

@(private)
load_node_module_from_directory_worker :: proc(st: ^Resolution_State, extensions: Extensions, candidate: string, only_record_failures: bool, pkg: Package_Json) -> Path_And_Extension {
	package_file := ""
	if pkg.ok && pkg.directory == candidate {
		if extensions & EXT_Declaration != 0 {
			field := pkg.typings != "" ? pkg.typings : pkg.types
			if field != "" { package_file = normalize_path(combine_paths(candidate, field)) }
		}
		if package_file == "" && extensions & (EXT_Implementation_Files | EXT_Declaration) != 0 && pkg.main != "" {
			package_file = normalize_path(combine_paths(candidate, pkg.main))
		}
	}
	loader :: proc(st: ^Resolution_State, extensions: Extensions, candidate: string, only_record_failures: bool, pkg: Package_Json) -> Path_And_Extension {
		// loadFileNameFromPackageJsonField
		if extensions & EXT_TypeScript != 0 && has_ts_file_extension(candidate) || extensions & EXT_Declaration != 0 && is_declaration_file_name(candidate) {
			if f, ok := try_file(st, candidate, only_record_failures); ok { return {f, extension_of(candidate), true} }
		}
		expanded := extensions == EXT_Declaration ? EXT_TypeScript | EXT_Declaration : extensions
		save := st.esm_mode
		save_field := st.candidate_is_from_package_json_field
		st.candidate_is_from_package_json_field = true
		if pkg.type != "module" { st.esm_mode = false }
		r := node_load_module_by_relative_name(st, expanded, candidate, only_record_failures, false)
		st.esm_mode = save
		st.candidate_is_from_package_json_field = save_field
		return r
	}
	if package_file != "" {
		only := !directory_probably_exists(st.p, get_directory_path(package_file))
		if r := loader(st, extensions, package_file, only, pkg); r.ok { return r }
	}
	only_for_index := only_record_failures || !directory_probably_exists(st.p, candidate)
	if !st.esm_mode {
		return load_module_from_file(st, extensions, combine_paths(candidate, "index"), only_for_index)
	}
	return {}
}

@(private)
has_ts_file_extension :: proc(path: string) -> bool {
	for e in ([]string{".ts", ".tsx", ".mts", ".cts"}) { if file_extension_is(path, e) { return true } }
	return false
}

@(private)
extension_of :: proc(path: string) -> string {
	for ext in ([]string{".d.ts", ".d.mts", ".d.cts", ".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs", ".json"}) {
		if file_extension_is(path, ext) { return ext }
	}
	if is_declaration_file_name(path) { return ".d.ts" }
	return ""
}

@(private)
node_load_module_by_relative_name :: proc(st: ^Resolution_State, extensions: Extensions, candidate: string, only_record_failures: bool, consider_package_json: bool) -> Path_And_Extension {
	only_record_failures := only_record_failures
	if !strings.has_suffix(candidate, "/") {
		if !only_record_failures {
			if !directory_probably_exists(st.p, get_directory_path(candidate)) { only_record_failures = true }
		}
		if r := load_module_from_file(st, extensions, candidate, only_record_failures); r.ok { return r }
	}
	if !only_record_failures {
		if !directory_probably_exists(st.p, candidate) { only_record_failures = true }
	}
	if !st.esm_mode {
		pkg: Package_Json
		if consider_package_json { pkg = get_package_json_info(st, candidate, only_record_failures) }
		return load_node_module_from_directory_worker(st, extensions, candidate, only_record_failures, pkg)
	}
	return {}
}

// parse_package_name: "@scope/pkg/rest" -> ("@scope/pkg", "rest").
@(private)
parse_package_name :: proc(module_name: string) -> (package_name: string, rest: string) {
	idx := strings.index_byte(module_name, '/')
	if len(module_name) > 0 && module_name[0] == '@' && idx >= 0 {
		next := strings.index_byte(module_name[idx + 1:], '/')
		idx = next < 0 ? -1 : idx + 1 + next
	}
	if idx < 0 { return module_name, "" }
	return module_name[:idx], module_name[idx + 1:]
}

// mangle_scoped_package_name: "@scope/name" -> "scope__name".
mangle_scoped_package_name :: proc(name: string) -> string {
	if len(name) > 0 && name[0] == '@' {
		if i := strings.index_byte(name, '/'); i >= 0 {
			return strings.concatenate({name[1:i], "__", name[i + 1:]})
		}
	}
	return name
}

@(private)
load_module_from_specific_node_modules_directory :: proc(st: ^Resolution_State, extensions: Extensions, module_name, node_modules_directory: string, node_modules_directory_exists: bool) -> Path_And_Extension {
	candidate := normalize_path(combine_paths(node_modules_directory, module_name))
	package_name, rest := parse_package_name(module_name)
	package_directory := combine_paths(node_modules_directory, package_name)
	pkg := get_package_json_info(st, candidate, !node_modules_directory_exists)
	if rest != "" && pkg.ok {
		if r := load_module_from_file(st, extensions, candidate, !node_modules_directory_exists); r.ok { return r }
		return load_node_module_from_directory_worker(st, extensions, candidate, !node_modules_directory_exists, pkg)
	}
	if rest != "" { pkg = get_package_json_info(st, package_directory, !node_modules_directory_exists) }
	r: Path_And_Extension
	if rest != "" || !st.esm_mode {
		r = load_module_from_file(st, extensions, candidate, !node_modules_directory_exists)
	}
	if !r.ok { r = load_node_module_from_directory_worker(st, extensions, candidate, !node_modules_directory_exists, pkg) }
	return r
}

@(private)
load_module_from_immediate_node_modules_directory :: proc(st: ^Resolution_State, extensions: Extensions, module_name, directory: string, types_scope_only: bool) -> Path_And_Extension {
	node_modules_folder := combine_paths(directory, "node_modules")
	exists := directory_probably_exists(st.p, node_modules_folder)
	if !types_scope_only {
		if r := load_module_from_specific_node_modules_directory(st, extensions, module_name, node_modules_folder, exists); r.ok { return r }
	}
	if extensions & EXT_Declaration != 0 {
		at_types := combine_paths(node_modules_folder, "@types")
		at_types_exists := exists
		if exists && !directory_probably_exists(st.p, at_types) { at_types_exists = false }
		return load_module_from_specific_node_modules_directory(st, EXT_Declaration, mangle_scoped_package_name(module_name), at_types, at_types_exists)
	}
	return {}
}

@(private)
load_module_from_nearest_node_modules_directory :: proc(st: ^Resolution_State, extensions: Extensions, module_name, directory: string, types_scope_only: bool) -> Path_And_Extension {
	lookup :: proc(st: ^Resolution_State, extensions: Extensions, module_name, directory: string, types_scope_only: bool) -> Path_And_Extension {
		dir := normalize_slashes(directory)
		for {
			if get_base_file_name(dir) != "node_modules" {
				if r := load_module_from_immediate_node_modules_directory(st, extensions, module_name, dir, types_scope_only); r.ok { return r }
			}
			parent := get_directory_path(dir)
			if parent == dir { break }
			dir = parent
		}
		return {}
	}
	priority := extensions & (EXT_TypeScript | EXT_Declaration)
	secondary := extensions & ~(EXT_TypeScript | EXT_Declaration)
	if priority != 0 {
		if r := lookup(st, priority, module_name, directory, types_scope_only); r.ok { return r }
	}
	if secondary != 0 && !types_scope_only {
		return lookup(st, secondary, module_name, directory, types_scope_only)
	}
	return {}
}

// get_effective_type_roots: TS getEffectiveTypeRoots (default:
// node_modules/@types of every ancestor of the current directory).
get_effective_type_roots :: proc(p: ^Program) -> [dynamic]string {
	roots := make([dynamic]string)
	if len(p.options.type_roots) > 0 {
		for r in p.options.type_roots {
			append(&roots, get_normalized_absolute_path(r, p.host.current_directory))
		}
		return roots
	}
	dir := p.host.current_directory
	for {
		append(&roots, combine_paths(dir, "node_modules/@types"))
		parent := get_directory_path(dir)
		if parent == dir { break }
		dir = parent
	}
	return roots
}

@(private)
resolve_from_type_root :: proc(st: ^Resolution_State, module_name: string) -> Path_And_Extension {
	for root in get_effective_type_roots(st.p) {
		candidate := combine_paths(root, module_name)
		dir_exists := directory_probably_exists(st.p, root)
		if r := load_module_from_file(st, EXT_Declaration, candidate, !dir_exists); r.ok { return r }
		pkg := get_package_json_info(st, candidate, !dir_exists)
		if r := load_node_module_from_directory_worker(st, EXT_Declaration, candidate, !dir_exists, pkg); r.ok { return r }
	}
	return {}
}

// tryLoadModuleUsingOptionalResolutionSettings: "paths" and "baseUrl".
@(private)
try_load_module_using_optional_resolution_settings :: proc(st: ^Resolution_State, extensions: Extensions, module_name: string, classic: bool) -> Path_And_Extension {
	o := st.p.options
	base_url, has_base_url := o.base_url.?
	if has_base_url && base_url == "" { has_base_url = false }
	load :: proc(st: ^Resolution_State, extensions: Extensions, candidate: string, classic: bool) -> Path_And_Extension {
		only := !directory_probably_exists(st.p, get_directory_path(candidate))
		if classic { return load_module_from_file(st, extensions, candidate, only) }
		return node_load_module_by_relative_name(st, extensions, candidate, only, true)
	}
	if len(o.paths) > 0 && !path_is_relative(module_name) {
		base := has_base_url ? base_url : o.paths_base_path
		// matchPatternOrExact: an exact key, else the longest matching prefix
		matched_key := ""
		matched_star := ""
		found := false
		if _, exact := o.paths[module_name]; exact && strings.index_byte(module_name, '*') < 0 {
			matched_key = module_name
			found = true
		} else {
			best_prefix := -1
			for key in o.paths {
				star := strings.index_byte(key, '*')
				if star < 0 { continue }
				prefix, suffix := key[:star], key[star + 1:]
				if len(module_name) >= len(prefix) + len(suffix) && strings.has_prefix(module_name, prefix) && strings.has_suffix(module_name, suffix) && len(prefix) > best_prefix {
					best_prefix = len(prefix)
					matched_key = key
					matched_star = module_name[len(prefix):len(module_name) - len(suffix)]
					found = true
				}
			}
		}
		if found {
			for subst in o.paths[matched_key] {
				path := subst
				if strings.index_byte(matched_key, '*') >= 0 {
					if star := strings.index_byte(subst, '*'); star >= 0 { path = strings.concatenate({subst[:star], matched_star, subst[star + 1:]}) }
				}
				candidate := normalize_path(combine_paths(base, path))
				ext := extension_of(subst)
				if ext != "" {
					if f, ok := try_file(st, candidate, false); ok { return {path = f, ext = ext, ok = true} }
				}
				if r := load(st, extensions, candidate, classic); r.ok { return r }
			}
			return {}
		}
	}
	if has_base_url && !is_external_module_name_relative(module_name) {
		candidate := normalize_path(combine_paths(base_url, module_name))
		return load(st, extensions, candidate, classic)
	}
	return {}
}

resolve_module_name :: proc(p: ^Program, module_name, containing_file: string) -> ^Resolved_Module {
	st := Resolution_State{p = p}
	containing_directory := get_directory_path(get_normalized_absolute_path(containing_file, p.host.current_directory))
	kind := core.get_emit_module_resolution_kind(p.options)
	r: Path_And_Extension
	external := false
	if kind == .Classic {
		try_resolve :: proc(st: ^Resolution_State, extensions: Extensions, module_name, containing_directory: string) -> (Path_And_Extension, bool) {
			if r := try_load_module_using_optional_resolution_settings(st, extensions, module_name, true); r.ok { return r, false }
			if !is_external_module_name_relative(module_name) {
				dir := containing_directory
				for {
					search := normalize_path(combine_paths(dir, module_name))
					if r := load_module_from_file(st, extensions, search, false); r.ok { return r, false }
					parent := get_directory_path(dir)
					if parent == dir { break }
					dir = parent
				}
				if extensions & (EXT_TypeScript | EXT_Declaration) != 0 {
					r := load_module_from_nearest_node_modules_directory(st, EXT_Declaration, module_name, containing_directory, true)
					if !r.ok && extensions & EXT_Declaration != 0 { r = resolve_from_type_root(st, module_name) }
					return r, true
				}
				return {}, false
			}
			candidate := normalize_path(combine_paths(containing_directory, module_name))
			return load_module_from_file(st, extensions, candidate, false), false
		}
		r, external = try_resolve(&st, EXT_TypeScript | EXT_Declaration, module_name, containing_directory)
		if !r.ok {
			ext2 := EXT_JavaScript
			if core.get_resolve_json_module(p.options) { ext2 |= EXT_Json }
			r, external = try_resolve(&st, ext2, module_name, containing_directory)
		}
	} else {
		extensions := EXT_TypeScript | EXT_JavaScript | EXT_Declaration
		if core.get_resolve_json_module(p.options) { extensions |= EXT_Json }
		try_resolve :: proc(st: ^Resolution_State, extensions: Extensions, module_name, containing_directory: string) -> (Path_And_Extension, bool) {
			if r := try_load_module_using_optional_resolution_settings(st, extensions, module_name, false); r.ok {
				return r, strings.contains(r.path, "/node_modules/")
			}
			if !is_external_module_name_relative(module_name) {
				r := load_module_from_nearest_node_modules_directory(st, extensions, module_name, containing_directory, false)
				if !r.ok && extensions & EXT_Declaration != 0 { r = resolve_from_type_root(st, module_name) }
				return r, true
			}
			candidate := normalize_path(combine_paths(containing_directory, module_name))
			r := node_load_module_by_relative_name(st, extensions, candidate, false, true)
			return r, strings.contains(candidate, "/node_modules/")
		}
		if kind == .Node10 {
			priority := extensions & (EXT_TypeScript | EXT_Declaration)
			secondary := extensions & ~(EXT_TypeScript | EXT_Declaration)
			if priority != 0 { r, external = try_resolve(&st, priority, module_name, containing_directory) }
			if !r.ok && secondary != 0 { r, external = try_resolve(&st, secondary, module_name, containing_directory) }
		} else {
			r, external = try_resolve(&st, extensions, module_name, containing_directory)
		}
	}
	if !r.ok { return nil }
	m := new(Resolved_Module)
	m.resolved_file_name = r.path
	m.extension = r.ext
	m.is_external_library_import = external
	return m
}

resolve_type_reference_directive :: proc(p: ^Program, name, containing_file: string) -> ^Resolved_Module {
	st := Resolution_State{p = p}
	// primary lookup: type roots
	for root in get_effective_type_roots(p) {
		candidate := normalize_path(combine_paths(root, name))
		dir_exists := directory_probably_exists(p, root)
		pkg := get_package_json_info(&st, candidate, !dir_exists)
		if r := load_node_module_from_directory_worker(&st, EXT_Declaration, candidate, !dir_exists, pkg); r.ok {
			m := new(Resolved_Module)
			m^ = {r.path, r.ext, false, nil}
			return m
		}
	}
	// secondary lookup: node_modules from the containing file
	dir := get_directory_path(get_normalized_absolute_path(containing_file, p.host.current_directory))
	if r := load_module_from_nearest_node_modules_directory(&st, EXT_Declaration, name, dir, false); r.ok {
		m := new(Resolved_Module)
		m^ = {r.path, r.ext, true, nil}
		return m
	}
	return nil
}
