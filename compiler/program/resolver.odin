package program

import "core:strings"

import "../ast"
import "../core"
import "../jsonc"

// Module resolution (TS moduleNameResolver.ts): classic, node10, node16,
// nodenext and bundler resolution of relative and node_modules modules,
// package.json "types"/"typings"/"main"/"exports"/"imports"/"typesVersions",
// self-name references, @types and type roots.

Extensions :: distinct u8
EXT_TypeScript  :: Extensions(1 << 0) // .ts, .tsx, .mts, .cts
EXT_JavaScript  :: Extensions(1 << 1) // .js, .jsx, .mjs, .cjs
EXT_Declaration :: Extensions(1 << 2) // .d.ts, etc.
EXT_Json        :: Extensions(1 << 3)
EXT_Implementation_Files :: EXT_TypeScript | EXT_JavaScript

@(private)
Resolution_State :: struct {
	p:                  ^Program,
	features:           Features,
	conditions:         []string,
	candidate_is_from_package_json_field: bool,
	resolved_package_directory: bool,
	request_containing_directory: string,
}

Features :: distinct u8
FEAT_Imports                  :: Features(1 << 1)
FEAT_Self_Name                :: Features(1 << 2)
FEAT_Exports                  :: Features(1 << 3)
FEAT_Exports_Pattern_Trailers :: Features(1 << 4)
FEAT_All                      :: FEAT_Imports | FEAT_Self_Name | FEAT_Exports | FEAT_Exports_Pattern_Trailers
FEAT_Esm_Mode                 :: Features(1 << 5)

@(private)
Path_And_Extension :: struct {
	path:         string,
	ext:          string,
	ok:           bool,
	using_ts_ext: bool, // TS resolvedUsingTsExtension
}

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
	r := try_adding_extensions_worker(st, candidate, extensions, original_extension, only_record_failures)
	// resolvedUsingTsExtension: a TS result reached from a TS original extension
	if r.ok {
		switch original_extension {
		case ".mts", ".d.mts": r.using_ts_ext = r.ext == ".mts" || r.ext == ".d.mts"
		case ".cts", ".d.cts": r.using_ts_ext = r.ext == ".cts" || r.ext == ".d.cts"
		case ".tsx", ".ts", ".d.ts": r.using_ts_ext = r.ext == ".ts" || r.ext == ".tsx" || r.ext == ".d.ts"
		}
	}
	return r
}

@(private = "file")
try_adding_extensions_worker :: proc(st: ^Resolution_State, candidate: string, extensions: Extensions, original_extension: string, only_record_failures: bool) -> Path_And_Extension {
	only_record_failures := only_record_failures
	if !only_record_failures {
		dir := get_directory_path(candidate)
		if dir != "" { only_record_failures = !directory_probably_exists(st.p, dir) }
	}
	try_ext :: proc(st: ^Resolution_State, candidate, ext: string, only: bool) -> Path_And_Extension {
		path := strings.concatenate({candidate, ext})
		if f, ok := try_file(st, path, only); ok { return {f, ext, true, false} }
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
	if st.features & FEAT_Esm_Mode == 0 {
		if r := try_adding_extensions(st, candidate, extensions, "", only_record_failures); r.ok { return r }
	}
	return {}
}

// ---------------------------------------------------------------------------
// package.json

Package_Json_Contents :: struct {
	json:                   ^jsonc.Json_Value,
	version_paths_computed: bool,
	version_paths:          ^jsonc.Json_Value, // the matching typesVersions entry (an object), or nil
}

Package_Json_Info :: struct {
	directory: string,
	contents:  ^Package_Json_Contents,
}

// json_prop: the value of an object member (the last occurrence wins).
json_prop :: proc(v: ^jsonc.Json_Value, key: string) -> ^jsonc.Json_Value {
	m, ok := jsonc.json_get(v, key)
	return ok ? m.value : nil
}

@(private)
json_string_prop :: proc(v: ^jsonc.Json_Value, key: string) -> string {
	p := json_prop(v, key)
	return p != nil && p.kind == .String ? p.s : ""
}

// json_truthy: JS truthiness of a parsed JSON value.
@(private)
json_truthy :: proc(v: ^jsonc.Json_Value) -> bool {
	if v == nil { return false }
	switch v.kind {
	case .Null: return false
	case .Bool: return v.b
	case .Number: return v.n != 0
	case .String: return v.s != ""
	case .Array, .Object: return true
	}
	return false
}

package_json_type :: proc(info: ^Package_Json_Info) -> string {
	if info == nil { return "" }
	return json_string_prop(info.contents.json, "type")
}

// get_package_json_info: TS getPackageJsonInfo (cached per package.json path).
get_package_json_info :: proc(st: ^Resolution_State, package_directory: string, only_record_failures: bool) -> ^Package_Json_Info {
	if only_record_failures { return nil }
	p := st.p
	path := combine_paths(package_directory, "package.json")
	contents, cached := p.package_json_cache[path]
	if !cached {
		contents = nil
		if directory_probably_exists(p, package_directory) && file_exists(p, path) {
			text, _ := p.host.read_file(p.host.user, path)
			errors: [dynamic]jsonc.Json_Error
			v := jsonc.parse_json(text, &errors)
			contents = new(Package_Json_Contents)
			contents.json = v
		}
		p.package_json_cache[strings.clone(path)] = contents
	}
	if contents == nil { return nil }
	info := new(Package_Json_Info)
	info^ = {package_directory, contents}
	return info
}

// get_package_scope_for_path: the nearest ancestor directory with a package.json.
get_package_scope_for_path :: proc(st: ^Resolution_State, directory: string) -> ^Package_Json_Info {
	dir := directory
	for {
		if info := get_package_json_info(st, dir, false); info != nil { return info }
		parent := get_directory_path(dir)
		if parent == dir { break }
		dir = parent
	}
	return nil
}

@(private)
read_package_json_path_field :: proc(info: ^Package_Json_Info, field: string) -> string {
	name := json_string_prop(info.contents.json, field)
	if name == "" { return "" }
	return normalize_path(combine_paths(info.directory, name))
}

// get_version_paths: TS getVersionPathsOfPackageJsonInfo.
@(private)
get_version_paths :: proc(info: ^Package_Json_Info) -> ^jsonc.Json_Value {
	c := info.contents
	if !c.version_paths_computed {
		c.version_paths_computed = true
		tv := json_prop(c.json, "typesVersions")
		if tv != nil && tv.kind == .Object {
			for m in tv.members {
				matches, valid := version_range_matches_compiler(m.key)
				if !valid { continue }
				if matches {
					if m.value != nil && m.value.kind == .Object { c.version_paths = m.value }
					break
				}
			}
		}
	}
	return c.version_paths
}

// ---------------------------------------------------------------------------
// loaders

// A ResolutionKindSpecificLoader: the closure variants of TS.
@(private)
Loader_Kind :: enum u8 { Relative, Directory_Field, Specific_Node_Modules }

@(private)
Loader :: struct {
	kind: Loader_Kind,
	pkg:  ^Package_Json_Info,
	rest: string,
}

@(private)
run_loader :: proc(st: ^Resolution_State, l: Loader, extensions: Extensions, candidate: string, only_record_failures: bool) -> Path_And_Extension {
	switch l.kind {
	case .Relative:
		return node_load_module_by_relative_name(st, extensions, candidate, only_record_failures, true)
	case .Directory_Field:
		if r := load_file_name_from_package_json_field(st, extensions, candidate, only_record_failures); r.ok { return r }
		// Even if extensions is DtsOnly, we can still look up a .ts file as a result of package.json "types"
		expanded := extensions == EXT_Declaration ? EXT_TypeScript | EXT_Declaration : extensions
		features := st.features
		save_field := st.candidate_is_from_package_json_field
		st.candidate_is_from_package_json_field = true
		if l.pkg == nil || package_json_type(l.pkg) != "module" { st.features &~= FEAT_Esm_Mode }
		r := node_load_module_by_relative_name(st, expanded, candidate, only_record_failures, false)
		st.features = features
		st.candidate_is_from_package_json_field = save_field
		return r
	case .Specific_Node_Modules:
		r: Path_And_Extension
		if l.rest != "" || st.features & FEAT_Esm_Mode == 0 {
			r = load_module_from_file(st, extensions, candidate, only_record_failures)
		}
		if !r.ok { r = load_node_module_from_directory_worker(st, extensions, candidate, only_record_failures, l.pkg) }
		if !r.ok && l.rest == "" && l.pkg != nil && !json_truthy_or_present_nonnull(json_prop(l.pkg.contents.json, "exports")) && st.features & FEAT_Esm_Mode != 0 {
			// non-relative package resolutions still assume a default `index.js` entrypoint
			r = load_module_from_file(st, extensions, combine_paths(candidate, "index.js"), only_record_failures)
		}
		return r
	}
	return {}
}

// exports === undefined || exports === null is the negation of this
@(private)
json_truthy_or_present_nonnull :: proc(v: ^jsonc.Json_Value) -> bool {
	return v != nil && v.kind != .Null
}

// load_file_name_from_package_json_field: TS loadFileNameFromPackageJsonField.
@(private)
load_file_name_from_package_json_field :: proc(st: ^Resolution_State, extensions: Extensions, candidate: string, only_record_failures: bool, package_json_value := "") -> Path_And_Extension {
	if extensions & EXT_TypeScript != 0 && has_ts_implementation_extension(candidate) || extensions & EXT_Declaration != 0 && is_declaration_file_name(candidate) {
		if f, ok := try_file(st, candidate, only_record_failures); ok {
			ext := extension_of(candidate)
			return {f, ext, true, package_json_value != "" && !strings.has_suffix(package_json_value, ext)}
		}
		return {}
	}
	return load_module_from_file_no_implicit_extensions(st, extensions, candidate, only_record_failures)
}

@(private)
has_ts_implementation_extension :: proc(path: string) -> bool {
	if is_declaration_file_name(path) { return false }
	return has_ts_file_extension(path)
}

@(private)
load_node_module_from_directory :: proc(st: ^Resolution_State, extensions: Extensions, candidate: string, only_record_failures: bool, consider_package_json: bool) -> Path_And_Extension {
	pkg := consider_package_json ? get_package_json_info(st, candidate, only_record_failures) : nil
	return load_node_module_from_directory_worker(st, extensions, candidate, only_record_failures, pkg)
}

// load_node_module_from_directory_worker: TS loadNodeModuleFromDirectoryWorker.
@(private)
load_node_module_from_directory_worker :: proc(st: ^Resolution_State, extensions: Extensions, candidate: string, only_record_failures: bool, pkg: ^Package_Json_Info) -> Path_And_Extension {
	version_paths := pkg != nil ? get_version_paths(pkg) : nil
	package_file := ""
	if pkg != nil && pkg.directory == candidate {
		if extensions & EXT_Declaration != 0 {
			package_file = read_package_json_path_field(pkg, "typings")
			if package_file == "" { package_file = read_package_json_path_field(pkg, "types") }
		}
		if package_file == "" && extensions & (EXT_Implementation_Files | EXT_Declaration) != 0 {
			package_file = read_package_json_path_field(pkg, "main")
		}
	}
	loader := Loader{kind = .Directory_Field, pkg = pkg}
	only_for_package_file := package_file != "" ? !directory_probably_exists(st.p, get_directory_path(package_file)) : false
	only_for_index := only_record_failures || !directory_probably_exists(st.p, candidate)
	index_path := combine_paths(candidate, "index")
	if version_paths != nil && (package_file == "" || contains_path(candidate, package_file)) {
		module_name := get_relative_path_from_directory(candidate, package_file != "" ? package_file : index_path)
		if r, found := try_load_module_using_paths(st, extensions, module_name, candidate, version_paths, loader, only_for_package_file || only_for_index); found {
			return r
		}
	}
	if package_file != "" {
		if r := run_loader(st, loader, extensions, package_file, only_for_package_file); r.ok { return r }
	}
	// esm mode resolutions don't do package `index` lookups
	if st.features & FEAT_Esm_Mode == 0 {
		return load_module_from_file(st, extensions, index_path, only_for_index)
	}
	return {}
}

@(private)
contains_path :: proc(parent, child: string) -> bool {
	p := strings.trim_right(parent, "/")
	return child == p || strings.has_prefix(child, strings.concatenate({p, "/"}, context.temp_allocator))
}

@(private)
get_relative_path_from_directory :: proc(from, to: string) -> string {
	f := strings.split(strings.trim_right(normalize_path(from), "/"), "/", context.temp_allocator)
	t := strings.split(normalize_path(to), "/", context.temp_allocator)
	i := 0
	for i < len(f) && i < len(t) && f[i] == t[i] { i += 1 }
	parts := make([dynamic]string, context.temp_allocator)
	for _ in i ..< len(f) { append(&parts, "..") }
	for j in i ..< len(t) { append(&parts, t[j]) }
	return strings.join(parts[:], "/")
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

// extension_is_ok: TS extensionIsOk.
@(private)
extension_is_ok :: proc(extensions: Extensions, ext: string) -> bool {
	switch ext {
	case ".js", ".jsx", ".mjs", ".cjs": return extensions & EXT_JavaScript != 0
	case ".ts", ".tsx", ".mts", ".cts": return extensions & EXT_TypeScript != 0
	case ".d.ts", ".d.mts", ".d.cts": return extensions & EXT_Declaration != 0
	case ".json": return extensions & EXT_Json != 0
	}
	return false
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
	// esm mode relative imports shouldn't do any directory lookups
	if st.features & FEAT_Esm_Mode == 0 {
		return load_node_module_from_directory(st, extensions, candidate, only_record_failures, consider_package_json)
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

// ---------------------------------------------------------------------------
// exports / imports

@(private)
all_keys_start_with_dot :: proc(v: ^jsonc.Json_Value) -> bool {
	if v.kind != .Object { return true } // getOwnKeys of a non-object is empty
	for m in v.members { if !strings.has_prefix(m.key, ".") { return false } }
	return true
}

@(private)
no_key_starts_with_dot :: proc(v: ^jsonc.Json_Value) -> bool {
	for m in v.members { if strings.has_prefix(m.key, ".") { return false } }
	return true
}

// load_module_from_self_name_reference: TS loadModuleFromSelfNameReference.
@(private)
load_module_from_self_name_reference :: proc(st: ^Resolution_State, extensions: Extensions, module_name, directory: string) -> (Path_And_Extension, bool) {
	directory_path := get_normalized_absolute_path(directory, st.p.host.current_directory)
	scope := get_package_scope_for_path(st, directory_path)
	if scope == nil || !json_truthy(json_prop(scope.contents.json, "exports")) { return {}, false }
	name := json_prop(scope.contents.json, "name")
	if name == nil || name.kind != .String { return {}, false }
	parts := strings.split(module_name, "/", context.temp_allocator)
	name_parts := strings.split(name.s, "/", context.temp_allocator)
	if len(name_parts) > len(parts) { return {}, false }
	for p, i in name_parts { if parts[i] != p { return {}, false } }
	trailing := parts[len(name_parts):]
	subpath := len(trailing) == 0 ? "." : strings.concatenate({"./", strings.join(trailing, "/", context.temp_allocator)})
	if core.get_allow_js(st.p.options) && !strings.contains(directory, "/node_modules/") {
		return load_module_from_exports(st, scope, extensions, subpath)
	}
	priority := extensions & (EXT_TypeScript | EXT_Declaration)
	secondary := extensions & ~(EXT_TypeScript | EXT_Declaration)
	if r, found := load_module_from_exports(st, scope, priority, subpath); found { return r, true }
	return load_module_from_exports(st, scope, secondary, subpath)
}

// load_module_from_exports: TS loadModuleFromExports. `found` reports a
// SearchResult (which stops the search even without a value).
@(private)
load_module_from_exports :: proc(st: ^Resolution_State, scope: ^Package_Json_Info, extensions: Extensions, subpath: string) -> (Path_And_Extension, bool) {
	exports := json_prop(scope.contents.json, "exports")
	if !json_truthy(exports) { return {}, false }
	if subpath == "." {
		main_export: ^jsonc.Json_Value
		if exports.kind == .String || exports.kind == .Array || exports.kind == .Object && no_key_starts_with_dot(exports) {
			main_export = exports
		} else if exports.kind == .Object {
			main_export = json_prop(exports, ".")
		}
		if json_truthy(main_export) {
			ctx := Target_Context{extensions, subpath, scope, false}
			return load_module_from_target_export_or_import(st, &ctx, main_export, "", false, ".")
		}
	} else if all_keys_start_with_dot(exports) {
		if exports.kind != .Object { return {}, true }
		if r, found := load_module_from_exports_or_imports(st, extensions, subpath, exports, scope, false); found { return r, true }
	}
	return {}, true
}

// load_module_from_imports: TS loadModuleFromImports.
@(private)
load_module_from_imports :: proc(st: ^Resolution_State, extensions: Extensions, module_name, directory: string) -> (Path_And_Extension, bool) {
	if module_name == "#" || strings.has_prefix(module_name, "#/") { return {}, true }
	directory_path := get_normalized_absolute_path(directory, st.p.host.current_directory)
	scope := get_package_scope_for_path(st, directory_path)
	if scope == nil { return {}, true }
	imports := json_prop(scope.contents.json, "imports")
	if !json_truthy(imports) { return {}, true }
	if r, found := load_module_from_exports_or_imports(st, extensions, module_name, imports, scope, true); found { return r, true }
	return {}, true
}

// compare_pattern_keys: TS comparePatternKeys (as a "less than" for sorting).
@(private)
compare_pattern_keys :: proc(a, b: string) -> int {
	a_star := strings.index_byte(a, '*')
	b_star := strings.index_byte(b, '*')
	base_a := a_star == -1 ? len(a) : a_star + 1
	base_b := b_star == -1 ? len(b) : b_star + 1
	if base_a > base_b { return -1 }
	if base_b > base_a { return 1 }
	if a_star == -1 { return 1 }
	if b_star == -1 { return -1 }
	if len(a) > len(b) { return -1 }
	if len(b) > len(a) { return 1 }
	return 0
}

@(private)
has_one_asterisk :: proc(key: string) -> bool {
	first := strings.index_byte(key, '*')
	return first != -1 && first == strings.last_index_byte(key, '*')
}

@(private)
load_module_from_exports_or_imports :: proc(st: ^Resolution_State, extensions: Extensions, module_name: string, lookup_table: ^jsonc.Json_Value, scope: ^Package_Json_Info, is_imports: bool) -> (Path_And_Extension, bool) {
	ctx := Target_Context{extensions, module_name, scope, is_imports}
	if !strings.has_suffix(module_name, "/") && strings.index_byte(module_name, '*') < 0 {
		if target, ok := jsonc.json_get(lookup_table, module_name); ok {
			return load_module_from_target_export_or_import(st, &ctx, target.value, "", false, module_name)
		}
	}
	keys := make([dynamic]string, context.temp_allocator)
	for m in lookup_table.members {
		if has_one_asterisk(m.key) || strings.has_suffix(m.key, "/") {
			// stable insertion sort
			i := len(keys)
			append(&keys, m.key)
			for i > 0 && compare_pattern_keys(keys[i - 1], keys[i]) > 0 {
				keys[i - 1], keys[i] = keys[i], keys[i - 1]
				i -= 1
			}
		}
	}
	for potential in keys {
		target := json_prop(lookup_table, potential)
		star := strings.index_byte(potential, '*')
		if st.features & FEAT_Exports_Pattern_Trailers != 0 && !strings.has_suffix(potential, "*") && star != -1 &&
		   strings.has_prefix(module_name, potential[:star]) && strings.has_suffix(module_name, potential[star + 1:]) {
			end := len(module_name) - (len(potential) - 1 - star)
			if end < star { continue }
			subpath := module_name[star:end]
			return load_module_from_target_export_or_import(st, &ctx, target, subpath, true, potential)
		} else if strings.has_suffix(potential, "*") && strings.has_prefix(module_name, potential[:len(potential) - 1]) {
			subpath := module_name[len(potential) - 1:]
			return load_module_from_target_export_or_import(st, &ctx, target, subpath, true, potential)
		} else if strings.has_prefix(module_name, potential) {
			subpath := module_name[len(potential):]
			return load_module_from_target_export_or_import(st, &ctx, target, subpath, false, potential)
		}
	}
	return {}, false
}

@(private)
Target_Context :: struct {
	extensions:  Extensions,
	module_name: string,
	scope:       ^Package_Json_Info,
	is_imports:  bool,
}

@(private)
path_has_invalid_segment :: proc(parts: []string) -> bool {
	for p in parts { if p == ".." || p == "." || p == "node_modules" { return true } }
	return false
}

// get_path_components_after_root: TS getPathComponents(path).slice(1) for
// a relative/unrooted path (empty segments dropped).
@(private)
path_segments :: proc(path: string) -> []string {
	out := make([dynamic]string, context.temp_allocator)
	for s in strings.split(path, "/", context.temp_allocator) { if s != "" { append(&out, s) } }
	return out[:]
}

// load_module_from_target_export_or_import: TS getLoadModuleFromTargetExportOrImport.
@(private)
load_module_from_target_export_or_import :: proc(st: ^Resolution_State, ctx: ^Target_Context, target: ^jsonc.Json_Value, subpath: string, pattern: bool, key: string) -> (Path_And_Extension, bool) {
	if target == nil { return {}, true }
	switch target.kind {
	case .String:
		t := target.s
		if !pattern && len(subpath) > 0 && !strings.has_suffix(t, "/") { return {}, true }
		if !strings.has_prefix(t, "./") {
			if ctx.is_imports && !strings.has_prefix(t, "../") && !strings.has_prefix(t, "/") && !is_rooted(t) {
				combined := pattern ? replace_all_stars(t, subpath) : strings.concatenate({t, subpath})
				sub := Resolution_State{p = st.p, features = st.features, conditions = st.conditions, request_containing_directory = st.request_containing_directory}
				r, _ := node_module_name_resolver_worker(&sub, combined, strings.concatenate({ctx.scope.directory, "/"}), ctx.extensions)
				return r, true
			}
			return {}, true
		}
		parts := path_is_relative(t) ? path_segments(t)[1:] : path_segments(t)
		parts_after_first := len(parts) > 0 ? parts[1:] : parts
		if path_has_invalid_segment(parts_after_first) { return {}, true }
		resolved_target := combine_paths(ctx.scope.directory, t)
		if path_has_invalid_segment(path_segments(subpath)) { return {}, true }
		final_path := get_normalized_absolute_path(pattern ? replace_all_stars(resolved_target, subpath) : strings.concatenate({resolved_target, subpath}), st.p.host.current_directory)
		if r, ok := try_load_input_file_for_path(st, ctx, final_path); ok { return r, true }
		return load_file_name_from_package_json_field(st, ctx.extensions, final_path, false, t), true
	case .Object:
		for m in target.members {
			cond := m.key
			if cond == "default" || slice_contains(st.conditions, cond) || is_applicable_versioned_types_key(st.conditions, cond) {
				if r, found := load_module_from_target_export_or_import(st, ctx, m.value, subpath, pattern, key); found { return r, true }
			}
		}
		return {}, false
	case .Array:
		if len(target.items) == 0 { return {}, true }
		for elem in target.items {
			if r, found := load_module_from_target_export_or_import(st, ctx, elem, subpath, pattern, key); found { return r, true }
		}
		// falls through to "invalid type": a SearchResult with no value
		return {}, true
	case .Null:
		return {}, true
	case .Bool, .Number:
	}
	return {}, true
}

@(private)
replace_all_stars :: proc(s, with: string) -> string {
	r, _ := strings.replace_all(s, "*", with)
	return r
}

@(private)
slice_contains :: proc(list: []string, s: string) -> bool {
	for x in list { if x == s { return true } }
	return false
}

// is_applicable_versioned_types_key: TS isApplicableVersionedTypesKey.
is_applicable_versioned_types_key :: proc(conditions: []string, key: string) -> bool {
	if !slice_contains(conditions, "types") { return false }
	if !strings.has_prefix(key, "types@") { return false }
	matches, valid := version_range_matches_compiler(key[len("types@"):])
	return valid && matches
}

// try_load_input_file_for_path: TS tryLoadInputFileForPath (maps a self-name
// export into outDir/declarationDir back to the input file).
@(private)
try_load_input_file_for_path :: proc(st: ^Resolution_State, ctx: ^Target_Context, final_path: string) -> (Path_And_Extension, bool) {
	o := st.p.options
	decl_dir := o.declaration_dir.? or_else ""
	out_dir := o.out_dir.? or_else ""
	if decl_dir == "" && out_dir == "" { return {}, false }
	if strings.contains(final_path, "/node_modules/") { return {}, false }
	cwd := st.p.host.current_directory
	guesses := make([dynamic]string, context.temp_allocator)
	root_dir := o.root_dir.? or_else ""
	if root_dir != "" {
		append(&guesses, get_normalized_absolute_path(root_dir, cwd))
	} else if st.request_containing_directory != "" {
		requesting := get_normalized_absolute_path(combine_paths(st.request_containing_directory, "index.ts"), cwd)
		package_path := get_normalized_absolute_path(combine_paths(ctx.scope.directory, "package.json"), cwd)
		common := common_directory_of(get_directory_path(requesting), get_directory_path(package_path))
		append(&guesses, common)
		fragment := common
		for len(fragment) > 1 {
			parent := get_directory_path(fragment)
			if parent == fragment { break }
			inject_at(&guesses, 0, parent)
			fragment = parent
		}
	}
	for guess in guesses {
		candidates := make([dynamic]string, context.temp_allocator)
		if decl_dir != "" { append(&candidates, get_normalized_absolute_path(combine_paths(guess, decl_dir), cwd)) }
		if out_dir != "" && out_dir != decl_dir { append(&candidates, get_normalized_absolute_path(combine_paths(guess, out_dir), cwd)) }
		for dir in candidates {
			if !contains_path(dir, final_path) || dir == final_path { continue }
			fragment := final_path[len(strings.trim_right(dir, "/")) + 1:]
			possible := combine_paths(guess, fragment)
			for ext in ([]string{".mjs", ".cjs", ".js", ".json", ".d.mts", ".d.cts", ".d.ts"}) {
				if !file_extension_is(possible, ext) { continue }
				for input_ext in possible_original_input_extensions(ext) {
					if !extension_is_ok(ctx.extensions, input_ext) { continue }
					with_ext := strings.concatenate({possible[:len(possible) - len(ext)], input_ext})
					if file_exists(st.p, with_ext) {
						return load_file_name_from_package_json_field(st, ctx.extensions, with_ext, false), true
					}
				}
			}
		}
	}
	return {}, false
}

@(private)
possible_original_input_extensions :: proc(ext: string) -> []string {
	@(static) mts := []string{".mts"}
	@(static) cts := []string{".cts"}
	@(static) json_ := []string{".json"}
	@(static) other := []string{".tsx", ".ts", ".jsx", ".js"}
	switch ext {
	case ".d.mts", ".mjs": return mts
	case ".d.cts", ".cjs": return cts
	case ".json": return json_
	}
	return other
}

@(private)
common_directory_of :: proc(a, b: string) -> string {
	pa := strings.split(a, "/", context.temp_allocator)
	pb := strings.split(b, "/", context.temp_allocator)
	i := 0
	for i < len(pa) && i < len(pb) && pa[i] == pb[i] { i += 1 }
	r := strings.join(pa[:i], "/")
	return r == "" ? "/" : r
}

// ---------------------------------------------------------------------------
// node_modules lookup

@(private)
load_module_from_specific_node_modules_directory :: proc(st: ^Resolution_State, extensions: Extensions, module_name, node_modules_directory: string, node_modules_directory_exists: bool) -> Path_And_Extension {
	candidate := normalize_path(combine_paths(node_modules_directory, module_name))
	package_name, rest := parse_package_name(module_name)
	package_directory := combine_paths(node_modules_directory, package_name)
	root_info: ^Package_Json_Info
	root_info_read := false
	// First look for a nested package.json, as in `node_modules/foo/bar/package.json`.
	info := get_package_json_info(st, candidate, !node_modules_directory_exists)
	if rest != "" && info != nil {
		use_nested := st.features & FEAT_Exports == 0
		if !use_nested {
			root_info = get_package_json_info(st, package_directory, !node_modules_directory_exists)
			root_info_read = true
			use_nested = root_info == nil || json_prop(root_info.contents.json, "exports") == nil
		}
		if use_nested {
			if r := load_module_from_file(st, extensions, candidate, !node_modules_directory_exists); r.ok { return r }
			return load_node_module_from_directory_worker(st, extensions, candidate, !node_modules_directory_exists, info)
		}
	}
	if rest != "" {
		// the package root's package.json
		info = root_info_read ? root_info : get_package_json_info(st, package_directory, !node_modules_directory_exists)
	}
	if info != nil { st.resolved_package_directory = true }
	// package exports are higher priority than file/directory/typesVersions lookups (and block them)
	if info != nil && json_truthy(json_prop(info.contents.json, "exports")) && st.features & FEAT_Exports != 0 {
		r, _ := load_module_from_exports(st, info, extensions, combine_paths(".", rest))
		return r
	}
	loader := Loader{kind = .Specific_Node_Modules, pkg = info, rest = rest}
	if rest != "" && info != nil {
		if version_paths := get_version_paths(info); version_paths != nil {
			package_directory_exists := node_modules_directory_exists && directory_probably_exists(st.p, package_directory)
			if r, found := try_load_module_using_paths(st, extensions, rest, package_directory, version_paths, loader, !package_directory_exists); found {
				return r
			}
		}
	}
	return run_loader(st, loader, extensions, candidate, !node_modules_directory_exists)
}

// try_load_module_using_paths: TS tryLoadModuleUsingPaths over a paths
// object (typesVersions entries).
@(private)
try_load_module_using_paths :: proc(st: ^Resolution_State, extensions: Extensions, module_name, base_directory: string, paths: ^jsonc.Json_Value, loader: Loader, only_record_failures: bool) -> (Path_And_Extension, bool) {
	matched_key := ""
	matched_star := ""
	found := false
	is_pattern := false
	// matchPatternOrExact: an exact key, else the longest matching prefix
	for m in paths.members {
		if strings.index_byte(m.key, '*') < 0 && m.key == module_name { matched_key = m.key; found = true; break }
	}
	if !found {
		best_prefix := -1
		for m in paths.members {
			key := m.key
			star := strings.index_byte(key, '*')
			if star < 0 || star != strings.last_index_byte(key, '*') { continue }
			prefix, suffix := key[:star], key[star + 1:]
			if len(module_name) >= len(prefix) + len(suffix) && strings.has_prefix(module_name, prefix) && strings.has_suffix(module_name, suffix) && len(prefix) > best_prefix {
				best_prefix = len(prefix)
				matched_key = key
				matched_star = module_name[len(prefix):len(module_name) - len(suffix)]
				found = true
				is_pattern = true
			}
		}
	}
	if !found { return {}, false }
	substs := json_prop(paths, matched_key)
	if substs == nil || substs.kind != .Array { return {}, true }
	for item in substs.items {
		if item.kind != .String { continue }
		subst := item.s
		path := subst
		if is_pattern {
			if star := strings.index_byte(subst, '*'); star >= 0 { path = strings.concatenate({subst[:star], matched_star, subst[star + 1:]}) }
		}
		candidate := normalize_path(combine_paths(base_directory, path))
		if ext := extension_of(subst); ext != "" {
			if f, ok := try_file(st, candidate, only_record_failures); ok { return {f, ext, true, false}, true }
		}
		if r := run_loader(st, loader, extensions, candidate, only_record_failures || !directory_probably_exists(st.p, get_directory_path(candidate))); r.ok {
			return r, true
		}
	}
	return {}, true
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
	// only explicit typeRoots are searched
	if len(st.p.options.type_roots) == 0 { return {} }
	for root in get_effective_type_roots(st.p) {
		name_for_lookup := module_name
		if strings.has_suffix(root, "/node_modules/@types") || strings.has_suffix(root, "/node_modules/@types/") {
			name_for_lookup = mangle_scoped_package_name(module_name)
		}
		candidate := combine_paths(root, name_for_lookup)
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

// ---------------------------------------------------------------------------
// entry points

// get_node_resolution_features: TS getNodeResolutionFeatures.
@(private)
get_node_resolution_features :: proc(o: ^core.Compiler_Options) -> Features {
	f := Features(0)
	#partial switch core.get_emit_module_resolution_kind(o) {
	case .Node16, .NodeNext, .Bundler: f = FEAT_All
	}
	if v, ok := o.resolve_package_json_exports.?; ok { if v { f |= FEAT_Exports } else { f &~= FEAT_Exports } }
	if v, ok := o.resolve_package_json_imports.?; ok { if v { f |= FEAT_Imports } else { f &~= FEAT_Imports } }
	return f
}

// get_conditions: TS getConditions.
get_conditions :: proc(o: ^core.Compiler_Options, mode: ast.Resolution_Mode) -> []string {
	mode := mode
	kind := core.get_emit_module_resolution_kind(o)
	if mode == .None {
		if kind == .Bundler {
			mode = .ES_Next
		} else if kind == .Node10 {
			return nil
		}
	}
	conditions := make([dynamic]string)
	append(&conditions, mode == .ES_Next ? "import" : "require")
	append(&conditions, "types")
	if kind != .Bundler { append(&conditions, "node") }
	append(&conditions, ..o.custom_conditions[:])
	return conditions[:]
}

// import_syntax_affects_module_resolution: TS importSyntaxAffectsModuleResolution.
import_syntax_affects_module_resolution :: proc(o: ^core.Compiler_Options) -> bool {
	kind := core.get_emit_module_resolution_kind(o)
	return kind == .Node16 || kind == .NodeNext || core.get_resolve_package_json_exports(o) || core.get_resolve_package_json_imports(o)
}

// node_module_name_resolver_worker: TS nodeModuleNameResolverWorker (the
// state carries features and conditions).
@(private)
node_module_name_resolver_worker :: proc(st: ^Resolution_State, module_name, containing_directory: string, extensions: Extensions) -> (Path_And_Extension, bool) {
	try_resolve :: proc(st: ^Resolution_State, extensions: Extensions, module_name, containing_directory: string) -> (Path_And_Extension, bool) {
		if r := try_load_module_using_optional_resolution_settings(st, extensions, module_name, false); r.ok {
			return r, strings.contains(r.path, "/node_modules/")
		}
		if !is_external_module_name_relative(module_name) {
			if st.features & FEAT_Imports != 0 && strings.has_prefix(module_name, "#") {
				if r, found := load_module_from_imports(st, extensions, module_name, containing_directory); found { return r, false }
			}
			if st.features & FEAT_Self_Name != 0 {
				if r, found := load_module_from_self_name_reference(st, extensions, module_name, containing_directory); found { return r, false }
			}
			if strings.index_byte(module_name, ':') >= 0 { return {}, false }
			r := load_module_from_nearest_node_modules_directory(st, extensions, module_name, containing_directory, false)
			if !r.ok && extensions & EXT_Declaration != 0 { r = resolve_from_type_root(st, module_name) }
			return r, true
		}
		// normalizePathForCJSResolution: "." / ".." / a trailing "/" name a directory
		combined := combine_paths(containing_directory, module_name)
		candidate := normalize_path(combined)
		last := combined[strings.last_index_byte(combined, '/') + 1:]
		if (last == "." || last == ".." || strings.has_suffix(combined, "/")) && !strings.has_suffix(candidate, "/") {
			candidate = strings.concatenate({candidate, "/"})
		}
		r := node_load_module_by_relative_name(st, extensions, candidate, false, true)
		return r, strings.contains(combined, "/node_modules/") || strings.has_suffix(combined, "/node_modules")
	}
	if core.get_emit_module_resolution_kind(st.p.options) == .Node10 {
		priority := extensions & (EXT_TypeScript | EXT_Declaration)
		secondary := extensions & ~(EXT_TypeScript | EXT_Declaration)
		if priority != 0 {
			if r, ext := try_resolve(st, priority, module_name, containing_directory); r.ok { return r, ext }
		}
		if secondary != 0 { return try_resolve(st, secondary, module_name, containing_directory) }
		return {}, false
	}
	return try_resolve(st, extensions, module_name, containing_directory)
}

resolve_module_name :: proc(p: ^Program, module_name, containing_file: string, mode: ast.Resolution_Mode = .None) -> ^Resolved_Module {
	containing_directory := get_directory_path(get_normalized_absolute_path(containing_file, p.host.current_directory))
	o := p.options
	kind := core.get_emit_module_resolution_kind(o)
	r: Path_And_Extension
	external := false
	alternate := ""
	if kind == .Classic {
		st := Resolution_State{p = p}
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
			if core.get_resolve_json_module(o) { ext2 |= EXT_Json }
			r, external = try_resolve(&st, ext2, module_name, containing_directory)
		}
	} else {
		extensions := EXT_TypeScript | EXT_JavaScript | EXT_Declaration
		if core.get_resolve_json_module(o) { extensions |= EXT_Json }
		features: Features
		cond_mode := ast.Resolution_Mode.None
		switch kind {
		case .Node16, .NodeNext:
			features = FEAT_All | (mode == .ES_Next ? FEAT_Esm_Mode : 0)
			cond_mode = mode == .ES_Next ? .ES_Next : .Common_JS
		case .Bundler:
			features = get_node_resolution_features(o)
			cond_mode = mode
		case .Node10, .Classic:
			// node10 honors exports only with an explicit resolution-mode override
			features = mode != .None ? FEAT_All : 0
			cond_mode = mode
		}
		st := Resolution_State{p = p, features = features, request_containing_directory = containing_directory}
		st.conditions = get_conditions(o, cond_mode)
		r, external = node_module_name_resolver_worker(&st, module_name, containing_directory, extensions)
		if st.resolved_package_directory && !is_external_module_name_relative(module_name) {
			wanted_types_but_got_js := r.ok && !extension_is_ok(EXT_TypeScript | EXT_Declaration, r.ext)
			if r.ok && external && wanted_types_but_got_js && features & FEAT_Exports != 0 && slice_contains(st.conditions, "import") {
				diagnostic_state := Resolution_State{p = p, features = features & ~FEAT_Exports, conditions = st.conditions, request_containing_directory = containing_directory}
				if r2, ext2 := node_module_name_resolver_worker(&diagnostic_state, module_name, containing_directory, EXT_TypeScript | EXT_Declaration); r2.ok && ext2 {
					alternate = r2.path
				}
			} else if (!r.ok || wanted_types_but_got_js) && kind == .Node10 {
				conds := make([dynamic]string)
				append(&conds, "import", "types")
				append(&conds, ..o.custom_conditions[:])
				diagnostic_state := Resolution_State{p = p, features = FEAT_All, conditions = conds[:], request_containing_directory = containing_directory}
				if r2, ext2 := node_module_name_resolver_worker(&diagnostic_state, module_name, containing_directory, EXT_TypeScript | EXT_Declaration); r2.ok && ext2 {
					alternate = r2.path
				}
			}
		}
	}
	p.last_unresolved_alternate = ""
	if !r.ok {
		p.last_unresolved_alternate = alternate
		return nil
	}
	m := new(Resolved_Module)
	m.resolved_file_name = r.path
	m.extension = r.ext
	m.resolved_using_ts_extension = r.using_ts_ext
	m.is_external_library_import = external
	m.alternate_result = alternate
	if external { m.package_name = package_id_name_of(p, r.path) }
	return m
}

// package_id_key_of: TS packageIdToString (name@version + the file's path
// within the package) for a file inside node_modules; "" without a packageId.
package_id_key_of :: proc(p: ^Program, path: string) -> string {
	i := strings.last_index(path, "/node_modules/")
	if i < 0 { return "" }
	rest := path[i + len("/node_modules/"):]
	seg := strings.index_byte(rest, '/')
	if seg < 0 { return "" }
	if rest[0] == '@' {
		s2 := strings.index_byte(rest[seg + 1:], '/')
		if s2 < 0 { return "" }
		seg = seg + 1 + s2
	}
	st := Resolution_State{p = p}
	root := path[:i + len("/node_modules/") + seg]
	info := get_package_json_info(&st, root, false)
	if info == nil || info.contents.json == nil { return "" }
	name := json_prop(info.contents.json, "name")
	version := json_prop(info.contents.json, "version")
	if name == nil || name.kind != .String || version == nil || version.kind != .String { return "" }
	return strings.concatenate({name.s, "/", path[len(root) + 1:], "@", version.s})
}

// package_id_name_of: the packageId name of a file inside node_modules (the
// innermost package root's package.json name, when it has a name and version).
package_id_name_of :: proc(p: ^Program, path: string) -> string {
	i := strings.last_index(path, "/node_modules/")
	if i < 0 { return "" }
	rest := path[i + len("/node_modules/"):]
	seg := strings.index_byte(rest, '/')
	if seg < 0 { return "" }
	if rest[0] == '@' {
		s2 := strings.index_byte(rest[seg + 1:], '/')
		if s2 < 0 { return "" }
		seg = seg + 1 + s2
	}
	st := Resolution_State{p = p}
	info := get_package_json_info(&st, path[:i + len("/node_modules/") + seg], false)
	if info == nil || info.contents.json == nil { return "" }
	name := json_prop(info.contents.json, "name")
	version := json_prop(info.contents.json, "version")
	if name == nil || name.kind != .String || version == nil || version.kind != .String { return "" }
	return name.s
}

resolve_type_reference_directive :: proc(p: ^Program, name, containing_file: string, mode: ast.Resolution_Mode = .None) -> ^Resolved_Module {
	features := get_node_resolution_features(p.options)
	if mode != .None { features |= FEAT_All }
	mrk := core.get_emit_module_resolution_kind(p.options)
	if mode == .ES_Next && (mrk == .Node16 || mrk == .NodeNext) { features |= FEAT_Esm_Mode }
	st := Resolution_State{p = p, features = features, conditions = features & FEAT_Exports != 0 ? get_conditions(p.options, mode) : nil}
	// primary lookup: type roots
	for root in get_effective_type_roots(p) {
		name_for_lookup := name
		if strings.has_suffix(root, "/node_modules/@types") || strings.has_suffix(root, "/node_modules/@types/") {
			name_for_lookup = mangle_scoped_package_name(name)
		}
		candidate := normalize_path(combine_paths(root, name_for_lookup))
		dir_exists := directory_probably_exists(p, root)
		if len(p.options.type_roots) > 0 {
			// custom typeRoots resolve as a file or a directory, like modules
			if r := load_module_from_file(&st, EXT_Declaration, candidate, !dir_exists); r.ok {
				m := new(Resolved_Module)
				m^ = {resolved_file_name = r.path, extension = r.ext}
				return m
			}
		}
		pkg := get_package_json_info(&st, candidate, !dir_exists)
		if r := load_node_module_from_directory_worker(&st, EXT_Declaration, candidate, !dir_exists, pkg); r.ok {
			m := new(Resolved_Module)
			m^ = {resolved_file_name = r.path, extension = r.ext}
			return m
		}
	}
	// secondary lookup: node_modules from the containing file (skipped for
	// automatic type directives when typeRoots is specified)
	if len(p.options.type_roots) > 0 && strings.has_suffix(containing_file, INFERRED_TYPES_CONTAINING_FILE) { return nil }
	dir := get_directory_path(get_normalized_absolute_path(containing_file, p.host.current_directory))
	if r := load_module_from_nearest_node_modules_directory(&st, EXT_Declaration, name, dir, false); r.ok {
		m := new(Resolved_Module)
		m^ = {resolved_file_name = r.path, extension = r.ext, is_external_library_import = true}
		return m
	}
	return nil
}

// get_implied_node_format_for_file: TS getImpliedNodeFormatForFileWorker.
// Returns the format and the package.json scope's "type" field.
get_implied_node_format_for_file :: proc(p: ^Program, file_name: string) -> (format: ast.Resolution_Mode, package_type: string, package_directory: string) {
	if file_extension_is(file_name, ".d.mts") || file_extension_is(file_name, ".mts") || file_extension_is(file_name, ".mjs") { return .ES_Next, "", "" }
	if file_extension_is(file_name, ".d.cts") || file_extension_is(file_name, ".cts") || file_extension_is(file_name, ".cjs") { return .Common_JS, "", "" }
	kind := core.get_emit_module_resolution_kind(p.options)
	should_lookup := kind == .Node16 || kind == .NodeNext || strings.contains(file_name, "/node_modules/")
	if !should_lookup { return .None, "", "" }
	ok_ext := false
	for e in ([]string{".d.ts", ".ts", ".tsx", ".js", ".jsx"}) { if file_extension_is(file_name, e) { ok_ext = true } }
	if !ok_ext { return .None, "", "" }
	st := Resolution_State{p = p}
	scope := get_package_scope_for_path(&st, get_directory_path(get_normalized_absolute_path(file_name, p.host.current_directory)))
	t := package_json_type(scope)
	return t == "module" ? .ES_Next : .Common_JS, strings.clone(t), scope != nil ? strings.clone(scope.directory) : ""
}
