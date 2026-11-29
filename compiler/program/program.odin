package program

import "core:mem"
import "core:mem/virtual"
import "core:strings"

import "../ast"
import "../binder"
import "../core"
import "../jsonc"
import "../parser"
import diag "../diagnostics"

// Host: how the program reads files. read_file returns false when the file
// does not exist.
Host :: struct {
	read_file:         proc(user: rawptr, path: string) -> (string, bool),
	file_exists:       proc(user: rawptr, path: string) -> bool,
	directory_exists:  proc(user: rawptr, path: string) -> bool,
	get_directories:   proc(user: rawptr, path: string) -> []string, // child directory names (optional)
	user:              rawptr,
	current_directory: string,
	default_lib_location: string, // directory holding lib.*.d.ts
}

Resolved_Module :: struct {
	resolved_file_name:        string,
	extension:                 string,
	is_external_library_import: bool,
	file:                      ^ast.Source_File,
	package_name:              string, // packageId.name ("" when the package.json lacks a name or version)
	alternate_result:          string, // types found when exports are ignored (TS alternateResult)
	resolved_using_ts_extension: bool,
}

Program :: struct {
	lib_paths:                 map[string]string, // lib file name -> the file it resolves to (libReplacement)
	package_id_to_file:        map[string]^ast.Source_File, // TS packageIdToSourceFile
	last_unresolved_alternate: string,
	unresolved_alternates:     map[string]string, // file + "\x00" + mode-aware name of failed resolutions -> alternateResult
	options:          ^core.Compiler_Options,
	host:             Host,
	root_names:       []string,
	files:            [dynamic]^ast.Source_File,
	files_by_path:    map[string]^ast.Source_File,
	missing_files:    map[string]struct{},
	// per file: module name -> resolution (nil when unresolved)
	resolved_modules: map[^ast.Source_File]map[string]^Resolved_Module,
	resolved_type_reference_directives: map[^ast.Source_File]map[string]^Resolved_Module,
	default_lib_files: map[^ast.Source_File]struct{},
	// file -> module specifiers (imports) and module augmentation names
	imports:          map[^ast.Source_File][dynamic]^ast.Node,
	module_augmentations: map[^ast.Source_File][dynamic]^ast.Node,
	ambient_module_names: map[^ast.Source_File][dynamic]string,
	diagnostics:      [dynamic]diag.Diagnostic, // file processing diagnostics
	file_diagnostics: map[^ast.Source_File][dynamic]diag.Diagnostic, // located in a referencing file
	skip_default_lib: bool,
	processing_default_lib_files: [dynamic]^ast.Source_File,
	processing_other_files: [dynamic]^ast.Source_File,
	arena:            virtual.Arena,
	allocator:        mem.Allocator,
	package_json_cache: map[string]^Package_Json_Contents, // package.json path -> contents (nil: missing)
	packages_map:     map[string]bool, // package name -> bundles .d.ts (TS getPackagesMap)
	packages_map_computed: bool,
}

// TS getPackagesMap / typesPackageExists / packageBundlesTypes
get_packages_map :: proc(p: ^Program) -> ^map[string]bool {
	if !p.packages_map_computed {
		p.packages_map_computed = true
		for _, per_file in p.resolved_modules {
			for _, m in per_file {
				if m == nil || m.package_name == "" { continue }
				p.packages_map[m.package_name] = m.extension == ".d.ts" || p.packages_map[m.package_name]
			}
		}
	}
	return &p.packages_map
}

types_package_exists :: proc(p: ^Program, package_name: string) -> bool {
	return strings.concatenate({"@types/", mangle_scoped_package_name(package_name)}, context.temp_allocator) in get_packages_map(p)
}

package_bundles_types :: proc(p: ^Program, package_name: string) -> bool {
	return get_packages_map(p)[package_name] or_else false
}

INFERRED_TYPES_CONTAINING_FILE :: "__inferred type names__.ts"

// get_automatic_type_directive_names: TS getAutomaticTypeDirectiveNames.
get_automatic_type_directive_names :: proc(p: ^Program) -> []string {
	if len(p.options.types) > 0 { return p.options.types[:] }
	result := make([dynamic]string)
	if p.host.get_directories == nil || p.host.directory_exists == nil { return result[:] }
	for root in get_effective_type_roots(p) {
		if !p.host.directory_exists(p.host.user, root) { continue }
		for name in p.host.get_directories(p.host.user, root) {
			package_json_path := combine_paths(combine_paths(root, name, context.temp_allocator), "package.json", context.temp_allocator)
			is_not_needed := false
			if file_exists(p, package_json_path) {
				text, _ := p.host.read_file(p.host.user, package_json_path)
				errors: [dynamic]jsonc.Json_Error
				v := jsonc.parse_json(text, &errors)
				if t := json_prop(v, "typings"); t != nil && t.kind == .Null { is_not_needed = true }
			}
			if !is_not_needed && len(name) > 0 && name[0] != '.' { append(&result, name) }
		}
	}
	return result[:]
}

// path_for_lib_file: TS pathForLibFile. Unless libReplacement is false, a
// lib resolves first as the package @typescript/lib-<name> (node10
// resolution from the project directory), else the bundled lib file.
path_for_lib_file :: proc(p: ^Program, lib_file_name: string) -> string {
	if cached, ok := p.lib_paths[lib_file_name]; ok { return cached }
	actual := combine_paths(p.host.default_lib_location, lib_file_name)
	if v, ok := p.options.lib_replacement.?; !ok || v {
		// getLibraryNameFromLibFileName: lib.dom.iterable.d.ts -> @typescript/lib-dom/iterable
		components := strings.split(lib_file_name, ".", context.temp_allocator)
		if len(components) > 1 {
			b := strings.builder_make(context.temp_allocator)
			strings.write_string(&b, "@typescript/lib-")
			strings.write_string(&b, components[1])
			for i := 2; i < len(components) && components[i] != "d"; i += 1 {
				strings.write_byte(&b, i == 2 ? '/' : '-')
				strings.write_string(&b, components[i])
			}
			library_name := strings.clone(strings.to_string(b))
			dir := p.host.current_directory
			if cfg, has := p.options.config_file_path.?; has && cfg != "" { dir = get_directory_path(cfg) }
			resolve_from := combine_paths(dir, strings.concatenate({"__lib_node_modules_lookup_", lib_file_name, "__.ts"}, context.temp_allocator))
			lib_options := new(core.Compiler_Options)
			lib_options.module_resolution = .Node10
			saved := p.options
			p.options = lib_options
			saved_alt := p.last_unresolved_alternate
			m := resolve_module_name(p, library_name, resolve_from)
			p.options = saved
			p.last_unresolved_alternate = saved_alt
			if m != nil { actual = m.resolved_file_name }
		}
	}
	p.lib_paths[lib_file_name] = actual
	return actual
}

// lib_file_name_for: the file of a `lib` option or `/// <reference lib>`
// name (TS libMap), or "" when unknown.
lib_file_name_for :: proc(name: string) -> string {
	switch strings.to_lower(name, context.temp_allocator) {
	case "es5": return "lib.es5.d.ts"
	case "es6", "es2015": return "lib.es2015.d.ts"
	case "es7", "es2016": return "lib.es2016.d.ts"
	case "es2017": return "lib.es2017.d.ts"
	case "es2018": return "lib.es2018.d.ts"
	case "es2019": return "lib.es2019.d.ts"
	case "es2020": return "lib.es2020.d.ts"
	case "es2021": return "lib.es2021.d.ts"
	case "es2022": return "lib.es2022.d.ts"
	case "es2023": return "lib.es2023.d.ts"
	case "es2024": return "lib.es2024.d.ts"
	case "esnext": return "lib.esnext.d.ts"
	case "dom": return "lib.dom.d.ts"
	case "dom.iterable": return "lib.dom.iterable.d.ts"
	case "dom.asynciterable": return "lib.dom.asynciterable.d.ts"
	case "webworker": return "lib.webworker.d.ts"
	case "webworker.importscripts": return "lib.webworker.importscripts.d.ts"
	case "webworker.iterable": return "lib.webworker.iterable.d.ts"
	case "webworker.asynciterable": return "lib.webworker.asynciterable.d.ts"
	case "scripthost": return "lib.scripthost.d.ts"
	case "es2015.core": return "lib.es2015.core.d.ts"
	case "es2015.collection": return "lib.es2015.collection.d.ts"
	case "es2015.generator": return "lib.es2015.generator.d.ts"
	case "es2015.iterable": return "lib.es2015.iterable.d.ts"
	case "es2015.promise": return "lib.es2015.promise.d.ts"
	case "es2015.proxy": return "lib.es2015.proxy.d.ts"
	case "es2015.reflect": return "lib.es2015.reflect.d.ts"
	case "es2015.symbol": return "lib.es2015.symbol.d.ts"
	case "es2015.symbol.wellknown": return "lib.es2015.symbol.wellknown.d.ts"
	case "es2016.array.include": return "lib.es2016.array.include.d.ts"
	case "es2016.intl": return "lib.es2016.intl.d.ts"
	case "es2017.arraybuffer": return "lib.es2017.arraybuffer.d.ts"
	case "es2017.date": return "lib.es2017.date.d.ts"
	case "es2017.object": return "lib.es2017.object.d.ts"
	case "es2017.sharedmemory": return "lib.es2017.sharedmemory.d.ts"
	case "es2017.string": return "lib.es2017.string.d.ts"
	case "es2017.intl": return "lib.es2017.intl.d.ts"
	case "es2017.typedarrays": return "lib.es2017.typedarrays.d.ts"
	case "es2018.asyncgenerator": return "lib.es2018.asyncgenerator.d.ts"
	case "es2018.asynciterable", "esnext.asynciterable": return "lib.es2018.asynciterable.d.ts"
	case "es2018.intl": return "lib.es2018.intl.d.ts"
	case "es2018.promise": return "lib.es2018.promise.d.ts"
	case "es2018.regexp": return "lib.es2018.regexp.d.ts"
	case "es2019.array": return "lib.es2019.array.d.ts"
	case "es2019.object": return "lib.es2019.object.d.ts"
	case "es2019.string": return "lib.es2019.string.d.ts"
	case "es2019.symbol", "esnext.symbol": return "lib.es2019.symbol.d.ts"
	case "es2019.intl": return "lib.es2019.intl.d.ts"
	case "es2020.bigint", "esnext.bigint": return "lib.es2020.bigint.d.ts"
	case "es2020.date": return "lib.es2020.date.d.ts"
	case "es2020.promise": return "lib.es2020.promise.d.ts"
	case "es2020.sharedmemory": return "lib.es2020.sharedmemory.d.ts"
	case "es2020.string": return "lib.es2020.string.d.ts"
	case "es2020.symbol.wellknown": return "lib.es2020.symbol.wellknown.d.ts"
	case "es2020.intl": return "lib.es2020.intl.d.ts"
	case "es2020.number": return "lib.es2020.number.d.ts"
	case "es2021.promise": return "lib.es2021.promise.d.ts"
	case "es2021.string": return "lib.es2021.string.d.ts"
	case "es2021.weakref", "esnext.weakref": return "lib.es2021.weakref.d.ts"
	case "es2021.intl": return "lib.es2021.intl.d.ts"
	case "es2022.array": return "lib.es2022.array.d.ts"
	case "es2022.error": return "lib.es2022.error.d.ts"
	case "es2022.intl": return "lib.es2022.intl.d.ts"
	case "es2022.object": return "lib.es2022.object.d.ts"
	case "es2022.string": return "lib.es2022.string.d.ts"
	case "es2022.regexp": return "lib.es2022.regexp.d.ts"
	case "es2023.array": return "lib.es2023.array.d.ts"
	case "es2023.collection": return "lib.es2023.collection.d.ts"
	case "es2023.intl": return "lib.es2023.intl.d.ts"
	case "es2024.arraybuffer": return "lib.es2024.arraybuffer.d.ts"
	case "es2024.collection": return "lib.es2024.collection.d.ts"
	case "es2024.object", "esnext.object": return "lib.es2024.object.d.ts"
	case "es2024.promise": return "lib.es2024.promise.d.ts"
	case "es2024.regexp", "esnext.regexp": return "lib.es2024.regexp.d.ts"
	case "es2024.sharedmemory": return "lib.es2024.sharedmemory.d.ts"
	case "es2024.string", "esnext.string": return "lib.es2024.string.d.ts"
	case "esnext.array": return "lib.esnext.array.d.ts"
	case "esnext.collection": return "lib.esnext.collection.d.ts"
	case "esnext.intl": return "lib.esnext.intl.d.ts"
	case "esnext.disposable": return "lib.esnext.disposable.d.ts"
	case "esnext.promise": return "lib.esnext.promise.d.ts"
	case "esnext.decorators": return "lib.esnext.decorators.d.ts"
	case "esnext.iterator": return "lib.esnext.iterator.d.ts"
	case "esnext.float16": return "lib.esnext.float16.d.ts"
	case "esnext.error": return "lib.esnext.error.d.ts"
	case "esnext.sharedmemory": return "lib.esnext.sharedmemory.d.ts"
	case "decorators": return "lib.decorators.d.ts"
	case "decorators.legacy": return "lib.decorators.legacy.d.ts"
	}
	return ""
}

// lib_names: TS `libs`, the lib names in declaration order (used to sort
// default library files).
lib_names := [?]string{
	"es5", "es6", "es2015", "es7", "es2016", "es2017", "es2018", "es2019", "es2020", "es2021", "es2022",
	"es2023", "es2024", "esnext", "dom", "dom.iterable", "dom.asynciterable", "webworker",
	"webworker.importscripts", "webworker.iterable", "webworker.asynciterable", "scripthost",
	"es2015.core", "es2015.collection", "es2015.generator", "es2015.iterable", "es2015.promise",
	"es2015.proxy", "es2015.reflect", "es2015.symbol", "es2015.symbol.wellknown", "es2016.array.include",
	"es2016.intl", "es2017.arraybuffer", "es2017.date", "es2017.object", "es2017.sharedmemory",
	"es2017.string", "es2017.intl", "es2017.typedarrays", "es2018.asyncgenerator", "es2018.asynciterable",
	"es2018.intl", "es2018.promise", "es2018.regexp", "es2019.array", "es2019.object", "es2019.string",
	"es2019.symbol", "es2019.intl", "es2020.bigint", "es2020.date", "es2020.promise", "es2020.sharedmemory",
	"es2020.string", "es2020.symbol.wellknown", "es2020.intl", "es2020.number", "es2021.promise",
	"es2021.string", "es2021.weakref", "es2021.intl", "es2022.array", "es2022.error", "es2022.intl",
	"es2022.object", "es2022.string", "es2022.regexp", "es2023.array", "es2023.collection", "es2023.intl",
	"es2024.arraybuffer", "es2024.collection", "es2024.object", "es2024.promise", "es2024.regexp",
	"es2024.sharedmemory", "es2024.string", "esnext.array", "esnext.collection", "esnext.symbol",
	"esnext.asynciterable", "esnext.intl", "esnext.disposable", "esnext.bigint", "esnext.string",
	"esnext.promise", "esnext.weakref", "esnext.decorators", "esnext.object", "esnext.array",
	"esnext.regexp", "esnext.string", "esnext.iterator", "esnext.promise", "esnext.float16",
	"esnext.error", "esnext.sharedmemory", "decorators", "decorators.legacy",
}

// get_default_lib_file_name: TS getDefaultLibFileName.
get_default_lib_file_name :: proc(o: ^core.Compiler_Options) -> string {
	#partial switch core.get_emit_script_target(o) {
	case .ESNext: return "lib.esnext.full.d.ts"
	case .ES2024: return "lib.es2024.full.d.ts"
	case .ES2023: return "lib.es2023.full.d.ts"
	case .ES2022: return "lib.es2022.full.d.ts"
	case .ES2021: return "lib.es2021.full.d.ts"
	case .ES2020: return "lib.es2020.full.d.ts"
	case .ES2019: return "lib.es2019.full.d.ts"
	case .ES2018: return "lib.es2018.full.d.ts"
	case .ES2017: return "lib.es2017.full.d.ts"
	case .ES2016: return "lib.es2016.full.d.ts"
	case .ES2015: return "lib.es6.d.ts"
	}
	return "lib.d.ts"
}

create_program :: proc(root_names: []string, options: ^core.Compiler_Options, host: Host) -> ^Program {
	p := new(Program)
	_ = virtual.arena_init_growing(&p.arena)
	p.allocator = virtual.arena_allocator(&p.arena)
	context.allocator = p.allocator
	p.options = options
	p.host = host
	p.root_names = root_names
	p.skip_default_lib = core.is_true(options.no_lib)

	for name in root_names {
		process_root_file(p, name, false, false)
	}
	// automatic type directives (compilerOptions.types or the type roots)
	if len(root_names) > 0 {
		type_references := get_automatic_type_directive_names(p)
		if len(type_references) > 0 {
			containing := combine_paths(p.host.current_directory, INFERRED_TYPES_CONTAINING_FILE)
			for name in type_references {
				r := resolve_type_reference_directive(p, name, containing)
				if r != nil {
					r.file = process_source_file(p, r.resolved_file_name, false, false, nil, -1)
				} else {
					d := diag.Diagnostic{message = diag.Cannot_find_type_definition_file_for_0}
					d.args[0] = name
					reason_msg := len(options.types) > 0 ? diag.Entry_point_of_type_library_0_specified_in_compilerOptions : diag.Entry_point_for_implicit_type_library_0
					reason := new(diag.Message_Chain)
					reason^ = {text = diag.format_message(reason_msg.text, {name}, context.allocator), code = reason_msg.code, category = .Message}
					because := new(diag.Message_Chain)
					because^ = {text = diag.The_file_is_in_the_program_because_Colon.text, code = diag.The_file_is_in_the_program_because_Colon.code, category = .Message}
					append(&because.next, reason)
					head := new(diag.Message_Chain)
					head^ = {text = diag.format(d, context.allocator), code = d.message.code, category = d.message.category}
					append(&head.next, because)
					d.chain = head
					append(&p.diagnostics, d)
				}
			}
		}
	}
	if len(root_names) > 0 && !p.skip_default_lib {
		if len(options.lib) == 0 {
			process_root_file(p, combine_paths(host.default_lib_location, get_default_lib_file_name(options)), true, false)
		} else {
			for lib in options.lib {
				file_name := lib_file_name_for(lib)
				if file_name == "" { continue } // reported by option validation
				process_root_file(p, path_for_lib_file(p, file_name), true, false)
			}
		}
	}
	// default library files first, sorted by priority (stable)
	libs := p.processing_default_lib_files[:]
	for i in 1 ..< len(libs) {
		j := i
		for j > 0 && default_lib_priority(p, libs[j - 1]) > default_lib_priority(p, libs[j]) {
			libs[j - 1], libs[j] = libs[j], libs[j - 1]
			j -= 1
		}
	}
	for f in libs { append(&p.files, f); p.default_lib_files[f] = {} }
	for f in p.processing_other_files { append(&p.files, f) }

	for f in p.files {
		binder.bind_source_file(f, options)
	}
	verify_compiler_options(p)
	return p
}

@(private)
default_lib_priority :: proc(p: ^Program, f: ^ast.Source_File) -> int {
	if strings.has_prefix(f.file_name, p.host.default_lib_location) {
		base := get_base_file_name(f.file_name)
		if base == "lib.d.ts" || base == "lib.es6.d.ts" { return 0 }
		name := strings.trim_suffix(strings.trim_prefix(base, "lib."), ".d.ts")
		for l, i in lib_names {
			if l == name { return i + 1 }
		}
	}
	return len(lib_names) + 2
}

process_root_file :: proc(p: ^Program, file_name: string, is_default_lib, ignore_no_default_lib: bool) {
	process_source_file(p, normalize_path(file_name), is_default_lib, ignore_no_default_lib, nil, -1)
}

supported_ts_extensions := [?]string{".ts", ".tsx", ".d.ts", ".cts", ".d.cts", ".mts", ".d.mts"}
supported_js_extensions := [?]string{".js", ".jsx", ".mjs", ".cjs"}

@(private)
is_supported_extension :: proc(p: ^Program, name: string) -> bool {
	for e in supported_ts_extensions { if file_extension_is(name, e) { return true } }
	if core.get_allow_js(p.options) {
		for e in supported_js_extensions { if file_extension_is(name, e) { return true } }
	}
	if core.get_resolve_json_module(p.options) && file_extension_is(name, ".json") { return true }
	return false
}

@(private)
has_js_file_extension :: proc(name: string) -> bool {
	for e in supported_js_extensions { if file_extension_is(name, e) { return true } }
	return false
}

// process_source_file: TS getSourceFileFromReferenceWorker + findSourceFile.
// referencing is the file whose reference is processed (nil for roots).
process_source_file :: proc(p: ^Program, file_name: string, is_default_lib, ignore_no_default_lib: bool, referencing: ^ast.Source_File, ref_index: int) -> ^ast.Source_File {
	// TS `fail`: a global diagnostic for roots, a diagnostic at the
	// reference for triple-slash references, nothing otherwise.
	fail :: proc(p: ^Program, referencing: ^ast.Source_File, ref_index: int, message: diag.Message, args: ..string) {
		if referencing == nil {
			// createDiagnosticExplainingFile: why the root file is in the program
			d := diag.Diagnostic{message = message}
			for a, i in args { if i < len(d.args) { d.args[i] = a } }
			reason := new(diag.Message_Chain)
			reason^ = {text = diag.Root_file_specified_for_compilation.text, code = diag.Root_file_specified_for_compilation.code, category = .Message}
			because := new(diag.Message_Chain)
			because^ = {text = diag.The_file_is_in_the_program_because_Colon.text, code = diag.The_file_is_in_the_program_because_Colon.code, category = .Message}
			append(&because.next, reason)
			head := new(diag.Message_Chain)
			head^ = {text = diag.format(d, context.allocator), code = message.code, category = message.category}
			append(&head.next, because)
			d.chain = head
			append(&p.diagnostics, d)
		} else if ref_index >= 0 && ref_index < len(referencing.referenced_files) {
			ref := referencing.referenced_files[ref_index]
			d := diag.Diagnostic{message = message, start = ref.pos, length = ref.end - ref.pos, file = referencing, has_file = true}
			for a, i in args { if i < len(d.args) { d.args[i] = a } }
			if p.file_diagnostics[referencing] == nil { p.file_diagnostics[referencing] = make([dynamic]diag.Diagnostic) }
			append(&p.file_diagnostics[referencing], d)
		}
	}
	can_fail := referencing == nil || ref_index >= 0
	if has_extension(file_name) {
		if !core.is_true(p.options.allow_non_ts_extensions) && !is_supported_extension(p, file_name) {
			if can_fail {
				if has_js_file_extension(file_name) {
					fail(p, referencing, ref_index, diag.File_0_is_a_JavaScript_file_Did_you_mean_to_enable_the_allowJs_option, file_name)
				} else {
					fail(p, referencing, ref_index, diag.File_0_has_an_unsupported_extension_The_only_supported_extensions_are_1, file_name, supported_extensions_text(p))
				}
			}
			return nil
		}
		file := find_source_file(p, file_name, is_default_lib, ignore_no_default_lib)
		if can_fail {
			if file == nil {
				fail(p, referencing, ref_index, diag.File_0_not_found, file_name)
			} else if referencing != nil && ref_index >= 0 && file == referencing {
				fail(p, referencing, ref_index, diag.A_file_cannot_have_a_reference_to_itself)
			}
		}
		return file
	}
	if core.is_true(p.options.allow_non_ts_extensions) {
		if f := find_source_file(p, file_name, is_default_lib, ignore_no_default_lib); f != nil { return f }
		if can_fail { fail(p, referencing, ref_index, diag.File_0_not_found, file_name) }
		return nil
	}
	for ext in ([]string{".ts", ".tsx", ".d.ts"}) {
		name := strings.concatenate({file_name, ext})
		if f := find_source_file(p, name, is_default_lib, ignore_no_default_lib); f != nil { return f }
	}
	if can_fail { fail(p, referencing, ref_index, diag.Could_not_resolve_the_path_0_with_the_extensions_Colon_1, file_name, supported_extensions_text(p)) }
	return nil
}

@(private)
supported_extensions_text :: proc(p: ^Program) -> string {
	b := strings.builder_make()
	exts := make([dynamic]string, context.temp_allocator)
	if core.get_allow_js(p.options) {
		// allSupportedExtensions: each module kind's TS and JS extensions together
		append(&exts, ".ts", ".tsx", ".d.ts", ".js", ".jsx", ".cts", ".d.cts", ".cjs", ".mts", ".d.mts", ".mjs")
	} else {
		append(&exts, ".ts", ".tsx", ".d.ts", ".cts", ".d.cts", ".mts", ".d.mts")
	}
	for e, i in exts {
		if i > 0 { strings.write_string(&b, ", ") }
		strings.write_string(&b, "'")
		strings.write_string(&b, e)
		strings.write_string(&b, "'")
	}
	return strings.to_string(b)
}

add_global_diagnostic :: proc(p: ^Program, message: diag.Message, args: ..string) {
	d := diag.Diagnostic{message = message}
	for a, i in args { if i < len(d.args) { d.args[i] = a } }
	append(&p.diagnostics, d)
}

@(private)
find_source_file :: proc(p: ^Program, file_name: string, is_default_lib, ignore_no_default_lib: bool) -> ^ast.Source_File {
	path := get_normalized_absolute_path(file_name, p.host.current_directory)
	if f, ok := p.files_by_path[path]; ok { return f }
	if path in p.missing_files { return nil }
	text, ok := p.host.read_file(p.host.user, path)
	if !ok {
		p.missing_files[path] = {}
		return nil
	}
	file := parser.parse_source_file(file_name, text, int(core.get_emit_script_target(p.options)))
	file.implied_node_format, file.package_json_type, file.package_json_directory = get_implied_node_format_for_file(p, path)
	file.implied_node_format_set = true
	set_external_module_indicator(file, p.options)
	p.files_by_path[path] = file
	p.skip_default_lib = p.skip_default_lib || (file.has_no_default_lib && !ignore_no_default_lib)
	if !core.is_true(p.options.no_resolve) {
		for ref, i in file.referenced_files {
			process_source_file(p, resolve_tripleslash_reference(ref.file_name, file.file_name), is_default_lib, false, file, i)
		}
		process_type_reference_directives(p, file)
	}
	if !core.is_true(p.options.no_lib) {
		for ref in file.lib_reference_directives {
			lib := lib_file_name_for(ref.file_name)
			if lib != "" {
				process_root_file(p, path_for_lib_file(p, lib), true, true)
			}
		}
	}
	process_imported_modules(p, file)
	if is_default_lib {
		append(&p.processing_default_lib_files, file)
	} else {
		append(&p.processing_other_files, file)
	}
	return file
}

resolve_tripleslash_reference :: proc(module_name, containing_file: string) -> string {
	base := get_directory_path(containing_file)
	reference := normalize_slashes(module_name, context.temp_allocator)
	if is_rooted(reference) { return normalize_path(reference) }
	return normalize_path(combine_paths(base, reference, context.temp_allocator))
}

@(private)
process_type_reference_directives :: proc(p: ^Program, file: ^ast.Source_File) {
	for ref in file.type_reference_directives {
		mode := ref.resolution_mode != .None ? ref.resolution_mode : get_default_resolution_mode_for_file(file, p.options)
		r := resolve_type_reference_directive(p, ref.file_name, file.file_name, mode)
		if p.resolved_type_reference_directives[file] == nil {
			p.resolved_type_reference_directives[file] = make(map[string]^Resolved_Module)
		}
		m := &p.resolved_type_reference_directives[file]
		m[ref.file_name] = r
		if r != nil {
			r.file = process_package_source_file(p, r.resolved_file_name, file)
		} else {
			d := diag.Diagnostic{message = diag.Cannot_find_type_definition_file_for_0, start = ref.pos, length = ref.end - ref.pos, file = file, has_file = true}
			d.args[0] = ref.file_name
			if p.file_diagnostics[file] == nil { p.file_diagnostics[file] = make([dynamic]diag.Diagnostic) }
			append(&p.file_diagnostics[file], d)
		}
	}
}

// collect_external_module_references: TS collectExternalModuleReferences.
@(private)
collect_external_module_references :: proc(p: ^Program, file: ^ast.Source_File) {
	imports := make([dynamic]^ast.Node)
	augmentations := make([dynamic]^ast.Node)
	ambient := make([dynamic]string)
	is_external := file.external_module_indicator != nil
	collect :: proc(p: ^Program, file: ^ast.Source_File, node: ^ast.Node, in_ambient_module, is_external: bool,
		imports, augmentations: ^[dynamic]^ast.Node, ambient: ^[dynamic]string) {
		if is_any_import_or_re_export(node) {
			name := get_external_module_name(node)
			if name != nil && name.kind == .String_Literal {
				text := ast.identifier_text(name)
				if text != "" && (!in_ambient_module || !is_external_module_name_relative(text)) {
					append(imports, name)
				}
			}
		} else if node.kind == .Module_Declaration {
			if ast.is_ambient_module(node) && (in_ambient_module || ast.has_syntactic_modifier(node, .Ambient) || file.is_declaration_file) {
				name := ast.node_name(node)
				text := ast.identifier_text(name)
				if is_external || (in_ambient_module && !is_external_module_name_relative(text)) {
					append(augmentations, name)
				} else if !in_ambient_module {
					if file.is_declaration_file { append(ambient, text) }
					body := ast.body_of(node)
					if body != nil && body.kind == .Module_Block {
						for s in ast.nodes(ast.statements_of(body)) {
							collect(p, file, s, true, is_external, imports, augmentations, ambient)
						}
					}
				}
			}
		}
	}
	for s in ast.nodes(ast.statements_of(file.root)) {
		collect(p, file, s, false, is_external, &imports, &augmentations, &ambient)
	}
	if (core.get_isolated_modules(p.options) || is_external) && (file.is_js || !file.is_declaration_file) {
		if core.is_true(p.options.import_helpers) {
			inject_at(&imports, 0, create_synthetic_import("tslib", file))
		}
		if base, ok := get_jsx_implicit_import_base(p.options, file); ok {
			// the synthesized JSX import is first, or after tslib
			inject_at(&imports, core.is_true(p.options.import_helpers) ? 1 : 0, create_synthetic_import(get_jsx_runtime_import(base, p.options), file))
		}
	}
	if .Possibly_Contains_Dynamic_Import in file.root.flags || file.is_js {
		collect_dynamic_imports(file.root, file.is_js, &imports)
	}
	p.imports[file] = imports
	p.module_augmentations[file] = augmentations
	p.ambient_module_names[file] = ambient
}

// collect_dynamic_imports: TS forEachDynamicImportOrRequireCall with
// includeTypeSpaceImports and requireStringLiteralLikeArgument.
@(private)
collect_dynamic_imports :: proc(root: ^ast.Node, is_js: bool, imports: ^[dynamic]^ast.Node) {
	State :: struct { is_js: bool, imports: ^[dynamic]^ast.Node }
	st := State{is_js, imports}
	visit :: proc(n: ^ast.Node, user: rawptr) -> bool {
		st := (^State)(user)
		if n.kind == .Call_Expression {
			d := n.data.(ast.Call)
			args := ast.nodes(d.arguments)
			is_import := ast.is_import_call(n)
			is_require := st.is_js && ast.is_require_call(n, true)
			if (is_import || is_require) && len(args) > 0 {
				a := args[0]
				if a.kind == .String_Literal || a.kind == .No_Substitution_Template_Literal {
					append(st.imports, a)
				}
			}
		} else if n.kind == .Import_Type {
			arg := n.data.(ast.Import_Type).argument
			if arg != nil && arg.kind == .Literal_Type {
				lit := arg.data.(ast.Single).child
				if lit != nil && lit.kind == .String_Literal { append(st.imports, lit) }
			}
		} else if n.kind == .JSDoc_Import_Tag {
			spec := n.data.(ast.JSDoc_Tag).module_specifier
			if spec != nil && spec.kind == .String_Literal { append(st.imports, spec) }
		}
		if st.is_js { for j in n.jsdoc { visit(j, user) } }
		ast.for_each_child(n, visit, user)
		return false
	}
	ast.for_each_child(root, visit, &st)
}

is_any_import_or_re_export :: proc(node: ^ast.Node) -> bool {
	#partial switch node.kind {
	case .Import_Declaration, .Export_Declaration:
		return true
	case .Import_Equals_Declaration:
		ref := node.data.(ast.Declaration).body
		return ref != nil && ref.kind == .External_Module_Reference
	}
	return false
}

// get_external_module_name: the module specifier of an import/export.
get_external_module_name :: proc(node: ^ast.Node) -> ^ast.Node {
	#partial switch node.kind {
	case .Import_Declaration, .Export_Declaration:
		return ast.module_specifier_of(node)
	case .Import_Equals_Declaration:
		ref := node.data.(ast.Declaration).body
		if ref != nil && ref.kind == .External_Module_Reference { return ref.data.(ast.Single).child }
	}
	return nil
}

@(private)
process_imported_modules :: proc(p: ^Program, file: ^ast.Source_File) {
	collect_external_module_references(p, file)
	names := make([dynamic]^ast.Node, context.temp_allocator)
	append(&names, ..p.imports[file][:])
	for a in p.module_augmentations[file] {
		if a.kind == .String_Literal { append(&names, a) }
	}
	if len(names) == 0 { return }
	resolutions := make(map[string]^Resolved_Module)
	for n in names {
		name := ast.identifier_text(n)
		mode := get_mode_for_usage_location(file, n, p.options)
		key := mode_aware_key(name, mode)
		if key in resolutions { continue }
		r := resolve_module_name(p, name, file.file_name, mode)
		resolutions[strings.clone(key)] = r
		if r == nil && p.last_unresolved_alternate != "" {
			p.unresolved_alternates[strings.concatenate({file.file_name, "\x00", key})] = p.last_unresolved_alternate
		}
	}
	p.resolved_modules[file] = resolutions
	for n in names {
		name := ast.identifier_text(n)
		r := resolutions[mode_aware_key(name, get_mode_for_usage_location(file, n, p.options))]
		if r == nil || r.file != nil { continue }
		is_js := r.extension == ".js" || r.extension == ".jsx" || r.extension == ".mjs" || r.extension == ".cjs"
		if is_js && r.is_external_library_import { continue }
		if is_js && !core.get_allow_js(p.options) { continue }
		if r.extension == ".json" && !core.get_resolve_json_module(p.options) { continue }
		if core.is_true(p.options.no_resolve) { continue }
		r.file = r.is_external_library_import ? process_package_source_file(p, r.resolved_file_name, file) : process_source_file(p, r.resolved_file_name, false, false, file, -1)
	}
}

// process_package_source_file: findSourceFile's packageId dedupe. A file of a
// package name@version already in the program stands in (as a redirect) for
// the same file of another copy of that package.
@(private)
process_package_source_file :: proc(p: ^Program, file_name: string, referencing: ^ast.Source_File) -> ^ast.Source_File {
	path := get_normalized_absolute_path(file_name, p.host.current_directory)
	if existing, ok := p.files_by_path[path]; ok { return existing }
	key := package_id_key_of(p, path)
	if key != "" {
		if existing, ok := p.package_id_to_file[key]; ok {
			p.files_by_path[path] = existing
			return existing
		}
	}
	f := process_source_file(p, file_name, false, false, referencing, -1)
	if key != "" && f != nil && key not_in p.package_id_to_file { p.package_id_to_file[strings.clone(key)] = f }
	return f
}

// get_jsx_runtime_import_specifier: TS getJSXRuntimeImportSpecifier, the
// synthesized JSX runtime import of a file (first, or after tslib).
get_jsx_runtime_import_specifier :: proc(p: ^Program, file: ^ast.Source_File, text: string) -> ^ast.Node {
	imports, ok := p.imports[file]
	if !ok { return nil }
	i := core.is_true(p.options.import_helpers) ? 1 : 0
	if i < len(imports) && imports[i].pos < 0 && ast.identifier_text(imports[i]) == text { return imports[i] }
	return nil
}

// get_existing_import_specifier: the text of the first import in `importing`
// that brought `target_file` into the program, from computeModuleSpecifiers'
// existingSpecifier (file include reasons of kind Import); "" when none.
get_existing_import_specifier :: proc(p: ^Program, importing: ^ast.Source_File, target_file: string) -> string {
	res, ok := p.resolved_modules[importing]
	if !ok { return "" }
	target_mode := get_default_resolution_mode_for_file(importing, p.options)
	names := make([dynamic]^ast.Node, context.temp_allocator)
	append(&names, ..p.imports[importing][:])
	for a in p.module_augmentations[importing] {
		if a.kind == .String_Literal { append(&names, a) }
	}
	for n in names {
		name := ast.identifier_text(n)
		mode := get_mode_for_usage_location(importing, n, p.options)
		r := res[mode_aware_key(name, mode)]
		if r == nil || r.file == nil || r.file.file_name != target_file { continue }
		if mode != .None && target_mode != .None && mode != target_mode { continue }
		return name
	}
	return ""
}

// get_unresolved_alternate_result: the alternateResult of a failed resolution.
get_unresolved_alternate_result :: proc(p: ^Program, file: ^ast.Source_File, name: string, mode: ast.Resolution_Mode = .None) -> string {
	return p.unresolved_alternates[strings.concatenate({file.file_name, "\x00", mode_aware_key(name, mode)}, context.temp_allocator)]
}

get_resolved_module :: proc(p: ^Program, file: ^ast.Source_File, name: string, mode: ast.Resolution_Mode = .None) -> ^Resolved_Module {
	m, ok := p.resolved_modules[file]
	if !ok { return nil }
	return m[mode_aware_key(name, mode)]
}

// mode_aware_key: TS createModeAwareCacheKey.
mode_aware_key :: proc(name: string, mode: ast.Resolution_Mode) -> string {
	if mode == .None { return name }
	return strings.concatenate({mode == .ES_Next ? "99|" : "1|", name}, context.temp_allocator)
}

get_source_file :: proc(p: ^Program, file_name: string) -> ^ast.Source_File {
	return p.files_by_path[get_normalized_absolute_path(file_name, p.host.current_directory, context.temp_allocator)]
}

is_source_file_default_library :: proc(p: ^Program, f: ^ast.Source_File) -> bool {
	return f in p.default_lib_files
}

// set_external_module_indicator: TS getSetExternalModuleIndicator. A file
// forced to be a module without import/export syntax gets its root node as
// the indicator (TS uses `true`).
set_external_module_indicator :: proc(file: ^ast.Source_File, options: ^core.Compiler_Options) {
	if file.external_module_indicator != nil || file.is_declaration_file || file.is_json { return }
	mk := core.get_emit_module_kind(options)
	detection := options.module_detection.? or_else (mk >= .Node16 && mk <= .NodeNext ? core.Module_Detection_Kind.Force : .Auto)
	#partial switch detection {
	case .Force:
		file.external_module_indicator = file.root
	case .Auto:
		jsx := options.jsx.? or_else .None
		if (jsx == .React_JSX || jsx == .React_JSXDev) && file_has_jsx_tag(file.root) {
			file.external_module_indicator = file.root
			return
		}
		// isFileForcedToBeModuleByFormat
		n := file.file_name
		forced := get_implied_node_format_for_emit(file, options) == .ES_Next ||
			strings.has_suffix(n, ".mts") || strings.has_suffix(n, ".mjs") || strings.has_suffix(n, ".cts") || strings.has_suffix(n, ".cjs")
		if forced { file.external_module_indicator = file.root }
	}
}

@(private = "file")
file_has_jsx_tag :: proc(root: ^ast.Node) -> bool {
	found := false
	walk :: proc(n: ^ast.Node, user: rawptr) -> bool {
		f := (^bool)(user)
		if f^ { return true }
		#partial switch n.kind {
		case .Jsx_Element, .Jsx_Self_Closing_Element, .Jsx_Fragment:
			f^ = true
			return true
		}
		ast.for_each_child(n, walk, user)
		return f^
	}
	walk(root, &found)
	return found
}

// create_synthetic_import: TS createSyntheticImport — a module specifier
// for an implicit import (JSX runtime), parented to an import declaration.
create_synthetic_import :: proc(text: string, file: ^ast.Source_File) -> ^ast.Node {
	lit := new(ast.Node)
	lit.kind = .String_Literal
	lit.data = ast.Literal{text = text}
	lit.pos, lit.end = -1, -1
	decl := new(ast.Node)
	decl.kind = .Import_Declaration
	decl.data = ast.Module_Import_Export{module_specifier = lit}
	decl.pos, decl.end = -1, -1
	decl.parent = file.root
	lit.parent = decl
	return lit
}

// get_implied_node_format_for_emit: TS getImpliedNodeFormatForEmitWorker.
get_implied_node_format_for_emit :: proc(file: ^ast.Source_File, options: ^core.Compiler_Options) -> ast.Resolution_Mode {
	format := file.implied_node_format
	if !file.implied_node_format_set {
		// a file outside a program: its format comes from the extension
		n := file.file_name
		if strings.has_suffix(n, ".mts") || strings.has_suffix(n, ".mjs") { format = .ES_Next }
		else if strings.has_suffix(n, ".cts") || strings.has_suffix(n, ".cjs") { format = .Common_JS }
		else {
			kind := core.get_emit_module_resolution_kind(options)
			if kind == .Node16 || kind == .NodeNext { format = .Common_JS }
		}
	}
	mk := core.get_emit_module_kind(options)
	if mk >= .Node16 && mk <= .NodeNext { return format }
	n := file.file_name
	if format == .Common_JS && (file.package_json_type == "commonjs" || strings.has_suffix(n, ".cjs") || strings.has_suffix(n, ".cts")) { return .Common_JS }
	if format == .ES_Next && (file.package_json_type == "module" || strings.has_suffix(n, ".mjs") || strings.has_suffix(n, ".mts")) { return .ES_Next }
	return .None
}

// get_emit_module_format_of_file: TS getEmitModuleFormatOfFileWorker.
get_emit_module_format_of_file :: proc(file: ^ast.Source_File, options: ^core.Compiler_Options) -> core.Module_Kind {
	#partial switch get_implied_node_format_for_emit(file, options) {
	case .ES_Next: return .ESNext
	case .Common_JS: return .CommonJS
	}
	return core.get_emit_module_kind(options)
}

// get_mode_for_usage_location: TS getModeForUsageLocationWorker.
get_mode_for_usage_location :: proc(file: ^ast.Source_File, usage: ^ast.Node, options: ^core.Compiler_Options) -> ast.Resolution_Mode {
	parent := usage.parent
	if parent != nil && (parent.kind == .Import_Declaration || parent.kind == .Export_Declaration || parent.kind == .JSDoc_Import_Tag) {
		if ast.is_exclusively_type_only_import_or_export(parent) {
			if override := get_resolution_mode_override(ast.import_attributes_of(parent)); override != .None { return override }
		}
	}
	if parent != nil && parent.parent != nil && parent.parent.kind == .Import_Type {
		if override := get_resolution_mode_override(parent.parent.data.(ast.Import_Type).attributes); override != .None { return override }
	}
	if import_syntax_affects_module_resolution(options) {
		return get_emit_syntax_for_usage_location(file, usage, options)
	}
	return .None
}

// get_emit_syntax_for_usage_location: TS getEmitSyntaxForUsageLocationWorker.
get_emit_syntax_for_usage_location :: proc(file: ^ast.Source_File, usage: ^ast.Node, options: ^core.Compiler_Options) -> ast.Resolution_Mode {
	walked := ast.walk_up_parenthesized_expressions(usage.parent)
	expr_parent_parent := walked != nil ? walked.parent : nil
	if expr_parent_parent != nil && expr_parent_parent.kind == .Import_Equals_Declaration || usage.parent != nil && ast.is_require_call(usage.parent, false) {
		return .Common_JS
	}
	if walked != nil && ast.is_import_call(walked) {
		mk := core.get_emit_module_kind(options)
		transform := !(mk >= .Node16 && mk <= .NodeNext || mk == .Preserve) && get_emit_module_format_of_file(file, options) < .ES2015
		return transform ? .Common_JS : .ES_Next
	}
	format := get_emit_module_format_of_file(file, options)
	if format == .CommonJS { return .Common_JS }
	if format >= .ES2015 && format <= .ESNext || format == .Preserve { return .ES_Next }
	return .None
}

// get_default_resolution_mode_for_file: TS getDefaultResolutionModeForFileWorker.
get_default_resolution_mode_for_file :: proc(file: ^ast.Source_File, options: ^core.Compiler_Options) -> ast.Resolution_Mode {
	return import_syntax_affects_module_resolution(options) ? get_implied_node_format_for_emit(file, options) : .None
}

// get_resolution_mode_override: TS getResolutionModeOverride (no diagnostics).
get_resolution_mode_override :: proc(attributes: ^ast.Node) -> ast.Resolution_Mode {
	if attributes == nil { return .None }
	elements := ast.nodes(attributes.data.(ast.List_Node).list)
	if len(elements) != 1 { return .None }
	elem := elements[0].data.(ast.Pair)
	if !ast.is_string_literal_like(elem.first) || elem.first.data.(ast.Literal).text != "resolution-mode" { return .None }
	if !ast.is_string_literal_like(elem.second) { return .None }
	switch elem.second.data.(ast.Literal).text {
	case "import": return .ES_Next
	case "require": return .Common_JS
	}
	return .None
}
