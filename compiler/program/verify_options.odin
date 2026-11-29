package program

import "core:strings"

import "../ast"
import "../core"
import "../scanner"
import "../utils"
import diag "../diagnostics"

// verifyCompilerOptions (program.ts): option combination checks reported as
// global diagnostics, plus a few located in the first module file.
verify_compiler_options :: proc(p: ^Program) {
	o := p.options
	opt :: proc(p: ^Program, message: diag.Message, args: ..string) { add_global_diagnostic(p, message, ..args) }
	is_set :: proc(v: Maybe(string)) -> bool { s, ok := v.?; return ok && s != "" }
	strict_null_checks := core.get_strict_option_value(o, o.strict_null_checks)

	if core.is_true(o.strict_property_initialization) && !strict_null_checks {
		opt(p, diag.Option_0_cannot_be_specified_without_specifying_option_1, "strictPropertyInitialization", "strictNullChecks")
	}
	if core.is_true(o.exact_optional_property_types) && !strict_null_checks {
		opt(p, diag.Option_0_cannot_be_specified_without_specifying_option_1, "exactOptionalPropertyTypes", "strictNullChecks")
	}
	isolated := core.is_true(o.isolated_modules)
	verbatim := core.is_true(o.verbatim_module_syntax)
	if (isolated || verbatim) && is_set(o.out_file) {
		opt(p, diag.Option_0_cannot_be_specified_with_option_1, "outFile", verbatim ? "verbatimModuleSyntax" : "isolatedModules")
	}
	if core.is_true(o.isolated_declarations) {
		if core.get_allow_js(o) { opt(p, diag.Option_0_cannot_be_specified_with_option_1, "allowJs", "isolatedDeclarations") }
		if !core.get_emit_declarations(o) {
			opt(p, diag.Option_0_cannot_be_specified_without_specifying_option_1_or_option_2, "isolatedDeclarations", "declaration", "composite")
		}
	}
	if core.is_true(o.inline_source_map) {
		if core.is_true(o.source_map) { opt(p, diag.Option_0_cannot_be_specified_with_option_1, "sourceMap", "inlineSourceMap") }
		if is_set(o.map_root) { opt(p, diag.Option_0_cannot_be_specified_with_option_1, "mapRoot", "inlineSourceMap") }
	}
	if core.is_true(o.composite) {
		if d, ok := o.declaration.?; ok && !d { opt(p, diag.Composite_projects_may_not_disable_declaration_emit, "declaration") }
		if d, ok := o.incremental.?; ok && !d { opt(p, diag.Composite_projects_may_not_disable_incremental_compilation, "declaration") }
	}
	output_file := is_set(o.out_file)
	if !is_set(o.ts_build_info_file) && core.is_true(o.incremental) && !output_file && !is_set(o.config_file_path) {
		opt(p, diag.Option_incremental_can_only_be_specified_using_tsconfig_emitting_to_single_file_or_when_option_tsBuildInfoFile_is_specified)
	}

	verify_deprecated_compiler_options(p)

	if !core.is_true(o.source_map) && !core.is_true(o.inline_source_map) {
		if core.is_true(o.inline_sources) {
			opt(p, diag.Option_0_can_only_be_used_when_either_option_inlineSourceMap_or_option_sourceMap_is_provided, "inlineSources")
		}
		if is_set(o.source_root) {
			opt(p, diag.Option_0_can_only_be_used_when_either_option_inlineSourceMap_or_option_sourceMap_is_provided, "sourceRoot")
		}
	}
	if is_set(o.map_root) && !(core.is_true(o.source_map) || core.is_true(o.declaration_map)) {
		opt(p, diag.Option_0_cannot_be_specified_without_specifying_option_1_or_option_2, "mapRoot", "sourceMap", "declarationMap")
	}
	if is_set(o.declaration_dir) {
		if !core.get_emit_declarations(o) {
			opt(p, diag.Option_0_cannot_be_specified_without_specifying_option_1_or_option_2, "declarationDir", "declaration", "composite")
		}
		if output_file { opt(p, diag.Option_0_cannot_be_specified_with_option_1, "declarationDir", "outFile") }
	}
	if core.is_true(o.declaration_map) && !core.get_emit_declarations(o) {
		opt(p, diag.Option_0_cannot_be_specified_without_specifying_option_1_or_option_2, "declarationMap", "declaration", "composite")
	}
	if len(o.lib) > 0 && core.is_true(o.no_lib) {
		opt(p, diag.Option_0_cannot_be_specified_with_option_1, "lib", "noLib")
	}

	language_version := core.get_emit_script_target(o)
	first_module_file: ^ast.Source_File
	for f in p.files {
		if ast.is_external_module(f) && !f.is_declaration_file { first_module_file = f; break }
	}
	module_option, has_module := o.module.?
	if isolated || verbatim {
		if has_module && module_option == .None && language_version < .ES2015 && isolated {
			opt(p, diag.Option_isolatedModules_can_only_be_used_when_either_option_module_is_provided_or_option_target_is_ES2015_or_higher, "isolatedModules", "target")
		}
		if v, ok := o.preserve_const_enums.?; ok && !v {
			opt(p, diag.Option_preserveConstEnums_cannot_be_disabled_when_0_is_enabled, verbatim ? "verbatimModuleSyntax" : "isolatedModules", "preserveConstEnums")
		}
	} else if first_module_file != nil && language_version < .ES2015 && has_module && module_option == .None {
		add_module_file_diagnostic(p, first_module_file, diag.Cannot_use_imports_exports_or_module_augmentations_when_module_is_none)
	}
	if output_file && !core.is_true(o.emit_declaration_only) {
		if has_module && module_option != .None && !(module_option == .AMD || module_option == .System) {
			opt(p, diag.Only_amd_and_system_modules_are_supported_alongside_0, "outFile", "module")
		} else if !has_module && first_module_file != nil {
			add_module_file_diagnostic(p, first_module_file, diag.Cannot_compile_modules_using_option_0_unless_the_module_flag_is_amd_or_system, "outFile")
		}
	}
	module_kind := core.get_emit_module_kind(o)
	module_resolution := core.get_emit_module_resolution_kind(o)
	if core.get_resolve_json_module(o) {
		if module_resolution == .Classic {
			opt(p, diag.Option_resolveJsonModule_cannot_be_specified_when_moduleResolution_is_set_to_classic, "resolveJsonModule")
		} else if module_kind == .None || module_kind == .System || module_kind == .UMD {
			opt(p, diag.Option_resolveJsonModule_cannot_be_specified_when_module_is_set_to_none_system_or_umd, "resolveJsonModule", "module")
		}
	}
	if core.is_true(o.check_js) && !core.get_allow_js(o) {
		opt(p, diag.Option_0_cannot_be_specified_without_specifying_option_1, "checkJs", "allowJs")
	}
	if core.is_true(o.emit_declaration_only) && !core.get_emit_declarations(o) {
		opt(p, diag.Option_0_cannot_be_specified_without_specifying_option_1_or_option_2, "emitDeclarationOnly", "declaration", "composite")
	}
	if core.is_true(o.emit_decorator_metadata) && !core.is_true(o.experimental_decorators) {
		opt(p, diag.Option_0_cannot_be_specified_without_specifying_option_1, "emitDecoratorMetadata", "experimentalDecorators")
	}

	jsx, _ := o.jsx.?
	jsx_name := jsx_option_name(jsx)
	is_react_jsx := jsx == .React_JSX || jsx == .React_JSXDev
	if is_set(o.jsx_factory) {
		if is_set(o.react_namespace) { opt(p, diag.Option_0_cannot_be_specified_with_option_1, "reactNamespace", "jsxFactory") }
		if is_react_jsx { opt(p, diag.Option_0_cannot_be_specified_when_option_jsx_is_1, "jsxFactory", jsx_name) }
		if !is_entity_name_text(o.jsx_factory.?) {
			opt(p, diag.Invalid_value_for_jsxFactory_0_is_not_a_valid_identifier_or_qualified_name, o.jsx_factory.?)
		}
	} else if is_set(o.react_namespace) && !scanner.is_identifier_text(o.react_namespace.?) {
		opt(p, diag.Invalid_value_for_reactNamespace_0_is_not_a_valid_identifier, o.react_namespace.?)
	}
	if is_set(o.jsx_fragment_factory) {
		if !is_set(o.jsx_factory) { opt(p, diag.Option_0_cannot_be_specified_without_specifying_option_1, "jsxFragmentFactory", "jsxFactory") }
		if is_react_jsx { opt(p, diag.Option_0_cannot_be_specified_when_option_jsx_is_1, "jsxFragmentFactory", jsx_name) }
		if !is_entity_name_text(o.jsx_fragment_factory.?) {
			opt(p, diag.Invalid_value_for_jsxFragmentFactory_0_is_not_a_valid_identifier_or_qualified_name, o.jsx_fragment_factory.?)
		}
	}
	if is_set(o.react_namespace) && is_react_jsx {
		opt(p, diag.Option_0_cannot_be_specified_when_option_jsx_is_1, "reactNamespace", jsx_name)
	}
	if is_set(o.jsx_import_source) && jsx == .React {
		opt(p, diag.Option_0_cannot_be_specified_when_option_jsx_is_1, "jsxImportSource", jsx_name)
	}
	if verbatim && (module_kind == .AMD || module_kind == .UMD || module_kind == .System) {
		opt(p, diag.Option_verbatimModuleSyntax_cannot_be_used_when_module_is_set_to_UMD_AMD_or_System, "verbatimModuleSyntax")
	}
	if core.is_true(o.allow_importing_ts_extensions) && !(core.is_true(o.no_emit) || core.is_true(o.emit_declaration_only) || core.is_true(o.rewrite_relative_import_extensions)) {
		opt(p, diag.Option_allowImportingTsExtensions_can_only_be_used_when_either_noEmit_or_emitDeclarationOnly_is_set)
	}
	supports_exports := module_resolution == .Node16 || module_resolution == .NodeNext || module_resolution == .Bundler
	if core.is_true(o.resolve_package_json_exports) && !supports_exports {
		opt(p, diag.Option_0_can_only_be_used_when_moduleResolution_is_set_to_node16_nodenext_or_bundler, "resolvePackageJsonExports")
	}
	if core.is_true(o.resolve_package_json_imports) && !supports_exports {
		opt(p, diag.Option_0_can_only_be_used_when_moduleResolution_is_set_to_node16_nodenext_or_bundler, "resolvePackageJsonImports")
	}
	if len(o.custom_conditions) > 0 && !supports_exports {
		opt(p, diag.Option_0_can_only_be_used_when_moduleResolution_is_set_to_node16_nodenext_or_bundler, "customConditions")
	}
	non_node_esm := module_kind >= .ES2015 && module_kind <= .ESNext
	if module_resolution == .Bundler && !non_node_esm && module_kind != .Preserve {
		opt(p, diag.Option_0_can_only_be_used_when_module_is_set_to_preserve_or_to_es2015_or_later, "bundler")
	}
	node_module := module_kind >= .Node16 && module_kind <= .NodeNext
	node_resolution := module_resolution == .Node16 || module_resolution == .NodeNext
	if node_module && !node_resolution {
		name := module_kind_name(module_kind)
		res_name := (name == "Node16" || name == "NodeNext") ? name : "Node16"
		opt(p, diag.Option_moduleResolution_must_be_set_to_0_or_left_unspecified_when_option_module_is_set_to_1, res_name, name)
	} else if node_resolution && !node_module {
		name := module_resolution == .Node16 ? "Node16" : "NodeNext"
		opt(p, diag.Option_module_must_be_set_to_0_when_option_moduleResolution_is_set_to_1, name, name)
	}

	if !core.is_true(o.no_emit) {
		verify_emit_file_paths(p)
	}
}

@(private = "file")
add_module_file_diagnostic :: proc(p: ^Program, file: ^ast.Source_File, message: diag.Message, args: ..string) {
	indicator := file.external_module_indicator
	span := utils.get_error_span_for_node(file, indicator)
	d := diag.Diagnostic{message = message, start = span.start, length = span.length, file = file, has_file = true}
	for a, i in args { if i < len(d.args) { d.args[i] = a } }
	if p.file_diagnostics[file] == nil { p.file_diagnostics[file] = make([dynamic]diag.Diagnostic) }
	append(&p.file_diagnostics[file], d)
}

@(private = "file")
chain_of :: proc(next: ^diag.Message_Chain, message: diag.Message, args: ..string) -> ^diag.Message_Chain {
	ch := new(diag.Message_Chain)
	ch.text = diag.format_message(message.text, args, context.allocator)
	ch.code = message.code
	ch.category = message.category
	if next != nil { append(&ch.next, next) }
	return ch
}

@(private = "file")
add_chain_diagnostic :: proc(p: ^Program, chain: ^diag.Message_Chain, message: diag.Message) {
	append(&p.diagnostics, diag.Diagnostic{message = message, chain = chain})
}

// verifyDeprecatedCompilerOptions: options deprecated in 5.0 were removed in
// 5.5, so they are always errors.
@(private = "file")
verify_deprecated_compiler_options :: proc(p: ^Program) {
	o := p.options
	if v, ok := o.ignore_deprecations.?; ok && v != "" && v != "5.0" {
		add_global_diagnostic(p, diag.Invalid_value_for_ignoreDeprecations)
	}
	removed :: proc(p: ^Program, name: string, value := "", use_instead := "") {
		message := value == "" ? diag.Option_0_has_been_removed_Please_remove_it_from_your_configuration : diag.Option_0_1_has_been_removed_Please_remove_it_from_your_configuration
		if use_instead == "" {
			add_global_diagnostic(p, message, name, value)
			return
		}
		details := chain_of(nil, diag.Use_0_instead, use_instead)
		add_chain_diagnostic(p, chain_of(details, message, name, value), message)
	}
	if t, ok := o.target.?; ok && t == .ES3 { removed(p, "target", "ES3") }
	if core.is_true(o.no_implicit_use_strict) { removed(p, "noImplicitUseStrict") }
	if core.is_true(o.keyof_strings_only) { removed(p, "keyofStringsOnly") }
	if core.is_true(o.suppress_excess_property_errors) { removed(p, "suppressExcessPropertyErrors") }
	if core.is_true(o.suppress_implicit_any_index_errors) { removed(p, "suppressImplicitAnyIndexErrors") }
	if core.is_true(o.no_strict_generic_checks) { removed(p, "noStrictGenericChecks") }
	if s, ok := o.charset.?; ok && s != "" { removed(p, "charset") }
	if s, ok := o.out.?; ok && s != "" { removed(p, "out", "", "outFile") }
	if _, ok := o.imports_not_used_as_values.?; ok { removed(p, "importsNotUsedAsValues", "", "verbatimModuleSyntax") }
	if core.is_true(o.preserve_value_imports) { removed(p, "preserveValueImports", "", "verbatimModuleSyntax") }
}

// The output-overwrites-input checks of verifyCompilerOptions, for the
// output layouts tsodin emits (outputs next to their inputs).
@(private = "file")
verify_emit_file_paths :: proc(p: ^Program) {
	o := p.options
	seen := make(map[string]bool, 16, context.temp_allocator)
	if out_file, has_out := o.out_file.?; has_out && out_file != "" {
		// a single bundle: the outFile and its declaration file
		has_emittable := false
		for f in p.files { if source_file_may_be_emitted(p, f) { has_emittable = true; break } }
		if !has_emittable { return }
		if !core.is_true(o.emit_declaration_only) { verify(p, out_file, &seen) }
		if core.get_emit_declarations(o) {
			base := out_file
			for ext in ([]string{".js", ".jsx", ".mjs", ".cjs", ".ts", ".tsx"}) { if strings.has_suffix(base, ext) { base = base[:len(base) - len(ext)]; break } }
			verify(p, strings.concatenate({base, ".d.ts"}, context.temp_allocator), &seen)
		}
		return
	}
	// outDir / declarationDir: outputs mirror the inputs below the common
	// source directory (rootDir, or the common directory of emitted files)
	out_dir := ""
	if s, ok := o.out_dir.?; ok && s != "" { out_dir = get_normalized_absolute_path(s, p.host.current_directory) }
	decl_dir := out_dir
	if s, ok := o.declaration_dir.?; ok && s != "" { decl_dir = get_normalized_absolute_path(s, p.host.current_directory) }
	common := ""
	if out_dir != "" || decl_dir != "" {
		if s, ok := o.root_dir.?; ok && s != "" {
			common = get_normalized_absolute_path(s, p.host.current_directory)
		} else {
			have := false
			for f in p.files {
				if !source_file_may_be_emitted(p, f) { continue }
				dir := get_directory_path(f.file_name)
				if !have { common = dir; have = true; continue }
				// common prefix by path components
				for common != dir && !strings.has_prefix(dir, strings.concatenate({strings.trim_right(common, "/"), "/"}, context.temp_allocator)) {
					parent := get_directory_path(common)
					if parent == common { break }
					common = parent
				}
			}
		}
	}
	relocate :: proc(name, common, dir: string) -> string {
		if dir == "" { return name }
		rel := name
		prefix := strings.concatenate({strings.trim_right(common, "/"), "/"}, context.temp_allocator)
		if strings.has_prefix(name, prefix) { rel = name[len(prefix):] } else if common == "/" { rel = strings.trim_left(name, "/") }
		return combine_paths(dir, rel)
	}
	verify :: proc(p: ^Program, name: string, seen: ^map[string]bool) {
		path := get_normalized_absolute_path(name, p.host.current_directory)
		if _, is_input := p.files_by_path[path]; is_input && path not_in seen {
			chain: ^diag.Message_Chain
			if !is_set_str(p.options.config_file_path) {
				chain = chain_of(nil, diag.Adding_a_tsconfig_json_file_will_help_organize_projects_that_contain_both_TypeScript_and_JavaScript_files_Learn_more_at_https_Colon_Slash_Slashaka_ms_Slashtsconfig)
			}
			chain = chain_of(chain, diag.Cannot_write_file_0_because_it_would_overwrite_input_file, name)
			add_chain_diagnostic(p, chain, diag.Cannot_write_file_0_because_it_would_overwrite_input_file)
		}
		if path in seen {
			add_global_diagnostic(p, diag.Cannot_write_file_0_because_it_would_be_overwritten_by_multiple_input_files, name)
		} else {
			seen[path] = true
		}
	}
	for f in p.files {
		if !source_file_may_be_emitted(p, f) { continue }
		if !core.is_true(o.emit_declaration_only) { verify(p, relocate(js_output_name(f.file_name, o), common, out_dir), &seen) }
		if core.get_emit_declarations(o) {
			verify(p, relocate(declaration_output_name(f.file_name), common, decl_dir), &seen)
		}
	}
}

@(private = "file")
is_set_str :: proc(v: Maybe(string)) -> bool { s, ok := v.?; return ok && s != "" }

source_file_may_be_emitted :: proc(p: ^Program, f: ^ast.Source_File) -> bool {
	if f.is_declaration_file { return false }
	if strings.has_prefix(f.file_name, "/.lib/") { return false }
	if strings.has_suffix(f.file_name, ".json") { return false }
	if strings.contains(f.file_name, "/node_modules/") {
		// files found searching node_modules are external libraries; a root
		// file under node_modules is not
		for r in p.root_names {
			if get_normalized_absolute_path(r, p.host.current_directory, context.temp_allocator) == f.file_name { return true }
		}
		return false
	}
	return true
}

@(private = "file")
js_output_name :: proc(name: string, options: ^core.Compiler_Options) -> string {
	ext_at := strings.last_index_byte(name, '.')
	if ext_at < 0 { return strings.concatenate({name, ".js"}) }
	base := name[:ext_at]
	switch name[ext_at:] {
	case ".mts", ".mjs": return strings.concatenate({base, ".mjs"})
	case ".cts", ".cjs": return strings.concatenate({base, ".cjs"})
	case ".jsx", ".tsx":
		if j, ok := options.jsx.?; ok && j == .Preserve { return strings.concatenate({base, ".jsx"}) }
	}
	return strings.concatenate({base, ".js"})
}

@(private = "file")
declaration_output_name :: proc(name: string) -> string {
	ext_at := strings.last_index_byte(name, '.')
	if ext_at < 0 { return strings.concatenate({name, ".d.ts"}) }
	base := name[:ext_at]
	switch name[ext_at:] {
	case ".mts", ".mjs": return strings.concatenate({base, ".d.mts"})
	case ".cts", ".cjs": return strings.concatenate({base, ".d.cts"})
	}
	return strings.concatenate({base, ".d.ts"})
}

@(private = "file")
is_entity_name_text :: proc(text: string) -> bool {
	parts := strings.split(text, ".", context.temp_allocator)
	for part in parts {
		if !scanner.is_identifier_text(part) { return false }
	}
	return len(parts) > 0
}

@(private = "file")
jsx_option_name :: proc(j: core.Jsx_Emit) -> string {
	switch j {
	case .None: return ""
	case .Preserve: return "preserve"
	case .React: return "react"
	case .React_Native: return "react-native"
	case .React_JSX: return "react-jsx"
	case .React_JSXDev: return "react-jsxdev"
	}
	return ""
}

@(private = "file")
module_kind_name :: proc(m: core.Module_Kind) -> string {
	#partial switch m {
	case .Node16: return "Node16"
	case .Node18: return "Node18"
	case .Node20: return "Node20"
	case .NodeNext: return "NodeNext"
	}
	return ""
}
