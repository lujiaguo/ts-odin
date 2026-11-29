package main

// `tsodin [options] [files]`: the tsc command line (executeCommandLine.ts).
// Reads tsconfig.json, type-checks, reports diagnostics in tsc's format and
// writes the emitted JavaScript.

import "base:runtime"
import "core:fmt"
import "core:os"
import "core:slice"
import "core:strings"
import "core:unicode/utf8"

import "../../compiler/ast"
import "../../compiler/checker"
import "../../compiler/config"
import "../../compiler/core"
import "../../compiler/emitter"
import "../../compiler/program"
import "../../compiler/transformers"
import diag "../../compiler/diagnostics"
import "../../compiler/utils"

TS_VERSION :: "5.9.3"

// lib.*.d.ts, embedded so the binary is self-contained
EMBEDDED_LIBS := #load_directory("../../lib")
EMBEDDED_LIB_DIR :: "/__tsodin__/lib"

Exit_Status :: enum int {
	Success                           = 0,
	Diagnostics_Present_Outputs_Skipped   = 1,
	Diagnostics_Present_Outputs_Generated = 2,
	Invalid_Project_Outputs_Skipped   = 3,
}

@(private = "file")
embedded_lib :: proc(path: string) -> (string, bool) {
	if !strings.has_prefix(path, EMBEDDED_LIB_DIR + "/") { return "", false }
	name := path[len(EMBEDDED_LIB_DIR) + 1:]
	for f in EMBEDDED_LIBS {
		if f.name == name { return string(f.data), true }
	}
	return "", false
}

@(private = "file")
fs_read :: proc(_: rawptr, path: string) -> (string, bool) {
	if strings.has_prefix(path, EMBEDDED_LIB_DIR) { return embedded_lib(path) }
	if os.is_dir(path) { return "", false }
	data, ok := os.read_entire_file(path)
	if !ok { return "", false }
	text := string(data)
	// tsc decodes UTF-16 files with a BOM; UTF-8 BOMs are dropped by the scanner
	return text, true
}

@(private = "file")
fs_exists :: proc(_: rawptr, path: string) -> bool {
	if strings.has_prefix(path, EMBEDDED_LIB_DIR) { _, ok := embedded_lib(path); return ok }
	return os.exists(path) && !os.is_dir(path)
}

@(private = "file")
fs_get_directories :: proc(_: rawptr, path: string) -> []string {
	fd, err := os.open(path)
	if err != nil { return nil }
	entries, rerr := os.read_dir(fd, -1)
	os.close(fd)
	if rerr != nil { return nil }
	out := make([dynamic]string)
	for e in entries { if e.is_dir { append(&out, strings.clone(e.name)) } }
	slice.sort(out[:])
	return out[:]
}

@(private = "file")
fs_dir_exists :: proc(_: rawptr, path: string) -> bool {
	if path == EMBEDDED_LIB_DIR || path == EMBEDDED_LIB_DIR + "/" { return true }
	return os.is_dir(path)
}

@(private = "file")
current_directory :: proc() -> string {
	cwd := os.get_current_directory()
	return program.normalize_slashes(cwd)
}

// execute_command_line returns the process exit status.
execute_command_line :: proc(args: []string) -> int {
	cwd := current_directory()
	cl := config.parse_command_line(args, cwd)
	out := strings.builder_make()
	defer os.write_string(os.stdout, strings.to_string(out))

	if len(cl.errors) > 0 {
		report_diagnostics(&out, cl.errors[:], cwd)
		return int(Exit_Status.Diagnostics_Present_Outputs_Skipped)
	}
	o := cl.options
	if core.is_true(o.version) {
		fmt.sbprintf(&out, "Version %s\n", TS_VERSION)
		return 0
	}
	if core.is_true(o.help) || core.is_true(o.all) {
		print_help(&out, core.is_true(o.all))
		return 0
	}
	if core.is_true(o.watch) {
		fmt.sbprintln(&out, "error TS6000: tsodin does not support --watch.")
		return int(Exit_Status.Diagnostics_Present_Outputs_Skipped)
	}
	if core.is_true(o.init) {
		return write_init_config(&out, cwd)
	}

	config_path := ""
	if project, ok := o.project.?; ok && project != "" {
		if len(cl.file_names) > 0 {
			report_diagnostics(&out, []diag.Diagnostic{{message = diag.Option_project_cannot_be_mixed_with_source_files_on_a_command_line}}, cwd)
			return int(Exit_Status.Diagnostics_Present_Outputs_Skipped)
		}
		if os.is_dir(project) {
			config_path = program.combine_paths(project, "tsconfig.json")
			if !os.exists(config_path) {
				report_diagnostics(&out, []diag.Diagnostic{make_global(diag.Cannot_find_a_tsconfig_json_file_at_the_specified_directory_Colon_0, args_display(project, cwd))}, cwd)
				return int(Exit_Status.Diagnostics_Present_Outputs_Skipped)
			}
		} else if os.exists(project) {
			config_path = project
		} else {
			report_diagnostics(&out, []diag.Diagnostic{make_global(diag.The_specified_path_does_not_exist_Colon_0, args_display(project, cwd))}, cwd)
			return int(Exit_Status.Diagnostics_Present_Outputs_Skipped)
		}
	} else if len(cl.file_names) == 0 {
		// findConfigFile: search upwards from the current directory
		for dir := cwd; true; {
			candidate := program.combine_paths(dir, "tsconfig.json")
			if os.exists(candidate) && !os.is_dir(candidate) { config_path = candidate; break }
			parent := program.get_directory_path(dir)
			if parent == dir || parent == "" { break }
			dir = parent
		}
		if config_path == "" {
			fmt.sbprintf(&out, "Version %s\n", TS_VERSION)
			print_help(&out, false)
			return int(Exit_Status.Diagnostics_Present_Outputs_Skipped)
		}
	}

	options := o
	root_names := make([dynamic]string)
	config_errors := make([dynamic]diag.Diagnostic)
	if config_path != "" {
		cf := config.read_config_file(program.get_normalized_absolute_path(config_path, cwd), cwd)
		append(&config_errors, ..cf.errors[:])
		// command-line options override the config file's
		merged := new(core.Compiler_Options)
		merged^ = cf.options^
		apply_command_line_overrides(merged, o, &cl)
		merged.config_file_path = cf.path
		options = merged
		files := config.get_file_names(cf, options)
		append(&root_names, ..files[:])
		if len(files) == 0 && cf.source != nil {
			_, has_files := cf.files.?
			if has_files && len(cf.files.?) == 0 {
				append(&config_errors, diag.Diagnostic{message = diag.The_files_list_in_config_file_0_is_empty, args = {cf.path, "", "", "", ""}, file = cf.source, has_file = true, start = cf.files_node.pos, length = cf.files_node.end - cf.files_node.pos})
			} else {
				include := "[\"**/*\"]"
				if inc, ok := cf.include.?; ok { include = json_list(inc[:]) }
				exclude := "[]"
				if exc, ok := cf.exclude.?; ok { exclude = json_list(exc[:]) }
				append(&config_errors, make_global(diag.No_inputs_were_found_in_config_file_0_Specified_include_paths_were_1_and_exclude_paths_were_2, cf.path, include, exclude))
			}
		}
	} else {
		for f in cl.file_names { append(&root_names, program.get_normalized_absolute_path(f, cwd)) }
	}
	if core.is_true(options.show_config) {
		print_show_config(&out, options, root_names[:], cwd)
		return 0
	}

	host := program.Host{
		read_file = fs_read,
		file_exists = fs_exists,
		directory_exists = fs_dir_exists,
		get_directories = fs_get_directories,
		current_directory = cwd,
		default_lib_location = EMBEDDED_LIB_DIR,
	}
	p := program.create_program(root_names[:], options, host)
	if core.is_true(options.list_files_only) {
		for f in p.files { fmt.sbprintln(&out, display_path(f.file_name, cwd)) }
		return 0
	}

	// emitFilesAndReportErrors
	all := make([dynamic]diag.Diagnostic)
	append(&all, ..config_errors[:])
	config_count := len(all)
	for f in p.files {
		for d in f.diagnostics {
			nd := d
			nd.file = f
			nd.has_file = true
			append(&all, nd)
		}
	}
	c: ^checker.Checker
	if len(all) == config_count {
		append(&all, ..p.diagnostics[:])
		c = checker.create_checker(p)
		// with no source files at all tsc reports no missing global types
		if len(p.files) > 0 { for d in checker.get_global_diagnostics(c) { append(&all, d^) } }
		if len(all) == config_count {
			no_emit := core.is_true(options.no_emit)
			for sf in p.files {
				if checker.skip_type_checking(c, sf) { continue }
				for d in collect_semantic_diagnostics(p, c, sf, no_emit) { append(&all, d^) }
			}
		}
	}
	error_count := 0
	for d in all { if diag_category(d) == .Error { error_count += 1 } }

	emitted := make([dynamic]string)
	emit_skipped := core.is_true(options.no_emit) || core.is_true(options.no_emit_on_error) && error_count > 0
	if !emit_skipped {
		if c == nil { c = checker.create_checker(p) }
		before := len(all)
		if emit_program(p, c, options, cwd, &emitted, &all) { emit_skipped = true }
		for d in all[before:] { if diag_category(d) == .Error { error_count += 1 } }
	}

	sorted := sort_diagnostics(all[:])
	report_diagnostics(&out, sorted, cwd)
	if core.is_true(options.list_emitted_files) {
		for f in emitted { fmt.sbprintf(&out, "TSFILE: %s\n", f) }
	}
	if core.is_true(options.list_files) || core.is_true(options.explain_files) {
		for f in p.files { fmt.sbprintln(&out, display_path(f.file_name, cwd)) }
	}
	if core.is_true(options.pretty) && error_count > 0 {
		report_error_summary(&out, sorted, error_count, cwd)
	}
	if emit_skipped && error_count > 0 { return int(Exit_Status.Diagnostics_Present_Outputs_Skipped) }
	if error_count > 0 { return int(Exit_Status.Diagnostics_Present_Outputs_Generated) }
	return 0
}

@(private = "file")
make_global :: proc(message: diag.Message, args: ..string) -> diag.Diagnostic {
	d := diag.Diagnostic{message = message}
	for a, i in args { if i < len(d.args) { d.args[i] = a } }
	return d
}

@(private = "file")
args_display :: proc(path, cwd: string) -> string {
	return program.get_normalized_absolute_path(path, cwd)
}

@(private = "file")
json_list :: proc(items: []string) -> string {
	b := strings.builder_make()
	strings.write_byte(&b, '[')
	for s, i in items {
		if i > 0 { strings.write_byte(&b, ',') }
		fmt.sbprintf(&b, "\"%s\"", s)
	}
	strings.write_byte(&b, ']')
	return strings.to_string(b)
}

// Options given on the command line win over the config file's.
@(private = "file")
apply_command_line_overrides :: proc(merged, cmd: ^core.Compiler_Options, cl: ^config.Parsed_Command_Line) {
	// re-apply each option the command line set, from the original arguments
	tmp := merged
	for name in cl.set_options {
		core.copy_option(tmp, cmd, config.snake_name(name))
	}
}

@(private = "file")
diag_category :: proc(d: diag.Diagnostic) -> diag.Category {
	if d.override_category { return d.category }
	if d.chain != nil { return d.chain.category }
	return d.message.category
}

@(private = "file")
sort_diagnostics :: proc(all: []diag.Diagnostic) -> []diag.Diagnostic {
	file_name :: proc(d: diag.Diagnostic) -> string {
		if !d.has_file || d.file == nil { return "" }
		return (^ast.Source_File)(d.file).file_name
	}
	less :: proc(a, b: diag.Diagnostic) -> bool {
		fa, fb := file_name(a), file_name(b)
		if fa != fb { return fa < fb }
		if a.start != b.start { return a.start < b.start }
		if a.length != b.length { return a.length < b.length }
		ca, cb := diag.code(a), diag.code(b)
		if ca != cb { return ca < cb }
		return diag.flatten(a) < diag.flatten(b)
	}
	out := slice.clone(all)
	slice.stable_sort_by(out, less)
	// deduplicate
	result := make([dynamic]diag.Diagnostic)
	for d, i in out {
		if i > 0 {
			prev := out[i - 1]
			if file_name(prev) == file_name(d) && prev.start == d.start && prev.length == d.length && diag.code(prev) == diag.code(d) && diag.flatten(prev) == diag.flatten(d) { continue }
		}
		append(&result, d)
	}
	return result[:]
}

// convertToRelativePath against the current directory
display_path :: proc(path, cwd: string) -> string {
	if strings.has_prefix(path, EMBEDDED_LIB_DIR) { return path }
	base := strings.trim_right(cwd, "/")
	if strings.has_prefix(path, strings.concatenate({base, "/"})) { return path[len(base) + 1:] }
	// walk up with ../ when the paths share a prefix
	from := strings.split(base, "/")
	to := strings.split(path, "/")
	common := 0
	for common < len(from) && common < len(to) - 1 && from[common] == to[common] { common += 1 }
	if common <= 1 { return path }
	b := strings.builder_make()
	for _ in common ..< len(from) { strings.write_string(&b, "../") }
	strings.write_string(&b, strings.join(to[common:], "/"))
	return strings.to_string(b)
}

// line and UTF-16 column (both 0-based) of a byte offset
line_and_character :: proc(text: string, pos: int) -> (int, int) {
	line, line_start := 0, 0
	end := min(pos, len(text))
	for i := 0; i < end; i += 1 {
		c := text[i]
		if c == '\n' {
			line += 1
			line_start = i + 1
		} else if c == '\r' {
			if i + 1 < len(text) && text[i + 1] == '\n' { continue }
			line += 1
			line_start = i + 1
		} else if c == 0xe2 && i + 2 < len(text) && text[i + 1] == 0x80 && (text[i + 2] == 0xa8 || text[i + 2] == 0xa9) {
			line += 1
			line_start = i + 3
			i += 2
		}
	}
	col := 0
	for i := line_start; i < end; {
		r, size := utf8.decode_rune_in_string(text[i:])
		col += r >= 0x10000 ? 2 : 1
		i += size
	}
	return line, col
}

@(private = "file")
category_name :: proc(c: diag.Category) -> string {
	switch c {
	case .Error: return "error"
	case .Warning: return "warning"
	case .Suggestion: return "suggestion"
	case .Message: return "message"
	}
	return "error"
}

report_diagnostics :: proc(out: ^strings.Builder, diags: []diag.Diagnostic, cwd: string) {
	for d in diags {
		if d.has_file && d.file != nil {
			f := (^ast.Source_File)(d.file)
			line, col := line_and_character(f.text, d.start)
			fmt.sbprintf(out, "%s(%d,%d): ", display_path(f.file_name, cwd), line + 1, col + 1)
		}
		fmt.sbprintf(out, "%s TS%d: %s\n", category_name(diag_category(d)), diag.code(d), diag.flatten(d))
	}
}

@(private = "file")
report_error_summary :: proc(out: ^strings.Builder, diags: []diag.Diagnostic, error_count: int, cwd: string) {
	files := make(map[string]int, 8, context.temp_allocator)
	first_file := ""
	first_line := 0
	for d in diags {
		if diag_category(d) != .Error || !d.has_file || d.file == nil { continue }
		f := (^ast.Source_File)(d.file)
		if !(f.file_name in files) {
			line, _ := line_and_character(f.text, d.start)
			if first_file == "" { first_file = f.file_name; first_line = line + 1 }
		}
		files[f.file_name] += 1
	}
	if error_count == 1 {
		if first_file != "" {
			fmt.sbprintf(out, "\nFound 1 error in %s:%d\n\n", display_path(first_file, cwd), first_line)
		} else {
			fmt.sbprintf(out, "\nFound 1 error.\n\n")
		}
	} else if len(files) == 1 && first_file != "" {
		fmt.sbprintf(out, "\nFound %d errors in the same file, starting at: %s:%d\n\n", error_count, display_path(first_file, cwd), first_line)
	} else {
		fmt.sbprintf(out, "\nFound %d errors in %d files.\n\n", error_count, len(files))
	}
}

// ---------------------------------------------------------------------------
// emit

@(private = "file")
source_file_may_be_emitted :: proc(p: ^program.Program, f: ^ast.Source_File) -> bool {
	if f.is_declaration_file || f.is_json { return false }
	if strings.has_prefix(f.file_name, EMBEDDED_LIB_DIR) { return false }
	if strings.contains(f.file_name, "/node_modules/") { return false }
	return true
}

// getCommonSourceDirectory
@(private = "file")
common_source_directory :: proc(p: ^program.Program, options: ^core.Compiler_Options, cwd: string) -> string {
	if rd, ok := options.root_dir.?; ok && rd != "" { return strings.trim_right(rd, "/") }
	if core.is_true(options.composite) {
		if cfp, ok := options.config_file_path.?; ok && cfp != "" { return program.get_directory_path(cfp) }
	}
	common: []string
	have := false
	for f in p.files {
		if !source_file_may_be_emitted(p, f) { continue }
		dir := strings.split(program.get_directory_path(f.file_name), "/")
		if !have { common = dir; have = true; continue }
		n := 0
		for n < len(common) && n < len(dir) && common[n] == dir[n] { n += 1 }
		common = common[:n]
	}
	if !have { return cwd }
	r := strings.join(common, "/")
	return r == "" ? "/" : r
}

@(private = "file")
change_extension :: proc(name: string, options: ^core.Compiler_Options) -> string {
	ext_at := strings.last_index_byte(name, '.')
	slash := strings.last_index_byte(name, '/')
	if ext_at < 0 || ext_at < slash { return strings.concatenate({name, ".js"}) }
	base := name[:ext_at]
	switch name[ext_at:] {
	case ".mts", ".mjs": return strings.concatenate({base, ".mjs"})
	case ".cts", ".cjs": return strings.concatenate({base, ".cjs"})
	case ".jsx": return strings.concatenate({base, ".jsx"})
	case ".tsx":
		if j, ok := options.jsx.?; ok && j == .Preserve { return strings.concatenate({base, ".jsx"}) }
	}
	return strings.concatenate({base, ".js"})
}

@(private = "file")
output_path :: proc(f: ^ast.Source_File, options: ^core.Compiler_Options, common_dir: string) -> string {
	name := f.file_name
	if od, ok := options.out_dir.?; ok && od != "" {
		rel := name
		prefix := strings.concatenate({strings.trim_right(common_dir, "/"), "/"})
		if strings.has_prefix(name, prefix) { rel = name[len(prefix):] } else { rel = strings.trim_left(name, "/") }
		name = program.combine_paths(od, rel)
	}
	return change_extension(name, options)
}

@(private = "file")
make_directories :: proc(dir: string) {
	if dir == "" || os.is_dir(dir) { return }
	make_directories(program.get_directory_path(dir))
	os.make_directory(dir)
}

@(private = "file")
emit_program :: proc(p: ^program.Program, c: ^checker.Checker, options: ^core.Compiler_Options, cwd: string, emitted: ^[dynamic]string, diags: ^[dynamic]diag.Diagnostic) -> (skipped: bool) {
	if of, ok := options.out_file.?; ok && of != "" {
		append(diags, make_global(diag.Option_0_cannot_be_specified_with_option_1, "outFile", "tsodin (not supported yet)"))
		return true
	}
	common_dir := common_source_directory(p, options, cwd)
	inputs := make(map[string]bool, len(p.files), context.temp_allocator)
	for f in p.files { inputs[f.file_name] = true }
	new_line := "\n"
	if nl, ok := options.new_line.?; ok && nl == .CRLF { new_line = "\r\n" }
	for sf in p.files {
		if !source_file_may_be_emitted(p, sf) { continue }
		out_name := output_path(sf, options, common_dir)
		if out_name in inputs { continue } // TS5055 is reported by the program
		if !core.is_true(options.emit_declaration_only) {
			checker.prepare_for_emit(c, sf)
			pl := transformers.pipeline_create(options, c)
			root := transformers.pipeline_transform(pl, sf)
			popts := emitter.Printer_Options{
				remove_comments = core.is_true(options.remove_comments),
				no_emit_helpers = core.is_true(options.no_emit_helpers),
				target = int(core.get_emit_script_target(options)),
				module_kind = int(core.get_emit_module_kind(options)),
			}
			pr := emitter.printer_make(popts, transformers.print_handlers(pl.ctx))
			text, map_text := print_with_source_map(pr, sf, root, options, out_name, common_dir)
			if new_line != "\n" { text, _ = strings.replace_all(text, "\n", new_line) }
			if core.is_true(options.emit_bom) { text = strings.concatenate({"\xef\xbb\xbf", text}) }
			make_directories(program.get_directory_path(out_name))
			if !os.write_entire_file(out_name, transmute([]byte)text) {
				append(diags, make_global(diag.Could_not_write_file_0_Colon_1, out_name, "write failed"))
				continue
			}
			append(emitted, out_name)
			if map_text != "" && !core.is_true(options.inline_source_map) {
				map_name := strings.concatenate({out_name, ".map"})
				os.write_entire_file(map_name, transmute([]byte)map_text)
				append(emitted, map_name)
			}
		}
		if (core.is_true(options.declaration) || core.is_true(options.composite)) && !sf.is_js {
			decl_name := declaration_output_path(sf, options, common_dir)
			if decl_name in inputs { continue }
			checker.prepare_for_emit(c, sf)
			text, ok := print_declaration_file(c, sf, options)
			if !ok {
				e := transformers.last_declaration_error
				if e.node != nil && e.node.pos >= 0 {
					d := utils.create_diagnostic_for_node(sf, e.node, diag.Declaration_emit_for_this_file_requires_using_private_name_0_An_explicit_type_annotation_may_unblock_declaration_emit, e.name)
					d.file = sf
					d.has_file = true
					append(diags, d)
				} else {
					append(diags, make_global(diag.Declaration_emit_for_this_file_requires_using_private_name_0_An_explicit_type_annotation_may_unblock_declaration_emit, e.name))
				}
				skipped = true
				continue
			}
			if new_line != "\n" { text, _ = strings.replace_all(text, "\n", new_line) }
			make_directories(program.get_directory_path(decl_name))
			if !os.write_entire_file(decl_name, transmute([]byte)text) {
				append(diags, make_global(diag.Could_not_write_file_0_Colon_1, decl_name, "write failed"))
				continue
			}
			append(emitted, decl_name)
		}
	}
	_ = runtime.Allocator{}
	return
}

// getDeclarationEmitOutputFilePath
@(private = "file")
declaration_output_path :: proc(f: ^ast.Source_File, options: ^core.Compiler_Options, common_dir: string) -> string {
	name := f.file_name
	dir := ""
	if dd, ok := options.declaration_dir.?; ok && dd != "" { dir = dd } else if od, ok := options.out_dir.?; ok && od != "" { dir = od }
	if dir != "" {
		rel := name
		prefix := strings.concatenate({strings.trim_right(common_dir, "/"), "/"})
		if strings.has_prefix(name, prefix) { rel = name[len(prefix):] } else { rel = strings.trim_left(name, "/") }
		name = program.combine_paths(dir, rel)
	}
	return declaration_output_name_for(name)
}

// print_with_source_map prints a file, with its source map and
// sourceMappingURL comment when sourceMap/inlineSourceMap is on.
print_with_source_map :: proc(pr: ^emitter.Printer, sf: ^ast.Source_File, root: ^ast.Node, options: ^core.Compiler_Options, out_name, common_dir: string) -> (text: string, map_text: string) {
	want_map := core.is_true(options.source_map) || core.is_true(options.inline_source_map)
	gen: ^emitter.Source_Map_Generator
	if want_map {
		source_root := ""
		if sr, ok := options.source_root.?; ok && sr != "" {
			source_root = program.normalize_slashes(sr)
			if !strings.has_suffix(source_root, "/") { source_root = strings.concatenate({source_root, "/"}) }
		}
		gen = emitter.source_map_generator_make(program.get_base_file_name(out_name), source_root)
		emitter.printer_set_source_map(pr, gen, source_map_directory(options, out_name, sf, common_dir), core.is_true(options.inline_sources), relative_path_to_directory)
	}
	text = emitter.print_file(pr, sf, root)
	if gen != nil {
		map_text = emitter.sm_to_string(gen)
		url: string
		if core.is_true(options.inline_source_map) {
			url = strings.concatenate({"data:application/json;base64,", base64_encode(map_text)})
		} else {
			url = strings.concatenate({program.get_base_file_name(out_name), ".map"})
			if mr, ok := options.map_root.?; ok && mr != "" {
				dir := program.normalize_slashes(mr)
				dir = program.get_directory_path(source_file_path_in_new_dir(sf.file_name, common_dir, dir))
				if program.root_length(dir) == 0 {
					url = program.combine_paths(dir, url)
				} else {
					url = strings.concatenate({strings.trim_right(relative_path_to_directory(program.get_directory_path(out_name), dir), "/"), "/", url})
				}
			}
		}
		if len(text) > 0 && text[len(text) - 1] != '\n' { text = strings.concatenate({text, "\n"}) }
		text = strings.concatenate({text, "//# sourceMappingURL=", url})
	}
	return
}

// getSourceMapDirectory
@(private = "file")
source_map_directory :: proc(options: ^core.Compiler_Options, js_path: string, sf: ^ast.Source_File, common_dir: string) -> string {
	if sr, ok := options.source_root.?; ok && sr != "" { return common_dir }
	if mr, ok := options.map_root.?; ok && mr != "" {
		dir := program.get_directory_path(source_file_path_in_new_dir(sf.file_name, common_dir, program.normalize_slashes(mr)))
		if program.root_length(dir) == 0 { dir = program.combine_paths(common_dir, dir) }
		return dir
	}
	return program.get_directory_path(program.normalize_path(js_path))
}

@(private = "file")
source_file_path_in_new_dir :: proc(file_name, common_dir, new_dir: string) -> string {
	prefix := strings.concatenate({strings.trim_right(common_dir, "/"), "/"})
	rel := strings.has_prefix(file_name, prefix) ? file_name[len(prefix):] : file_name
	return program.combine_paths(new_dir, rel)
}

// getRelativePathToDirectoryOrUrl for absolute paths
relative_path_to_directory :: proc(directory, file_name: string) -> string {
	from := strings.split(strings.trim_right(directory, "/"), "/")
	to := strings.split(file_name, "/")
	common := 0
	for common < len(from) && common < len(to) && from[common] == to[common] { common += 1 }
	b := strings.builder_make()
	for _ in common ..< len(from) { strings.write_string(&b, "../") }
	strings.write_string(&b, strings.join(to[common:], "/"))
	return strings.to_string(b)
}

@(private = "file")
base64_encode :: proc(s: string) -> string {
	TABLE := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
	b := strings.builder_make()
	i := 0
	for i + 2 < len(s) {
		n := u32(s[i]) << 16 | u32(s[i + 1]) << 8 | u32(s[i + 2])
		strings.write_byte(&b, TABLE[n >> 18 & 63]); strings.write_byte(&b, TABLE[n >> 12 & 63])
		strings.write_byte(&b, TABLE[n >> 6 & 63]); strings.write_byte(&b, TABLE[n & 63])
		i += 3
	}
	rest := len(s) - i
	if rest == 1 {
		n := u32(s[i]) << 16
		strings.write_byte(&b, TABLE[n >> 18 & 63]); strings.write_byte(&b, TABLE[n >> 12 & 63])
		strings.write_string(&b, "==")
	} else if rest == 2 {
		n := u32(s[i]) << 16 | u32(s[i + 1]) << 8
		strings.write_byte(&b, TABLE[n >> 18 & 63]); strings.write_byte(&b, TABLE[n >> 12 & 63]); strings.write_byte(&b, TABLE[n >> 6 & 63])
		strings.write_byte(&b, '=')
	}
	return strings.to_string(b)
}

// ---------------------------------------------------------------------------
// --help, --init, --showConfig

@(private = "file")
print_help :: proc(out: ^strings.Builder, all: bool) {
	fmt.sbprintf(out, "tsodin: The TypeScript Compiler (Odin port) - Version %s\n\n", TS_VERSION)
	fmt.sbprintln(out, "COMMON COMMANDS\n")
	fmt.sbprintln(out, "  tsodin\n  Compiles the current project (tsconfig.json in the working directory.)\n")
	fmt.sbprintln(out, "  tsodin app.ts util.ts\n  Ignoring tsconfig.json, compiles the specified files with default compiler options.\n")
	fmt.sbprintln(out, "  tsodin -p ./path/to/tsconfig.json\n  Compiles the TypeScript project located at the specified path.\n")
	fmt.sbprintln(out, "  tsodin --init\n  Creates a tsconfig.json with the recommended settings in the working directory.\n")
	fmt.sbprintln(out, all ? "ALL COMPILER OPTIONS\n" : "COMMON COMPILER OPTIONS\n")
	for info in core.OPTION_INFOS {
		if !all && !info.in_simplified_help { continue }
		if info.tsconfig_only { continue }
		names := info.short_name != "" ? fmt.tprintf("--%s, -%s", info.name, info.short_name) : fmt.tprintf("--%s", info.name)
		fmt.sbprintf(out, "  %s\n  %s\n", names, info.description)
		if info.enum_values != "" { fmt.sbprintf(out, "  one of: %s\n", info.enum_values) }
		strings.write_byte(out, '\n')
	}
	if !all { fmt.sbprintln(out, "You can learn about all of the compiler options with --all.") }
}

@(private = "file")
write_init_config :: proc(out: ^strings.Builder, cwd: string) -> int {
	path := program.combine_paths(cwd, "tsconfig.json")
	if os.exists(path) {
		fmt.sbprintf(out, "error TS5054: A 'tsconfig.json' file is already defined at: '%s'.\n", path)
		return int(Exit_Status.Diagnostics_Present_Outputs_Skipped)
	}
	text := `{
  // Visit https://aka.ms/tsconfig to read more about this file
  "compilerOptions": {
    // File Layout
    // "rootDir": "./src",
    // "outDir": "./dist",

    // Environment Settings
    "module": "nodenext",
    "target": "esnext",
    "types": [],

    // Other Outputs
    "sourceMap": true,
    "declaration": true,
    "declarationMap": true,

    // Stricter Typechecking Options
    "noUncheckedIndexedAccess": true,
    "exactOptionalPropertyTypes": true,

    // Recommended Options
    "strict": true,
    "jsx": "react-jsx",
    "verbatimModuleSyntax": true,
    "isolatedModules": true,
    "noUncheckedSideEffectImports": true,
    "moduleDetection": "force",
    "skipLibCheck": true,
  }
}
`
	os.write_entire_file(path, transmute([]byte)string(text))
	fmt.sbprintln(out, "\nCreated a new tsconfig.json\n\nYou can learn more at https://aka.ms/tsconfig")
	return 0
}

@(private = "file")
print_show_config :: proc(out: ^strings.Builder, options: ^core.Compiler_Options, files: []string, cwd: string) {
	fmt.sbprintln(out, "{")
	fmt.sbprintln(out, "    \"files\": [")
	for f, i in files {
		fmt.sbprintf(out, "        \"./%s\"%s\n", display_path(f, cwd), i + 1 < len(files) ? "," : "")
	}
	fmt.sbprintln(out, "    ]")
	fmt.sbprintln(out, "}")
}
