package main

// `tsodin emit <libdir> <file> [k=v,...]`: transform and print the .js
// outputs of a test file in the format of tools/ref_emit.js.

import "core:os"
import "core:strings"

import "../../compiler/ast"
import "../../compiler/checker"
import "../../compiler/core"
import "../../compiler/emitter"
import "../../compiler/transformers"

EMIT_DROPPED_OPTIONS :: []string{"nocheck", "noemit", "emitdeclarationonly", "outfile", "out", "outdir", "sourcemap",
	"inlinesourcemap", "declaration", "composite", "declarationmap"}

output_name_for :: proc(name: string, options: ^core.Compiler_Options) -> string {
	ext_at := strings.last_index_byte(name, '.')
	base := name[:ext_at]
	ext := name[ext_at:]
	switch ext {
	case ".mts", ".mjs": return strings.concatenate({base, ".mjs"})
	case ".cts", ".cjs": return strings.concatenate({base, ".cjs"})
	case ".tsx", ".jsx":
		if j, ok := options.jsx.?; ok && j == .Preserve { return strings.concatenate({base, ".jsx"}) }
	}
	return strings.concatenate({base, ".js"})
}

run_emit :: proc(libdir, file_name: string, forced_arg: string) -> string {
	forced := make(map[string]string)
	for k in EMIT_DROPPED_OPTIONS { forced[k] = "" }
	for kv in strings.split(forced_arg, ",") {
		if kv == "" { continue }
		eq := strings.index_byte(kv, '=')
		if eq < 0 { continue }
		forced[strings.to_lower(kv[:eq])] = kv[eq + 1:]
	}
	p, options, ok := load_test_program(libdir, file_name, forced)
	if !ok { return "crash cannot read\n" }
	c := checker.create_checker(p)
	b := strings.builder_make()
	input_names := make(map[string]bool)
	for sf in p.files { input_names[sf.file_name] = true }
	// TS5056: an output written by several inputs is blocked
	output_counts := make(map[string]int)
	for sf in p.files {
		if strings.has_prefix(sf.file_name, "/.lib/") || sf.is_declaration_file || sf.is_json { continue }
		output_counts[output_name_for(sf.file_name, options)] += 1
	}
	for sf in p.files {
		if strings.has_prefix(sf.file_name, "/.lib/") || sf.is_declaration_file || sf.is_json { continue }
		out_name := output_name_for(sf.file_name, options)
		if out_name in input_names { continue } // TS5055: would overwrite an input file
		if output_counts[out_name] > 1 { continue }
		checker.prepare_for_emit(c, sf)
		pl := transformers.pipeline_create(options, c)
		ctx := pl.ctx
		root := transformers.pipeline_transform(pl, sf)
		popts := emitter.Printer_Options{
			remove_comments = core.is_true(options.remove_comments),
			no_emit_helpers = core.is_true(options.no_emit_helpers),
			target = int(core.get_emit_script_target(options)),
			module_kind = int(core.get_emit_module_kind(options)),
		}
		pr := emitter.printer_make(popts, transformers.print_handlers(ctx))
		text, map_text := print_with_source_map(pr, sf, root, options, out_name, "/")
		// tsc writes the map before the JavaScript
		if map_text != "" && !core.is_true(options.inline_source_map) {
			strings.write_string(&b, "=== ")
			strings.write_string(&b, out_name)
			strings.write_string(&b, ".map\n")
			strings.write_string(&b, map_text)
		}
		strings.write_string(&b, "=== ")
		strings.write_string(&b, out_name)
		strings.write_string(&b, "\n")
		strings.write_string(&b, text)
	}
	_ = ast.Kind.Unknown
	return strings.to_string(b)
}

declaration_output_name_for :: proc(name: string) -> string {
	ext_at := strings.last_index_byte(name, '.')
	base := name[:ext_at]
	switch name[ext_at:] {
	case ".mts", ".mjs": return strings.concatenate({base, ".d.mts"})
	case ".cts", ".cjs": return strings.concatenate({base, ".d.cts"})
	}
	return strings.concatenate({base, ".d.ts"})
}

print_declaration_file :: proc(c: ^checker.Checker, sf: ^ast.Source_File, options: ^core.Compiler_Options) -> (string, bool) {
	root, ok := transformers.transform_declarations(c, options, sf.root)
	if !ok { return "", false }
	popts := emitter.Printer_Options{
		remove_comments = core.is_true(options.remove_comments),
		only_print_js_doc_style = true,
		target = int(core.get_emit_script_target(options)),
		module_kind = int(core.get_emit_module_kind(options)),
	}
	pr := emitter.printer_make(popts, {})
	return emitter.print_file(pr, root.data.(ast.Source_File_Data).file, root), true
}

// `tsodin dts <libdir> <file> [k=v,...]`: the .d.ts outputs (tools/ref_emit.js with DTS=1).
run_dts :: proc(libdir, file_name: string, forced_arg: string) -> string {
	forced := make(map[string]string)
	for k in EMIT_DROPPED_OPTIONS { forced[k] = "" }
	for kv in strings.split(forced_arg, ",") {
		if kv == "" { continue }
		eq := strings.index_byte(kv, '=')
		if eq < 0 { continue }
		forced[strings.to_lower(kv[:eq])] = kv[eq + 1:]
	}
	forced["declaration"] = "true"
	p, options, ok := load_test_program(libdir, file_name, forced)
	if !ok { return "crash cannot read\n" }
	c := checker.create_checker(p)
	b := strings.builder_make()
	inputs := make(map[string]bool)
	for sf in p.files { inputs[sf.file_name] = true }
	// program.emit() asks for an emit resolver over the whole program, which
	// checks every file first
	for sf in p.files {
		if strings.has_prefix(sf.file_name, "/.lib/") || sf.is_json { continue }
		checker.prepare_for_emit(c, sf)
	}
	for sf in p.files {
		if strings.has_prefix(sf.file_name, "/.lib/") || sf.is_declaration_file || sf.is_json { continue }
		if sf.is_js && !core.is_true(options.allow_js) { continue }
		if declaration_output_name_for(sf.file_name) in inputs { continue } // emit blocked: would overwrite an input
		checker.prepare_for_emit(c, sf)
		text, ok := print_declaration_file(c, sf, options)
		if !ok { continue }
		strings.write_string(&b, "=== ")
		strings.write_string(&b, declaration_output_name_for(sf.file_name))
		strings.write_string(&b, "\n")
		strings.write_string(&b, text)
	}
	return strings.to_string(b)
}
