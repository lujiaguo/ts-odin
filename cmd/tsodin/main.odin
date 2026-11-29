// tsodin: command-line driver. `tsodin [tsc options] [files]` works like tsc
// (see tsc.odin); the debug commands below expose the compiler's stages.
//
//   tsodin tokens <file>   print one token per line: kind, start, end, text
//   tsodin bench  <file>   time a full scan of the file
//   tsodin ast    <file>   print the syntax tree in pre-order: kind, pos, end
//   tsodin parse  <file>   parse and report diagnostics and timing
package main

import "core:fmt"
import "core:os"
import "core:strings"
import "core:time"
import "base:runtime"
import "core:sys/posix"

import "../../compiler/ast"
import "../../compiler/binder"
import "../../compiler/core"
import "../../compiler/emitter"
import "../../compiler/parser"
import "../../compiler/scanner"
import diag "../../compiler/diagnostics"

usage :: proc() {
	fmt.eprintln("usage: tsodin tokens <file>")
	fmt.eprintln("       tsodin bench <file>")
	os.exit(2)
}

// TypeScript-style kind name: `Open_Brace_Token` -> `OpenBraceToken`.
kind_name :: proc(k: ast.Kind) -> string {
	if k == .End_Of_File { return "EndOfFileToken" }
	name, _ := strings.remove_all(fmt.tprint(k), "_", context.temp_allocator)
	return name
}

// main runs the real driver on a thread with a large stack: the parser,
// checker and printer recurse on deeply nested expressions like tsc does.
main :: proc() {
	attr: posix.pthread_attr_t
	posix.pthread_attr_init(&attr)
	posix.pthread_attr_setstacksize(&attr, 1 << 30)
	tid: posix.pthread_t
	entry :: proc "c" (_: rawptr) -> rawptr {
		context = runtime.default_context()
		real_main()
		return nil
	}
	if posix.pthread_create(&tid, &attr, entry, nil) != .NONE {
		real_main()
		return
	}
	posix.pthread_join(tid, nil)
}

DEBUG_COMMANDS :: []string{"emit", "dts", "test", "ast", "pragmas", "diags", "bind", "print", "printbatch", "parse", "tokens", "bench"}

real_main :: proc() {
	// anything but a debug command is a tsc command line
	is_debug := len(os.args) >= 3
	if is_debug {
		is_debug = false
		for c in DEBUG_COMMANDS { if os.args[1] == c { is_debug = true } }
	}
	if !is_debug {
		os.exit(execute_command_line(os.args[1:]))
	}
	cmd, path := os.args[1], os.args[2]
	if cmd == "emit" {
		// tsodin emit <libdir> <file> [k=v,...]
		os.write_string(os.stdout, run_emit(path, os.args[3], len(os.args) > 4 ? os.args[4] : ""))
		return
	}
	if cmd == "dts" {
		os.write_string(os.stdout, run_dts(path, os.args[3], len(os.args) > 4 ? os.args[4] : ""))
		return
	}
	if cmd == "test" {
		// tsodin test <libdir> <file>...
		for f in os.args[3:] {
			os.write_string(os.stdout, run_test(path, f))
		}
		return
	}

	data, ok := os.read_entire_file(path)
	if !ok {
		fmt.eprintfln("tsodin: cannot read %s", path)
		os.exit(1)
	}
	defer delete(data)
	text := string(data)

	switch cmd {
	case "ast":
		file := parser.parse_source_file(path, text)
		defer ast.source_file_destroy(file)
		w := strings.builder_make()
		defer strings.builder_destroy(&w)
		dump :: proc(n: ^ast.Node, user: rawptr) -> bool {
			w := (^strings.Builder)(user)
			fmt.sbprintf(w, "%s %d %d", kind_name(n.kind), n.pos, n.end)
			if n.kind == .Numeric_Literal || n.kind == .Big_Int_Literal {
				fmt.sbprintf(w, " %s", ast.identifier_text(n))
			}
			// NodeFlags set by the parser (see tools/ref_ast_batch.js)
			if f := transmute(u32)n.flags & 0x60fe86f; f != 0 {
				fmt.sbprintf(w, " f=%x", f)
			}
			if n.kind >= .JSDoc && n.kind <= .JSDoc_Import_Tag {
				#partial switch d in n.data {
				case ast.JSDoc_Data: if d.comment != "" { fmt.sbprintf(w, " c=%q", d.comment) }
				case ast.JSDoc_Tag: if d.comment != "" { fmt.sbprintf(w, " c=%q", d.comment) }
				}
			}
			strings.write_byte(w, '\n')
			free_all(context.temp_allocator)
			for j in n.jsdoc { dump(j, user) }
			ast.for_each_child(n, dump, user)
			return false
		}
		dump(file.root, &w)
		os.write_string(os.stdout, strings.to_string(w))
		print_diagnostics(path, file.diagnostics[:])
		return
	case "pragmas":
		file := parser.parse_source_file(path, text)
		defer ast.source_file_destroy(file)
		w := strings.builder_make()
		defer strings.builder_destroy(&w)
		refs :: proc(w: ^strings.Builder, tag: string, list: []ast.File_Reference) {
			for r in list {
				fmt.sbprintf(w, "%s %d %d %s", tag, r.pos, r.end, r.file_name)
				if r.resolution_mode != .None { fmt.sbprintf(w, " mode=%v", r.resolution_mode) }
				if r.preserve { strings.write_string(w, " preserve") }
				strings.write_byte(w, '\n')
			}
		}
		refs(&w, "path", file.referenced_files[:])
		refs(&w, "types", file.type_reference_directives[:])
		refs(&w, "lib", file.lib_reference_directives[:])
		if file.has_no_default_lib { strings.write_string(&w, "nodefaultlib\n") }
		if c, ok := file.check_js_directive.?; ok { fmt.sbprintf(&w, "checkjs %v %d %d\n", c.enabled, c.pos, c.end) }
		if file.module_name != "" { fmt.sbprintf(&w, "amdmodule %s\n", file.module_name) }
		for d in file.amd_dependencies { fmt.sbprintf(&w, "amddep %s %s\n", d.path, d.name) }
		for k in ast.Jsx_Pragma_Kind {
			if v, ok := file.jsx_pragmas[k].?; ok { fmt.sbprintf(&w, "%v %s\n", k, v) }
		}
		for d in file.comment_directives { fmt.sbprintf(&w, "directive %d %d %v\n", d.pos, d.end, d.kind) }
		for d in file.diagnostics {
			if d.message.code == 1084 || d.message.code == 1453 || d.message.code == 2458 {
				fmt.sbprintf(&w, "E %d %d %d\n", d.message.code, d.start, d.length)
			}
		}
		os.write_string(os.stdout, strings.to_string(w))
		return
	case "diags":
		// parse diagnostics as "code start length message", one per line
		file := parser.parse_source_file(path, text)
		defer ast.source_file_destroy(file)
		w := strings.builder_make()
		defer strings.builder_destroy(&w)
		for d in file.diagnostics {
			fmt.sbprintf(&w, "%d %d %d %s\n", d.message.code, d.start, d.length, diag.format(d))
		}
		if len(file.diagnostics) == 0 { strings.write_string(&w, "\n") }
		os.write_string(os.stdout, strings.to_string(w))
		return
	case "bind":
		file := parser.parse_source_file(path, text)
		defer ast.source_file_destroy(file)
		options: core.Compiler_Options
		if len(os.args) > 3 { parse_options(&options, os.args[3:]) }
		binder.bind_source_file(file, &options)
		os.write_string(os.stdout, dump_binding(file))
		return
	case "print":
		file := parser.parse_source_file(path, text)
		pr := emitter.printer_make()
		os.write_string(os.stdout, emitter.print_file(pr, file))
		return
	case "printbatch":
		// argv[2] is a list file of paths; writes <outdir>/<index>.js
		outdir := os.args[3]
		list, _ := os.read_entire_file(path)
		idx := 0
		for line in strings.split_lines(string(list)) {
			if line == "" { continue }
			defer idx += 1
			src, ok := os.read_entire_file(line)
			if !ok { continue }
			file := parser.parse_source_file(line, string(src))
			pr := emitter.printer_make()
			out := emitter.print_file(pr, file)
			os.write_entire_file(fmt.tprintf("%s/%d.js", outdir, idx), transmute([]u8)out)
			free_all(context.temp_allocator)
		}
		return
	case "parse":
		start := time.tick_now()
		file := parser.parse_source_file(path, text)
		elapsed := time.tick_since(start)
		defer ast.source_file_destroy(file)
		print_diagnostics(path, file.diagnostics[:])
		fmt.printfln("%d nodes, %d diagnostics, parsed in %v", file.node_count, len(file.diagnostics), elapsed)
		return
	}

	s: scanner.Scanner
	scanner.init(&s, text)
	defer scanner.destroy(&s)

	switch cmd {
	case "tokens":
		w := strings.builder_make()
		defer strings.builder_destroy(&w)
		for {
			k := scanner.scan(&s)
			fmt.sbprintf(&w, "%s %d %d\n", kind_name(k), s.token_start, s.pos)
			free_all(context.temp_allocator)
			if k == .End_Of_File { break }
		}
		os.write_string(os.stdout, strings.to_string(w))
		for d in s.diagnostics {
			fmt.eprintfln("%s(%d): error TS%d: %s", path, d.start, d.message.code, d.message.text)
		}
	case "bench":
		count := 0
		start := time.tick_now()
		for scanner.scan(&s) != .End_Of_File { count += 1 }
		elapsed := time.tick_since(start)
		mb := f64(len(text)) / (1024 * 1024)
		fmt.printfln("%d tokens, %.2f MB in %v (%.1f MB/s)", count, mb, elapsed, mb / time.duration_seconds(elapsed))
	case:
		usage()
	}
}

print_diagnostics :: proc(path: string, diags: []diag.Diagnostic) {
	for d in diags {
		fmt.eprintfln("%s(%d): error TS%d: %s", path, d.start, d.message.code, diag.format(d))
	}
}

// parse_options reads `--name value` pairs (booleans and --target).
parse_options :: proc(o: ^core.Compiler_Options, args: []string) {
	for i := 0; i + 1 < len(args); i += 2 {
		name, value := args[i], args[i + 1]
		b := value == "true"
		switch name {
		case "--strict":                   o.strict = b
		case "--alwaysStrict":             o.always_strict = b
		case "--allowUnreachableCode":     o.allow_unreachable_code = b
		case "--allowUnusedLabels":        o.allow_unused_labels = b
		case "--noFallthroughCasesInSwitch": o.no_fallthrough_cases_in_switch = b
		case "--preserveConstEnums":       o.preserve_const_enums = b
		case "--isolatedModules":          o.isolated_modules = b
		case "--target":
			switch value {
			case "es3":    o.target = .ES3
			case "es5":    o.target = .ES5
			case "es2015": o.target = .ES2015
			case "esnext": o.target = .ESNext
			}
		}
	}
}
