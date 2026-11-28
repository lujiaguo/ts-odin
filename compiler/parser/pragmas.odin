package parser

import "core:strings"

import "../ast"
import "../scanner"
import diag "../diagnostics"

// Comment pragmas: TS processCommentPragmas + processPragmasIntoFields.
// Only the leading comments of the file are examined.

@(private)
Pragma_Arg :: struct {
	value:    string,
	pos, end: int,
	present:  bool,
}

@(private)
xml_arg :: proc(comment: string, range_pos: int, name: string) -> Pragma_Arg {
	// /(\s${name}\s*=\s*)(?:(?:'([^']*)')|(?:"([^"]*)"))/im
	i := 0
	for i < len(comment) {
		c, size := scanner.decode(comment, i)
		if !(scanner.is_white_space_like(c) || c == 0xfeff) { i += size; continue }
		j := i + size
		if j + len(name) <= len(comment) && strings.equal_fold(comment[j:j + len(name)], name) {
			k := scanner.skip_js_white_space(comment, j + len(name))
			if k < len(comment) && comment[k] == '=' {
				k = scanner.skip_js_white_space(comment, k + 1)
				if k < len(comment) && (comment[k] == '\'' || comment[k] == '"') {
					q := comment[k]
					if e := strings.index_byte(comment[k + 1:], q); e >= 0 {
						start := range_pos + k + 1
						return {comment[k + 1:k + 1 + e], start, start + e, true}
					}
				}
			}
		}
		i += size
	}
	return {}
}

@(private)
Reference_Pragma :: struct {
	types, lib, path, no_default_lib, resolution_mode, preserve: Pragma_Arg,
	range: scanner.Comment_Range,
}

process_pragmas :: proc(p: ^Parser) {
	file := p.file
	text := file.text
	ranges := scanner.get_leading_comment_ranges(text, 0, context.temp_allocator)
	references := make([dynamic]Reference_Pragma, context.temp_allocator)
	amd_modules := make([dynamic]Reference_Pragma, context.temp_allocator)
	check_js: Maybe(ast.Check_Js_Directive)
	for r in ranges {
		comment := text[r.pos:r.end]
		if !r.multi_line {
			// /^\/\/\/\s*<(\S+)\s.*?\/>/m
			if strings.has_prefix(comment, "///") {
				i := scanner.skip_js_white_space(comment, 3)
				if i < len(comment) && comment[i] == '<' {
					j := i + 1
					for j < len(comment) {
						c, size := scanner.decode(comment, j)
						if scanner.is_white_space_like(c) || c == 0xfeff { break }
						j += size
					}
					if j > i + 1 && j < len(comment) && strings.contains(comment[j + 1:], "/>") {
						name := strings.to_lower(comment[i + 1:j], context.temp_allocator)
						switch name {
						case "reference":
							ref := Reference_Pragma{
								types = xml_arg(comment, r.pos, "types"),
								lib = xml_arg(comment, r.pos, "lib"),
								path = xml_arg(comment, r.pos, "path"),
								no_default_lib = xml_arg(comment, r.pos, "no-default-lib"),
								resolution_mode = xml_arg(comment, r.pos, "resolution-mode"),
								preserve = xml_arg(comment, r.pos, "preserve"),
								range = r,
							}
							append(&references, ref)
						case "amd-dependency":
							path := xml_arg(comment, r.pos, "path")
							if path.present {
								name_arg := xml_arg(comment, r.pos, "name")
								if file.amd_dependencies == nil { file.amd_dependencies = make([dynamic]ast.Amd_Dependency, p.allocator) }
								append(&file.amd_dependencies, ast.Amd_Dependency{path.value, name_arg.value})
							}
						case "amd-module":
							n := xml_arg(comment, r.pos, "name")
							if n.present { append(&amd_modules, Reference_Pragma{path = n, range = r}) }
						}
						continue
					}
				}
			}
			// /^\/\/\/?\s*@([^\s:]+)((?:[^\S\r\n]|:).*)?$/m
			if strings.has_prefix(comment, "//") {
				i := 2
				if i < len(comment) && comment[i] == '/' { i += 1 }
				i = scanner.skip_js_white_space(comment, i)
				if i < len(comment) && comment[i] == '@' {
					j := i + 1
					for j < len(comment) {
						c, size := scanner.decode(comment, j)
						if scanner.is_white_space_like(c) || c == 0xfeff || c == ':' { break }
						j += size
					}
					if j > i + 1 {
						name := strings.to_lower(comment[i + 1:j], context.temp_allocator)
						if name == "ts-check" || name == "ts-nocheck" {
							// _last_ of either nocheck or check in a file is the "winner"
							cur, has := check_js.?
							if !has || r.pos > cur.pos {
								check_js = ast.Check_Js_Directive{name == "ts-check", r.pos, r.end}
							}
						}
					}
				}
			}
			continue
		}
		// /@(\S+)(\s+(?:\S.*)?)?$/gm over a multi-line comment
		i := 0
		for i < len(comment) {
			if comment[i] != '@' { i += 1; continue }
			j := i + 1
			for j < len(comment) {
				c, size := scanner.decode(comment, j)
				if scanner.is_white_space_like(c) || c == 0xfeff { break }
				j += size
			}
			if j == i + 1 { i += 1; continue }
			name := strings.to_lower(comment[i + 1:j], context.temp_allocator)
			k := scanner.skip_js_white_space(comment, j)
			args := ""
			has_args := k > j
			end := k
			if has_args && k < len(comment) {
				// \S.* to end of line
				for end < len(comment) {
					c, size := scanner.decode(comment, end)
					if scanner.is_line_break(c) { break }
					end += size
				}
			}
			if has_args { args = comment[j:end] }
			i = end > j ? end : j
			kind: ast.Jsx_Pragma_Kind
			switch name {
			case "jsx": kind = .Jsx
			case "jsxfrag": kind = .Jsx_Frag
			case "jsximportsource": kind = .Jsx_Import_Source
			case "jsxruntime": kind = .Jsx_Runtime
			case: continue
			}
			if !has_args {
				// no argument text: recorded with no factory
				if _, ok := file.jsx_pragmas[kind].?; !ok { file.jsx_pragmas[kind] = "" }
				continue
			}
			trimmed := strings.trim_space(args)
			first := trimmed
			for c, idx in trimmed {
				if scanner.is_white_space_like(c) || c == 0xfeff { first = trimmed[:idx]; break }
			}
			if first == "" { continue } // missing required argument
			// jsx/jsxfrag use the first pragma, jsxImportSource/jsxRuntime the last
			if _, ok := file.jsx_pragmas[kind].?; !ok || kind == .Jsx_Import_Source || kind == .Jsx_Runtime { file.jsx_pragmas[kind] = first }
		}
	}
	file.check_js_directive = check_js
	for ref in references {
		if ref.no_default_lib.present && ref.no_default_lib.value == "true" {
			file.has_no_default_lib = true
		} else if ref.types.present {
			mode := ast.Resolution_Mode.None
			if ref.resolution_mode.present {
				switch ref.resolution_mode.value {
				case "import": mode = .ES_Next
				case "require": mode = .Common_JS
				case "":
				case: error_at(p, ref.types.pos, ref.types.end - ref.types.pos, diag.resolution_mode_should_be_either_require_or_import)
				}
			}
			append_reference(p, &file.type_reference_directives, ref.types, mode, ref.preserve)
		} else if ref.lib.present {
			append_reference(p, &file.lib_reference_directives, ref.lib, .None, ref.preserve)
		} else if ref.path.present {
			append_reference(p, &file.referenced_files, ref.path, .None, ref.preserve)
		} else {
			error_at(p, ref.range.pos, ref.range.end - ref.range.pos, diag.Invalid_reference_directive_syntax)
		}
	}
	if len(amd_modules) > 1 {
		for m in amd_modules {
			if file.module_name != "" {
				error_at(p, m.range.pos, m.range.end - m.range.pos, diag.An_AMD_module_cannot_have_multiple_name_assignments)
			}
			file.module_name = m.path.value
		}
	} else if len(amd_modules) == 1 {
		file.module_name = amd_modules[0].path.value
	}
}

@(private)
append_reference :: proc(p: ^Parser, list: ^[dynamic]ast.File_Reference, arg: Pragma_Arg, mode: ast.Resolution_Mode, preserve: Pragma_Arg) {
	if list^ == nil { list^ = make([dynamic]ast.File_Reference, p.allocator) }
	append(list, ast.File_Reference{arg.pos, arg.end, arg.value, mode, preserve.present && preserve.value == "true"})
}
