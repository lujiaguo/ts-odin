package main

import "core:fmt"
import "core:strings"

import "../../compiler/ast"
import "../../compiler/utils"
import diag "../../compiler/diagnostics"

// Dump of the binder's output in the format of tools/ref_bind_batch.js.
Bind_Dump :: struct {
	w:          strings.Builder,
	sym_ids:    map[^ast.Symbol]int,
	sym_queue:  [dynamic]^ast.Symbol,
	flow_ids:   map[^ast.Flow_Node]int,
	flow_queue: [dynamic]^ast.Flow_Node,
}

@(private = "file")
nd :: proc(n: ^ast.Node) -> string {
	if n == nil { return "-" }
	return fmt.tprintf("%s@%d", kind_name(n.kind), n.pos)
}

@(private = "file")
sid :: proc(d: ^Bind_Dump, s: ^ast.Symbol) -> string {
	if s == nil { return "-" }
	id, ok := d.sym_ids[s]
	if !ok {
		id = len(d.sym_ids) + 1
		d.sym_ids[s] = id
		append(&d.sym_queue, s)
	}
	return fmt.tprintf("#%d", id)
}

@(private = "file")
fid :: proc(d: ^Bind_Dump, f: ^ast.Flow_Node) -> string {
	if f == nil { return "-" }
	id, ok := d.flow_ids[f]
	if !ok {
		id = len(d.flow_ids) + 1
		d.flow_ids[f] = id
		append(&d.flow_queue, f)
	}
	return fmt.tprintf("f%d", id)
}

@(private = "file")
sname :: proc(name: string) -> string {
	if strings.has_prefix(name, "__#") {
		if at := strings.index_byte(name, '@'); at > 0 { return fmt.tprintf("__#@%s", name[at + 1:]) }
	}
	return name
}

@(private = "file")
tbl :: proc(d: ^Bind_Dump, t: ^ast.Symbol_Table) -> string {
	if t == nil { return "-" }
	b := strings.builder_make(context.temp_allocator)
	strings.write_byte(&b, '{')
	for name, i in t.names {
		if i > 0 { strings.write_byte(&b, ',') }
		fmt.sbprintf(&b, "%s=%s", sname(name), sid(d, t.symbols[i]))
	}
	strings.write_byte(&b, '}')
	return strings.to_string(b)
}

dump_binding :: proc(file: ^ast.Source_File) -> string {
	d: Bind_Dump
	d.w = strings.builder_make()
	visit :: proc(n: ^ast.Node, user: rawptr) -> bool {
		d := (^Bind_Dump)(user)
		w := &d.w
		strings.write_string(w, nd(n))
		BIND_FLAGS :: ast.Node_Flags{.Export_Context, .Contains_This, .Has_Implicit_Return, .Has_Explicit_Return, .Has_Async_Functions}
		if f := n.flags & BIND_FLAGS; f != {} { fmt.sbprintf(w, " f=%x", transmute(u32)f) }
		if n.symbol != nil { fmt.sbprintf(w, " sym=%s", sid(d, n.symbol)) }
		if n.local_symbol != nil { fmt.sbprintf(w, " local=%s", sid(d, n.local_symbol)) }
		if n.locals != nil { fmt.sbprintf(w, " locals=%s", tbl(d, n.locals)) }
		if n.flow_node != nil { fmt.sbprintf(w, " flow=%s", fid(d, n.flow_node)) }
		#partial switch v in n.data {
		case ast.Function_Like:
			if v.end_flow_node != nil { fmt.sbprintf(w, " end=%s", fid(d, v.end_flow_node)) }
			if v.return_flow_node != nil { fmt.sbprintf(w, " ret=%s", fid(d, v.return_flow_node)) }
		case ast.Source_File_Data:
			if v.end_flow_node != nil { fmt.sbprintf(w, " end=%s", fid(d, v.end_flow_node)) }
		case ast.Case_Clause:
			if v.fallthrough_flow_node != nil { fmt.sbprintf(w, " fall=%s", fid(d, v.fallthrough_flow_node)) }
		case ast.Conditional_Expression:
			if v.flow_node_when_true != nil { fmt.sbprintf(w, " wt=%s", fid(d, v.flow_node_when_true)) }
			if v.flow_node_when_false != nil { fmt.sbprintf(w, " wf=%s", fid(d, v.flow_node_when_false)) }
		case ast.Pair:
			if v.possibly_exhaustive { strings.write_string(w, " exhaustive") }
		}
		strings.write_byte(w, '\n')
		ast.for_each_child(n, visit, user)
		return false
	}
	visit(file.root, &d)
	if file.js_global_augmentations != nil {
		fmt.sbprintf(&d.w, "globals %s\n", tbl(&d, file.js_global_augmentations))
	}
	for i := 0; i < len(d.sym_queue); i += 1 {
		s := d.sym_queue[i]
		w := &d.w
		fmt.sbprintf(w, "#%d %s %x decls=[", i + 1, sname(s.escaped_name), transmute(u32)s.flags)
		for decl, j in s.declarations {
			if j > 0 { strings.write_byte(w, ',') }
			strings.write_string(w, nd(decl))
		}
		fmt.sbprintf(w, "] value=%s", nd(s.value_declaration))
		if s.parent != nil { fmt.sbprintf(w, " parent=%s", sid(&d, s.parent)) }
		if s.export_symbol != nil { fmt.sbprintf(w, " export=%s", sid(&d, s.export_symbol)) }
		if s.members != nil { fmt.sbprintf(w, " members=%s", tbl(&d, s.members)) }
		if s.exports != nil { fmt.sbprintf(w, " exports=%s", tbl(&d, s.exports)) }
		if s.global_exports != nil { fmt.sbprintf(w, " global=%s", tbl(&d, s.global_exports)) }
		if v, ok := s.const_enum_only_module.?; ok { fmt.sbprintf(w, " constEnumOnly=%v", v) }
		strings.write_byte(w, '\n')
	}
	for i := 0; i < len(d.flow_queue); i += 1 {
		f := d.flow_queue[i]
		w := &d.w
		fmt.sbprintf(w, "f%d %x", i + 1, transmute(u16)f.flags)
		if .Switch_Clause in f.flags {
			fmt.sbprintf(w, " switch=%s %d-%d", nd(f.switch_statement), f.clause_start, f.clause_end)
		} else if .Reduce_Label in f.flags {
			fmt.sbprintf(w, " target=%s reduced=[", fid(&d, f.reduce_target))
			for a, j in f.antecedents {
				if j > 0 { strings.write_byte(w, ',') }
				strings.write_string(w, fid(&d, a))
			}
			strings.write_byte(w, ']')
		} else if f.node != nil {
			fmt.sbprintf(w, " node=%s", nd(f.node))
		}
		if f.flags & ast.FLOW_LABEL != {} {
			if len(f.antecedents) > 0 {
				strings.write_string(w, " ante=[")
				for a, j in f.antecedents {
					if j > 0 { strings.write_byte(w, ',') }
					strings.write_string(w, fid(&d, a))
				}
				strings.write_byte(w, ']')
			}
		} else if f.antecedent != nil {
			fmt.sbprintf(w, " ante=%s", fid(&d, f.antecedent))
		}
		strings.write_byte(w, '\n')
	}
	wd :: proc(w: ^strings.Builder, tag: string, x: diag.Diagnostic) {
		fmt.sbprintf(w, "%s %d %d %d %s\n", tag, x.message.code, x.start, x.length, diag.format(x))
	}
	for x in file.bind_diagnostics { wd(&d.w, "E", x) }
	for x in file.bind_suggestion_diagnostics { wd(&d.w, "S", x) }
	_ = utils.Text_Span{}
	return strings.to_string(d.w)
}
