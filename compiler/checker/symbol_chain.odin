package checker

// getAccessibleSymbolChain / getSymbolChain (checker.ts), used by the type
// printer for declaration emit: how a symbol can be named from a location,
// through the scopes' symbol tables, import aliases and parent containers.

import "core:slice"
import "core:strings"
import "../ast"

@(private = "file")
Chain_State :: struct {
	c:         ^Checker,
	enclosing: ^Node,
	visited:   [dynamic]^Symbol_Table,
}

// forEachSymbolTableInScope
for_each_symbol_table_in_scope :: proc(c: ^Checker, enclosing: ^Node, user: rawptr, cb: proc(user: rawptr, table: ^Symbol_Table, ignore_qualification, is_local_name_lookup: bool) -> []^Symbol) -> []^Symbol {
	for location := enclosing; location != nil; location = location.parent {
		if location.locals != nil && !is_global_source_file(location) {
			if r := cb(user, location.locals, false, true); r != nil { return r }
		}
		#partial switch location.kind {
		case .Source_File:
			if !ast.is_external_or_common_js_module(location.data.(ast.Source_File_Data).file) { break }
			fallthrough
		case .Module_Declaration:
			sym := get_symbol_of_declaration(c, location)
			if sym != nil && sym.exports != nil {
				if r := cb(user, sym.exports, false, true); r != nil { return r }
			}
		case .Class_Declaration, .Class_Expression, .Interface_Declaration:
			sym := get_symbol_of_declaration(c, location)
			if sym != nil && sym.members != nil {
				table := ast.symbol_table_make(context.temp_allocator)
				any := false
				for m, i in sym.members.symbols {
					if m.flags & (ast.SYMBOL_TYPE - {.Assignment}) != {} {
						ast.symbol_table_set(table, sym.members.names[i], m)
						any = true
					}
				}
				if any {
					if r := cb(user, table, false, false); r != nil { return r }
				}
			}
		}
	}
	return cb(user, c.globals, false, true)
}

get_qualified_left_meaning :: proc(right: Symbol_Flags) -> Symbol_Flags {
	return right == ast.SYMBOL_VALUE ? ast.SYMBOL_VALUE : ast.SYMBOL_NAMESPACE
}

@(private = "file")
is_property_or_method_declaration_symbol :: proc(symbol: ^Symbol) -> bool {
	if len(symbol.declarations) == 0 { return false }
	for d in symbol.declarations {
		#partial switch d.kind {
		case .Property_Declaration, .Method_Declaration, .Get_Accessor, .Set_Accessor: continue
		}
		return false
	}
	return true
}

symbol_has_non_global_augmentation_external_module :: proc(symbol: ^Symbol) -> bool {
	for d in symbol.declarations {
		if has_non_global_augmentation_external_module_symbol_decl(d) { return true }
	}
	return false
}

has_non_global_augmentation_external_module_symbol_decl :: proc(d: ^Node) -> bool {
	if d.kind == .Module_Declaration && ast.node_name(d) != nil && ast.node_name(d).kind == .String_Literal { return true }
	if d.kind == .Source_File && ast.is_external_or_common_js_module(d.data.(ast.Source_File_Data).file) { return true }
	return false
}

needs_qualification :: proc(c: ^Checker, symbol: ^Symbol, enclosing: ^Node, meaning: Symbol_Flags) -> bool {
	Q :: struct { c: ^Checker, symbol: ^Symbol, meaning: Symbol_Flags, qualify: bool }
	q := Q{c, symbol, meaning, false}
	SENTINEL := []^Symbol{nil}
	_ = SENTINEL
	for_each_symbol_table_in_scope(c, enclosing, &q, proc(user: rawptr, table: ^Symbol_Table, _, _: bool) -> []^Symbol {
		q := (^Q)(user)
		from := ast.symbol_table_get(table, q.symbol.escaped_name)
		if from == nil { return nil }
		from = get_merged_symbol(q.c, from)
		stop := make([]^Symbol, 1, context.temp_allocator)
		if from == q.symbol { return stop }
		should_resolve := .Alias in from.flags && get_declaration_of_kind(from, .Export_Specifier) == nil
		flags := from.flags
		if should_resolve {
			from = resolve_alias(q.c, from)
			flags = get_symbol_flags(q.c, from)
		}
		if flags & q.meaning != {} {
			q.qualify = true
			return stop
		}
		return nil
	})
	return q.qualify
}

@(private = "file")
get_declaration_of_kind :: proc(symbol: ^Symbol, kind: ast.Kind) -> ^Node {
	for d in symbol.declarations { if d.kind == kind { return d } }
	return nil
}

@(private = "file")
Accessible_State :: struct {
	c:                   ^Checker,
	symbol:              ^Symbol,
	enclosing:           ^Node,
	meaning:             Symbol_Flags,
	use_only_external:   bool,
	visited:             ^[dynamic]^Symbol_Table,
}

get_accessible_symbol_chain :: proc(c: ^Checker, symbol: ^Symbol, enclosing: ^Node, meaning: Symbol_Flags, use_only_external_aliasing: bool, visited: ^[dynamic]^Symbol_Table = nil) -> []^Symbol {
	if symbol == nil || is_property_or_method_declaration_symbol(symbol) { return nil }
	vis := visited
	local: [dynamic]^Symbol_Table
	if vis == nil { local = make([dynamic]^Symbol_Table, context.temp_allocator); vis = &local }
	st := Accessible_State{c, symbol, enclosing, meaning, use_only_external_aliasing, vis}
	return for_each_symbol_table_in_scope(c, enclosing, &st, proc(user: rawptr, table: ^Symbol_Table, ignore_q, is_local: bool) -> []^Symbol {
		return accessible_chain_from_table((^Accessible_State)(user), table, ignore_q, is_local)
	})
}

@(private = "file")
accessible_chain_from_table :: proc(st: ^Accessible_State, table: ^Symbol_Table, ignore_qualification, is_local_name_lookup: bool) -> []^Symbol {
	for t in st.visited { if t == table { return nil } }
	append(st.visited, table)
	r := try_symbol_table(st, table, ignore_qualification, is_local_name_lookup)
	pop(st.visited)
	return r
}

@(private = "file")
can_qualify_symbol :: proc(st: ^Accessible_State, from: ^Symbol, meaning: Symbol_Flags) -> bool {
	if !needs_qualification(st.c, from, st.enclosing, meaning) { return true }
	return get_accessible_symbol_chain(st.c, from.parent, st.enclosing, get_qualified_left_meaning(meaning), st.use_only_external, st.visited) != nil
}

@(private = "file")
is_accessible_from :: proc(st: ^Accessible_State, from: ^Symbol, resolved: ^Symbol, ignore_qualification: bool) -> bool {
	if from == nil { return false }
	target := resolved != nil ? resolved : from
	c := st.c
	if !(st.symbol == target || get_merged_symbol(c, st.symbol) == get_merged_symbol(c, target)) { return false }
	if symbol_has_non_global_augmentation_external_module(from) { return false }
	return ignore_qualification || can_qualify_symbol(st, get_merged_symbol(c, from), st.meaning)
}

@(private = "file")
one :: proc(s: ^Symbol) -> []^Symbol {
	r := make([]^Symbol, 1)
	r[0] = s
	return r
}

@(private = "file")
try_symbol_table :: proc(st: ^Accessible_State, table: ^Symbol_Table, ignore_qualification, is_local_name_lookup: bool) -> []^Symbol {
	c := st.c
	if is_accessible_from(st, ast.symbol_table_get(table, st.symbol.escaped_name), nil, ignore_qualification) {
		return one(st.symbol)
	}
	for from in table.symbols {
		if .Alias in from.flags && from.escaped_name != ast.NAME_EXPORT_EQUALS && from.escaped_name != ast.NAME_DEFAULT &&
		   !(len(from.declarations) > 0 && from.declarations[0].kind == .Namespace_Export_Declaration && st.enclosing != nil && enclosing_is_module(st.enclosing)) &&
		   (!st.use_only_external || has_external_module_import_equals(from)) &&
		   (!is_local_name_lookup || !has_namespace_reexport(from)) &&
		   (ignore_qualification || get_declaration_of_kind(from, .Export_Specifier) == nil) {
			resolved := resolve_alias(c, from)
			if r := candidate_list_for_symbol(st, from, resolved, ignore_qualification); r != nil { return r }
		}
		if from.escaped_name == st.symbol.escaped_name && from.export_symbol != nil {
			if is_accessible_from(st, get_merged_symbol(c, from.export_symbol), nil, ignore_qualification) { return one(st.symbol) }
		}
	}
	if table == c.globals {
		return candidate_list_for_symbol(st, c.global_this_symbol, c.global_this_symbol, ignore_qualification)
	}
	return nil
}

@(private = "file")
enclosing_is_module :: proc(n: ^Node) -> bool {
	sf := ast.get_source_file_of_node(n)
	return sf != nil && ast.is_external_module(sf)
}

@(private = "file")
has_external_module_import_equals :: proc(s: ^Symbol) -> bool {
	for d in s.declarations {
		if d.kind == .Import_Equals_Declaration && d.data.(ast.Declaration).body != nil && d.data.(ast.Declaration).body.kind == .External_Module_Reference { return true }
	}
	return false
}

@(private = "file")
has_namespace_reexport :: proc(s: ^Symbol) -> bool {
	for d in s.declarations {
		if d.kind == .Namespace_Export && d.parent != nil && d.parent.kind == .Export_Declaration { return true }
	}
	return false
}

@(private = "file")
candidate_list_for_symbol :: proc(st: ^Accessible_State, from, resolved: ^Symbol, ignore_qualification: bool) -> []^Symbol {
	if is_accessible_from(st, from, resolved, ignore_qualification) { return one(from) }
	if resolved == nil || resolved == st.c.unknown_symbol { return nil }
	exports := get_exports_of_symbol(st.c, resolved)
	if exports == nil { return nil }
	sub := accessible_chain_from_table(st, exports, true, false)
	if sub != nil && can_qualify_symbol(st, from, get_qualified_left_meaning(st.meaning)) {
		r := make([]^Symbol, len(sub) + 1)
		r[0] = from
		copy(r[1:], sub)
		return r
	}
	return nil
}

@(private = "file")
get_symbol_if_same_reference :: proc(c: ^Checker, s1, s2: ^Symbol) -> ^Symbol {
	if get_merged_symbol(c, resolve_symbol(c, get_merged_symbol(c, s1))) == get_merged_symbol(c, resolve_symbol(c, get_merged_symbol(c, s2))) { return s1 }
	return nil
}

get_alias_for_symbol_in_container :: proc(c: ^Checker, container, symbol: ^Symbol) -> ^Symbol {
	if container == get_parent_of_symbol(c, symbol) { return symbol }
	if container.exports != nil {
		if eq := ast.symbol_table_get(container.exports, ast.NAME_EXPORT_EQUALS); eq != nil && get_symbol_if_same_reference(c, eq, symbol) != nil {
			return container
		}
	}
	exports := get_exports_of_symbol(c, container)
	if exports == nil { return nil }
	if quick := ast.symbol_table_get(exports, symbol.escaped_name); quick != nil && get_symbol_if_same_reference(c, quick, symbol) != nil {
		return quick
	}
	for e in exports.symbols {
		if get_symbol_if_same_reference(c, e, symbol) != nil { return e }
	}
	return nil
}

// getContainersOfSymbol (without alternative re-export containers)
get_containers_of_symbol :: proc(c: ^Checker, symbol: ^Symbol, enclosing: ^Node, meaning: Symbol_Flags) -> []^Symbol {
	container := get_parent_of_symbol(c, symbol)
	if container != nil && .Type_Parameter not_in symbol.flags {
		return with_alternative_containers(c, symbol, container, enclosing, meaning)
	}
	candidates := make([dynamic]^Symbol, context.temp_allocator)
	for d in symbol.declarations {
		if !ast.is_ambient_module(d) && d.parent != nil {
			if has_non_global_augmentation_external_module_symbol_decl(d.parent) {
				if s := get_symbol_of_declaration(c, d.parent); s != nil { append(&candidates, s) }
				continue
			}
			if d.parent.kind == .Module_Block && d.parent.parent != nil {
				ms := get_symbol_of_declaration(c, d.parent.parent)
				if ms != nil && resolve_external_module_symbol(c, ms) == symbol { append(&candidates, ms) }
			}
		}
	}
	if len(candidates) == 0 { return nil }
	result := make([dynamic]^Symbol)
	alternatives := make([dynamic]^Symbol, context.temp_allocator)
	for cand in candidates {
		if get_alias_for_symbol_in_container(c, cand, symbol) == nil { continue }
		w := with_alternative_containers(c, symbol, cand, enclosing, meaning)
		if len(w) > 0 {
			append(&result, w[0])
			for x in w[1:] { append(&alternatives, x) }
		}
	}
	for a in alternatives { append(&result, a) }
	return result[:]
}

@(private = "file")
with_alternative_containers :: proc(c: ^Checker, symbol, container: ^Symbol, enclosing: ^Node, meaning: Symbol_Flags) -> []^Symbol {
	res := make([dynamic]^Symbol)
	additional := make([dynamic]^Symbol, context.temp_allocator)
	for d in container.declarations {
		if f := file_symbol_if_export_equals_container(c, d, container); f != nil { append(&additional, f) }
	}
	object_literal_container: ^Symbol
	if meaning & ast.SYMBOL_VALUE != {} && len(container.declarations) > 0 {
		fd := container.declarations[0]
		if fd.parent != nil && fd.parent.kind == .Variable_Declaration {
			vl := fd.parent.data.(ast.Variable_Like)
			if fd.kind == .Object_Literal_Expression && fd == vl.initializer || fd.kind == .Type_Literal && fd == vl.type {
				object_literal_container = get_symbol_of_declaration(c, fd.parent)
			}
		}
	}
	reexports: []^Symbol
	if enclosing != nil { reexports = get_alternative_containing_modules(c, symbol, enclosing) }
	if enclosing != nil && container.flags & get_qualified_left_meaning(meaning) != {} &&
	   get_accessible_symbol_chain(c, container, enclosing, ast.SYMBOL_NAMESPACE, false) != nil {
		append(&res, container)
		for a in additional { append(&res, a) }
		for a in reexports { append(&res, a) }
		if object_literal_container != nil { append(&res, object_literal_container) }
		return res[:]
	}
	// a variable in scope with the container's type acting as a namespace
	// (eg `Symbol` when looking up `Symbol.toStringTag`)
	if v := variable_of_type_container(c, container, enclosing, meaning); v != nil { append(&res, v) }
	for a in additional { append(&res, a) }
	append(&res, container)
	if object_literal_container != nil { append(&res, object_literal_container) }
	for a in reexports { append(&res, a) }
	return res[:]
}

// getAlternativeContainingModules: modules that re-export the symbol,
// preferring ones the enclosing file already imports.
@(private = "file")
get_alternative_containing_modules :: proc(c: ^Checker, symbol: ^Symbol, enclosing: ^Node) -> []^Symbol {
	if c.program == nil { return nil }
	file := ast.get_source_file_of_node(enclosing)
	results := make([dynamic]^Symbol)
	if file != nil {
		if imports, ok := c.program.imports[file]; ok {
			for ref in imports {
				if ref == nil || ref.pos < 0 || ref.parent == nil { continue }
				module := resolve_external_module_name(c, ref, ref, true)
				if module == nil { continue }
				if get_alias_for_symbol_in_container(c, module, symbol) == nil { continue }
				append(&results, module)
			}
		}
		if len(results) > 0 { return results[:] }
	}
	if cached, ok := c.extended_containers[symbol]; ok { return cached }
	for f in c.program.files {
		if !ast.is_external_module(f) || f.root == nil { continue }
		sym := get_symbol_of_declaration(c, f.root)
		if sym == nil || get_alias_for_symbol_in_container(c, sym, symbol) == nil { continue }
		append(&results, sym)
	}
	c.extended_containers[symbol] = results[:]
	return results[:]
}

// countPathComponents
@(private = "file")
count_path_components :: proc(path: string) -> int {
	n := 0
	for i := strings.has_prefix(path, "./") ? 2 : 0; i < len(path); i += 1 { if path[i] == '/' { n += 1 } }
	return n
}

@(private = "file")
chain_parent_specifier :: proc(c: ^Checker, sym: ^Symbol, enclosing: ^Node) -> (string, bool) {
	if !symbol_has_non_global_augmentation_external_module(sym) { return "", false }
	file: ^ast.Source_File
	for d in sym.declarations {
		if d.kind == .Source_File { file = d.data.(ast.Source_File_Data).file; break }
	}
	name := sym.escaped_name
	if file == nil {
		if len(name) >= 2 && name[0] == '"' { return name[1:len(name) - 1], true }
		return name, true
	}
	if file.module_name != "" { return file.module_name, true }
	ef := ast.get_source_file_of_node(enclosing)
	if ef == nil { return file.file_name, true }
	return relative_module_specifier(ef.file_name, file.file_name), true
}

@(private = "file")
is_relative_specifier :: proc(s: string) -> bool {
	return strings.has_prefix(s, "./") || strings.has_prefix(s, "../") || s == "." || s == ".." || strings.has_prefix(s, "/")
}

// sortByBestName
@(private = "file")
sort_parents_by_best_name :: proc(c: ^Checker, parents: []^Symbol, enclosing: ^Node) -> []^Symbol {
	if len(parents) < 2 { return parents }
	Entry :: struct { sym: ^Symbol, spec: string, has: bool, index: int }
	entries := make([]Entry, len(parents), context.temp_allocator)
	for p, i in parents {
		spec, has := chain_parent_specifier(c, p, enclosing)
		entries[i] = {p, spec, has, i}
	}
	slice.stable_sort_by_cmp(entries, proc(a, b: Entry) -> slice.Ordering {
		if !a.has || !b.has { return .Equal }
		ra, rb := is_relative_specifier(a.spec), is_relative_specifier(b.spec)
		d := 0
		if ra == rb { d = count_path_components(a.spec) - count_path_components(b.spec) } else if rb { d = -1 } else { d = 1 }
		return d < 0 ? .Less : d > 0 ? .Greater : .Equal
	})
	out := make([]^Symbol, len(parents))
	for e, i in entries { out[i] = e.sym }
	return out
}

@(private = "file")
file_symbol_if_export_equals_container :: proc(c: ^Checker, d: ^Node, container: ^Symbol) -> ^Symbol {
	// getExternalModuleContainer
	n := d
	for n != nil && !(n.kind == .Source_File || ast.is_ambient_module(n)) { n = n.parent }
	if n == nil { return nil }
	file_symbol := get_symbol_of_declaration(c, n)
	if file_symbol == nil || file_symbol.exports == nil { return nil }
	exported := ast.symbol_table_get(file_symbol.exports, ast.NAME_EXPORT_EQUALS)
	if exported != nil && get_symbol_if_same_reference(c, exported, container) != nil { return file_symbol }
	return nil
}

// getSymbolChain (lookupSymbolChainWorker), with yieldModuleSymbol set.
get_symbol_chain :: proc(c: ^Checker, symbol: ^Symbol, enclosing: ^Node, meaning: Symbol_Flags, end_of_chain: bool, depth := 0) -> []^Symbol {
	if depth > 16 { return end_of_chain ? one(symbol) : nil }
	chain := get_accessible_symbol_chain(c, symbol, enclosing, meaning, false)
	if chain == nil || needs_qualification(c, chain[0], enclosing, len(chain) == 1 ? meaning : get_qualified_left_meaning(meaning)) {
		parents := sort_parents_by_best_name(c, get_containers_of_symbol(c, chain != nil ? chain[0] : symbol, enclosing, meaning), enclosing)
		for parent in parents {
			parent_chain := get_symbol_chain(c, parent, enclosing, get_qualified_left_meaning(meaning), false, depth + 1)
			if parent_chain == nil { continue }
			if parent.exports != nil {
				if eq := ast.symbol_table_get(parent.exports, ast.NAME_EXPORT_EQUALS); eq != nil && get_symbol_if_same_reference(c, eq, symbol) != nil {
					chain = parent_chain
					break
				}
			}
			tail := chain
			if tail == nil {
				a := get_alias_for_symbol_in_container(c, parent, symbol)
				tail = one(a != nil ? a : symbol)
			}
			r := make([]^Symbol, len(parent_chain) + len(tail))
			copy(r, parent_chain)
			copy(r[len(parent_chain):], tail)
			chain = r
			break
		}
	}
	if chain != nil { return chain }
	if end_of_chain || symbol.flags & {.Type_Literal, .Object_Literal} == {} {
		return one(symbol)
	}
	return nil
}

// isSymbolAccessibleWorker without computing aliases to make visible.
is_symbol_accessible :: proc(c: ^Checker, symbol: ^Symbol, enclosing: ^Node, meaning: Symbol_Flags, allow_modules: bool) -> bool {
	if symbol == nil || enclosing == nil { return true }
	syms := []^Symbol{symbol}
	return is_any_symbol_accessible(c, syms, enclosing, symbol, meaning, allow_modules, 0)
}

@(private = "file")
is_any_symbol_accessible :: proc(c: ^Checker, symbols: []^Symbol, enclosing: ^Node, initial: ^Symbol, meaning: Symbol_Flags, allow_modules: bool, depth: int) -> bool {
	if depth > 16 { return false }
	for symbol in symbols {
		chain := get_accessible_symbol_chain(c, symbol, enclosing, meaning, false)
		if chain != nil {
			if has_visible_declarations(c, chain[0], false, nil) { return true }
		}
		if allow_modules && symbol_has_non_global_augmentation_external_module(symbol) { return true }
		containers := get_containers_of_symbol(c, symbol, enclosing, meaning)
		if len(containers) > 0 {
			m := initial == symbol ? get_qualified_left_meaning(meaning) : meaning
			if is_any_symbol_accessible(c, containers, enclosing, initial, m, allow_modules, depth + 1) { return true }
		}
	}
	return false
}

// variable_of_type_container: the firstVariableMatch of getContainersOfSymbol.
variable_of_type_container :: proc(c: ^Checker, container: ^Symbol, enclosing: ^Node, meaning: Symbol_Flags) -> ^Symbol {
	if container.flags & get_qualified_left_meaning(meaning) == {} && container.flags & ast.SYMBOL_TYPE != {} && meaning == ast.SYMBOL_VALUE {
		declared := get_declared_type_of_symbol(c, container)
		if declared.flags & TF_Object != 0 {
			State :: struct { c: ^Checker, declared: ^Type, left: Symbol_Flags }
			st := State{c, declared, get_qualified_left_meaning(meaning)}
			found := for_each_symbol_table_in_scope(c, enclosing, &st, proc(user: rawptr, table: ^Symbol_Table, _, _: bool) -> []^Symbol {
				st := (^State)(user)
				for sym in table.symbols {
					if sym.flags & st.left != {} && get_type_of_symbol(st.c, sym) == st.declared { return one(sym) }
				}
				return nil
			})
			if len(found) > 0 { return found[0] }
		}
	}
	return nil
}
