package emitter

// Name generation for generated identifiers (TS printer generateName and
// friends).

import "core:strconv"
import "core:strings"

import "../ast"

@(private)
file_identifiers_of :: proc(p: ^Printer, sf: ^ast.Source_File) -> ^Name_Set {
	if s, ok := p.file_identifiers[sf]; ok { return s }
	set := new(Name_Set)
	set^ = make(Name_Set)
	walk :: proc(n: ^Node, user: rawptr) -> bool {
		set := (^Name_Set)(user)
		if n.kind == .Identifier || n.kind == .Private_Identifier {
			set[ast.identifier_text(n)] = {}
		}
		ast.for_each_child(n, walk, user)
		return false
	}
	if sf.root != nil { walk(sf.root, set) }
	p.file_identifiers[sf] = set
	return set
}

// is_file_level_unique_name: TS isFileLevelUniqueName.
is_file_level_unique_name :: proc(p: ^Printer, sf: ^ast.Source_File, name: string) -> bool {
	if p.handlers.has_global_name != nil && p.handlers.has_global_name(p.handlers.user, name) { return false }
	return name not_in file_identifiers_of(p, sf)
}

@(private)
is_file_level_unique_name_in_current_file :: proc(p: ^Printer, name: string, _private: bool) -> bool {
	return p.current_source_file != nil ? is_file_level_unique_name(p, p.current_source_file, name) : true
}

@(private)
is_unique_name :: proc(p: ^Printer, name: string, private_name: bool) -> bool {
	return is_file_level_unique_name_in_current_file(p, name, private_name) && !is_reserved_name(p, name, private_name) && name not_in p.generated_names
}

@(private)
is_reserved_name :: proc(p: ^Printer, name: string, private_name: bool) -> bool {
	set := private_name ? p.reserved_private_names : p.reserved_names
	stack := private_name ? p.reserved_private_names_stack[:] : p.reserved_names_stack[:]
	if set != nil && name in set { return true }
	for i := len(stack) - 1; i >= 0; i -= 1 {
		if set == stack[i] { continue }
		set = stack[i]
		if set != nil && name in set { return true }
	}
	return false
}

@(private)
push_name_generation_scope :: proc(p: ^Printer, node: ^Node) {
	append(&p.private_name_temp_flags_stack, p.private_name_temp_flags)
	p.private_name_temp_flags = TEMP_FLAGS_AUTO
	append(&p.reserved_private_names_stack, p.reserved_private_names)
	if node != nil && .Reuse_Temp_Variable_Scope in ast.get_emit_flags(node) { return }
	append(&p.temp_flags_stack, p.temp_flags)
	p.temp_flags = TEMP_FLAGS_AUTO
	append(&p.formatted_name_temp_flags_stack, p.formatted_name_temp_flags)
	p.formatted_name_temp_flags = nil
	append(&p.reserved_names_stack, p.reserved_names)
}

@(private)
pop_name_generation_scope :: proc(p: ^Printer, node: ^Node) {
	p.private_name_temp_flags = pop(&p.private_name_temp_flags_stack)
	p.reserved_private_names = pop(&p.reserved_private_names_stack)
	if node != nil && .Reuse_Temp_Variable_Scope in ast.get_emit_flags(node) { return }
	p.temp_flags = pop(&p.temp_flags_stack)
	p.formatted_name_temp_flags = pop(&p.formatted_name_temp_flags_stack)
	p.reserved_names = pop(&p.reserved_names_stack)
}

@(private)
reserve_name_in_nested_scopes :: proc(p: ^Printer, name: string) {
	if p.reserved_names == nil || (len(p.reserved_names_stack) > 0 && p.reserved_names == p.reserved_names_stack[len(p.reserved_names_stack) - 1]) {
		p.reserved_names = new(Name_Set)
		p.reserved_names^ = make(Name_Set)
	}
	p.reserved_names[name] = {}
}

@(private)
reserve_private_name_in_nested_scopes :: proc(p: ^Printer, name: string) {
	if p.reserved_private_names == nil || (len(p.reserved_private_names_stack) > 0 && p.reserved_private_names == p.reserved_private_names_stack[len(p.reserved_private_names_stack) - 1]) {
		p.reserved_private_names = new(Name_Set)
		p.reserved_private_names^ = make(Name_Set)
	}
	p.reserved_private_names[name] = {}
}

generate_names :: proc(p: ^Printer, node: ^Node) {
	if node == nil { return }
	each :: proc(p: ^Printer, l: ^Node_List) {
		if l == nil { return }
		for c in l.nodes { generate_names(p, c) }
	}
	#partial switch node.kind {
	case .Block:
		each(p, node.data.(ast.List_Node).list)
	case .Labeled_Statement, .With_Statement, .While_Statement:
		generate_names(p, node.data.(ast.Pair).second)
	case .Do_Statement:
		generate_names(p, node.data.(ast.Pair).first)
	case .If_Statement:
		d := node.data.(ast.Triple)
		generate_names(p, d.second)
		generate_names(p, d.third)
	case .For_Statement, .For_Of_Statement, .For_In_Statement:
		d := node.data.(ast.For_Like)
		generate_names(p, d.initializer)
		generate_names(p, d.statement)
	case .Switch_Statement:
		generate_names(p, node.data.(ast.Pair).second)
	case .Case_Block:
		each(p, node.data.(ast.List_Node).list)
	case .Case_Clause, .Default_Clause:
		each(p, node.data.(ast.Case_Clause).statements)
	case .Try_Statement:
		d := node.data.(ast.Triple)
		generate_names(p, d.first)
		generate_names(p, d.second)
		generate_names(p, d.third)
	case .Catch_Clause:
		d := node.data.(ast.Pair)
		generate_names(p, d.first)
		generate_names(p, d.second)
	case .Variable_Statement:
		generate_names(p, node.data.(ast.Statement_Like).child)
	case .Variable_Declaration_List:
		each(p, node.data.(ast.List_Node).list)
	case .Variable_Declaration, .Parameter, .Binding_Element:
		generate_name_if_needed(p, node.data.(ast.Variable_Like).name)
	case .Class_Declaration:
		generate_name_if_needed(p, node.data.(ast.Class_Like).name)
	case .Function_Declaration:
		d := node.data.(ast.Function_Like)
		generate_name_if_needed(p, d.name)
		if .Reuse_Temp_Variable_Scope in ast.get_emit_flags(node) {
			each(p, d.parameters)
			generate_names(p, d.body)
		}
	case .Object_Binding_Pattern, .Array_Binding_Pattern:
		each(p, node.data.(ast.List_Node).list)
	case .Import_Declaration:
		generate_names(p, node.data.(ast.Module_Import_Export).clause)
	case .Import_Clause:
		d := node.data.(ast.Pair)
		generate_name_if_needed(p, d.first)
		generate_names(p, d.second)
	case .Namespace_Import, .Namespace_Export:
		generate_name_if_needed(p, node.data.(ast.Single).child)
	case .Named_Imports:
		each(p, node.data.(ast.List_Node).list)
	case .Import_Specifier:
		d := node.data.(ast.Pair)
		generate_name_if_needed(p, d.first != nil ? d.first : d.second)
	}
}

generate_member_names :: proc(p: ^Printer, node: ^Node) {
	if node == nil { return }
	#partial switch node.kind {
	case .Property_Assignment, .Shorthand_Property_Assignment, .Property_Declaration, .Property_Signature:
		generate_name_if_needed(p, node.data.(ast.Variable_Like).name)
	case .Method_Declaration, .Method_Signature, .Get_Accessor, .Set_Accessor:
		generate_name_if_needed(p, node.data.(ast.Function_Like).name)
	}
}

@(private)
generate_member_names_list :: proc(p: ^Printer, l: ^Node_List) {
	if l == nil { return }
	for c in l.nodes { generate_member_names(p, c) }
}

generate_name_if_needed :: proc(p: ^Printer, name: ^Node) {
	if name == nil { return }
	if ast.is_generated_identifier(name) || ast.is_generated_private_identifier(name) {
		generate_name(p, name)
	} else if ast.is_binding_pattern(name) {
		generate_names(p, name)
	}
}

// generate_name: text of a generated identifier.
generate_name :: proc(p: ^Printer, name: ^Node) -> string {
	ag := ast.get_auto_generate(name)
	if ag.kind == .Node {
		return generate_name_cached(p, get_node_for_generated_name(name), name.kind == .Private_Identifier, ag.flags, ag)
	}
	if s, ok := p.auto_generated_id_to_name[ag.id]; ok { return s }
	s := make_name(p, name)
	p.auto_generated_id_to_name[ag.id] = s
	return s
}

// get_node_for_generated_name: TS getNodeForGeneratedName.
get_node_for_generated_name :: proc(name: ^Node) -> ^Node {
	ag := ast.get_auto_generate(name)
	if ag.kind == .Node {
		auto_generate_id := ag.id
		node := name
		original := node.original
		for original != nil {
			node = original
			oag := ast.get_auto_generate(node)
			if (node.kind == .Identifier || node.kind == .Private_Identifier) && (oag == nil || (oag.kind == .Node && oag.id != auto_generate_id)) { break }
			original = node.original
		}
		return node
	}
	return name
}

@(private)
format_prefix :: proc(p: ^Printer, ag: ^ast.Auto_Generate_Info) -> string {
	if ag.prefix_node != nil {
		n := ag.prefix_node
		base: string
		if ast.is_generated_private_identifier(n) {
			base = generate_name(p, n)[1:]
		} else if ast.is_generated_identifier(n) {
			base = generate_name(p, n)
		} else {
			base = ast.identifier_text(n)
			if n.kind == .Private_Identifier { base = base[1:] }
		}
		return strings.concatenate({ag.prefix, base, ag.prefix_node_suffix})
	}
	return ag.prefix
}

@(private)
format_suffix :: proc(p: ^Printer, ag: ^ast.Auto_Generate_Info) -> string {
	return ag.suffix
}

@(private)
generate_name_cached :: proc(p: ^Printer, node: ^Node, private_name: bool, flags: ast.Generated_Identifier_Flags, ag: ^ast.Auto_Generate_Info = nil) -> string {
	cache := private_name ? &p.node_to_generated_private_name : &p.node_to_generated_name
	if s, ok := cache[node]; ok { return s }
	prefix := ag != nil ? format_prefix(p, ag) : ""
	suffix := ag != nil ? format_suffix(p, ag) : ""
	s := generate_name_for_node(p, node, private_name, flags, prefix, suffix)
	cache[node] = s
	return s
}

@(private)
format_generated_name :: proc(private_name: bool, prefix, base, suffix: string) -> string {
	return strings.concatenate({private_name ? "#" : "", prefix, base, suffix})
}

@(private)
get_temp_flags :: proc(p: ^Printer, key: string) -> int {
	switch key {
	case "": return p.temp_flags
	case "#": return p.private_name_temp_flags
	}
	if p.formatted_name_temp_flags != nil {
		if v, ok := p.formatted_name_temp_flags[key]; ok { return v }
	}
	return TEMP_FLAGS_AUTO
}

@(private)
set_temp_flags :: proc(p: ^Printer, key: string, flags: int) {
	switch key {
	case "": p.temp_flags = flags
	case "#": p.private_name_temp_flags = flags
	case:
		if p.formatted_name_temp_flags == nil { p.formatted_name_temp_flags = new(map[string]int) }
		p.formatted_name_temp_flags[strings.clone(key)] = flags
	}
}

// make_temp_variable_name: names _a.._z, _0, _1, ... (TS makeTempVariableName).
make_temp_variable_name :: proc(p: ^Printer, flags: int, reserved_in_nested_scopes, private_name: bool, prefix_in, suffix: string) -> string {
	prefix := prefix_in
	if len(prefix) > 0 && prefix[0] == '#' { prefix = prefix[1:] }
	key := format_generated_name(private_name, prefix, "", suffix)
	temp_flags := get_temp_flags(p, key)
	if flags != 0 && temp_flags & flags == 0 {
		name := flags == TEMP_FLAGS_I ? "_i" : "_n"
		full := format_generated_name(private_name, prefix, name, suffix)
		if is_unique_name(p, full, private_name) {
			temp_flags |= flags
			if private_name {
				reserve_private_name_in_nested_scopes(p, full)
			} else if reserved_in_nested_scopes {
				reserve_name_in_nested_scopes(p, full)
			}
			set_temp_flags(p, key, temp_flags)
			return full
		}
	}
	for {
		count := temp_flags & TEMP_FLAGS_COUNT_MASK
		temp_flags += 1
		if count != 8 && count != 13 {
			name: string
			if count < 26 {
				b := [2]u8{'_', u8('a' + count)}
				name = strings.clone(string(b[:]), context.temp_allocator)
			} else {
				buf: [32]u8
				name = strings.concatenate({"_", strconv.write_int(buf[:], i64(count - 26), 10)}, context.temp_allocator)
			}
			full := format_generated_name(private_name, prefix, name, suffix)
			if is_unique_name(p, full, private_name) {
				if private_name {
					reserve_private_name_in_nested_scopes(p, full)
				} else if reserved_in_nested_scopes {
					reserve_name_in_nested_scopes(p, full)
				}
				set_temp_flags(p, key, temp_flags)
				return full
			}
		}
	}
}

Unique_Check :: enum u8 { Unique, File_Level }

@(private)
run_unique_check :: proc(p: ^Printer, check: Unique_Check, name: string, private_name: bool) -> bool {
	return check == .Unique ? is_unique_name(p, name, private_name) : is_file_level_unique_name_in_current_file(p, name, private_name)
}

// make_unique_name: TS makeUniqueName.
make_unique_name :: proc(p: ^Printer, base_name_in: string, check: Unique_Check, optimistic, scoped, private_name: bool, prefix_in, suffix: string) -> string {
	base_name := base_name_in
	prefix := prefix_in
	if len(base_name) > 0 && base_name[0] == '#' { base_name = base_name[1:] }
	if len(prefix) > 0 && prefix[0] == '#' { prefix = prefix[1:] }
	record :: proc(p: ^Printer, full: string, private_name, scoped: bool) {
		if private_name {
			reserve_private_name_in_nested_scopes(p, full)
		} else if scoped {
			reserve_name_in_nested_scopes(p, full)
		} else {
			p.generated_names[full] = {}
		}
	}
	if optimistic {
		full := format_generated_name(private_name, prefix, base_name, suffix)
		if run_unique_check(p, check, full, private_name) {
			record(p, full, private_name, scoped)
			return full
		}
	}
	if len(base_name) == 0 || base_name[len(base_name) - 1] != '_' {
		base_name = strings.concatenate({base_name, "_"}, context.temp_allocator)
	}
	i := 1
	for {
		buf: [32]u8
		full := format_generated_name(private_name, prefix, strings.concatenate({base_name, strconv.write_int(buf[:], i64(i), 10)}, context.temp_allocator), suffix)
		if run_unique_check(p, check, full, private_name) {
			record(p, full, private_name, scoped)
			return full
		}
		i += 1
	}
}

make_file_level_optimistic_unique_name :: proc(p: ^Printer, name: string) -> string {
	return make_unique_name(p, name, .File_Level, true, false, false, "", "")
}

@(private)
is_unique_local_name :: proc(name: string, container: ^Node) -> bool {
	escaped := ast.escape_leading_underscores(name, context.temp_allocator)
	for node := container; node != nil && is_node_descendant_of(node, container); node = node.next_container {
		if node.locals != nil {
			if local := ast.symbol_table_get(node.locals, escaped); local != nil {
				if local.flags & (ast.SYMBOL_VALUE + {.Export_Value, .Alias}) != {} { return false }
			}
		}
	}
	return true
}

@(private)
is_node_descendant_of :: proc(node, ancestor: ^Node) -> bool {
	n := node
	for n != nil {
		if n == ancestor { return true }
		n = n.parent
	}
	return false
}

// make_identifier_from_module_name: TS makeIdentifierFromModuleName.
make_identifier_from_module_name :: proc(module_name: string) -> string {
	base := strings.trim_right(module_name, "/")
	if i := strings.last_index_byte(base, '/'); i >= 0 { base = base[i + 1:] }
	b := strings.builder_make(context.temp_allocator)
	if len(base) > 0 && base[0] >= '0' && base[0] <= '9' { strings.write_byte(&b, '_') }
	for i in 0 ..< len(base) {
		c := base[i]
		if c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '_' {
			strings.write_byte(&b, c)
		} else if c >= 0x80 {
			// non-ASCII bytes of one character become a single underscore
			if c & 0xC0 != 0x80 { strings.write_byte(&b, '_') }
		} else {
			strings.write_byte(&b, '_')
		}
	}
	return strings.to_string(b)
}

@(private)
generate_name_for_node :: proc(p: ^Printer, node: ^Node, private_name: bool, flags: ast.Generated_Identifier_Flags, prefix, suffix: string) -> string {
	#partial switch node.kind {
	case .Identifier, .Private_Identifier:
		return make_unique_name(p, get_text_of_node(p, node), .Unique, .Optimistic in flags, .Reserved_In_Nested_Scopes in flags, private_name, prefix, suffix)
	case .Module_Declaration, .Enum_Declaration:
		name := get_text_of_node(p, node.data.(ast.Declaration).name)
		if is_unique_local_name(name, node) { return name }
		return make_unique_name(p, name, .Unique, false, false, false, "", "")
	case .Import_Declaration, .Export_Declaration:
		expr := node.data.(ast.Module_Import_Export).module_specifier
		base := expr != nil && expr.kind == .String_Literal ? make_identifier_from_module_name(expr.data.(ast.Literal).text) : "module"
		return make_unique_name(p, base, .Unique, false, false, false, "", "")
	case .Function_Declaration, .Class_Declaration:
		name := node.kind == .Function_Declaration ? node.data.(ast.Function_Like).name : node.data.(ast.Class_Like).name
		if name != nil && !ast.is_generated_identifier(name) {
			return generate_name_for_node(p, name, false, flags, prefix, suffix)
		}
		return make_unique_name(p, "default", .Unique, false, false, false, "", "")
	case .Export_Assignment:
		return make_unique_name(p, "default", .Unique, false, false, false, "", "")
	case .Class_Expression:
		return make_unique_name(p, "class", .Unique, false, false, false, "", "")
	case .Method_Declaration, .Get_Accessor, .Set_Accessor:
		name := node.data.(ast.Function_Like).name
		if name != nil && name.kind == .Identifier {
			return generate_name_cached(p, name, private_name, {})
		}
		return make_temp_variable_name(p, TEMP_FLAGS_AUTO, false, private_name, prefix, suffix)
	case .Computed_Property_Name:
		return make_temp_variable_name(p, TEMP_FLAGS_AUTO, true, private_name, prefix, suffix)
	}
	return make_temp_variable_name(p, TEMP_FLAGS_AUTO, false, private_name, prefix, suffix)
}

@(private)
make_name :: proc(p: ^Printer, name: ^Node) -> string {
	ag := ast.get_auto_generate(name)
	prefix := format_prefix(p, ag)
	suffix := format_suffix(p, ag)
	#partial switch ag.kind {
	case .Auto:
		return make_temp_variable_name(p, TEMP_FLAGS_AUTO, .Reserved_In_Nested_Scopes in ag.flags, name.kind == .Private_Identifier, prefix, suffix)
	case .Loop:
		return make_temp_variable_name(p, TEMP_FLAGS_I, .Reserved_In_Nested_Scopes in ag.flags, false, prefix, suffix)
	case .Unique:
		return make_unique_name(p, ast.identifier_text(name), .File_Level in ag.flags ? .File_Level : .Unique, .Optimistic in ag.flags, .Reserved_In_Nested_Scopes in ag.flags, name.kind == .Private_Identifier, prefix, suffix)
	}
	return ""
}
