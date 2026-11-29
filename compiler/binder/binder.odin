// Package binder is a port of TypeScript's binder.ts: it creates symbols
// for declarations, builds symbol tables (locals, members, exports), merges
// declarations, reports binder diagnostics and builds the control flow graph
// used by narrowing in the checker.
package binder

import "core:mem"
import "core:mem/virtual"
import "core:strings"
import "core:sync"

import "../ast"
import "../core"
import "../utils"
import diag "../diagnostics"

Node :: ast.Node
Symbol :: ast.Symbol
Symbol_Table :: ast.Symbol_Table
Symbol_Flags :: ast.Symbol_Flags
Flow_Node :: ast.Flow_Node

Module_Instance_State :: enum u8 {
	Non_Instantiated = 0,
	Instantiated     = 1,
	Const_Enum_Only  = 2,
}

Container_Flag :: enum u8 {
	Is_Container,
	Is_Block_Scoped_Container,
	Is_Control_Flow_Container,
	Is_Function_Like,
	Is_Function_Expression,
	Has_Locals,
	Is_Interface,
	Is_Object_Literal_Or_Class_Expression_Method_Or_Accessor,
}
Container_Flags :: bit_set[Container_Flag; u8]

Active_Label :: struct {
	next:            ^Active_Label,
	name:            string,
	break_target:    ^Flow_Node,
	continue_target: ^Flow_Node,
	referenced:      bool,
}

Binder :: struct {
	file:                  ^ast.Source_File,
	options:               ^core.Compiler_Options,
	language_version:      core.Script_Target,
	allocator:             mem.Allocator,
	parent:                ^Node,
	container:             ^Node,
	this_parent_container: ^Node,
	block_scope_container: ^Node,
	last_container:        ^Node,
	seen_this_keyword:     bool,

	// control flow analysis
	current_flow:             ^Flow_Node,
	current_break_target:     ^Flow_Node,
	current_continue_target:  ^Flow_Node,
	current_return_target:    ^Flow_Node,
	current_true_target:      ^Flow_Node,
	current_false_target:     ^Flow_Node,
	current_exception_target: ^Flow_Node,
	pre_switch_case_flow:     ^Flow_Node,
	active_label_list:        ^Active_Label,
	has_explicit_return:      bool,
	in_return_position:       bool,
	has_flow_effects:         bool,

	emit_flags:            ast.Node_Flags,
	in_strict_mode:        bool,
	in_assignment_pattern: bool,
	symbol_count:          int,

	unreachable_flow:          ^Flow_Node,
	reported_unreachable_flow: ^Flow_Node,

	// JSDoc type aliases and @import tags, bound after the file
	delayed_type_aliases: [dynamic]^Node,
	jsdoc_imports:        [dynamic]^Node,
}

// Ids are shared by every file in a program, as in TypeScript.
@(private) next_symbol_id: u32 = 1
@(private) next_node_id: u32 = 1

get_symbol_id :: proc(s: ^Symbol) -> u32 {
	if s.id == 0 { s.id = sync.atomic_add(&next_symbol_id, 1) }
	return s.id
}

get_node_id :: proc(n: ^Node) -> u32 {
	if n.id == 0 { n.id = sync.atomic_add(&next_node_id, 1) }
	return n.id
}

// bind_source_file binds `file` once. Symbols, tables and flow nodes are
// allocated in the file's arena.
bind_source_file :: proc(file: ^ast.Source_File, options: ^core.Compiler_Options) {
	if file.bound { return }
	file.bound = true
	b: Binder
	b.file = file
	b.options = options
	b.allocator = virtual.arena_allocator(&file.arena)
	b.language_version = core.get_emit_script_target(options)
	b.in_strict_mode = bind_in_strict_mode(file, options)
	file.classifiable_names = make(map[string]struct{}, b.allocator)
	file.bind_diagnostics = make([dynamic]diag.Diagnostic, b.allocator)
	file.bind_suggestion_diagnostics = make([dynamic]diag.Diagnostic, b.allocator)
	b.unreachable_flow = create_flow_node(&b, {.Unreachable}, nil, nil)
	b.reported_unreachable_flow = create_flow_node(&b, {.Unreachable}, nil, nil)

	b.delayed_type_aliases = make([dynamic]^Node, b.allocator)
	b.jsdoc_imports = make([dynamic]^Node, b.allocator)
	bind(&b, file.root)
	file.symbol_count = b.symbol_count
	delayed_bind_jsdoc_typedef_tag(&b)
	bind_jsdoc_imports(&b)
}

@(private)
bind_in_strict_mode :: proc(file: ^ast.Source_File, opts: ^core.Compiler_Options) -> bool {
	if core.get_strict_option_value(opts, opts.always_strict) && !file.is_declaration_file {
		return true
	}
	return file.external_module_indicator != nil
}

// ---------------------------------------------------------------------------
// Diagnostics

@(private)
diagnostic_for_node :: proc(b: ^Binder, node: ^Node, message: diag.Message, args: ..string) {
	append(&b.file.bind_diagnostics, utils.create_diagnostic_for_node(b.file, node, message, ..args))
}

@(private)
error_on_first_token :: proc(b: ^Binder, node: ^Node, message: diag.Message, args: ..string) {
	span := utils.get_span_of_token_at_position(b.file, node.pos)
	append(&b.file.bind_diagnostics, utils.create_file_diagnostic(span.start, span.length, message, ..args))
}

@(private)
error_or_suggestion_on_range :: proc(b: ^Binder, is_error: bool, start_node, end_node: ^Node, message: diag.Message) {
	pos := utils.get_token_pos_of_node(b.file, start_node)
	d := utils.create_file_diagnostic(pos, end_node.end - pos, message)
	if is_error {
		append(&b.file.bind_diagnostics, d)
	} else {
		d.message.category = .Suggestion
		append(&b.file.bind_suggestion_diagnostics, d)
	}
}

// ---------------------------------------------------------------------------
// Symbols

@(private)
create_symbol :: proc(b: ^Binder, flags: Symbol_Flags, name: string) -> ^Symbol {
	b.symbol_count += 1
	s := new(Symbol, b.allocator)
	s.flags = flags
	s.escaped_name = name
	s.declarations = make([dynamic]^Node, b.allocator)
	return s
}

@(private)
table :: proc(b: ^Binder) -> ^Symbol_Table {
	return ast.symbol_table_make(b.allocator)
}

@(private)
add_declaration_to_symbol :: proc(b: ^Binder, symbol: ^Symbol, node: ^Node, symbol_flags: Symbol_Flags) {
	symbol.flags += symbol_flags
	node.symbol = symbol
	found := false
	for d in symbol.declarations { if d == node { found = true; break } }
	if !found { append(&symbol.declarations, node) }

	if symbol_flags & (Symbol_Flags{.Class, .Value_Module, .Namespace_Module} + ast.SYMBOL_ENUM + ast.SYMBOL_VARIABLE) != {} && symbol.exports == nil {
		symbol.exports = table(b)
	}
	if symbol_flags & {.Class, .Interface, .Type_Literal, .Object_Literal} != {} && symbol.members == nil {
		symbol.members = table(b)
	}
	// On merge of const enum module with class or function, reset const enum only flag
	if v, ok := symbol.const_enum_only_module.?; ok && v && symbol.flags & {.Function, .Class, .Regular_Enum} != {} {
		symbol.const_enum_only_module = false
	}
	if symbol_flags & ast.SYMBOL_VALUE != {} {
		ast.set_value_declaration(symbol, node)
	}
}

@(private)
escaped_text :: proc(b: ^Binder, n: ^Node) -> string {
	return ast.escape_leading_underscores(ast.identifier_text(n), b.allocator)
}

// get_declaration_name returns the escaped symbol name for a declaration.
@(private)
get_declaration_name :: proc(b: ^Binder, node: ^Node) -> (string, bool) {
	if node.kind == .Export_Assignment {
		return node.data.(ast.Statement_Like).is_export_equals ? ast.NAME_EXPORT_EQUALS : ast.NAME_DEFAULT, true
	}
	name := ast.get_name_of_declaration(node)
	if name != nil {
		if ast.is_ambient_module(node) {
			if ast.is_global_scope_augmentation(node) { return ast.NAME_GLOBAL, true }
			return strings.concatenate({"\"", ast.identifier_text(name), "\""}, b.allocator), true
		}
		if name.kind == .Computed_Property_Name {
			e := name.data.(ast.Single).child
			if ast.is_string_or_numeric_literal_like(e) { return escaped_text(b, e), true }
			if ast.is_signed_numeric_literal(e) {
				d := e.data.(ast.Single)
				return strings.concatenate({ast.token_text(d.op), ast.identifier_text(d.child)}, b.allocator), true
			}
			return "", false
		}
		if name.kind == .Private_Identifier {
			containing_class := ast.get_containing_class(node)
			if containing_class == nil || containing_class.symbol == nil { return "", false }
			return symbol_name_for_private_identifier(b, containing_class.symbol, ast.identifier_text(name)), true
		}
		if name.kind == .Jsx_Namespaced_Name {
			d := name.data.(ast.Pair)
			return strings.concatenate({escaped_text(b, d.first), ":", ast.identifier_text(d.second)}, b.allocator), true
		}
		if ast.is_property_name_literal(name) { return escaped_text(b, name), true }
		return "", false
	}
	#partial switch node.kind {
	case .Constructor:
		return ast.NAME_CONSTRUCTOR, true
	case .Function_Type, .Call_Signature, .JSDoc_Signature:
		return ast.NAME_CALL, true
	case .Constructor_Type, .Construct_Signature:
		return ast.NAME_NEW, true
	case .Index_Signature:
		return ast.NAME_INDEX, true
	case .Export_Declaration:
		return ast.NAME_EXPORT_STAR, true
	case .Source_File:
		return ast.NAME_EXPORT_EQUALS, true
	case .Binary_Expression:
		if ast.get_assignment_declaration_kind(node) == .Module_Exports { return ast.NAME_EXPORT_EQUALS, true }
	case .JSDoc_Function_Type:
		params := ast.parameters_of(node)
		if ast.list_len(params) > 0 {
			p0 := params.nodes[0].data.(ast.Variable_Like).name
			if p0 != nil && p0.kind == .Identifier && ast.identifier_text(p0) == "new" { return ast.NAME_NEW, true }
		}
		return ast.NAME_CALL, true
	case .Parameter:
		fn := node.parent
		for p, i in ast.parameters_of(fn).nodes {
			if p == node { return strings.concatenate({"arg", int_to_string(i, b.allocator)}, b.allocator), true }
		}
	}
	return "", false
}

symbol_name_for_private_identifier :: proc(b: ^Binder, class_symbol: ^Symbol, description: string) -> string {
	return strings.concatenate({"__#", int_to_string(int(get_symbol_id(class_symbol)), b.allocator), "@", description}, b.allocator)
}

@(private)
int_to_string :: proc(i: int, allocator: mem.Allocator) -> string {
	buf: [32]u8
	n := i
	neg := n < 0
	if neg { n = -n }
	j := len(buf)
	for {
		j -= 1
		buf[j] = u8('0' + n % 10)
		n /= 10
		if n == 0 { break }
	}
	if neg { j -= 1; buf[j] = '-' }
	return strings.clone(string(buf[j:]), allocator)
}

@(private)
get_display_name :: proc(b: ^Binder, node: ^Node) -> string {
	if name := ast.node_name(node); name != nil {
		return utils.declaration_name_to_string(b.file, name)
	}
	n, _ := get_declaration_name(b, node)
	return ast.unescape_leading_underscores(n)
}

@(private)
module_export_name_is_default :: proc(n: ^Node) -> bool {
	return n != nil && ast.identifier_text(n) == ast.NAME_DEFAULT
}

// declare_symbol declares a symbol for `node` in `symbol_table`, merging
// with an existing symbol of the same name or reporting a conflict.
@(private)
declare_symbol :: proc(b: ^Binder, symbol_table: ^Symbol_Table, parent: ^Symbol, node: ^Node, includes, excludes: Symbol_Flags, is_replaceable_by_method := false, is_computed_name := false) -> ^Symbol {
	is_default_export := ast.has_syntactic_modifier(node, .Default) ||
		node.kind == .Export_Specifier && module_export_name_is_default(node.data.(ast.Pair).second)

	name: string
	has_name := true
	if is_computed_name {
		name = ast.NAME_COMPUTED
	} else if is_default_export && parent != nil {
		name = ast.NAME_DEFAULT
	} else {
		name, has_name = get_declaration_name(b, node)
	}

	symbol: ^Symbol
	if !has_name {
		symbol = create_symbol(b, {}, ast.NAME_MISSING)
	} else {
		symbol = ast.symbol_table_get(symbol_table, name)
		if includes & ast.SYMBOL_CLASSIFIABLE != {} {
			b.file.classifiable_names[name] = {}
		}
		if symbol == nil {
			symbol = create_symbol(b, {}, name)
			ast.symbol_table_set(symbol_table, name, symbol)
			if is_replaceable_by_method { symbol.is_replaceable_by_method = true }
		} else if is_replaceable_by_method && !symbol.is_replaceable_by_method {
			// A symbol already exists, so don't add this as a declaration.
			return symbol
		} else if symbol.flags & excludes != {} {
			if symbol.is_replaceable_by_method {
				// JavaScript constructor-declared symbols can be discarded in
				// favor of prototype symbols like methods.
				symbol = create_symbol(b, {}, name)
				ast.symbol_table_set(symbol_table, name, symbol)
			} else if !(includes & ast.SYMBOL_VARIABLE != {} && .Assignment in symbol.flags) {
				report_duplicate(b, symbol, node, includes, is_default_export)
				symbol = create_symbol(b, {}, name)
			}
		}
	}

	add_declaration_to_symbol(b, symbol, node, includes)
	if symbol.parent == nil { symbol.parent = parent }
	return symbol
}

@(private)
report_duplicate :: proc(b: ^Binder, symbol: ^Symbol, node: ^Node, includes: Symbol_Flags, is_default_export: bool) {
	message := .Block_Scoped_Variable in symbol.flags ? diag.Cannot_redeclare_block_scoped_variable_0 : diag.Duplicate_identifier_0
	message_needs_name := true
	if symbol.flags & ast.SYMBOL_ENUM != {} || includes & ast.SYMBOL_ENUM != {} {
		message = diag.Enum_declarations_can_only_merge_with_namespace_or_other_enum_declarations
		message_needs_name = false
	}
	if len(symbol.declarations) > 0 {
		if is_default_export {
			message = diag.A_module_cannot_have_multiple_default_exports
			message_needs_name = false
		} else if node.kind == .Export_Assignment && !node.data.(ast.Statement_Like).is_export_equals {
			message = diag.A_module_cannot_have_multiple_default_exports
			message_needs_name = false
		}
	}
	for declaration in symbol.declarations {
		decl := ast.get_name_of_declaration(declaration)
		if decl == nil { decl = declaration }
		if message_needs_name {
			diagnostic_for_node(b, decl, message, get_display_name(b, declaration))
		} else {
			diagnostic_for_node(b, decl, message)
		}
	}
	declaration_name := ast.get_name_of_declaration(node)
	if declaration_name == nil { declaration_name = node }
	if message_needs_name {
		diagnostic_for_node(b, declaration_name, message, get_display_name(b, node))
	} else {
		diagnostic_for_node(b, declaration_name, message)
	}
}

@(private)
declare_module_member :: proc(b: ^Binder, node: ^Node, symbol_flags, symbol_excludes: Symbol_Flags) -> ^Symbol {
	has_export_modifier := .Export in ast.get_combined_modifier_flags(node) || jsdoc_treat_as_exported(node)
	container := b.container
	if .Alias in symbol_flags {
		if node.kind == .Export_Specifier || (node.kind == .Import_Equals_Declaration && has_export_modifier) {
			return declare_symbol(b, container.symbol.exports, container.symbol, node, symbol_flags, symbol_excludes)
		}
		return declare_symbol(b, container.locals, nil, node, symbol_flags, symbol_excludes)
	}
	// Exported module members are given 2 symbols: a local symbol with the
	// Export_Value flag, and an associated export symbol with all the flags.
	if !ast.is_ambient_module(node) && (has_export_modifier || .Export_Context in container.flags) {
		_, named := get_declaration_name(b, node)
		if container.locals == nil || (ast.has_syntactic_modifier(node, .Default) && !named) {
			// No local symbol for an unnamed default!
			return declare_symbol(b, container.symbol.exports, container.symbol, node, symbol_flags, symbol_excludes)
		}
		export_kind := symbol_flags & ast.SYMBOL_VALUE != {} ? Symbol_Flags{.Export_Value} : Symbol_Flags{}
		local := declare_symbol(b, container.locals, nil, node, export_kind, symbol_excludes)
		local.export_symbol = declare_symbol(b, container.symbol.exports, container.symbol, node, symbol_flags, symbol_excludes)
		node.local_symbol = local
		return local
	}
	return declare_symbol(b, container.locals, nil, node, symbol_flags, symbol_excludes)
}

@(private)
jsdoc_treat_as_exported :: proc(node_in: ^Node) -> bool {
	node := node_in
	if node.parent != nil && node.kind == .Module_Declaration { node = node.parent }
	if !ast.is_jsdoc_type_alias(node) { return false }
	// treat the typedef as exported if it has an explicit name, or
	if node.kind != .JSDoc_Enum_Tag && node.data.(ast.JSDoc_Tag).full_name != nil { return true }
	// the thing a nameless typedef pulls its name from is implicitly a direct export
	decl_name := ast.get_name_of_declaration(node)
	if decl_name == nil || decl_name.parent == nil { return false }
	if ast.is_property_access_entity_name_expression(decl_name.parent) && is_top_level_namespace_assignment(decl_name.parent) { return true }
	if ast.is_declaration(decl_name.parent) && .Export in ast.get_combined_modifier_flags(decl_name.parent) { return true }
	return false
}

@(private)
declare_symbol_and_add_to_symbol_table :: proc(b: ^Binder, node: ^Node, symbol_flags, symbol_excludes: Symbol_Flags) -> ^Symbol {
	c := b.container
	#partial switch c.kind {
	case .Module_Declaration:
		return declare_module_member(b, node, symbol_flags, symbol_excludes)
	case .Source_File:
		if ast.is_external_module(b.file) { return declare_module_member(b, node, symbol_flags, symbol_excludes) }
		return declare_symbol(b, b.file.root.locals, nil, node, symbol_flags, symbol_excludes)
	case .Class_Expression, .Class_Declaration:
		if ast.is_static(node) {
			return declare_symbol(b, c.symbol.exports, c.symbol, node, symbol_flags, symbol_excludes)
		}
		return declare_symbol(b, c.symbol.members, c.symbol, node, symbol_flags, symbol_excludes)
	case .Enum_Declaration:
		return declare_symbol(b, c.symbol.exports, c.symbol, node, symbol_flags, symbol_excludes)
	case .Type_Literal, .JSDoc_Type_Literal, .Object_Literal_Expression, .Interface_Declaration, .Jsx_Attributes:
		return declare_symbol(b, c.symbol.members, c.symbol, node, symbol_flags, symbol_excludes)
	case .Function_Type, .Constructor_Type, .Call_Signature, .Construct_Signature, .Index_Signature,
	     .Method_Declaration, .Method_Signature, .Constructor, .Get_Accessor, .Set_Accessor,
	     .Function_Declaration, .Function_Expression, .Arrow_Function, .JSDoc_Function_Type, .JSDoc_Signature,
	     .Class_Static_Block_Declaration, .Type_Alias_Declaration, .Mapped_Type:
		return declare_symbol(b, c.locals, nil, node, symbol_flags, symbol_excludes)
	}
	return nil
}

@(private)
bind_anonymous_declaration :: proc(b: ^Binder, node: ^Node, symbol_flags: Symbol_Flags, name: string) -> ^Symbol {
	symbol := create_symbol(b, symbol_flags, name)
	if symbol_flags & (Symbol_Flags{.Enum_Member} + ast.SYMBOL_CLASS_MEMBER) != {} {
		symbol.parent = b.container.symbol
	}
	add_declaration_to_symbol(b, symbol, node, symbol_flags)
	return symbol
}

@(private)
bind_block_scoped_declaration :: proc(b: ^Binder, node: ^Node, symbol_flags, symbol_excludes: Symbol_Flags) {
	bsc := b.block_scope_container
	#partial switch bsc.kind {
	case .Module_Declaration:
		declare_module_member(b, node, symbol_flags, symbol_excludes)
		return
	case .Source_File:
		if b.container != nil && b.container.kind == .Source_File && ast.is_external_or_common_js_module(b.file) {
			declare_module_member(b, node, symbol_flags, symbol_excludes)
			return
		}
	}
	if bsc.locals == nil {
		bsc.locals = table(b)
		add_to_container_chain(b, bsc)
	}
	declare_symbol(b, bsc.locals, nil, node, symbol_flags, symbol_excludes)
}

@(private)
add_to_container_chain :: proc(b: ^Binder, next: ^Node) {
	if b.last_container != nil { b.last_container.next_container = next }
	b.last_container = next
}

lookup_symbol_for_name :: proc(file: ^ast.Source_File, container: ^Node, name: string) -> ^Symbol {
	if local := ast.symbol_table_get(container.locals, name); local != nil {
		return local.export_symbol != nil ? local.export_symbol : local
	}
	if container.kind == .Source_File && file.js_global_augmentations != nil {
		if s := ast.symbol_table_get(file.js_global_augmentations, name); s != nil { return s }
	}
	if container.symbol != nil { return ast.symbol_table_get(container.symbol.exports, name) }
	return nil
}

// ---------------------------------------------------------------------------
// Module instance state

get_module_instance_state :: proc(node: ^Node, visited: ^map[^Node]Maybe(Module_Instance_State) = nil) -> Module_Instance_State {
	body := node.data.(ast.Declaration).body
	if body == nil { return .Instantiated }
	if visited != nil { return get_module_instance_state_cached(body, visited) }
	v := make(map[^Node]Maybe(Module_Instance_State), context.temp_allocator)
	return get_module_instance_state_cached(body, &v)
}

@(private)
get_module_instance_state_cached :: proc(node: ^Node, visited: ^map[^Node]Maybe(Module_Instance_State)) -> Module_Instance_State {
	if v, ok := visited[node]; ok {
		return v.? or_else .Non_Instantiated
	}
	visited[node] = nil
	result := get_module_instance_state_worker(node, visited)
	visited[node] = result
	return result
}

@(private)
get_module_instance_state_worker :: proc(node: ^Node, visited: ^map[^Node]Maybe(Module_Instance_State)) -> Module_Instance_State {
	#partial switch node.kind {
	case .Interface_Declaration, .Type_Alias_Declaration:
		return .Non_Instantiated
	case .Enum_Declaration:
		if ast.is_enum_const(node) { return .Const_Enum_Only }
	case .Import_Declaration, .Import_Equals_Declaration:
		if !ast.has_syntactic_modifier(node, .Export) { return .Non_Instantiated }
	case .Export_Declaration:
		d := node.data.(ast.Module_Import_Export)
		if d.module_specifier == nil && d.clause != nil && d.clause.kind == .Named_Exports {
			state := Module_Instance_State.Non_Instantiated
			for specifier in ast.list_of(d.clause).nodes {
				s := get_module_instance_state_for_alias_target(specifier, visited)
				if s > state { state = s }
				if state == .Instantiated { return state }
			}
			return state
		}
	case .Module_Block:
		state := Module_Instance_State.Non_Instantiated
		for child in ast.list_of(node).nodes {
			switch get_module_instance_state_cached(child, visited) {
			case .Non_Instantiated:
			case .Const_Enum_Only: state = .Const_Enum_Only
			case .Instantiated:    return .Instantiated
			}
		}
		return state
	case .Module_Declaration:
		return get_module_instance_state(node, visited)
	case .Identifier:
		// only a typedef can live in a JSDoc namespace (IdentifierIsInJSDocNamespace,
		// which shares its bit with HasAsyncFunctions)
		if .Has_Async_Functions in node.flags { return .Non_Instantiated }
	}
	return .Instantiated
}

@(private)
get_module_instance_state_for_alias_target :: proc(specifier: ^Node, visited: ^map[^Node]Maybe(Module_Instance_State)) -> Module_Instance_State {
	d := specifier.data.(ast.Pair)
	name := d.first != nil ? d.first : d.second
	if name.kind != .Identifier { return .Instantiated }
	text := ast.identifier_text(name)
	for p := specifier.parent; p != nil; p = p.parent {
		if p.kind == .Block || p.kind == .Module_Block || p.kind == .Source_File {
			found: Maybe(Module_Instance_State)
			for statement in ast.statements_of(p).nodes {
				if node_has_name(statement, text) {
					state := get_module_instance_state_cached(statement, visited)
					if f, ok := found.?; !ok || state > f { found = state }
					if found.? == .Instantiated { return .Instantiated }
					if statement.kind == .Import_Equals_Declaration {
						// re-exports of import aliases are treated as instantiated
						found = .Instantiated
					}
				}
			}
			if f, ok := found.?; ok { return f }
		}
	}
	return .Instantiated
}

// node_has_name mirrors TypeScript's nodeHasName.
node_has_name :: proc(statement: ^Node, name: string) -> bool {
	n := ast.node_name(statement)
	if n != nil && n.kind == .Identifier && ast.identifier_text(n) == name { return true }
	if statement.kind == .Variable_Statement {
		list := statement.data.(ast.Statement_Like).child
		for decl in ast.list_of(list).nodes {
			if node_has_name(decl, name) { return true }
		}
	}
	return false
}

// ---------------------------------------------------------------------------
// Containers

get_container_flags :: proc(node: ^Node) -> Container_Flags {
	#partial switch node.kind {
	case .Class_Expression, .Class_Declaration, .Enum_Declaration, .Object_Literal_Expression,
	     .Type_Literal, .JSDoc_Type_Literal, .Jsx_Attributes:
		return {.Is_Container}
	case .JSDoc_Import_Tag:
		// a container, so that import bindings are scoped correctly
		return {.Is_Container, .Is_Control_Flow_Container, .Has_Locals}
	case .Interface_Declaration:
		return {.Is_Container, .Is_Interface}
	case .Module_Declaration, .Type_Alias_Declaration, .Mapped_Type, .Index_Signature:
		return {.Is_Container, .Has_Locals}
	case .Source_File:
		return {.Is_Container, .Is_Control_Flow_Container, .Has_Locals}
	case .Get_Accessor, .Set_Accessor, .Method_Declaration:
		if ast.is_object_literal_or_class_expression_method_or_accessor(node) {
			return {.Is_Container, .Is_Control_Flow_Container, .Has_Locals, .Is_Function_Like,
				.Is_Object_Literal_Or_Class_Expression_Method_Or_Accessor}
		}
		return {.Is_Container, .Is_Control_Flow_Container, .Has_Locals, .Is_Function_Like}
	case .Constructor, .Function_Declaration, .Method_Signature, .Call_Signature, .JSDoc_Function_Type, .JSDoc_Signature,
	     .Function_Type, .Construct_Signature, .Constructor_Type, .Class_Static_Block_Declaration:
		return {.Is_Container, .Is_Control_Flow_Container, .Has_Locals, .Is_Function_Like}
	case .Function_Expression, .Arrow_Function:
		return {.Is_Container, .Is_Control_Flow_Container, .Has_Locals, .Is_Function_Like, .Is_Function_Expression}
	case .Module_Block:
		return {.Is_Control_Flow_Container}
	case .Property_Declaration:
		return node.data.(ast.Variable_Like).initializer != nil ? {.Is_Control_Flow_Container} : {}
	case .Catch_Clause, .For_Statement, .For_In_Statement, .For_Of_Statement, .Case_Block:
		return {.Is_Block_Scoped_Container, .Has_Locals}
	case .Block:
		if ast.is_function_like(node.parent) || node.parent.kind == .Class_Static_Block_Declaration { return {} }
		return {.Is_Block_Scoped_Container, .Has_Locals}
	}
	return {}
}

@(private)
bind_container :: proc(b: ^Binder, node: ^Node, container_flags: Container_Flags) {
	save_container := b.container
	save_this_parent_container := b.this_parent_container
	saved_block_scope_container := b.block_scope_container
	saved_in_return_position := b.in_return_position

	if node.kind == .Arrow_Function {
		if body := node.data.(ast.Function_Like).body; body != nil && body.kind != .Block {
			b.in_return_position = true
		}
	}

	if .Is_Container in container_flags {
		if node.kind != .Arrow_Function { b.this_parent_container = b.container }
		b.container = node
		b.block_scope_container = node
		if .Has_Locals in container_flags {
			node.locals = table(b)
			add_to_container_chain(b, node)
		}
	} else if .Is_Block_Scoped_Container in container_flags {
		b.block_scope_container = node
		if .Has_Locals in container_flags { node.locals = nil }
	}

	if .Is_Control_Flow_Container in container_flags {
		save_current_flow := b.current_flow
		save_break_target := b.current_break_target
		save_continue_target := b.current_continue_target
		save_return_target := b.current_return_target
		save_exception_target := b.current_exception_target
		save_active_label_list := b.active_label_list
		save_has_explicit_return := b.has_explicit_return
		is_immediately_invoked := false
		if .Is_Function_Expression in container_flags && !ast.has_syntactic_modifier(node, .Async) &&
		   node.data.(ast.Function_Like).asterisk_token == nil &&
		   ast.get_immediately_invoked_function_expression(node) != nil {
			is_immediately_invoked = true
		}
		if node.kind == .Class_Static_Block_Declaration { is_immediately_invoked = true }
		// A non-async, non-generator IIFE is considered part of the containing control flow.
		if !is_immediately_invoked {
			b.current_flow = create_flow_node(b, {.Start}, nil, nil)
			if container_flags & {.Is_Function_Expression, .Is_Object_Literal_Or_Class_Expression_Method_Or_Accessor} != {} {
				b.current_flow.node = node
			}
		}
		// We create a return control flow graph for IIFEs and constructors.
		is_js_function := ast.is_in_js_file(node) && (node.kind == .Function_Declaration || node.kind == .Function_Expression)
		b.current_return_target = is_immediately_invoked || node.kind == .Constructor || is_js_function ? create_branch_label(b) : nil
		b.current_exception_target = nil
		b.current_break_target = nil
		b.current_continue_target = nil
		b.active_label_list = nil
		b.has_explicit_return = false
		bind_children(b, node)
		// Reset all reachability check related flags on node (for incremental scenarios)
		node.flags -= {.Has_Implicit_Return, .Has_Explicit_Return, .Has_Async_Functions}
		if !(.Unreachable in b.current_flow.flags) && .Is_Function_Like in container_flags {
			if d, ok := &node.data.(ast.Function_Like); ok && !ast.node_is_missing(d.body) {
				node.flags += {.Has_Implicit_Return}
				if b.has_explicit_return { node.flags += {.Has_Explicit_Return} }
				d.end_flow_node = b.current_flow
			}
		}
		if node.kind == .Source_File {
			node.flags += b.emit_flags
			(&node.data.(ast.Source_File_Data)).end_flow_node = b.current_flow
		}
		if b.current_return_target != nil {
			add_antecedent(b, b.current_return_target, b.current_flow)
			b.current_flow = finish_flow_label(b, b.current_return_target)
			if node.kind == .Constructor || node.kind == .Class_Static_Block_Declaration || is_js_function {
				(&node.data.(ast.Function_Like)).return_flow_node = b.current_flow
			}
		}
		if !is_immediately_invoked { b.current_flow = save_current_flow }
		b.current_break_target = save_break_target
		b.current_continue_target = save_continue_target
		b.current_return_target = save_return_target
		b.current_exception_target = save_exception_target
		b.active_label_list = save_active_label_list
		b.has_explicit_return = save_has_explicit_return
	} else if .Is_Interface in container_flags {
		b.seen_this_keyword = false
		bind_children(b, node)
		if b.seen_this_keyword { node.flags += {.Contains_This} } else { node.flags -= {.Contains_This} }
	} else {
		bind_children(b, node)
	}

	b.in_return_position = saved_in_return_position
	b.container = save_container
	b.this_parent_container = save_this_parent_container
	b.block_scope_container = saved_block_scope_container
}

// ---------------------------------------------------------------------------
// Walking

@(private)
bind_each :: proc(b: ^Binder, list: ^ast.Node_List) {
	if list == nil { return }
	for n in list.nodes { bind(b, n) }
}

@(private)
bind_each_functions_first :: proc(b: ^Binder, list: ^ast.Node_List) {
	if list == nil { return }
	for n in list.nodes { if n.kind == .Function_Declaration { bind(b, n) } }
	for n in list.nodes { if n.kind != .Function_Declaration { bind(b, n) } }
}

@(private)
bind_each_child :: proc(b: ^Binder, node: ^Node) {
	visit :: proc(n: ^Node, user: rawptr) -> bool {
		bind((^Binder)(user), n)
		return false
	}
	ast.for_each_child(node, visit, b)
}

bind :: proc(b: ^Binder, node: ^Node) {
	if node == nil { return }
	node.parent = b.parent
	save_in_strict_mode := b.in_strict_mode
	bind_worker(b, node)
	if node.kind > ast.LAST_KEYWORD {
		save_parent := b.parent
		b.parent = node
		container_flags := get_container_flags(node)
		if container_flags == {} {
			bind_children(b, node)
		} else {
			bind_container(b, node, container_flags)
		}
		b.parent = save_parent
	} else if len(node.jsdoc) > 0 {
		save_parent := b.parent
		if node.kind == .End_Of_File { b.parent = node }
		bind_jsdoc(b, node)
		b.parent = save_parent
	}
	b.in_strict_mode = save_in_strict_mode
}

@(private)
update_strict_mode_statement_list :: proc(b: ^Binder, statements: ^ast.Node_List) {
	if b.in_strict_mode || statements == nil { return }
	for statement in statements.nodes {
		if !ast.is_prologue_directive(statement) { return }
		if is_use_strict_prologue_directive(b, statement) {
			b.in_strict_mode = true
			return
		}
	}
}

@(private)
is_use_strict_prologue_directive :: proc(b: ^Binder, node: ^Node) -> bool {
	text := utils.get_text_of_node(b.file, node.data.(ast.Single).child)
	return text == "\"use strict\"" || text == "'use strict'"
}
