package transformers

// Declaration (.d.ts) emit: TS transformers/declarations.ts transformDeclarations.
// Inferred types come from the checker as text (see checker/declaration_emit.odin)
// and are parsed back into synthesized type nodes.

import "core:strings"
import "../ast"
import "../checker"
import "../core"
import ef "../emitter"
import "../parser"
import "../scanner"

Decl_Transformer :: struct {
	c:                 ^checker.Checker,
	options:           ^core.Compiler_Options,
	ctx:               ^Context,
	sf:                ^ast.Source_File,
	enclosing:         ^Node,
	needs_declare:     bool,
	needs_scope_fix_marker:               bool,
	result_has_scope_marker:              bool,
	result_has_external_module_indicator: bool,
	suppress_new_diagnostic_contexts:     bool,
	late_marked:       [dynamic]^Node,
	late_map:          map[^Node]^Node,
	strip_internal:    bool,
	has_errors:        bool, // a declaration emit (accessibility) error: tsc does not write the file
	err_name:          string,
	err_node:          ^Node,
	current:           ^Node, // the parse tree declaration being transformed
}

Declaration_Error :: struct {
	name: string,
	node: ^Node,
}

// set by transform_declarations when it returns ok=false
last_declaration_error: Declaration_Error

@(private = "file")
mark_error :: proc(t: ^D, name: string, node: ^Node) {
	if !t.has_errors {
		t.err_name = name
		t.err_node = node != nil && node.pos >= 0 ? node : t.current
	}
	t.has_errors = true
}

@(private = "file")
D :: Decl_Transformer

@(private = "file")
sub_visitor :: proc(t: ^D) -> Visitor { return Visitor{fn = visit_declaration_subtree_cb, user = t} }
@(private = "file")
stmt_visitor :: proc(t: ^D) -> Visitor { return Visitor{fn = visit_declaration_statements_cb, user = t} }

@(private = "file")
visit_declaration_subtree_cb :: proc(user: rawptr, node: ^Node) -> ^Node { return visit_declaration_subtree((^D)(user), node) }
@(private = "file")
visit_declaration_statements_cb :: proc(user: rawptr, node: ^Node) -> ^Node { return visit_declaration_statements((^D)(user), node) }

// transform_declarations returns the declaration file's Source_File node.
transform_declarations :: proc(c: ^checker.Checker, options: ^core.Compiler_Options, root: ^Node) -> (result: ^Node, ok: bool) {
	sfd := root.data.(ast.Source_File_Data)
	sf := sfd.file
	if sf.is_declaration_file { return root, true }
	t := new(D)
	t.c = c
	t.options = options
	t.ctx = context_make(options, c)
	t.sf = sf
	t.enclosing = root
	t.needs_declare = true
	t.strip_internal = core.is_true(options.strip_internal)
	c.declaration_emit_error = ""
	t.late_map = make(map[^Node]^Node)

	statements := visit_nodes(sfd.statements, stmt_visitor(t))
	combined := transform_and_replace_late_painted_statements(t, statements)
	if ast.is_external_module(sf) && (!t.result_has_external_module_indicator || (t.needs_scope_fix_marker && !t.result_has_scope_marker)) {
		nodes := make([dynamic]^Node)
		for s in list_nodes(combined) { append(&nodes, s) }
		append(&nodes, create_empty_exports())
		combined = ef.list_of(nodes)
	}
	// the new file: a declaration file keeping the preserved references
	nf := new(ast.Source_File)
	nf^ = sf^
	nf.is_declaration_file = true
	nf.referenced_files = {}
	nf.type_reference_directives = {}
	nf.lib_reference_directives = {}
	for r in sf.referenced_files {
		if !r.preserve { continue }
		nr := r
		nr.pos, nr.end = -1, -1
		nr.file_name = referenced_declaration_file_name(sf, r.file_name)
		append(&nf.referenced_files, nr)
	}
	for r in sf.type_reference_directives {
		if !r.preserve { continue }
		nr := r
		nr.pos, nr.end = -1, -1
		append(&nf.type_reference_directives, nr)
	}
	for r in sf.lib_reference_directives {
		if !r.preserve { continue }
		nr := r
		nr.pos, nr.end = -1, -1
		append(&nf.lib_reference_directives, nr)
	}
	nd := sfd
	nd.statements = combined
	nd.file = nf
	n := ef.create_node(.Source_File, nd)
	n.pos, n.end = root.pos, root.end
	n.flags = root.flags | {.Synthesized}
	n.symbol = root.symbol
	n.locals = root.locals
	ast.set_original_node(n, root)
	if t.has_errors { last_declaration_error = {t.err_name, t.err_node} }
	return n, !t.has_errors
}

@(private = "file")
referenced_declaration_file_name :: proc(sf: ^ast.Source_File, name_in: string) -> string {
	// getRelativePathToDirectoryOrUrl yields no leading "./"
	name := name_in
	for strings.has_prefix(name, "./") { name = name[2:] }
	for ext in ([]string{".d.ts", ".d.mts", ".d.cts"}) {
		if strings.has_suffix(name, ext) { return name }
	}
	for pair in ([][2]string{{".mts", ".d.mts"}, {".cts", ".d.cts"}, {".tsx", ".d.ts"}, {".ts", ".d.ts"}}) {
		if strings.has_suffix(name, pair[0]) { return strings.concatenate({name[:len(name) - len(pair[0])], pair[1]}) }
	}
	return name
}

@(private = "file")
create_empty_exports :: proc() -> ^Node {
	return ef.create_export_declaration(nil, false, ef.create_named_exports(ef.create_node_array(nil)), nil)
}

// ---------------------------------------------------------------------------
// Late painting

@(private = "file")
handle_aliases :: proc(t: ^D, aliases: [dynamic]^Node) {
	for a in aliases {
		found := false
		for x in t.late_marked { if x == a { found = true; break } }
		if !found { append(&t.late_marked, a) }
	}
}

@(private = "file")
check_entity_name_visibility :: proc(t: ^D, entity: ^Node) {
	aliases: [dynamic]^Node
	if checker.is_entity_name_visible(t.c, entity, t.enclosing, &aliases) == .Not_Accessible { mark_error(t, checker.entity_name_to_string(entity), entity) }
	handle_aliases(t, aliases)
}

@(private = "file")
is_late_painted :: proc(n: ^Node) -> bool { return checker.is_late_visibility_painted_statement(n) }

@(private = "file")
transform_and_replace_late_painted_statements :: proc(t: ^D, statements: ^List) -> ^List {
	for len(t.late_marked) > 0 {
		i := t.late_marked[0]
		ordered_remove(&t.late_marked, 0)
		prior := t.needs_declare
		t.needs_declare = i.parent != nil && i.parent.kind == .Source_File
		result := transform_top_level_declaration(t, i)
		t.needs_declare = prior
		t.late_map[i] = result
	}
	out := make([dynamic]^Node)
	for s in list_nodes(statements) {
		if is_late_painted(s) {
			if result, ok := t.late_map[s]; ok {
				delete_key(&t.late_map, s)
				if result != nil {
					items := result.kind == .Syntax_List ? result.data.(ast.List_Node).list.nodes : []^Node{result}
					for r in items {
						if needs_scope_marker(r) { t.needs_scope_fix_marker = true }
						if s.parent != nil && s.parent.kind == .Source_File && is_external_module_indicator(r) {
							t.result_has_external_module_indicator = true
						}
					}
					for r in items { append(&out, r) }
				}
				continue
			}
		}
		append(&out, s)
	}
	l := ef.list_of(out)
	if statements != nil { l.pos, l.end = statements.pos, statements.end }
	return l
}

@(private = "file")
is_any_import_or_re_export :: proc(n: ^Node) -> bool {
	return n.kind == .Import_Declaration || n.kind == .Import_Equals_Declaration || n.kind == .Export_Declaration
}

@(private = "file")
needs_scope_marker :: proc(r: ^Node) -> bool {
	return !is_any_import_or_re_export(r) && r.kind != .Export_Assignment && !ast.has_syntactic_modifier(r, .Export) && !ast.is_ambient_module(r)
}

@(private = "file")
is_external_module_indicator :: proc(r: ^Node) -> bool {
	return is_any_import_or_re_export(r) || r.kind == .Export_Assignment || ast.has_syntactic_modifier(r, .Export)
}

// ---------------------------------------------------------------------------
// Modifiers

@(private = "file")
ensure_modifier_flags :: proc(t: ^D, node: ^Node) -> ast.Modifier_Flags {
	mask := ~ast.Modifier_Flags{} - {.Public, .Async, .Override}
	additions := ast.Modifier_Flags{}
	if t.needs_declare && node.kind != .Interface_Declaration { additions = {.Ambient} }
	if node.parent == nil || node.parent.kind != .Source_File {
		mask -= {.Ambient}
		additions = {}
	}
	return mask_modifier_flags(node, mask, additions)
}

@(private = "file")
mask_modifier_flags :: proc(node: ^Node, mask: ast.Modifier_Flags = ~ast.Modifier_Flags{} - {.Public}, additions := ast.Modifier_Flags{}) -> ast.Modifier_Flags {
	flags := (ast.get_effective_modifier_flags(node) & mask) | additions
	if .Default in flags && .Export not_in flags { flags += {.Export} }
	if .Default in flags && .Ambient in flags { flags -= {.Ambient} }
	return flags
}

MODIFIER_ORDER :: [?]struct{ f: ast.Modifier_Flag, k: Kind }{
	{.Export, .Export_Keyword}, {.Ambient, .Declare_Keyword}, {.Default, .Default_Keyword}, {.Const, .Const_Keyword},
	{.Public, .Public_Keyword}, {.Private, .Private_Keyword}, {.Protected, .Protected_Keyword}, {.Abstract, .Abstract_Keyword},
	{.Static, .Static_Keyword}, {.Override, .Override_Keyword}, {.Readonly, .Readonly_Keyword}, {.Accessor, .Accessor_Keyword},
	{.Async, .Async_Keyword}, {.In, .In_Keyword}, {.Out, .Out_Keyword},
}

create_modifiers_from_flags :: proc(flags: ast.Modifier_Flags) -> ^List {
	r := make([dynamic]^Node)
	for e in MODIFIER_ORDER {
		if e.f in flags { append(&r, ef.create_modifier(e.k)) }
	}
	if len(r) == 0 { return nil }
	return ef.list_of(r)
}

@(private = "file")
modifiers_only :: proc(mods: ^List) -> ^List {
	if mods == nil { return nil }
	has_dec := false
	for m in mods.nodes { if m.kind == .Decorator { has_dec = true; break } }
	if !has_dec { return mods }
	r := make([dynamic]^Node)
	for m in mods.nodes { if m.kind != .Decorator { append(&r, m) } }
	if len(r) == 0 { return nil }
	return ef.list_of(r)
}

@(private = "file")
ensure_modifiers :: proc(t: ^D, node: ^Node) -> ^List {
	current := ast.get_effective_modifier_flags(node)
	new_flags := ensure_modifier_flags(t, node)
	if current == new_flags { return modifiers_only(ast.node_modifiers(node)) }
	return create_modifiers_from_flags(new_flags)
}

@(private = "file")
mask_modifiers :: proc(node: ^Node, mask: ast.Modifier_Flags = ~ast.Modifier_Flags{} - {.Public}, additions := ast.Modifier_Flags{}) -> ^List {
	return create_modifiers_from_flags(mask_modifier_flags(node, mask, additions))
}

// replace_modifiers: factory.replaceModifiers
replace_modifiers :: proc(node: ^Node, mods: ^List) -> ^Node {
	data := node.data
	switch &d in data {
	case ast.Variable_Like:        d.modifiers = mods
	case ast.Function_Like:        d.modifiers = mods
	case ast.Class_Like:           d.modifiers = mods
	case ast.Declaration:          d.modifiers = mods
	case ast.Type_Parameter:       d.modifiers = mods
	case ast.Module_Import_Export: d.modifiers = mods
	case ast.Statement_Like:       d.modifiers = mods
	case ast.Identifier, ast.Literal, ast.Single, ast.Pair, ast.Triple, ast.List_Node, ast.Type_Reference, ast.Conditional_Type,
	     ast.Import_Type, ast.Mapped_Type, ast.Access, ast.Call, ast.Tagged_Template, ast.Binary, ast.Conditional_Expression,
	     ast.For_Like, ast.Case_Clause, ast.Template, ast.Source_File_Data, ast.Jsx_Element, ast.Jsx_Opening, ast.Synthetic, ast.JSDoc_Data, ast.JSDoc_Tag, ast.JSDoc_Type_Literal_Data:
		return node
	}
	return ef.update_node(node, data)
}

// ---------------------------------------------------------------------------
// Types

@(private = "file")
keyword_type :: proc(k: Kind) -> ^Node { return ef.create_token(k) }

// parse_type_text: a synthesized type node for the type printer's text.
parse_type_text :: proc(text: string) -> ^Node {
	src := strings.concatenate({"type __T = ", text, ";"})
	f := parser.parse_source_file("/__tsodin__/type.d.ts", src)
	stmts := f.root.data.(ast.Source_File_Data).statements
	if stmts == nil || len(stmts.nodes) == 0 || stmts.nodes[0].kind != .Type_Alias_Declaration { return keyword_type(.Any_Keyword) }
	type := stmts.nodes[0].data.(ast.Declaration).body
	if type == nil { return keyword_type(.Any_Keyword) }
	attach_member_comments(type, src)
	mark_synthesized(type)
	return type
}

@(private = "file")
parse_class_members_text :: proc(text: string) -> []^Node {
	src := strings.concatenate({"declare class __C { ", text, " }"})
	f := parser.parse_source_file("/__tsodin__/type.d.ts", src)
	stmts := f.root.data.(ast.Source_File_Data).statements
	if stmts == nil || len(stmts.nodes) == 0 || stmts.nodes[0].kind != .Class_Declaration { return nil }
	members := stmts.nodes[0].data.(ast.Class_Like).members
	result := make([dynamic]^Node)
	for m in list_nodes(members) {
		mark_synthesized(m)
		append(&result, m)
	}
	return result[:]
}

// JSDoc comments the type printer wrote in front of members become
// synthetic leading comments of the reparsed members.
@(private = "file")
attach_member_comments :: proc(n: ^Node, src: string) {
	walk :: proc(n: ^Node, user: rawptr) -> bool {
		if n == nil { return false }
		src := (^string)(user)^
		#partial switch n.kind {
		case .Property_Signature, .Method_Signature, .Get_Accessor, .Set_Accessor:
			for r in scanner.get_leading_comment_ranges(src, n.pos, context.temp_allocator) {
				ct := src[r.pos:r.end]
				if !strings.has_prefix(ct, "/**") { continue }
				ast.add_synthetic_leading_comment(n, .Multi_Line_Comment_Trivia, ct[2:len(ct) - 2], true)
			}
		}
		ast.for_each_child(n, walk, user)
		return false
	}
	s := src
	walk(n, &s)
}

// tryVisitSimpleTypeNode: `keyof (X)` and `(X)[K]` drop the parentheses
// around a simple operand (the factory adds back the ones needed).
@(private = "file")
skip_simple_operand_parens :: proc(n: ^Node) -> ^Node {
	simple :: proc(n: ^Node) -> ^Node {
		inner := n
		for inner.kind == .Parenthesized_Type { inner = inner.data.(ast.Single).child }
		#partial switch inner.kind {
		case .Type_Reference, .Type_Query, .Indexed_Access_Type: return inner
		case .Type_Operator: if inner.data.(ast.Single).op == .Key_Of_Keyword { return inner }
		}
		return n
	}
	#partial switch n.kind {
	case .Type_Operator:
		d := n.data.(ast.Single)
		if d.op == .Key_Of_Keyword {
			if c := simple(d.child); c != d.child { nd := d; nd.child = c; return ef.update_node(n, nd) }
		}
	case .Indexed_Access_Type:
		d := n.data.(ast.Pair)
		if c := simple(d.first); c != d.first { nd := d; nd.first = c; u := ef.update_node(n, nd); ef.parenthesize_node_children(u); return u }
	}
	return n
}

@(private = "file")
mark_synthesized :: proc(n: ^Node) {
	walk :: proc(n: ^Node, user: rawptr) -> bool {
		if n == nil { return false }
		n.pos, n.end = -1, -1
		n.flags += {.Synthesized}
		n.parent = nil
		if n.kind == .Type_Reference {
			if name := n.data.(ast.Type_Reference).name; name != nil && name.kind == .Identifier && ast.identifier_text(name) == checker.ELIDED_SENTINEL {
				n.kind = .Any_Keyword
				n.data = nil
				ast.add_synthetic_leading_comment(n, .Multi_Line_Comment_Trivia, "elided")
				return false
			}
		}
		#partial switch n.kind {
		case .Tuple_Type, .Mapped_Type: ast.add_emit_flags(n, {.Single_Line})
		}
		mark_lists(n)
		ef.parenthesize_node_children(n)
		ast.for_each_child(n, walk, nil)
		return false
	}
	walk(n, nil)
}

@(private = "file")
mark_lists :: proc(n: ^Node) {
	set :: proc(l: ^List) { if l != nil { l.pos, l.end = -1, -1 } }
	#partial switch d in n.data {
	case ast.List_Node: set(d.list)
	case ast.Function_Like: set(d.type_parameters); set(d.parameters); set(d.modifiers)
	case ast.Type_Reference: set(d.type_arguments)
	case ast.Import_Type: set(d.type_arguments)
	case ast.Template: set(d.spans)
	case ast.Mapped_Type: set(d.members)
	case ast.Variable_Like: set(d.modifiers)
	case ast.Type_Parameter: set(d.modifiers)
	}
}

// track_type_names: the symbol tracker for a reparsed type — entity names
// it uses must be visible from the enclosing declaration (marking aliases).
@(private = "file")
track_type_names :: proc(t: ^D, n: ^Node) {
	State :: struct { t: ^D, local_names: map[string]bool }
	st := State{t, make(map[string]bool, context.temp_allocator)}
	// type parameters declared inside the printed type itself
	collect :: proc(n: ^Node, user: rawptr) -> bool {
		if n == nil { return false }
		st := (^State)(user)
		if n.kind == .Type_Parameter {
			if nm := n.data.(ast.Type_Parameter).name; nm != nil { st.local_names[ast.identifier_text(nm)] = true }
		}
		ast.for_each_child(n, collect, user)
		return false
	}
	collect(n, &st)
	walk :: proc(n: ^Node, user: rawptr) -> bool {
		if n == nil { return false }
		st := (^State)(user)
		#partial switch n.kind {
		case .Type_Reference, .Type_Query:
			name := n.data.(ast.Type_Reference).name
			if name != nil && (name.kind == .Identifier || name.kind == .Qualified_Name) {
				first := name
				for first.kind == .Qualified_Name { first = first.data.(ast.Pair).first }
				meaning: checker.Symbol_Flags = ast.SYMBOL_TYPE
				if n.kind == .Type_Query { meaning = ast.SYMBOL_VALUE + {.Export_Value} } else if name.kind == .Qualified_Name { meaning = ast.SYMBOL_NAMESPACE }
				aliases: [dynamic]^Node
				vis := checker.entity_name_visibility(st.t.c, ast.identifier_text(first), meaning, st.t.enclosing, &aliases)
				if vis == .Not_Accessible {
					mark_error(st.t, ast.identifier_text(first), nil)
				}
				handle_aliases(st.t, aliases)
			}
		case .Computed_Property_Name:
			expr := n.data.(ast.Single).child
			if expr != nil && ast.is_entity_name_expression(expr) {
				first := expr
				for first.kind == .Property_Access_Expression { first = first.data.(ast.Access).expression }
				aliases: [dynamic]^Node
				if vis := checker.entity_name_visibility(st.t.c, ast.identifier_text(first), ast.SYMBOL_VALUE + {.Export_Value}, st.t.enclosing, &aliases); vis == .Not_Accessible || vis == .Not_Resolved && !st.t.c.declaration_emit_unresolved_names[ast.identifier_text(first)] {
					mark_error(st.t, ast.identifier_text(first), nil)
				}
				handle_aliases(st.t, aliases)
			}
		}
		ast.for_each_child(n, walk, user)
		return false
	}
	walk(n, &st)
}

@(private = "file")
type_from_text :: proc(t: ^D, text: string) -> ^Node {
	if t.c.declaration_emit_error != "" {
		mark_error(t, t.c.declaration_emit_error, nil)
		t.c.declaration_emit_error = ""
	}
	n := parse_type_text(text)
	track_type_names(t, n)
	return n
}

@(private = "file")
has_inferred_type :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Parameter, .Property_Signature, .Property_Declaration, .Binding_Element, .Variable_Declaration, .Export_Assignment,
	     .Property_Assignment, .Shorthand_Property_Assignment:
		return true
	}
	return false
}

@(private = "file")
declared_type_of :: proc(n: ^Node) -> ^Node {
	#partial switch d in n.data {
	case ast.Variable_Like: return d.type
	case ast.Function_Like: return d.type
	}
	return nil
}

@(private = "file")
can_add_undefined :: proc(c: ^checker.Checker, n: ^Node) -> bool {
	if !c.strict_null_checks { return true }
	if ast.is_keyword(n.kind) { return true }
	#partial switch n.kind {
	case .Literal_Type, .Function_Type, .Constructor_Type, .Array_Type, .Tuple_Type, .Type_Literal, .Template_Literal_Type, .This_Type:
		return true
	case .Parenthesized_Type: return can_add_undefined(c, n.data.(ast.Single).child)
	case .Union_Type, .Intersection_Type:
		for m in n.data.(ast.List_Node).list.nodes { if !can_add_undefined(c, m) { return false } }
		return true
	}
	return false
}

@(private = "file")
add_undefined :: proc(n: ^Node) -> ^Node {
	if n.kind == .Union_Type {
		r := make([dynamic]^Node)
		for m in n.data.(ast.List_Node).list.nodes { append(&r, m) }
		append(&r, keyword_type(.Undefined_Keyword))
		return ef.create_node(.Union_Type, ast.List_Node{list = ef.list_of(r)})
	}
	u := ef.create_node(.Union_Type, ast.List_Node{list = ef.lists(n, keyword_type(.Undefined_Keyword))})
	ef.parenthesize_node_children(u)
	return u
}

@(private = "file")
should_print_with_initializer :: proc(t: ^D, node: ^Node) -> bool {
	if !can_have_literal_initializer(node) { return false }
	vl, ok := node.data.(ast.Variable_Like)
	if !ok || vl.initializer == nil { return false }
	return checker.is_literal_const_declaration(t.c, node)
}

@(private = "file")
can_have_literal_initializer :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Property_Declaration, .Property_Signature: return !ast.has_syntactic_modifier(node, .Private)
	case .Parameter, .Variable_Declaration: return true
	}
	return false
}

@(private = "file")
ensure_no_initializer :: proc(t: ^D, node: ^Node) -> ^Node {
	if !should_print_with_initializer(t, node) { return nil }
	v := checker.literal_const_value(t.c, node)
	switch v.kind {
	case .True: return ef.create_true()
	case .False: return ef.create_false()
	case .String: return ef.create_string_literal(v.text)
	case .Number:
		lit := ef.create_numeric_literal(v.text)
		return v.negative ? ef.create_prefix_unary(.Minus_Token, lit) : lit
	case .Big_Int:
		lit := ef.create_node(.Big_Int_Literal, ast.Literal{text = v.text})
		return v.negative ? ef.create_prefix_unary(.Minus_Token, lit) : lit
	case .Enum:
		e := entity_expression_from_text(v.text)
		first := strings.split(v.text, ".")[0]
		aliases: [dynamic]^Node
		if checker.entity_name_visibility(t.c, first, ast.SYMBOL_VALUE + {.Export_Value}, t.enclosing, &aliases) == .Not_Accessible { mark_error(t, first, node) }
		handle_aliases(t, aliases)
		return e
	}
	return nil
}

@(private = "file")
entity_expression_from_text :: proc(text: string) -> ^Node {
	parts := strings.split(text, ".")
	e := ef.create_identifier(parts[0])
	for p in parts[1:] { e = ef.create_property_access_name(e, p) }
	return e
}

// ensureType
@(private = "file")
ensure_type :: proc(t: ^D, node: ^Node, ignore_private := false) -> ^Node {
	if node.pos >= 0 { t.current = node }
	if !ignore_private && ast.has_syntactic_modifier(node, .Private) { return nil }
	if should_print_with_initializer(t, node) { return nil }
	declared := declared_type_of(node)
	if node.kind != .Export_Assignment && node.kind != .Binding_Element && declared != nil {
		if node.kind != .Parameter || !checker.requires_adding_implicit_undefined(t.c, node, t.enclosing) {
			return visit_node(declared, sub_visitor(t))
		}
		if can_add_undefined(t.c, declared) || !checker.type_node_contains_undefined(t.c, declared) && annotation_is_nameable(t, declared) {
			return add_undefined(visit_node(declared, sub_visitor(t)))
		}
	}
	if node.kind == .Parameter && node.parent != nil && node.parent.kind == .Set_Accessor && declared == nil {
		return accessor_type(t, node.parent)
	}
	if has_inferred_type(node) {
		if r := syntactic_type_of_declaration(t, node); r != nil { return r }
		return type_from_text(t, checker.type_of_declaration_text(t.c, node, t.enclosing))
	}
	if node.kind == .Get_Accessor || node.kind == .Set_Accessor {
		return accessor_type(t, node)
	}
	if ast.is_function_like(node) {
		return return_from_signature(t, node)
	}
	return keyword_type(.Any_Keyword)
}

// serializeTypeOfAccessor
@(private = "file")
accessor_type :: proc(t: ^D, accessor: ^Node) -> ^Node {
	getter, setter := get_all_accessors(t.c, accessor)
	annotation := func_or_setter_annotation(accessor)
	if annotation == nil && getter != nil && getter != accessor { annotation = func_or_setter_annotation(getter) }
	if annotation == nil && setter != nil && setter != accessor { annotation = func_or_setter_annotation(setter) }
	if annotation != nil && annotation.kind != .Type_Predicate { return visit_node(annotation, sub_visitor(t)) }
	if getter != nil { return return_from_signature(t, getter) }
	return type_from_text(t, checker.accessor_type_text(t.c, accessor, t.enclosing))
}

@(private = "file")
func_or_setter_annotation :: proc(a: ^Node) -> ^Node {
	if a == nil { return nil }
	fl := a.data.(ast.Function_Like)
	if a.kind == .Get_Accessor { return fl.type }
	if fl.parameters != nil {
		for p in fl.parameters.nodes {
			if ast.node_name(p) != nil && ast.identifier_text(ast.node_name(p)) == "this" { continue }
			return p.data.(ast.Variable_Like).type
		}
	}
	return nil
}

@(private = "file")
get_all_accessors :: proc(c: ^checker.Checker, accessor: ^Node) -> (getter, setter: ^Node) {
	if accessor.kind == .Get_Accessor { getter = accessor } else { setter = accessor }
	sym := checker.get_symbol_of_declaration(c, accessor)
	if sym == nil { return }
	for d in sym.declarations {
		if d.kind == .Get_Accessor && getter == nil { getter = d }
		if d.kind == .Set_Accessor && setter == nil { setter = d }
	}
	return
}

// ---------------------------------------------------------------------------
// Parameters

@(private = "file")
filter_binding_pattern_initializers :: proc(t: ^D, name: ^Node) -> ^Node {
	if name == nil || name.kind == .Identifier { return name }
	elems := name.data.(ast.List_Node).list
	out := make([dynamic]^Node)
	changed := false
	for e in list_nodes(elems) {
		if e.kind == .Omitted_Expression { append(&out, e); continue }
		vl := e.data.(ast.Variable_Like)
		if vl.property_name != nil && vl.property_name.kind == .Computed_Property_Name {
			expr := vl.property_name.data.(ast.Single).child
			if ast.is_entity_name_expression(expr) { check_entity_name_visibility(t, expr) }
		}
		nv := vl
		nv.name = filter_binding_pattern_initializers(t, vl.name)
		nv.initializer = nil
		u := ef.update_node(e, nv)
		if u != e { changed = true }
		append(&out, u)
	}
	if !changed { return name }
	nd := name.data.(ast.List_Node)
	nl := ef.list_of(out, elems.has_trailing_comma)
	nd.list = nl
	return ef.update_node(name, nd)
}

@(private = "file")
ensure_parameter :: proc(t: ^D, p: ^Node, mask: Maybe(ast.Modifier_Flags) = nil) -> ^Node {
	vl := p.data.(ast.Variable_Like)
	nv := vl
	if m, ok := mask.?; ok { nv.modifiers = mask_modifiers(p, m) } else { nv.modifiers = mask_modifiers(p) }
	nv.name = filter_binding_pattern_initializers(t, vl.name)
	nv.question_token = nil
	if checker.is_optional_parameter(t.c, p) {
		nv.question_token = vl.question_token != nil ? vl.question_token : ef.create_token(.Question_Token)
	}
	nv.type = ensure_type(t, p, true)
	nv.initializer = ensure_no_initializer(t, p)
	nv.equals_token = nil
	nv.exclamation_token = nil
	return ef.update_node(p, nv)
}

@(private = "file")
update_params_list :: proc(t: ^D, node: ^Node, params: ^List, mask: Maybe(ast.Modifier_Flags) = nil) -> ^List {
	if ast.has_syntactic_modifier(node, .Private) { return ef.create_node_array(nil) }
	if params == nil { return ef.create_node_array(nil) }
	out := make([dynamic]^Node)
	for p in params.nodes { append(&out, ensure_parameter(t, p, mask)) }
	return ef.list_of(out, params.has_trailing_comma)
}

@(private = "file")
update_accessor_params_list :: proc(t: ^D, input: ^Node, is_private: bool) -> ^List {
	out := make([dynamic]^Node)
	params := input.data.(ast.Function_Like).parameters
	this_param: ^Node
	value_param: ^Node
	for p in list_nodes(params) {
		if n := ast.node_name(p); n != nil && n.kind == .Identifier && ast.identifier_text(n) == "this" { this_param = p } else if value_param == nil { value_param = p }
	}
	if !is_private && this_param != nil { append(&out, ensure_parameter(t, this_param)) }
	if input.kind == .Set_Accessor {
		np: ^Node
		if !is_private && value_param != nil { np = ensure_parameter(t, value_param) }
		if np == nil { np = ef.create_parameter(nil, nil, ef.create_identifier("value")) }
		append(&out, np)
	}
	return ef.list_of(out)
}

@(private = "file")
ensure_type_params :: proc(t: ^D, node: ^Node, params: ^List) -> ^List {
	if ast.has_syntactic_modifier(node, .Private) { return nil }
	return visit_nodes(params, sub_visitor(t))
}

@(private = "file")
is_enclosing_declaration :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Source_File, .Type_Alias_Declaration, .Module_Declaration, .Class_Declaration, .Interface_Declaration, .Index_Signature, .Mapped_Type:
		return true
	}
	return ast.is_function_like(n)
}

@(private = "file")
should_strip_internal :: proc(t: ^D, n: ^Node) -> bool {
	return t.strip_internal && n != nil && is_internal_declaration(t, n)
}

@(private = "file")
is_internal_declaration :: proc(t: ^D, node: ^Node) -> bool {
	text := t.sf.text
	has_internal :: proc(text: string, pos: int) -> bool {
		ranges := scanner.get_leading_comment_ranges(text, pos, context.temp_allocator)
		for r in ranges {
			c := text[r.pos:r.end]
			if strings.contains(c, "@internal") { return true }
		}
		return false
	}
	parse := node
	if parse.pos < 0 { return false }
	if parse.kind == .Parameter && parse.parent != nil {
		params := parse.parent.data.(ast.Function_Like).parameters.nodes
		idx := -1
		for p, i in params { if p == parse { idx = i } }
		ranges: [dynamic]scanner.Comment_Range
		if idx > 0 {
			ranges = scanner.get_trailing_comment_ranges(text, scanner.skip_trivia(text, params[idx - 1].end + 1, false, true), context.temp_allocator)
			for r in scanner.get_leading_comment_ranges(text, parse.pos, context.temp_allocator) { append(&ranges, r) }
		} else {
			ranges = scanner.get_trailing_comment_ranges(text, scanner.skip_trivia(text, parse.pos, false, true), context.temp_allocator)
		}
		return len(ranges) > 0 && strings.contains(text[ranges[len(ranges) - 1].pos:ranges[len(ranges) - 1].end], "@internal")
	}
	return has_internal(text, parse.pos)
}

// ---------------------------------------------------------------------------
// visitDeclarationSubtree

@(private = "file")
is_declaration_and_not_visible :: proc(t: ^D, node: ^Node) -> bool {
	#partial switch node.kind {
	case .Function_Declaration, .Module_Declaration, .Interface_Declaration, .Class_Declaration, .Type_Alias_Declaration, .Enum_Declaration:
		return !checker.is_declaration_visible(t.c, node)
	case .Variable_Declaration:
		return !get_binding_name_visible(t, node)
	case .Class_Static_Block_Declaration:
		return true
	}
	return false
}

@(private = "file")
get_binding_name_visible :: proc(t: ^D, elem: ^Node) -> bool {
	if elem.kind == .Omitted_Expression { return false }
	name := ast.node_name(elem)
	if ast.is_binding_pattern(name) {
		for e in list_nodes(name.data.(ast.List_Node).list) {
			if get_binding_name_visible(t, e) { return true }
		}
		return false
	}
	return checker.is_declaration_visible(t.c, elem)
}

@(private = "file")
is_declaration_kind :: proc(n: ^Node) -> bool { return ast.is_declaration(n) }

@(private = "file")
finish_component :: proc(t: ^D, input, result: ^Node) -> ^Node {
	if result == nil || result == input { return result }
	if result.pos < 0 && input.pos >= 0 { ast.set_comment_range(result, {input.pos, input.end}) }
	ast.set_original_node(result, input)
	return result
}

visit_declaration_subtree :: proc(t: ^D, input: ^Node) -> ^Node {
	if input.pos >= 0 && is_declaration_kind(input) { t.current = input }
	if should_strip_internal(t, input) { return nil }
	if is_declaration_kind(input) {
		if is_declaration_and_not_visible(t, input) { return nil }
		if ast.has_dynamic_name(input) {
			name := ast.node_name(input)
			expr := name.data.(ast.Single).child
			if !checker.is_late_bound_declaration(t.c, input) || !ast.is_entity_name_expression(expr) { return nil }
			check_entity_name_visibility(t, expr)
		}
	}
	if ast.is_function_like(input) && checker.is_implementation_of_overload(t.c, input) { return nil }
	if input.kind == .Semicolon_Class_Element { return nil }

	prev_enclosing := t.enclosing
	is_encl := is_enclosing_declaration(input)
	if is_encl { t.enclosing = input }
	defer if is_encl { t.enclosing = prev_enclosing }

	if input.kind == .Method_Declaration || input.kind == .Method_Signature {
		if ast.has_syntactic_modifier(input, .Private) {
			if input.symbol != nil && len(input.symbol.declarations) > 0 && input.symbol.declarations[0] != input { return nil }
			fl := input.data.(ast.Function_Like)
			return finish_component(t, input, ef.create_property_declaration(ensure_modifiers(t, input), fl.name, nil, nil, nil))
		}
	}
	if input.kind == .Type_Query {
		check_entity_name_visibility(t, input.data.(ast.Type_Reference).name)
	}

	#partial switch input.kind {
	case .Expression_With_Type_Arguments:
		expr := input.data.(ast.Type_Reference).name
		if ast.is_entity_name_expression(expr) || expr.kind == .Qualified_Name { check_entity_name_visibility(t, expr) }
		return finish_component(t, input, visit_each_child(input, sub_visitor(t), t.ctx))
	case .Type_Reference:
		check_entity_name_visibility(t, input.data.(ast.Type_Reference).name)
		return finish_component(t, input, visit_each_child(input, sub_visitor(t), t.ctx))
	case .Construct_Signature, .Call_Signature:
		fl := input.data.(ast.Function_Like)
		nf := fl
		nf.type_parameters = ensure_type_params(t, input, fl.type_parameters)
		nf.parameters = update_params_list(t, input, fl.parameters)
		nf.type = ensure_type(t, input)
		return finish_component(t, input, ef.update_node(input, nf))
	case .Constructor:
		fl := input.data.(ast.Function_Like)
		return finish_component(t, input, ef.create_constructor_declaration(ensure_modifiers(t, input), update_params_list(t, input, fl.parameters, ast.Modifier_Flags{}), nil))
	case .Method_Declaration:
		fl := input.data.(ast.Function_Like)
		if fl.name.kind == .Private_Identifier { return nil }
		n := ef.create_node(.Method_Declaration, ast.Function_Like{
			modifiers = ensure_modifiers(t, input), name = fl.name, question_token = fl.question_token,
			type_parameters = ensure_type_params(t, input, fl.type_parameters),
			parameters = update_params_list(t, input, fl.parameters), type = ensure_type(t, input),
		})
		return finish_component(t, input, n)
	case .Get_Accessor:
		fl := input.data.(ast.Function_Like)
		if fl.name.kind == .Private_Identifier { return nil }
		nf := fl
		nf.modifiers = ensure_modifiers(t, input)
		nf.parameters = update_accessor_params_list(t, input, ast.has_syntactic_modifier(input, .Private))
		nf.type = ensure_type(t, input)
		nf.body = nil
		return finish_component(t, input, ef.update_node(input, nf))
	case .Set_Accessor:
		fl := input.data.(ast.Function_Like)
		if fl.name.kind == .Private_Identifier { return nil }
		nf := fl
		nf.modifiers = ensure_modifiers(t, input)
		nf.parameters = update_accessor_params_list(t, input, ast.has_syntactic_modifier(input, .Private))
		nf.type = nil
		nf.body = nil
		return finish_component(t, input, ef.update_node(input, nf))
	case .Property_Declaration:
		vl := input.data.(ast.Variable_Like)
		if vl.name.kind == .Private_Identifier { return nil }
		nv := vl
		nv.modifiers = ensure_modifiers(t, input)
		nv.exclamation_token = nil
		nv.type = ensure_type(t, input)
		nv.initializer = ensure_no_initializer(t, input)
		nv.equals_token = nil
		return finish_component(t, input, ef.update_node(input, nv))
	case .Property_Signature:
		vl := input.data.(ast.Variable_Like)
		if vl.name.kind == .Private_Identifier { return nil }
		nv := vl
		nv.modifiers = ensure_modifiers(t, input)
		nv.type = ensure_type(t, input)
		nv.initializer = nil
		return finish_component(t, input, ef.update_node(input, nv))
	case .Method_Signature:
		fl := input.data.(ast.Function_Like)
		if fl.name.kind == .Private_Identifier { return nil }
		nf := fl
		nf.modifiers = ensure_modifiers(t, input)
		nf.type_parameters = ensure_type_params(t, input, fl.type_parameters)
		nf.parameters = update_params_list(t, input, fl.parameters)
		nf.type = ensure_type(t, input)
		return finish_component(t, input, ef.update_node(input, nf))
	case .Index_Signature:
		fl := input.data.(ast.Function_Like)
		nf := fl
		nf.modifiers = ensure_modifiers(t, input)
		nf.parameters = update_params_list(t, input, fl.parameters)
		nf.type = visit_node(fl.type, sub_visitor(t))
		if nf.type == nil { nf.type = keyword_type(.Any_Keyword) }
		return finish_component(t, input, ef.update_node(input, nf))
	case .Variable_Declaration:
		vl := input.data.(ast.Variable_Like)
		if ast.is_binding_pattern(vl.name) { return recreate_binding_pattern(t, vl.name) }
		nv := vl
		nv.exclamation_token = nil
		nv.type = ensure_type(t, input)
		nv.initializer = ensure_no_initializer(t, input)
		nv.equals_token = nil
		return finish_component(t, input, ef.update_node(input, nv))
	case .Type_Parameter:
		if input.parent != nil && input.parent.kind == .Method_Declaration && ast.has_syntactic_modifier(input.parent, .Private) {
			tp := input.data.(ast.Type_Parameter)
			if tp.default_ != nil || tp.constraint != nil {
				nt := tp
				nt.default_ = nil
				nt.constraint = nil
				return finish_component(t, input, ef.update_node(input, nt))
			}
		}
		return finish_component(t, input, visit_each_child(input, sub_visitor(t), t.ctx))
	case .Conditional_Type:
		d := input.data.(ast.Conditional_Type)
		nd := d
		nd.check_type = visit_node(d.check_type, sub_visitor(t))
		nd.extends_type = visit_node(d.extends_type, sub_visitor(t))
		old := t.enclosing
		t.enclosing = d.true_type
		nd.true_type = visit_node(d.true_type, sub_visitor(t))
		t.enclosing = old
		nd.false_type = visit_node(d.false_type, sub_visitor(t))
		return finish_component(t, input, ef.update_node(input, nd))
	case .Function_Type, .Constructor_Type:
		fl := input.data.(ast.Function_Like)
		nf := fl
		if input.kind == .Constructor_Type { nf.modifiers = ensure_modifiers(t, input) }
		nf.type_parameters = visit_nodes(fl.type_parameters, sub_visitor(t))
		nf.parameters = update_params_list(t, input, fl.parameters)
		nf.type = visit_node(fl.type, sub_visitor(t))
		return finish_component(t, input, ef.update_node(input, nf))
	case .Import_Type:
		d := input.data.(ast.Import_Type)
		nd := d
		nd.type_arguments = visit_nodes(d.type_arguments, sub_visitor(t))
		return finish_component(t, input, ef.update_node(input, nd))
	case .Tuple_Type:
		if input.pos >= 0 {
			l1 := line_of(t.sf, input.pos)
			l2 := line_of(t.sf, input.end)
			if l1 == l2 { ast.add_emit_flags(input, {.Single_Line}) }
		}
	}
	return finish_component(t, input, visit_each_child(input, sub_visitor(t), t.ctx))
}

@(private = "file")
line_of :: proc(sf: ^ast.Source_File, pos: int) -> int {
	line := 0
	p := pos
	// skip leading trivia like getLineAndCharacterOfPosition(pos) on node.pos (which includes trivia)
	for i in 0 ..< min(p, len(sf.text)) { if sf.text[i] == '\n' { line += 1 } }
	return line
}

@(private = "file")
recreate_binding_pattern :: proc(t: ^D, pattern: ^Node) -> ^Node {
	out := make([dynamic]^Node)
	recreate_into(t, pattern, &out)
	return many(out)
}

@(private = "file")
recreate_into :: proc(t: ^D, pattern: ^Node, out: ^[dynamic]^Node) {
	for e in list_nodes(pattern.data.(ast.List_Node).list) {
		if e.kind == .Omitted_Expression { continue }
		name := ast.node_name(e)
		if name == nil { continue }
		if !get_binding_name_visible(t, e) { continue }
		if ast.is_binding_pattern(name) {
			recreate_into(t, name, out)
		} else {
			append(out, ef.create_variable_declaration(name, nil, ensure_type(t, e), nil))
		}
	}
}

// ---------------------------------------------------------------------------
// visitDeclarationStatements

@(private = "file")
is_preserved_declaration_statement :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Function_Declaration, .Module_Declaration, .Import_Equals_Declaration, .Interface_Declaration, .Class_Declaration,
	     .Type_Alias_Declaration, .Enum_Declaration, .Variable_Statement, .Import_Declaration, .Export_Declaration, .Export_Assignment:
		return true
	}
	return false
}

visit_declaration_statements :: proc(t: ^D, input: ^Node) -> ^Node {
	if !is_preserved_declaration_statement(input) { return nil }
	if should_strip_internal(t, input) { return nil }
	#partial switch input.kind {
	case .Export_Declaration:
		if input.parent != nil && input.parent.kind == .Source_File { t.result_has_external_module_indicator = true }
		t.result_has_scope_marker = true
		d := input.data.(ast.Module_Import_Export)
		nd := d
		nd.attributes = try_get_resolution_mode_override(d.attributes)
		return ef.update_node(input, nd)
	case .Export_Assignment:
		if input.parent != nil && input.parent.kind == .Source_File { t.result_has_external_module_indicator = true }
		t.result_has_scope_marker = true
		d := input.data.(ast.Statement_Like)
		if d.child.kind == .Identifier { return input }
		new_id := ef.create_unique_name("_default", {.Optimistic})
		type := ensure_type(t, input)
		var_decl := ef.create_variable_declaration(new_id, nil, type, nil)
		mods := t.needs_declare ? ef.list1(ef.create_modifier(.Declare_Keyword)) : nil
		stmt := ef.create_variable_statement(mods, ef.create_variable_declaration_list(ef.list1(var_decl), {.Const}))
		if input.pos >= 0 { ast.set_comment_range(stmt, {input.pos, input.end}) }
		nd := d
		nd.child = new_id
		ea := ef.create_node(.Export_Assignment, nd)
		ast.add_emit_flags(ea, {.No_Leading_Comments, .No_Trailing_Comments})
		return many_of(stmt, ea)
	}
	result := transform_top_level_declaration(t, input)
	t.late_map[input] = result
	return input
}

@(private = "file")
try_get_resolution_mode_override :: proc(attrs: ^Node) -> ^Node {
	if attrs == nil { return nil }
	// keep `with { "resolution-mode": ... }` only
	for e in list_nodes(attrs.data.(ast.List_Node).list) {
		d := e.data.(ast.Pair)
		if d.first != nil && ast.identifier_text(d.first) == "resolution-mode" { return attrs }
	}
	return nil
}

@(private = "file")
strip_export_modifiers :: proc(statement: ^Node) -> ^Node {
	if statement.kind == .Import_Equals_Declaration || ast.has_syntactic_modifier(statement, .Default) || ast.node_modifiers(statement) == nil && !can_have_modifiers_stmt(statement) {
		return statement
	}
	if !can_have_modifiers_stmt(statement) { return statement }
	flags := ast.get_effective_modifier_flags(statement) - {.Export}
	return replace_modifiers(statement, create_modifiers_from_flags(flags))
}

@(private = "file")
can_have_modifiers_stmt :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Export_Declaration, .Export_Assignment: return true
	}
	#partial switch _ in n.data {
	case ast.Variable_Like, ast.Function_Like, ast.Class_Like, ast.Declaration, ast.Module_Import_Export, ast.Statement_Like: return true
	}
	return false
}

@(private = "file")
transform_import_equals_declaration :: proc(t: ^D, decl: ^Node) -> ^Node {
	if !checker.is_declaration_visible(t.c, decl) { return nil }
	d := decl.data.(ast.Declaration)
	if d.body.kind == .External_Module_Reference {
		t.result_has_external_module_indicator = true
		return decl
	}
	check_entity_name_visibility(t, d.body)
	return decl
}

@(private = "file")
transform_import_declaration :: proc(t: ^D, decl: ^Node) -> ^Node {
	d := decl.data.(ast.Module_Import_Export)
	r := transform_import_declaration_worker(t, decl, d)
	if r != nil { t.result_has_external_module_indicator = true }
	return r
}

@(private = "file")
transform_import_declaration_worker :: proc(t: ^D, decl: ^Node, d: ast.Module_Import_Export) -> ^Node {
	update := proc(decl: ^Node, d: ast.Module_Import_Export, clause: ^Node) -> ^Node {
		nd := d
		nd.clause = clause
		nd.attributes = try_get_resolution_mode_override(d.attributes)
		return ef.update_node(decl, nd)
	}
	if d.clause == nil { return update(decl, d, nil) }
	cd := d.clause.data.(ast.Pair)
	visible_default: ^Node
	if cd.first != nil && checker.is_declaration_visible(t.c, d.clause) { visible_default = cd.first }
	new_clause :: proc(clause: ^Node, cd: ast.Pair, name, bindings: ^Node) -> ^Node {
		nc := cd
		nc.first = name
		nc.second = bindings
		nc.is_defer = false
		return ef.update_node(clause, nc)
	}
	if cd.second == nil {
		if visible_default == nil { return nil }
		return update(decl, d, new_clause(d.clause, cd, visible_default, nil))
	}
	if cd.second.kind == .Namespace_Import {
		nb := checker.is_declaration_visible(t.c, cd.second) ? cd.second : nil
		if visible_default == nil && nb == nil { return nil }
		return update(decl, d, new_clause(d.clause, cd, visible_default, nb))
	}
	elems := make([dynamic]^Node)
	for b in list_nodes(cd.second.data.(ast.List_Node).list) {
		if checker.is_declaration_visible(t.c, b) { append(&elems, b) }
	}
	if len(elems) > 0 || visible_default != nil {
		nb: ^Node
		if len(elems) > 0 {
			nl := cd.second.data.(ast.List_Node)
			nl.list = ef.list_of(elems)
			nb = ef.update_node(cd.second, nl)
		}
		return update(decl, d, new_clause(d.clause, cd, visible_default, nb))
	}
	if checker.is_import_required_by_augmentation(t.c, decl) {
		return update(decl, d, nil)
	}
	return nil
}

@(private = "file")
transform_heritage_clauses :: proc(t: ^D, nodes: ^List) -> ^List {
	out := make([dynamic]^Node)
	for clause in list_nodes(nodes) {
		d := clause.data.(ast.List_Node)
		types := make([dynamic]^Node)
		for ty in list_nodes(d.list) {
			expr := ty.data.(ast.Type_Reference).name
			if ast.is_entity_name_expression(expr) || d.op == .Extends_Keyword && expr.kind == .Null_Keyword { append(&types, ty) }
		}
		visited := visit_nodes(ef.list_of(types), sub_visitor(t))
		if len(list_nodes(visited)) == 0 { continue }
		nd := d
		nd.list = visited
		append(&out, ef.update_node(clause, nd))
	}
	return ef.list_of(out)
}

@(private = "file")
finish_top :: proc(t: ^D, input, node: ^Node) -> ^Node {
	if node == nil || node == input { return node }
	if node.kind == .Syntax_List { return node }
	if input.pos >= 0 && node.pos < 0 { ast.set_comment_range(node, {input.pos, input.end}) }
	ast.set_original_node(node, input)
	return node
}

transform_top_level_declaration :: proc(t: ^D, input: ^Node) -> ^Node {
	if input.pos >= 0 { t.current = input }
	for i := len(t.late_marked) - 1; i >= 0; i -= 1 {
		if t.late_marked[i] == input { ordered_remove(&t.late_marked, i) }
	}
	if should_strip_internal(t, input) { return nil }
	#partial switch input.kind {
	case .Import_Equals_Declaration: return transform_import_equals_declaration(t, input)
	case .Import_Declaration: return transform_import_declaration(t, input)
	}
	if is_declaration_kind(input) && is_declaration_and_not_visible(t, input) { return nil }
	if ast.is_function_like(input) && checker.is_implementation_of_overload(t.c, input) { return nil }

	prev_enclosing := t.enclosing
	is_encl := is_enclosing_declaration(input)
	if is_encl { t.enclosing = input }
	defer if is_encl { t.enclosing = prev_enclosing }
	previous_needs_declare := t.needs_declare

	#partial switch input.kind {
	case .Type_Alias_Declaration:
		t.needs_declare = false
		d := input.data.(ast.Declaration)
		nd := d
		nd.modifiers = ensure_modifiers(t, input)
		nd.type_parameters = visit_nodes(d.type_parameters, sub_visitor(t))
		nd.body = visit_node(d.body, sub_visitor(t))
		t.needs_declare = previous_needs_declare
		return finish_top(t, input, ef.update_node(input, nd))
	case .Interface_Declaration:
		d := input.data.(ast.Class_Like)
		nd := d
		nd.modifiers = ensure_modifiers(t, input)
		nd.type_parameters = ensure_type_params(t, input, d.type_parameters)
		nd.heritage_clauses = transform_heritage_clauses(t, d.heritage_clauses)
		nd.members = visit_nodes(d.members, sub_visitor(t))
		return finish_top(t, input, ef.update_node(input, nd))
	case .Function_Declaration:
		fl := input.data.(ast.Function_Like)
		nf := fl
		nf.modifiers = ensure_modifiers(t, input)
		nf.asterisk_token = nil
		nf.type_parameters = ensure_type_params(t, input, fl.type_parameters)
		nf.parameters = update_params_list(t, input, fl.parameters)
		nf.type = ensure_type(t, input)
		nf.body = nil
		clean := finish_top(t, input, ef.update_node(input, nf))
		if clean != nil && checker.is_expando_function_declaration(t.c, input) && should_emit_function_properties(input) {
			return expando_namespace(t, input, clean)
		}
		return clean
	case .Module_Declaration:
		t.needs_declare = false
		d := input.data.(ast.Declaration)
		inner := d.body
		if inner != nil && inner.kind == .Module_Block {
			old_needs_scope_fix := t.needs_scope_fix_marker
			old_has_scope_fix := t.result_has_scope_marker
			t.result_has_scope_marker = false
			t.needs_scope_fix_marker = false
			statements := visit_nodes(inner.data.(ast.List_Node).list, stmt_visitor(t))
			late := transform_and_replace_late_painted_statements(t, statements)
			if .Ambient in input.flags { t.needs_scope_fix_marker = false }
			if .Global_Augmentation not_in input.flags && !has_scope_marker(late) && !t.result_has_scope_marker {
				if t.needs_scope_fix_marker {
					nodes := make([dynamic]^Node)
					for s in late.nodes { append(&nodes, s) }
					append(&nodes, create_empty_exports())
					late = ef.list_of(nodes)
				} else {
					nodes := make([dynamic]^Node)
					for s in late.nodes { append(&nodes, strip_export_modifiers(s)) }
					late = ef.list_of(nodes)
				}
			}
			bd := inner.data.(ast.List_Node)
			bd.list = late
			body := ef.update_node(inner, bd)
			t.needs_declare = previous_needs_declare
			t.needs_scope_fix_marker = old_needs_scope_fix
			t.result_has_scope_marker = old_has_scope_fix
			mods := ensure_modifiers(t, input)
			nd := d
			nd.modifiers = mods
			nd.body = body
			if d.name.kind == .String_Literal && !(input.parent != nil && input.parent.kind == .Source_File && !ast.is_external_module(t.sf)) {
				// rewriteModuleSpecifier: only counts as a module indicator for non-ambient-module declarations
			}
			r := update_module_declaration_and_keyword(input, nd)
			t.needs_declare = previous_needs_declare
			return finish_top(t, input, r)
		} else {
			t.needs_declare = previous_needs_declare
			mods := ensure_modifiers(t, input)
			t.needs_declare = false
			body: ^Node
			if inner != nil {
				visit_declaration_statements(t, inner)
				body = t.late_map[inner]
				delete_key(&t.late_map, inner)
			}
			nd := d
			nd.modifiers = mods
			nd.body = body
			r := update_module_declaration_and_keyword(input, nd)
			t.needs_declare = previous_needs_declare
			return finish_top(t, input, r)
		}
	case .Class_Declaration:
		return transform_class_declaration(t, input)
	case .Variable_Statement:
		return finish_top(t, input, transform_variable_statement(t, input))
	case .Enum_Declaration:
		d := input.data.(ast.Declaration)
		members := make([dynamic]^Node)
		for m in list_nodes(d.members) {
			if should_strip_internal(t, m) { continue }
			v := checker.resolver_get_enum_member_value(t.c, m)
			init: ^Node
			switch val in v.value {
			case string: init = ef.create_string_literal(val)
			case f64:
				if val < 0 || (val == 0 && 1 / val < 0) {
					init = ef.create_prefix_unary(.Minus_Token, ef.create_numeric_literal(number_text(-val)))
				} else {
					init = ef.create_numeric_literal(number_text(val))
				}
			}
			vl := m.data.(ast.Variable_Like)
			nv := vl
			nv.initializer = init
			nm := ef.update_node(m, nv)
			append(&members, nm)
		}
		nd := d
		nd.modifiers = ensure_modifiers(t, input)
		nd.members = ef.list_of(members)
		return finish_top(t, input, ef.update_node(input, nd))
	}
	return nil
}

@(private = "file")
number_text :: proc(v: f64) -> string {
	if v != v { return "NaN" }
	if v > 1.7976931348623157e308 { return "Infinity" }
	return ef.number_to_string(v)
}

@(private = "file")
has_scope_marker :: proc(l: ^List) -> bool {
	for s in list_nodes(l) { if s.kind == .Export_Assignment || s.kind == .Export_Declaration { return true } }
	return false
}

@(private = "file")
update_module_declaration_and_keyword :: proc(input: ^Node, nd: ast.Declaration) -> ^Node {
	updated := ef.update_node(input, nd)
	if ast.is_ambient_module(updated) || .Namespace in updated.flags { return updated }
	fixed := ef.create_node(.Module_Declaration, nd, (updated.flags & ef.SYNTAX_FLAGS) + {.Namespace})
	ast.set_original_node(fixed, updated)
	fixed.pos, fixed.end = updated.pos, updated.end
	return fixed
}

@(private = "file")
should_emit_function_properties :: proc(input: ^Node) -> bool {
	if input.data.(ast.Function_Like).body != nil { return true }
	if input.symbol == nil { return true }
	last: ^Node
	for d in input.symbol.declarations {
		if d.kind == .Function_Declaration && d.data.(ast.Function_Like).body == nil { last = d }
	}
	return last == nil || last == input
}

@(private = "file")
expando_namespace :: proc(t: ^D, input, clean: ^Node) -> ^Node {
	props := checker.get_properties_of_container_function(t.c, input)
	decls := make([dynamic]^Node)
	export_mappings := make([dynamic][2]^Node)
	// fakespace: a namespace scope holding the properties, so they shadow outer names
	fake := ef.create_node(.Module_Declaration, ast.Declaration{name = input.data.(ast.Function_Like).name}, {.Namespace})
	fake.parent = t.enclosing
	fake.locals = ast.symbol_table_make(context.allocator)
	for p in props { ast.symbol_table_set(fake.locals, p.escaped_name, p) }
	if len(props) > 0 { fake.symbol = props[0].parent }
	old_enclosing := t.enclosing
	t.enclosing = fake
	defer t.enclosing = old_enclosing
	for p in props {
		if !checker.is_expando_property_declaration(p.value_declaration) { continue }
		name_str := p.escaped_name
		if !is_identifier_text_es_next(name_str) { continue }
		type := type_from_text(t, checker.type_of_expando_property_text(t.c, p, t.enclosing))
		is_keyword := is_non_contextual_keyword(name_str)
		name := is_keyword ? ef.get_generated_name_for_node(p.value_declaration) : ef.create_identifier(name_str)
		if is_keyword { append(&export_mappings, [2]^Node{name, ef.create_identifier(name_str)}) }
		vd := ef.create_variable_declaration(name, nil, type, nil)
		mods := is_keyword ? nil : ef.list1(ef.create_modifier(.Export_Keyword))
		append(&decls, ef.create_variable_statement(mods, ef.create_variable_declaration_list(ef.list1(vd))))
	}
	if len(export_mappings) == 0 {
		for &d in decls { d = replace_modifiers(d, nil) }
	} else {
		specs := make([dynamic]^Node)
		for m in export_mappings { append(&specs, ef.create_export_specifier(false, m[0], m[1])) }
		append(&decls, ef.create_export_declaration(nil, false, ef.create_named_exports(ef.list_of(specs))))
	}
	fname := input.data.(ast.Function_Like).name
	ns := ef.create_node(.Module_Declaration, ast.Declaration{
		modifiers = ensure_modifiers(t, input), name = fname,
		body = ef.create_node(.Module_Block, ast.List_Node{list = ef.list_of(decls)}),
	}, {.Namespace})
	if !ast.has_syntactic_modifier(clean, .Default) {
		return many_of(clean, ns)
	}
	flags := (ast.get_effective_modifier_flags(clean) - {.Export, .Default}) + {.Ambient}
	mods := create_modifiers_from_flags(flags)
	cfl := clean.data.(ast.Function_Like)
	cfl.modifiers = mods
	clean_decl := ef.update_node(clean, cfl)
	nsd := ns.data.(ast.Declaration)
	nsd.modifiers = mods
	ns2 := ef.update_node(ns, nsd)
	ea := ef.create_export_assignment(nil, false, nsd.name)
	if input.parent != nil && input.parent.kind == .Source_File { t.result_has_external_module_indicator = true }
	t.result_has_scope_marker = true
	return many_of(clean_decl, ns2, ea)
}

@(private = "file")
is_identifier_text_es_next :: proc(s: string) -> bool { return scanner.is_identifier_text(s) }

@(private = "file")
is_non_contextual_keyword :: proc(s: string) -> bool {
	KW :: []string{"break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do", "else", "enum",
		"export", "extends", "false", "finally", "for", "function", "if", "import", "in", "instanceof", "new", "null", "return",
		"super", "switch", "this", "throw", "true", "try", "typeof", "var", "void", "while", "with",
		"implements", "interface", "let", "package", "private", "protected", "public", "static", "yield"}
	for k in KW { if k == s { return true } }
	return false
}

@(private = "file")
transform_variable_statement :: proc(t: ^D, input: ^Node) -> ^Node {
	d := input.data.(ast.Statement_Like)
	list := d.child
	decls := list.data.(ast.List_Node).list
	any_visible := false
	for v in list_nodes(decls) { if get_binding_name_visible(t, v) { any_visible = true; break } }
	if !any_visible { return nil }
	nodes := visit_nodes(decls, sub_visitor(t))
	if len(list_nodes(nodes)) == 0 { return nil }
	mods := ensure_modifiers(t, input)
	decl_list: ^Node
	if .Using in list.flags {
		decl_list = ef.create_variable_declaration_list(nodes, {.Const})
		ast.set_original_node(decl_list, list)
		decl_list.pos, decl_list.end = list.pos, list.end
	} else {
		ld := list.data.(ast.List_Node)
		ld.list = nodes
		decl_list = ef.update_node(list, ld)
	}
	nd := d
	nd.modifiers = mods
	nd.child = decl_list
	return ef.update_node(input, nd)
}

@(private = "file")
transform_class_declaration :: proc(t: ^D, input: ^Node) -> ^Node {
	d := input.data.(ast.Class_Like)
	modifiers := ensure_modifiers(t, input)
	type_parameters := ensure_type_params(t, input, d.type_parameters)
	members := make([dynamic]^Node)
	// #private
	has_private := false
	for m in list_nodes(d.members) {
		if n := ast.node_name(m); n != nil && n.kind == .Private_Identifier { has_private = true; break }
	}
	if has_private {
		append(&members, ef.create_property_declaration(nil, ef.create_private_identifier("#private"), nil, nil, nil))
	}
	// late-bound index signatures
	if texts := checker.late_bound_index_signature_texts(t.c, input, t.enclosing); len(texts) > 0 {
		for m in parse_class_members_text(strings.join(texts, " ")) {
			track_type_names(t, m)
			append(&members, m)
		}
	}
	// parameter properties
	ctor: ^Node
	for m in list_nodes(d.members) {
		if m.kind == .Constructor && m.data.(ast.Function_Like).body != nil { ctor = m; break }
	}
	if ctor != nil {
		for param in list_nodes(ctor.data.(ast.Function_Like).parameters) {
			if ast.get_syntactic_modifier_flags(param) & ast.MODIFIER_PARAMETER_PROPERTY == {} || should_strip_internal(t, param) { continue }
			pv := param.data.(ast.Variable_Like)
			if pv.name.kind == .Identifier {
				pd := ef.create_property_declaration(ensure_modifiers(t, param), pv.name, pv.question_token, ensure_type(t, param), ensure_no_initializer(t, param))
				if param.pos >= 0 { ast.set_comment_range(pd, {param.pos, param.end}) }
				ast.set_original_node(pd, param)
				append(&members, pd)
			} else {
				walk_param_pattern(t, param, pv.name, &members)
			}
		}
	}
	visited := visit_nodes(d.members, sub_visitor(t))
	for m in list_nodes(visited) { append(&members, m) }
	member_list := ef.list_of(members)

	extends_clause: ^Node
	for h in list_nodes(d.heritage_clauses) {
		hd := h.data.(ast.List_Node)
		if hd.op == .Extends_Keyword && len(list_nodes(hd.list)) > 0 { extends_clause = hd.list.nodes[0] }
	}
	if extends_clause != nil {
		expr := extends_clause.data.(ast.Type_Reference).name
		if !ast.is_entity_name_expression(expr) && expr.kind != .Null_Keyword {
			old_id := d.name != nil ? ast.identifier_text(d.name) : "default"
			new_id := ef.create_unique_name(strings.concatenate({old_id, "_base"}), {.Optimistic})
			type := type_from_text(t, checker.type_of_expression_text(t.c, expr, input))
			var_decl := ef.create_variable_declaration(new_id, nil, type, nil)
			mods := t.needs_declare ? ef.list1(ef.create_modifier(.Declare_Keyword)) : nil
			statement := ef.create_variable_statement(mods, ef.create_variable_declaration_list(ef.list1(var_decl), {.Const}))
			clauses := make([dynamic]^Node)
			for h in list_nodes(d.heritage_clauses) {
				hd := h.data.(ast.List_Node)
				if hd.op == .Extends_Keyword {
					types := make([dynamic]^Node)
					for ty in list_nodes(hd.list) {
						td := ty.data.(ast.Type_Reference)
						nt := td
						nt.name = new_id
						nt.type_arguments = visit_nodes(td.type_arguments, sub_visitor(t))
						append(&types, ef.update_node(ty, nt))
					}
					nh := hd
					nh.list = ef.list_of(types)
					append(&clauses, ef.update_node(h, nh))
				} else {
					types := make([dynamic]^Node)
					for ty in list_nodes(hd.list) {
						e := ty.data.(ast.Type_Reference).name
						if ast.is_entity_name_expression(e) || e.kind == .Null_Keyword { append(&types, ty) }
					}
					nh := hd
					nh.list = visit_nodes(ef.list_of(types), sub_visitor(t))
					append(&clauses, ef.update_node(h, nh))
				}
			}
			nd := d
			nd.modifiers = modifiers
			nd.type_parameters = type_parameters
			nd.heritage_clauses = ef.list_of(clauses)
			nd.members = member_list
			cls := finish_top(t, input, ef.update_node(input, nd))
			return many_of(statement, cls)
		}
	}
	nd := d
	nd.modifiers = modifiers
	nd.type_parameters = type_parameters
	nd.heritage_clauses = transform_heritage_clauses(t, d.heritage_clauses)
	nd.members = member_list
	return finish_top(t, input, ef.update_node(input, nd))
}

@(private = "file")
walk_param_pattern :: proc(t: ^D, param, pattern: ^Node, out: ^[dynamic]^Node) {
	for e in list_nodes(pattern.data.(ast.List_Node).list) {
		if e.kind == .Omitted_Expression { continue }
		name := ast.node_name(e)
		if ast.is_binding_pattern(name) { walk_param_pattern(t, param, name, out) }
		append(out, ef.create_property_declaration(ensure_modifiers(t, param), name, nil, ensure_type(t, e), nil))
	}
}

// ---------------------------------------------------------------------------
// The syntactic type node builder (expressionToTypeNode.ts) for the cases
// declaration emit uses without isolatedDeclarations: type assertions,
// primitive literals and function expressions are written from the source.

@(private = "file")
is_contextually_typed :: proc(node: ^Node) -> bool {
	for n := node.parent; n != nil; n = n.parent {
		if n.kind == .Call_Expression || n.kind == .Jsx_Element || n.kind == .Jsx_Expression || n.kind == .Jsx_Self_Closing_Element { return true }
		if !ast.is_function_like_declaration(n) && declared_type_of(n) != nil { return true }
	}
	return false
}

@(private = "file")
is_const_type_reference :: proc(n: ^Node) -> bool {
	if n.kind != .Type_Reference { return false }
	d := n.data.(ast.Type_Reference)
	return d.type_arguments == nil && d.name.kind == .Identifier && ast.identifier_text(d.name) == "const"
}

@(private = "file")
add_undefined_if_needed :: proc(t: ^D, node: ^Node, add: bool, owner: ^Node) -> ^Node {
	optional_declaration := false
	if owner != nil {
		p := owner
		for p.parent != nil && p.parent.kind == .Parenthesized_Expression { p = p.parent }
		pd := p.parent
		if pd != nil && ast.is_declaration(pd) {
			#partial switch d in pd.data {
			case ast.Variable_Like: optional_declaration = d.question_token != nil
			case ast.Function_Like: optional_declaration = d.question_token != nil
			}
		}
	}
	if !t.c.strict_null_checks || !(add || optional_declaration) { return node }
	return add_undefined(node)
}

@(private = "file")
undefined_type_node :: proc(t: ^D) -> ^Node {
	return keyword_type(t.c.strict_null_checks ? .Undefined_Keyword : .Any_Keyword)
}

@(private = "file")
literal_type_of :: proc(n: ^Node) -> ^Node {
	return ef.create_node(.Literal_Type, ast.Single{child = n})
}

// typeFromExpression; nil when the type has to be inferred.
type_from_expression :: proc(t: ^D, node: ^Node, is_const_context := false, requires_adding_undefined := false, preserve_literals := false) -> ^Node {
	#partial switch node.kind {
	case .Parenthesized_Expression:
		return type_from_expression(t, node.data.(ast.Single).child, is_const_context, requires_adding_undefined)
	case .Identifier:
		if ast.identifier_text(node) == "undefined" && checker.get_resolved_symbol(t.c, node) == t.c.undefined_symbol {
			return undefined_type_node(t)
		}
	case .Null_Keyword:
		if t.c.strict_null_checks {
			return add_undefined_if_needed(t, literal_type_of(ef.create_null()), requires_adding_undefined, node)
		}
		return keyword_type(.Any_Keyword)
	case .Arrow_Function, .Function_Expression:
		return type_from_function_like_expression(t, node)
	case .Type_Assertion_Expression, .As_Expression:
		d := node.data.(ast.Pair)
		expr, type := d.first, d.second
		if node.kind == .As_Expression || node.kind == .Type_Assertion_Expression {
			if node.kind == .Type_Assertion_Expression { expr, type = d.second, d.first }
		}
		if is_const_type_reference(type) { return type_from_expression(t, expr, true, requires_adding_undefined) }
		if !annotation_is_nameable(t, type) { return nil }
		if requires_adding_undefined && t.c.strict_null_checks && !can_add_undefined(t.c, type) {
			// serializeExistingTypeNode: reuse `T | undefined` when T has no undefined
			if !checker.type_node_contains_undefined(t.c, type) && annotation_is_nameable(t, type) {
				return add_undefined(requote(t, visit_node(type, sub_visitor(t)), true))
			}
			return type_from_text(t, checker.type_node_text(t.c, type, true, t.enclosing))
		}
		visited := requote(t, visit_node(type, sub_visitor(t)), true)
		if requires_adding_undefined && t.c.strict_null_checks { return add_undefined(visited) }
		return visited
	case .Prefix_Unary_Expression:
		d := node.data.(ast.Single)
		if (d.op == .Minus_Token || d.op == .Plus_Token) && (d.child.kind == .Numeric_Literal || d.child.kind == .Big_Int_Literal) {
			base := d.child.kind == .Big_Int_Literal ? Kind.Big_Int_Keyword : Kind.Number_Keyword
			lit := d.op == .Plus_Token ? d.child : node
			return type_from_primitive_literal(t, lit, base, is_const_context || preserve_literals, requires_adding_undefined)
		}
	case .Template_Expression:
		if !is_const_context && !preserve_literals { return keyword_type(.String_Keyword) }
	case .Numeric_Literal:
		return type_from_primitive_literal(t, node, .Number_Keyword, is_const_context || preserve_literals, requires_adding_undefined)
	case .No_Substitution_Template_Literal:
		lit := ef.create_string_literal(node.data.(ast.Literal).text)
		return type_from_primitive_literal(t, lit, .String_Keyword, is_const_context || preserve_literals, requires_adding_undefined, node)
	case .String_Literal:
		return type_from_primitive_literal(t, node, .String_Keyword, is_const_context || preserve_literals, requires_adding_undefined)
	case .Big_Int_Literal:
		return type_from_primitive_literal(t, node, .Big_Int_Keyword, is_const_context || preserve_literals, requires_adding_undefined)
	case .True_Keyword, .False_Keyword:
		return type_from_primitive_literal(t, node, .Boolean_Keyword, is_const_context || preserve_literals, requires_adding_undefined)
	}
	return nil
}

@(private = "file")
type_from_primitive_literal :: proc(t: ^D, node: ^Node, base: Kind, preserve: bool, requires_adding_undefined: bool, owner: ^Node = nil) -> ^Node {
	result := preserve ? requote(t, literal_type_of(node)) : keyword_type(base)
	return add_undefined_if_needed(t, result, requires_adding_undefined, owner != nil ? owner : node)
}

@(private = "file")
is_value_signature_declaration :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Function_Expression, .Arrow_Function, .Method_Declaration, .Get_Accessor, .Set_Accessor, .Function_Declaration, .Constructor:
		return true
	}
	return false
}

// createReturnFromSignature
return_from_signature :: proc(t: ^D, fn: ^Node) -> ^Node {
	fl := fn.data.(ast.Function_Like)
	if fl.type != nil { return requote(t, visit_node(fl.type, sub_visitor(t)), fn.kind == .Arrow_Function || fn.kind == .Function_Expression) }
	if is_value_signature_declaration(fn) {
		if r := type_from_single_return_expression(t, fn); r != nil { return r }
	}
	// the node builder enters the signature's scope (enterNewScope)
	enclosing := t.enclosing
	if fn.kind == .Arrow_Function || fn.kind == .Function_Expression { enclosing = fn }
	return type_from_text(t, checker.return_type_of_signature_text(t.c, fn, enclosing))
}

@(private = "file")
type_from_single_return_expression :: proc(t: ^D, fn: ^Node) -> ^Node {
	fl := fn.data.(ast.Function_Like)
	if fl.body == nil || ast.node_is_missing(fl.body) { return nil }
	if checker.get_function_flags(fn) & checker.FF_Async_Generator != 0 { return nil }
	candidate: ^Node
	if fl.body.kind == .Block {
		S :: struct { body: ^Node, candidate: ^Node, done: bool }
		s := S{body = fl.body}
		ast.for_each_return_statement(fl.body, proc(n: ^Node, user: rawptr) -> bool {
			s := (^S)(user)
			if n.parent != s.body { s.candidate = nil; s.done = true; return true }
			if s.candidate == nil && !s.done {
				s.candidate = n.data.(ast.Single).child
				if s.candidate == nil { s.done = true }
				return false
			}
			s.candidate = nil
			s.done = true
			return true
		}, &s)
		candidate = s.candidate
	} else {
		candidate = fl.body
	}
	if candidate == nil { return nil }
	if is_contextually_typed(candidate) {
		type: ^Node
		if candidate.kind == .As_Expression { type = candidate.data.(ast.Pair).second }
		if candidate.kind == .Type_Assertion_Expression { type = candidate.data.(ast.Pair).first }
		if type != nil && !is_const_type_reference(type) && annotation_is_nameable(t, type) { return requote(t, visit_node(type, sub_visitor(t)), true) }
		return nil
	}
	return type_from_expression(t, candidate)
}

@(private = "file")
type_from_function_like_expression :: proc(t: ^D, fn: ^Node) -> ^Node {
	fl := fn.data.(ast.Function_Like)
	if !can_reuse_signature_syntax(t, fn) { return nil }
	return_type := return_from_signature(t, fn)
	type_params := visit_nodes(fl.type_parameters, sub_visitor(t))
	params := make([dynamic]^Node)
	for p in list_nodes(fl.parameters) { append(&params, syntactic_parameter(t, p)) }
	return ef.create_node(.Function_Type, ast.Function_Like{type_parameters = type_params, parameters = ef.list_of(params), type = return_type})
}

// The reused type parameters must not need renaming (a shadowed outer type
// parameter), and the reused annotations must be nameable from the
// signature; otherwise the type is serialized by the checker instead.
@(private = "file")
can_reuse_signature_syntax :: proc(t: ^D, fn: ^Node) -> bool {
	fl := fn.data.(ast.Function_Like)
	for tp in list_nodes(fl.type_parameters) {
		name := ast.identifier_text(tp.data.(ast.Type_Parameter).name)
		if fn.parent == nil || tp.symbol == nil { continue }
		r := checker.resolve_name(t.c, fn.parent, name, ast.SYMBOL_TYPE, nil, false)
		if r != nil && .Type_Parameter in r.flags && r != tp.symbol { return false }
	}
	for p in list_nodes(fl.parameters) {
		if ty := p.data.(ast.Variable_Like).type; ty != nil && !annotation_is_nameable(t, ty) { return false }
	}
	return fl.type == nil || annotation_is_nameable(t, fl.type)
}

// tryReuseExistingTypeNode: every entity name in a reused annotation must
// be nameable from the output.
@(private = "file")
annotation_is_nameable :: proc(t: ^D, type: ^Node) -> bool {
	State :: struct { t: ^D, ok: bool }
	st := State{t, true}
	walk :: proc(n: ^Node, user: rawptr) -> bool {
		if n == nil { return false }
		st := (^State)(user)
		if !st.ok { return true }
		#partial switch n.kind {
		case .Type_Reference, .Type_Query:
			name := n.data.(ast.Type_Reference).name
			if name != nil && (name.kind == .Identifier || name.kind == .Qualified_Name) {
				first := name
				for first.kind == .Qualified_Name { first = first.data.(ast.Pair).first }
				meaning: checker.Symbol_Flags = ast.SYMBOL_TYPE
				if n.kind == .Type_Query { meaning = ast.SYMBOL_VALUE + {.Export_Value} } else if name.kind == .Qualified_Name { meaning = ast.SYMBOL_NAMESPACE }
				if !reference_is_nameable(st.t.c, first, meaning) {
					st.ok = false
					return true
				}
			}
		}
		ast.for_each_child(n, walk, user)
		return false
	}
	walk(type, &st)
	return st.ok
}

@(private = "file")
reference_is_nameable :: proc(c: ^checker.Checker, first: ^Node, meaning: checker.Symbol_Flags) -> bool {
	sym := checker.resolve_name(c, first, ast.identifier_text(first), meaning, nil, false)
	if sym == nil { return ast.identifier_text(first) == "this" }
	if .Type_Parameter in sym.flags { return true }
	for d in sym.declarations {
		if d.kind == .Parameter || d.kind == .Binding_Element { return true }
	}
	return checker.has_visible_declarations(c, sym, false, nil)
}

@(private = "file")
syntactic_parameter :: proc(t: ^D, p: ^Node) -> ^Node {
	vl := p.data.(ast.Variable_Like)
	nv := vl
	nv.modifiers = nil
	nv.name = filter_binding_pattern_initializers(t, vl.name)
	nv.question_token = checker.is_optional_parameter(t.c, p) ? ef.create_token(.Question_Token) : nil
	nv.type = type_from_parameter(t, p)
	nv.initializer = nil
	nv.equals_token = nil
	return ef.update_node(p, nv)
}

// typeFromParameter
@(private = "file")
type_from_parameter :: proc(t: ^D, p: ^Node) -> ^Node {
	if p.parent != nil && p.parent.kind == .Set_Accessor { return accessor_type(t, p.parent) }
	vl := p.data.(ast.Variable_Like)
	add := checker.requires_adding_implicit_undefined(t.c, p, t.enclosing)
	if vl.type != nil {
		in_expr := p.parent != nil && (p.parent.kind == .Arrow_Function || p.parent.kind == .Function_Expression)
		visited := requote(t, visit_node(vl.type, sub_visitor(t)), in_expr)
		if add && (can_add_undefined(t.c, vl.type) || !checker.type_node_contains_undefined(t.c, vl.type) && annotation_is_nameable(t, vl.type)) { return add_undefined(visited) }
		if !add { return visited }
	} else if vl.initializer != nil && vl.name.kind == .Identifier && !is_contextually_typed(p) {
		if r := type_from_expression(t, vl.initializer, false, add); r != nil { return r }
	}
	return type_from_text(t, checker.type_of_declaration_text(t.c, p, t.enclosing))
}

@(private = "file")
syntactic_type_of_declaration :: proc(t: ^D, node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Variable_Declaration:
		vl := node.data.(ast.Variable_Like)
		if vl.type != nil || vl.initializer == nil { return nil }
		sym := node.symbol
		if sym != nil {
			count := 0
			for d in sym.declarations { if d.kind == .Variable_Declaration { count += 1 } }
			if len(sym.declarations) != 1 && count != 1 { return nil }
		}
		if checker.is_expando_function_declaration(t.c, node) || is_contextually_typed(node) { return nil }
		return type_from_expression(t, vl.initializer, false, false, checker.is_var_const_like(t.c, node))
	case .Parameter:
		vl := node.data.(ast.Variable_Like)
		if vl.type != nil { return nil }
		if vl.initializer != nil && vl.name.kind == .Identifier && !is_contextually_typed(node) {
			return type_from_expression(t, vl.initializer, false, checker.requires_adding_implicit_undefined(t.c, node, t.enclosing))
		}
	case .Property_Declaration:
		vl := node.data.(ast.Variable_Like)
		if vl.type != nil || vl.initializer == nil || is_contextually_typed(node) { return nil }
		return type_from_expression(t, vl.initializer, false, false, checker.is_declaration_readonly(t.c, node))
	case .Export_Assignment:
		return type_from_expression(t, node.data.(ast.Statement_Like).child, false, false, true)
	}
	return nil
}

// requote: type nodes reused by the syntactic builder print string literals
// with double quotes (they are not printed from the source text).
@(private = "file")
requote :: proc(t: ^D, n: ^Node, single_line := false) -> ^Node {
	if n == nil { return nil }
	State :: struct { t: ^D, single_line: bool }
	st := State{t, single_line}
	fn :: proc(user: rawptr, node: ^Node) -> ^Node {
		st := (^State)(user)
		if node.kind == .String_Literal {
			lit := node.data.(ast.Literal)
			if !lit.single_quote { return node }
			return ef.create_string_literal(lit.text)
		}
		r := visit_each_child(node, Visitor{fn = fn, user = st}, st.t.ctx)
		if st.single_line { r = skip_simple_operand_parens(r) }
		if st.single_line && (node.kind == .Tuple_Type || node.kind == .Mapped_Type) {
			// visitExistingNodeTreeSymbols: reused tuples and mapped types print on one line
			c := new(Node)
			c^ = r^
			c.emit_node = nil
			if r.emit_node != nil { en := new(ast.Emit_Node); en^ = r.emit_node^; c.emit_node = en }
			ast.add_emit_flags(c, {.Single_Line})
			if c.original == nil { ast.set_original_node(c, node) }
			return c
		}
		return r
	}
	return fn(&st, n)
}
