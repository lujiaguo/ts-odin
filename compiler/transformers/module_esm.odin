package transformers

// ES module output (TS transformers/module/esnextAnd2015.ts
// transformECMAScriptModule).

import "../ast"
import "../core"
import ef "../emitter"

ESM_Transformer :: struct {
	ctx:                      ^Context,
	options:                  ^core.Compiler_Options,
	inactive:                 bool, // another module transform owns this file
	language_version:         core.Script_Target,
	current_source_file:      ^Node,
	import_require_statements: [2]^Node,
	has_import_require:       bool,
	helper_name_substitutions: map[string]^Node,
	use_helper_substitutions: bool,
	no_substitution:          map[^Node]bool,
}

@(private = "file")
E :: ESM_Transformer

transform_ecmascript_module_create :: proc(ctx: ^Context) -> ^ESM_Transformer {
	t := new(ESM_Transformer)
	t.ctx = ctx
	t.options = ctx.options
	t.language_version = ctx.target
	enable_emit_notification(ctx, .Source_File)
	enable_substitution(ctx, .Identifier)
	add_emit_hook(ctx, esm_on_emit_node, t)
	add_substitute_hook(ctx, esm_on_substitute_node, t)
	return t
}

is_external_module_indicator :: proc(s: ^Node) -> bool {
	if ast.has_syntactic_modifier(s, .Export) { return true }
	#partial switch s.kind {
	case .Import_Declaration, .Export_Assignment, .Export_Declaration:
		return true
	case .Import_Equals_Declaration:
		return s.data.(ast.Declaration).body.kind == .External_Module_Reference
	}
	return false
}

create_empty_exports :: proc() -> ^Node {
	return ef.create_export_declaration(nil, false, ef.create_named_exports(ef.create_node_array(nil)), nil)
}

transform_ecmascript_module_source_file :: proc(t: ^ESM_Transformer, node: ^Node) -> ^Node {
	sf := node.data.(ast.Source_File_Data).file
	if sf.is_declaration_file { return node }
	if !(ast.is_external_module(sf) || core.get_isolated_modules(t.options)) { return node }
	t.current_source_file = node
	t.has_import_require = false
	result: ^Node
	if helpers_decl := create_external_helpers_import_declaration_if_needed(t.ctx, node); helpers_decl != nil {
		statements := make([dynamic]^Node)
		src := list_nodes(node.data.(ast.Source_File_Data).statements)
		offset := copy_prologue(src, &statements, false, Visitor{esm_visitor, t})
		if v := esm_visitor(t, helpers_decl); v != nil { append(&statements, v) }
		append(&statements, ..list_nodes(visit_nodes(node.data.(ast.Source_File_Data).statements, Visitor{esm_visitor, t}, offset)))
		result = ef.update_source_file_statements(node, ef.set_list_range(ef.list_of(statements), node.data.(ast.Source_File_Data).statements))
	} else {
		result = visit_each_child(node, Visitor{esm_visitor, t}, t.ctx)
	}
	ast.add_emit_helpers(result, read_emit_helpers(t.ctx)[:])
	t.current_source_file = nil
	statements := result.data.(ast.Source_File_Data).statements
	if t.has_import_require {
		s := make([dynamic]^Node)
		append(&s, ..statements.nodes)
		i := 0
		for i < len(s) && (ast.is_prologue_directive(s[i]) || .Custom_Prologue in ast.get_emit_flags(s[i])) { i += 1 }
		inject_at_elems(&s, i, t.import_require_statements[0], t.import_require_statements[1])
		result = ef.update_source_file_statements(result, ef.set_list_range(ef.list_of(s), statements))
		statements = result.data.(ast.Source_File_Data).statements
	}
	if !ast.is_external_module(sf) || ctx_module_kind(t.ctx) == .Preserve { return result }
	for s in statements.nodes { if is_external_module_indicator(s) { return result } }
	s := make([dynamic]^Node)
	append(&s, ..statements.nodes)
	append(&s, create_empty_exports())
	return ef.update_source_file_statements(result, ef.set_list_range(ef.list_of(s), statements))
}

ctx_module_kind :: proc(ctx: ^Context) -> core.Module_Kind { return ctx.module_kind }

@(private = "file")
esm_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^E)user
	#partial switch node.kind {
	case .Import_Equals_Declaration:
		return ctx_module_kind(t.ctx) >= .Node16 ? esm_visit_import_equals_declaration(t, node) : nil
	case .Export_Assignment:
		d := node.data.(ast.Statement_Like)
		if d.is_export_equals {
			if ctx_module_kind(t.ctx) == .Preserve {
				return ast.set_original_node(ef.create_expression_statement(ef.create_assignment(
					ef.create_property_access_name(ef.create_identifier("module"), "exports"), d.child)), node)
			}
			return nil
		}
		return node
	case .Export_Declaration:
		return esm_visit_export_declaration(t, rewrite_import_or_export_specifier(t, node))
	case .Import_Declaration:
		return rewrite_import_or_export_specifier(t, node)
	}
	if core.is_true(t.options.rewrite_relative_import_extensions) && ast.get_transform_flags(node) & ast.TF_CONTAINS_DYNAMIC_IMPORT != 0 {
		return esm_rewrite_visitor(t, node)
	}
	return node
}

// esm_rewrite_visitor: rewrite (or shim) the specifiers of dynamic imports.
@(private = "file")
esm_rewrite_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^E)user
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_DYNAMIC_IMPORT == 0 { return node }
	if node.kind == .Call_Expression && node.data.(ast.Call).expression.kind == .Import_Keyword && should_rewrite_or_shim_call(node, t.options) {
		d := node.data.(ast.Call)
		args := make([dynamic]^Node)
		for a, i in d.arguments.nodes {
			append(&args, i == 0 ? rewrite_or_shim_argument(t.ctx, a, t.options) : visit_node(a, Visitor{esm_rewrite_visitor, t}))
		}
		d.arguments = ef.set_list_range(ef.list_of(args), d.arguments)
		return ef.update_node(node, d)
	}
	return visit_each_child(node, Visitor{esm_rewrite_visitor, t}, t.ctx)
}

@(private = "file")
rewrite_import_or_export_specifier :: proc(t: ^E, node: ^Node) -> ^Node {
	if !core.is_true(t.options.rewrite_relative_import_extensions) { return node }
	d := node.data.(ast.Module_Import_Export)
	updated := rewrite_module_specifier(d.module_specifier, t.options)
	if updated == d.module_specifier { return node }
	d.module_specifier = updated
	return ef.update_node(node, d)
}

@(private = "file")
create_require_call :: proc(t: ^E, import_node: ^Node) -> ^Node {
	module_name := get_external_module_name(import_node)
	args := make([dynamic]^Node)
	if module_name != nil && module_name.kind == .String_Literal { append(&args, rewrite_module_specifier(ef.clone_node(module_name), t.options)) }
	if ctx_module_kind(t.ctx) == .Preserve {
		return ef.create_call(ef.create_identifier("require"), nil, ef.list_of(args))
	}
	if !t.has_import_require {
		create_require_name := ef.create_unique_name("_createRequire", {.Optimistic, .File_Level})
		import_statement := ef.create_import_declaration(nil,
			ef.create_import_clause(false, nil, ef.create_named_imports(ef.list1(ef.create_import_specifier(false, ef.create_identifier("createRequire"), create_require_name)))),
			ef.create_string_literal("module"))
		require_helper_name := ef.create_unique_name("__require", {.Optimistic, .File_Level})
		flags := t.language_version >= .ES2015 ? ast.Node_Flags{.Const} : ast.Node_Flags{}
		require_statement := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(
			ef.create_variable_declaration(require_helper_name, nil, nil, ef.create_call(ef.clone_node(create_require_name), nil, ef.list1(
				ef.create_property_access(ef.create_meta_property(.Import_Keyword, ef.create_identifier("meta")), ef.create_identifier("url")))))), flags))
		t.import_require_statements = {import_statement, require_statement}
		t.has_import_require = true
	}
	list := t.import_require_statements[1].data.(ast.Statement_Like).child
	name := list.data.(ast.List_Node).list.nodes[0].data.(ast.Variable_Like).name
	return ef.create_call(ef.clone_node(name), nil, ef.list_of(args))
}

get_external_module_name :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Import_Declaration, .Export_Declaration:
		return node.data.(ast.Module_Import_Export).module_specifier
	case .Import_Equals_Declaration:
		ref := node.data.(ast.Declaration).body
		return ref.kind == .External_Module_Reference ? ref.data.(ast.Single).child : nil
	case .Import_Type:
		return nil
	case .Call_Expression:
		args := node.data.(ast.Call).arguments
		return args != nil && len(args.nodes) > 0 ? args.nodes[0] : nil
	case .Module_Declaration:
		n := node.data.(ast.Declaration).name
		return n.kind == .String_Literal ? n : nil
	}
	return nil
}

@(private = "file")
esm_visit_import_equals_declaration :: proc(t: ^E, node: ^Node) -> ^Node {
	d := node.data.(ast.Declaration)
	flags := t.language_version >= .ES2015 ? ast.Node_Flags{.Const} : ast.Node_Flags{}
	stmt := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(
		ef.create_variable_declaration(ef.clone_node(d.name), nil, nil, create_require_call(t, node))), flags))
	ast.set_original_node(ef.set_text_range(stmt, node), node)
	if ast.has_syntactic_modifier(node, .Export) {
		exp := ef.create_export_declaration(nil, d.is_type_only, ef.create_named_exports(ef.list1(
			ef.create_export_specifier(false, nil, ef.create_identifier(d.name.data.(ast.Identifier).text)))))
		return many_of(stmt, exp)
	}
	return stmt
}

@(private = "file")
esm_visit_export_declaration :: proc(t: ^E, node: ^Node) -> ^Node {
	d := node.data.(ast.Module_Import_Export)
	module_set := t.options.module != nil
	if (module_set && ctx_module_kind(t.ctx) > .ES2015 && t.options.module.? != .ES2015) || d.clause == nil || d.clause.kind != .Namespace_Export || d.module_specifier == nil {
		return node
	}
	old_identifier := d.clause.data.(ast.Single).child
	synth_name := ef.get_generated_name_for_node(old_identifier)
	import_decl := ef.create_import_declaration(nil, ef.create_import_clause(false, nil, ef.create_namespace_import(synth_name)), d.module_specifier, d.attributes)
	ast.set_original_node(import_decl, d.clause)
	export_decl: ^Node
	if module_export_name_text(old_identifier) == "default" {
		export_decl = ef.create_export_default(synth_name)
	} else {
		export_decl = ef.create_export_declaration(nil, false, ef.create_named_exports(ef.list1(ef.create_export_specifier(false, synth_name, old_identifier))))
	}
	ast.set_original_node(export_decl, node)
	return many_of(import_decl, export_decl)
}

@(private = "file")
esm_on_emit_node :: proc(user: rawptr, ctx: ^Context, prev: int, p: ^ef.Printer, hint: Emit_Hint, node: ^Node) {
	t := cast(^E)user
	if t.inactive { ctx_emit_prev(ctx, prev, p, hint, node); return }
	if node.kind == .Source_File {
		t.current_source_file = node
		clear(&t.helper_name_substitutions)
		sf := node.data.(ast.Source_File_Data).file
		t.use_helper_substitutions = (ast.is_external_module(sf) || core.get_isolated_modules(t.options)) && (t.options.import_helpers.? or_else false)
		ctx_emit_prev(ctx, prev, p, hint, node)
		t.use_helper_substitutions = false
		t.current_source_file = nil
		return
	}
	ctx_emit_prev(ctx, prev, p, hint, node)
}

@(private = "file")
esm_on_substitute_node :: proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node_in: ^Node) -> ^Node {
	t := cast(^E)user
	if t.inactive { return ctx_substitute_prev(ctx, prev, hint, node_in) }
	node := ctx_substitute_prev(ctx, prev, hint, node_in)
	if t.no_substitution[node] { return node }
	if node.kind == .Identifier && .Helper_Name in ast.get_emit_flags(node) {
		if t.current_source_file != nil {
			if m := get_external_helpers_module_name(t.current_source_file); m != nil {
				t.no_substitution[node] = true
				return ef.create_property_access(m, node)
			}
		}
		if t.use_helper_substitutions {
			name := ast.identifier_text(node)
			if sub, ok := t.helper_name_substitutions[name]; ok { return sub }
			sub := ef.create_unique_name(name, {.Optimistic, .File_Level})
			t.helper_name_substitutions[name] = sub
			return sub
		}
	}
	return node
}

module_export_name_text :: proc(n: ^Node) -> string {
	#partial switch d in n.data {
	case ast.Identifier: return d.text
	case ast.Literal:    return d.text
	}
	return ""
}
