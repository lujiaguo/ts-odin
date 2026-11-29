package transformers

// CommonJS/AMD/UMD module output (TS transformers/module/module.ts
// transformModule) and the external module info it collects
// (TS transformers/utilities.ts collectExternalModuleInfo).

import "core:fmt"
import "core:strings"
import "../ast"
import "../binder"
import "../checker"
import "../core"
import ef "../emitter"

// ---------------------------------------------------------------------------
// External module info

External_Module_Info :: struct {
	external_imports:                    [dynamic]^Node,
	external_helpers_import_declaration: ^Node,
	export_specifiers:                   map[string][dynamic]^Node,
	exported_bindings:                   map[^Node][dynamic]^Node, // keyed by original node
	exported_names:                      [dynamic]^Node,
	exported_functions:                  [dynamic]^Node,
	export_equals:                       ^Node,
	has_export_stars_to_export_values:   bool,
}

// identifier_name_key: TS IdentifierNameMap.toKey.
identifier_name_key :: proc(name: ^Node) -> string {
	if ast.is_generated_identifier(name) || ast.is_generated_private_identifier(name) {
		ag := name.emit_node.auto_generate
		base: string
		if ag.kind == .Node {
			node := get_node_for_generated_name(name)
			if ef.is_member_name(node) && node != name {
				base = identifier_name_key(node)
			} else {
				base = fmt.aprintf("(generated@%d)", binder.get_node_id(node))
			}
		} else {
			base = fmt.aprintf("(auto@%d)", ag.id)
		}
		return strings.concatenate({ag.prefix, base, ag.suffix})
	}
	text := ast.identifier_text(name)
	if name.kind == .Private_Identifier { return text[1:] }
	return text
}

get_node_for_generated_name :: proc(name: ^Node) -> ^Node {
	if name.emit_node != nil && name.emit_node.auto_generate != nil && name.emit_node.auto_generate.kind == .Node {
		id := name.emit_node.auto_generate.id
		node := name
		original := node.original
		for original != nil {
			ag := original.emit_node != nil ? original.emit_node.auto_generate : nil
			if (original.kind == .Identifier || original.kind == .Private_Identifier) && ag != nil && ag.kind == .Node && ag.id != id {
				break
			}
			node = original
			if ag == nil && !(original.kind == .Identifier || original.kind == .Private_Identifier) { break }
			original = node.original
		}
		return node
	}
	return name
}

original_key :: proc(n: ^Node) -> ^Node { return ast.get_original_node(n) }

get_namespace_declaration_node :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Import_Declaration:
		clause := node.data.(ast.Module_Import_Export).clause
		if clause != nil {
			nb := clause.data.(ast.Pair).second
			if nb != nil && nb.kind == .Namespace_Import { return nb }
		}
	case .Import_Equals_Declaration:
		return node
	case .Export_Declaration:
		clause := node.data.(ast.Module_Import_Export).clause
		if clause != nil && clause.kind == .Namespace_Export { return clause }
	}
	return nil
}

is_default_import :: proc(node: ^Node) -> bool {
	if node.kind != .Import_Declaration { return false }
	clause := node.data.(ast.Module_Import_Export).clause
	return clause != nil && clause.data.(ast.Pair).first != nil
}

@(private = "file")
is_named_default_reference :: proc(e: ^Node) -> bool {
	d := e.data.(ast.Pair)
	n := d.first != nil ? d.first : d.second
	return module_export_name_text(n) == "default"
}

@(private = "file")
contains_default_reference :: proc(node: ^Node) -> bool {
	if node == nil || (node.kind != .Named_Imports && node.kind != .Named_Exports) { return false }
	for e in list_nodes(node.data.(ast.List_Node).list) { if is_named_default_reference(e) { return true } }
	return false
}

get_export_needs_import_star_helper :: proc(node: ^Node) -> bool { return get_namespace_declaration_node(node) != nil }

get_import_needs_import_star_helper :: proc(node: ^Node) -> bool {
	if get_namespace_declaration_node(node) != nil { return true }
	clause := node.data.(ast.Module_Import_Export).clause
	if clause == nil { return false }
	bindings := clause.data.(ast.Pair).second
	if bindings == nil || bindings.kind != .Named_Imports { return false }
	elements := list_nodes(bindings.data.(ast.List_Node).list)
	default_ref_count := 0
	for b in elements { if is_named_default_reference(b) { default_ref_count += 1 } }
	return (default_ref_count > 0 && default_ref_count != len(elements)) || (len(elements) - default_ref_count != 0 && is_default_import(node))
}

get_import_needs_import_default_helper :: proc(node: ^Node) -> bool {
	if get_import_needs_import_star_helper(node) { return false }
	if is_default_import(node) { return true }
	clause := node.data.(ast.Module_Import_Export).clause
	if clause == nil { return false }
	nb := clause.data.(ast.Pair).second
	return nb != nil && nb.kind == .Named_Imports && contains_default_reference(nb)
}

collect_external_module_info :: proc(ctx: ^Context, source_file: ^Node) -> ^External_Module_Info {
	info := new(External_Module_Info)
	resolver := ctx.resolver
	unique_exports := make(map[string]bool)
	has_export_default := false
	has_import_star, has_import_default := false, false
	add_binding :: proc(info: ^External_Module_Info, key: ^Node, value: ^Node) {
		k := original_key(key)
		if !(k in info.exported_bindings) { info.exported_bindings[k] = make([dynamic]^Node) }
		append(&info.exported_bindings[k], value)
	}
	add_exported_function :: proc(info: ^External_Module_Info, node: ^Node, name: ^Node, is_default: bool, unique_exports: ^map[string]bool, has_export_default: ^bool) {
		orig := ast.get_original_node(node)
		found := false
		for f in info.exported_functions { if f == orig { found = true; break } }
		if !found { append(&info.exported_functions, orig) }
		if is_default {
			if !has_export_default^ {
				add_binding(info, node, name != nil ? name : ef.get_declaration_name(node))
				has_export_default^ = true
			}
		} else {
			n := name != nil ? name : ast.node_name(node)
			text := module_export_name_text(n)
			if !unique_exports[text] {
				add_binding(info, node, n)
				unique_exports[text] = true
			}
		}
	}
	add_exported_names_for_export_declaration :: proc(info: ^External_Module_Info, resolver: ^checker.Checker, node: ^Node, unique_exports: ^map[string]bool, has_export_default: ^bool) {
		d := node.data.(ast.Module_Import_Export)
		for specifier in list_nodes(d.clause.data.(ast.List_Node).list) {
			sd := specifier.data.(ast.Pair)
			spec_name := sd.second
			text := module_export_name_text(spec_name)
			if unique_exports[text] { continue }
			name := sd.first != nil ? sd.first : sd.second
			if name.kind != .String_Literal {
				if d.module_specifier == nil {
					key := identifier_name_key(name)
					if !(key in info.export_specifiers) { info.export_specifiers[key] = make([dynamic]^Node) }
					append(&info.export_specifiers[key], specifier)
				}
				decl := checker.resolver_get_referenced_import_declaration(resolver, name)
				if decl == nil { decl = checker.resolver_get_referenced_value_declaration(resolver, name) }
				if decl != nil {
					if decl.kind == .Function_Declaration {
						add_exported_function(info, decl, spec_name, module_export_name_text(spec_name) == "default", unique_exports, has_export_default)
						continue
					}
					add_binding(info, decl, spec_name)
				}
			}
			unique_exports[text] = true
			append(&info.exported_names, spec_name)
		}
	}
	for node in list_nodes(source_file.data.(ast.Source_File_Data).statements) {
		#partial switch node.kind {
		case .Import_Declaration:
			append(&info.external_imports, node)
			if !has_import_star && get_import_needs_import_star_helper(node) { has_import_star = true }
			if !has_import_default && get_import_needs_import_default_helper(node) { has_import_default = true }
		case .Import_Equals_Declaration:
			if node.data.(ast.Declaration).body.kind == .External_Module_Reference { append(&info.external_imports, node) }
		case .Export_Declaration:
			d := node.data.(ast.Module_Import_Export)
			if d.module_specifier != nil {
				append(&info.external_imports, node)
				if d.clause == nil {
					info.has_export_stars_to_export_values = true
				} else if d.clause.kind == .Named_Exports {
					add_exported_names_for_export_declaration(info, resolver, node, &unique_exports, &has_export_default)
					has_import_default ||= contains_default_reference(d.clause)
				} else {
					has_import_star = true
					name := d.clause.data.(ast.Single).child
					text := module_export_name_text(name)
					if !unique_exports[text] {
						add_binding(info, node, name)
						unique_exports[text] = true
						append(&info.exported_names, name)
					}
				}
			} else {
				add_exported_names_for_export_declaration(info, resolver, node, &unique_exports, &has_export_default)
			}
		case .Export_Assignment:
			if node.data.(ast.Statement_Like).is_export_equals && info.export_equals == nil { info.export_equals = node }
		case .Variable_Statement:
			if ast.has_syntactic_modifier(node, .Export) {
				list := node.data.(ast.Statement_Like).child
				for decl in list_nodes(list.data.(ast.List_Node).list) {
					collect_exported_variable_info(info, decl, &unique_exports)
				}
			}
		case .Function_Declaration:
			if ast.has_syntactic_modifier(node, .Export) {
				add_exported_function(info, node, nil, ast.has_syntactic_modifier(node, .Default), &unique_exports, &has_export_default)
			}
		case .Class_Declaration:
			if ast.has_syntactic_modifier(node, .Export) {
				if ast.has_syntactic_modifier(node, .Default) {
					if !has_export_default {
						add_binding(info, node, ef.get_declaration_name(node))
						has_export_default = true
					}
				} else {
					name := node.data.(ast.Class_Like).name
					if name != nil && !unique_exports[ast.identifier_text(name)] {
						add_binding(info, node, name)
						unique_exports[ast.identifier_text(name)] = true
						append(&info.exported_names, name)
					}
				}
			}
		}
	}
	info.external_helpers_import_declaration = create_external_helpers_import_declaration_if_needed(ctx, source_file, info.has_export_stars_to_export_values, has_import_star, has_import_default)
	if info.external_helpers_import_declaration != nil { inject_at(&info.external_imports, 0, info.external_helpers_import_declaration) }
	return info
}

@(private = "file")
collect_exported_variable_info :: proc(info: ^External_Module_Info, decl: ^Node, unique_exports: ^map[string]bool) {
	name := decl.data.(ast.Variable_Like).name
	if ast.is_binding_pattern(name) {
		for e in list_nodes(name.data.(ast.List_Node).list) {
			if e.kind != .Omitted_Expression { collect_exported_variable_info(info, e, unique_exports) }
		}
	} else if !ast.is_generated_identifier(name) {
		text := ast.identifier_text(name)
		if !unique_exports[text] {
			unique_exports[text] = true
			append(&info.exported_names, name)
			if .Local_Name in ast.get_emit_flags(name) {
				k := original_key(decl)
				if !(k in info.exported_bindings) { info.exported_bindings[k] = make([dynamic]^Node) }
				append(&info.exported_bindings[k], name)
			}
		}
	}
}

// ---------------------------------------------------------------------------
// Transformer

CJS_Transformer :: struct {
	ctx:                 ^Context,
	options:             ^core.Compiler_Options,
	resolver:            ^checker.Checker,
	inactive:                 bool, // another module transform owns this file
	language_version:    core.Script_Target,
	module_kind:         core.Module_Kind,
	module_info_map:     map[^Node]^External_Module_Info,
	current_source_file: ^Node,
	current_module_info: ^External_Module_Info,
	no_substitution:     map[^Node]bool,
	need_umd_dynamic_import_helper: bool,
}

@(private = "file")
M :: CJS_Transformer

transform_module_create :: proc(ctx: ^Context) -> ^CJS_Transformer {
	t := new(CJS_Transformer)
	t.ctx = ctx
	t.options = ctx.options
	t.resolver = ctx.resolver
	t.language_version = ctx.target
	t.module_kind = ctx.module_kind
	add_substitute_hook(ctx, cjs_on_substitute_node, t)
	add_emit_hook(ctx, cjs_on_emit_node, t)
	enable_substitution(ctx, .Call_Expression)
	enable_substitution(ctx, .Tagged_Template_Expression)
	enable_substitution(ctx, .Identifier)
	enable_substitution(ctx, .Binary_Expression)
	enable_substitution(ctx, .Shorthand_Property_Assignment)
	enable_emit_notification(ctx, .Source_File)
	return t
}

is_common_js_containing_module_kind :: proc(k: core.Module_Kind) -> bool {
	return k == .CommonJS || k == .Node16 || k == .Node18 || k == .Node20 || k == .NodeNext
}

is_effective_external_module :: proc(sf: ^ast.Source_File, options: ^core.Compiler_Options) -> bool {
	return ast.is_external_module(sf) || (is_common_js_containing_module_kind(core.get_emit_module_kind(options)) && sf.common_js_module_indicator != nil)
}

transform_module_source_file :: proc(t: ^M, node: ^Node) -> ^Node {
	sf := node.data.(ast.Source_File_Data).file
	if sf.is_declaration_file || !(is_effective_external_module(sf, t.options) || ast.get_transform_flags(node) & ast.TF_CONTAINS_DYNAMIC_IMPORT != 0) {
		return node
	}
	t.current_source_file = node
	t.current_module_info = collect_external_module_info(t.ctx, node)
	t.module_info_map[ast.get_original_node(node)] = t.current_module_info
	updated: ^Node
	#partial switch t.module_kind {
	case .AMD: updated = transform_amd_module(t, node)
	case .UMD: updated = transform_umd_module(t, node)
	case:      updated = transform_common_js_module(t, node)
	}
	t.current_source_file = nil
	t.current_module_info = nil
	t.need_umd_dynamic_import_helper = false
	return updated
}

@(private = "file")
current_sf :: proc(t: ^M) -> ^ast.Source_File { return t.current_source_file.data.(ast.Source_File_Data).file }

@(private = "file")
should_emit_underscore_underscore_es_module :: proc(t: ^M) -> bool {
	sf := current_sf(t)
	if sf.is_js && sf.common_js_module_indicator != nil && sf.external_module_indicator == nil { return false }
	return t.current_module_info.export_equals == nil && ast.is_external_module(sf)
}

@(private = "file")
append_exported_names_statements :: proc(t: ^M, statements: ^[dynamic]^Node, chunked: bool) {
	names := t.current_module_info.exported_names[:]
	if len(names) == 0 { return }
	chunk := chunked ? 50 : len(names)
	for i := 0; i < len(names); i += chunk {
		prev := ef.create_void_zero()
		for next_id in names[i:min(i + chunk, len(names))] {
			if next_id.kind == .String_Literal {
				prev = ef.create_assignment(ef.create_element_access(ef.create_identifier("exports"), ef.create_string_literal(next_id.data.(ast.Literal).text)), prev)
			} else {
				prev = ef.create_assignment(ef.create_property_access(ef.create_identifier("exports"), ef.create_identifier(ast.identifier_text(next_id))), prev)
			}
		}
		append(statements, ef.create_expression_statement(prev))
	}
}

@(private = "file")
transform_common_js_module :: proc(t: ^M, node: ^Node) -> ^Node {
	start_lexical_environment(t.ctx)
	statements := make([dynamic]^Node)
	sf := current_sf(t)
	ensure_use_strict := core.get_strict_option_value(t.options, t.options.always_strict) || ast.is_external_module(sf)
	src := list_nodes(node.data.(ast.Source_File_Data).statements)
	statement_offset := copy_prologue(src, &statements, ensure_use_strict && !sf.is_json, Visitor{top_level_visitor, t})
	if should_emit_underscore_underscore_es_module(t) { append(&statements, create_underscore_underscore_es_module()) }
	append_exported_names_statements(t, &statements, true)
	for f in t.current_module_info.exported_functions {
		append_exports_of_hoisted_declaration(t, &statements, f)
	}
	if h := visit_node(t.current_module_info.external_helpers_import_declaration, Visitor{top_level_visitor, t}); h != nil {
		append(&statements, h)
	}
	append(&statements, ..list_nodes(visit_nodes(node.data.(ast.Source_File_Data).statements, Visitor{top_level_visitor, t}, statement_offset)))
	add_export_equals_if_needed(t, &statements, false)
	decls := end_lexical_environment(t.ctx)
	insert_statements_after_standard_prologue(&statements, decls[:])
	updated := ef.update_source_file_statements(node, ef.set_list_range(ef.list_of(statements), node.data.(ast.Source_File_Data).statements))
	ast.add_emit_helpers(updated, read_emit_helpers(t.ctx)[:])
	return updated
}

@(private = "file")
collect_asynchronous_dependencies :: proc(t: ^M, node: ^Node, include_non_amd: bool) -> (aliased, unaliased, import_alias_names: [dynamic]^Node) {
	sf := current_sf(t)
	for dep in sf.amd_dependencies {
		if dep.name != "" {
			append(&aliased, ef.create_string_literal(dep.path))
			append(&import_alias_names, ef.create_parameter(nil, nil, ef.create_identifier(dep.name)))
		} else {
			append(&unaliased, ef.create_string_literal(dep.path))
		}
	}
	for import_node in t.current_module_info.external_imports {
		external_module_name := get_external_module_name_literal(import_node, t.resolver)
		import_alias_name := get_local_name_for_external_import(import_node, sf)
		if external_module_name != nil {
			if include_non_amd && import_alias_name != nil {
				ast.set_emit_flags(import_alias_name, ast.get_emit_flags(import_alias_name) + {.No_Substitution})
				append(&aliased, external_module_name)
				append(&import_alias_names, ef.create_parameter(nil, nil, import_alias_name))
			} else {
				append(&unaliased, external_module_name)
			}
		}
	}
	return
}

@(private = "file")
string_list :: proc(a: ..string) -> [dynamic]^Node {
	r := make([dynamic]^Node)
	for s in a { append(&r, ef.create_string_literal(s)) }
	return r
}

@(private = "file")
transform_amd_module :: proc(t: ^M, node: ^Node) -> ^Node {
	define := ef.create_identifier("define")
	sf := current_sf(t)
	module_name := sf.module_name != "" ? ef.create_string_literal(sf.module_name) : nil
	aliased, unaliased, import_alias_names := collect_asynchronous_dependencies(t, node, true)
	args := make([dynamic]^Node)
	if module_name != nil { append(&args, module_name) }
	if sf.is_json {
		append(&args, ef.create_array_literal(ef.create_node_array(nil)))
		stmts := list_nodes(node.data.(ast.Source_File_Data).statements)
		append(&args, len(stmts) > 0 ? stmts[0].data.(ast.Single).child : ef.create_object_literal(ef.create_node_array(nil)))
	} else {
		deps := string_list("require", "exports")
		append(&deps, ..aliased[:])
		append(&deps, ..unaliased[:])
		append(&args, ef.create_array_literal(ef.list_of(deps)))
		params := make([dynamic]^Node)
		append(&params, ef.create_parameter_name("require"), ef.create_parameter_name("exports"))
		append(&params, ..import_alias_names[:])
		append(&args, ef.create_function_expression(nil, nil, nil, nil, ef.list_of(params), nil, transform_asynchronous_module_body(t, node)))
	}
	stmt := ef.create_expression_statement(ef.create_call(define, nil, ef.list_of(args)))
	updated := ef.update_source_file_statements(node, ef.set_list_range(ef.list1(stmt), node.data.(ast.Source_File_Data).statements))
	ast.add_emit_helpers(updated, read_emit_helpers(t.ctx)[:])
	return updated
}

@(private = "file")
transform_umd_module :: proc(t: ^M, node: ^Node) -> ^Node {
	aliased, unaliased, import_alias_names := collect_asynchronous_dependencies(t, node, false)
	sf := current_sf(t)
	module_name := sf.module_name != "" ? ef.create_string_literal(sf.module_name) : nil
	id :: ef.create_identifier
	v_decl := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(ef.create_variable_declaration(id("v"), nil, nil,
		ef.create_call(id("factory"), nil, ef.lists(id("require"), id("exports")))))))
	set_exports := ast.set_emit_flags(ef.create_if(ef.create_strict_inequality(id("v"), id("undefined")),
		ef.create_expression_statement(ef.create_assignment(ef.create_property_access_name(id("module"), "exports"), id("v")))), {.Single_Line})
	define_args := make([dynamic]^Node)
	if module_name != nil { append(&define_args, module_name) }
	deps := string_list("require", "exports")
	append(&deps, ..aliased[:])
	append(&deps, ..unaliased[:])
	append(&define_args, ef.create_array_literal(ef.list_of(deps)), id("factory"))
	umd_body := ef.create_block(ef.list1(ef.create_if(
		ef.create_logical_and(ef.create_type_check(id("module"), "object"), ef.create_type_check(ef.create_property_access_name(id("module"), "exports"), "object")),
		ef.create_block(ef.lists(v_decl, set_exports)),
		ef.create_if(ef.create_logical_and(ef.create_type_check(id("define"), "function"), ef.create_property_access_name(id("define"), "amd")),
			ef.create_block(ef.list1(ef.create_expression_statement(ef.create_call(id("define"), nil, ef.list_of(define_args)))))))), true)
	umd_header := ef.create_function_expression(nil, nil, nil, nil, ef.list1(ef.create_parameter_name("factory")), nil, umd_body)
	params := make([dynamic]^Node)
	append(&params, ef.create_parameter_name("require"), ef.create_parameter_name("exports"))
	append(&params, ..import_alias_names[:])
	stmt := ef.create_expression_statement(ef.create_call(umd_header, nil, ef.list1(
		ef.create_function_expression(nil, nil, nil, nil, ef.list_of(params), nil, transform_asynchronous_module_body(t, node)))))
	updated := ef.update_source_file_statements(node, ef.set_list_range(ef.list1(stmt), node.data.(ast.Source_File_Data).statements))
	ast.add_emit_helpers(updated, read_emit_helpers(t.ctx)[:])
	return updated
}

@(private = "file")
get_amd_import_expression_for_import :: proc(t: ^M, node: ^Node) -> ^Node {
	if node.kind == .Import_Equals_Declaration || node.kind == .Export_Declaration || get_external_module_name_literal(node, t.resolver) == nil { return nil }
	name := get_local_name_for_external_import(node, current_sf(t))
	expr := get_helper_expression_for_import(t, node, name)
	if expr == name { return nil }
	return ef.create_expression_statement(ef.create_assignment(name, expr))
}

@(private = "file")
DYNAMIC_IMPORT_UMD_HELPER := ast.Emit_Helper{
	name = "typescript:dynamicimport-sync-require",
	scoped = true,
	text = `
            var __syncRequire = typeof module === "object" && typeof module.exports === "object";`,
}

@(private = "file")
transform_asynchronous_module_body :: proc(t: ^M, node: ^Node) -> ^Node {
	start_lexical_environment(t.ctx)
	statements := make([dynamic]^Node)
	src := list_nodes(node.data.(ast.Source_File_Data).statements)
	statement_offset := copy_prologue(src, &statements, true, Visitor{top_level_visitor, t})
	if should_emit_underscore_underscore_es_module(t) { append(&statements, create_underscore_underscore_es_module()) }
	append_exported_names_statements(t, &statements, false)
	for f in t.current_module_info.exported_functions { append_exports_of_hoisted_declaration(t, &statements, f) }
	if h := visit_node(t.current_module_info.external_helpers_import_declaration, Visitor{top_level_visitor, t}); h != nil {
		append(&statements, h)
	}
	if t.module_kind == .AMD {
		for imp in t.current_module_info.external_imports {
			if s := get_amd_import_expression_for_import(t, imp); s != nil { append(&statements, s) }
		}
	}
	append(&statements, ..list_nodes(visit_nodes(node.data.(ast.Source_File_Data).statements, Visitor{top_level_visitor, t}, statement_offset)))
	add_export_equals_if_needed(t, &statements, true)
	decls := end_lexical_environment(t.ctx)
	insert_statements_after_standard_prologue(&statements, decls[:])
	body := ef.create_block(ef.list_of(statements), true)
	if t.need_umd_dynamic_import_helper { ast.add_emit_helper(body, &DYNAMIC_IMPORT_UMD_HELPER) }
	return body
}

@(private = "file")
add_export_equals_if_needed :: proc(t: ^M, statements: ^[dynamic]^Node, emit_as_return: bool) {
	ee := t.current_module_info.export_equals
	if ee == nil { return }
	expression_result := visit_node(ee.data.(ast.Statement_Like).child, Visitor{cjs_visitor, t})
	if expression_result == nil { return }
	if emit_as_return {
		s := ef.create_return(expression_result)
		ef.set_text_range(s, ee)
		ast.set_emit_flags(s, ast.EF_NO_TOKEN_SOURCE_MAPS + ast.EF_NO_COMMENTS)
		append(statements, s)
	} else {
		s := ef.create_expression_statement(ef.create_assignment(ef.create_property_access_name(ef.create_identifier("module"), "exports"), expression_result))
		ef.set_text_range(s, ee)
		ast.set_emit_flags(s, ast.EF_NO_COMMENTS)
		append(statements, s)
	}
}

// ---------------------------------------------------------------------------
// Visitors

@(private = "file")
top_level_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^M)user
	#partial switch node.kind {
	case .Import_Declaration:        return visit_top_level_import_declaration(t, node)
	case .Import_Equals_Declaration: return visit_top_level_import_equals_declaration(t, node)
	case .Export_Declaration:        return visit_top_level_export_declaration(t, node)
	case .Export_Assignment:         return visit_top_level_export_assignment(t, node)
	}
	return top_level_nested_visitor(user, node)
}

@(private = "file")
tlnv :: proc(t: ^M) -> Visitor { return Visitor{top_level_nested_visitor, t} }
@(private = "file")
cv :: proc(t: ^M) -> Visitor { return Visitor{cjs_visitor, t} }
@(private = "file")
dv :: proc(t: ^M) -> Visitor { return Visitor{discarded_value_visitor, t} }

@(private = "file")
top_level_nested_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^M)user
	#partial switch node.kind {
	case .Variable_Statement:    return visit_variable_statement(t, node)
	case .Function_Declaration:  return visit_function_declaration(t, node)
	case .Class_Declaration:     return visit_class_declaration(t, node)
	case .For_Statement:         return visit_for_statement(t, node, true)
	case .For_In_Statement, .For_Of_Statement: return visit_for_in_or_of_statement(t, node)
	case .Do_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.first = visit_iteration_body(d.first, tlnv(t), t.ctx)
		nd.second = visit_node(d.second, cv(t))
		return ef.update_node(node, nd)
	case .While_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.first = visit_node(d.first, cv(t))
		nd.second = visit_iteration_body(d.second, tlnv(t), t.ctx)
		return ef.update_node(node, nd)
	case .Labeled_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.second = visit_node(d.second, tlnv(t), .Block)
		if nd.second == nil { nd.second = ef.set_text_range(ef.create_empty_statement(), d.second) }
		return ef.update_node(node, nd)
	case .With_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.first = visit_node(d.first, cv(t))
		nd.second = visit_node(d.second, tlnv(t), .Block)
		return ef.update_node(node, nd)
	case .If_Statement:
		d := node.data.(ast.Triple)
		nd := d
		nd.first = visit_node(d.first, cv(t))
		nd.second = visit_node(d.second, tlnv(t), .Block)
		if nd.second == nil { nd.second = ef.create_block(ef.create_node_array(nil)) }
		nd.third = visit_node(d.third, tlnv(t), .Block)
		return ef.update_node(node, nd)
	case .Switch_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.first = visit_node(d.first, cv(t))
		nd.second = visit_node(d.second, tlnv(t))
		return ef.update_node(node, nd)
	case .Case_Block:
		d := node.data.(ast.List_Node)
		nd := d
		nd.list = visit_nodes(d.list, tlnv(t))
		return ef.update_node(node, nd)
	case .Case_Clause:
		d := node.data.(ast.Case_Clause)
		nd := d
		nd.expression = visit_node(d.expression, cv(t))
		nd.statements = visit_nodes(d.statements, tlnv(t))
		return ef.update_node(node, nd)
	case .Default_Clause, .Try_Statement, .Block:
		return visit_each_child(node, tlnv(t), t.ctx)
	case .Catch_Clause:
		d := node.data.(ast.Pair)
		nd := d
		nd.second = visit_node(d.second, tlnv(t))
		return ef.update_node(node, nd)
	}
	return cjs_visitor(user, node)
}

@(private = "file")
cjs_visitor :: proc(user: rawptr, node: ^Node) -> ^Node { return visitor_worker(cast(^M)user, node, false) }

@(private = "file")
discarded_value_visitor :: proc(user: rawptr, node: ^Node) -> ^Node { return visitor_worker(cast(^M)user, node, true) }

@(private = "file")
visitor_worker :: proc(t: ^M, node: ^Node, value_is_discarded: bool) -> ^Node {
	if ast.get_transform_flags(node) & (ast.TF_CONTAINS_DYNAMIC_IMPORT | ast.TF_CONTAINS_DESTRUCTURING_ASSIGNMENT | ast.TF_CONTAINS_UPDATE_EXPRESSION_FOR_IDENTIFIER) == 0 {
		return node
	}
	#partial switch node.kind {
	case .For_Statement:
		return visit_for_statement(t, node, false)
	case .Expression_Statement:
		return ef.update_node(node, ast.Single{child = visit_node(node.data.(ast.Single).child, dv(t))})
	case .Parenthesized_Expression, .Partially_Emitted_Expression:
		d := node.data.(ast.Single)
		nd := d
		nd.child = visit_node(d.child, value_is_discarded ? dv(t) : cv(t))
		return ef.update_node(node, nd)
	case .Call_Expression:
		if is_import_call(node) && should_transform_import_call(t) {
			return visit_import_call_expression(t, node)
		}
	case .Binary_Expression:
		if is_destructuring_assignment(node) { return visit_destructuring_assignment(t, node, value_is_discarded) }
	case .Prefix_Unary_Expression, .Postfix_Unary_Expression:
		return visit_pre_or_postfix_unary_expression(t, node, value_is_discarded)
	}
	return visit_each_child(node, cv(t), t.ctx)
}

is_import_call :: proc(n: ^Node) -> bool {
	return n.kind == .Call_Expression && n.data.(ast.Call).expression.kind == .Import_Keyword
}

@(private = "file")
should_transform_import_call :: proc(t: ^M) -> bool {
	// TS emitHost.shouldTransformImportCall: CommonJS-family output transforms import().
	#partial switch t.module_kind {
	case .Node16, .Node18, .Node20, .NodeNext:
		fname := current_sf(t).file_name
		return !(strings.has_suffix(fname, ".mts") || strings.has_suffix(fname, ".mjs"))
	case .Preserve, .ES2015, .ES2020, .ES2022, .ESNext:
		return false
	}
	return true
}

@(private = "file")
destructuring_needs_flattening :: proc(t: ^M, node: ^Node) -> bool {
	#partial switch node.kind {
	case .Object_Literal_Expression:
		for elem in list_nodes(node.data.(ast.List_Node).list) {
			#partial switch elem.kind {
			case .Property_Assignment:
				if destructuring_needs_flattening(t, elem.data.(ast.Variable_Like).initializer) { return true }
			case .Shorthand_Property_Assignment:
				if destructuring_needs_flattening(t, elem.data.(ast.Variable_Like).name) { return true }
			case .Spread_Assignment:
				if destructuring_needs_flattening(t, elem.data.(ast.Single).child) { return true }
			case:
				return false
			}
		}
	case .Array_Literal_Expression:
		for elem in list_nodes(node.data.(ast.List_Node).list) {
			e := elem.kind == .Spread_Element ? elem.data.(ast.Single).child : elem
			if destructuring_needs_flattening(t, e) { return true }
		}
	case .Identifier:
		return len(get_exports(t, node)) > (.Export_Name in ast.get_emit_flags(node) ? 1 : 0)
	}
	return false
}

@(private = "file")
visit_destructuring_assignment :: proc(t: ^M, node: ^Node, value_is_discarded: bool) -> ^Node {
	if destructuring_needs_flattening(t, node.data.(ast.Binary).left) {
		return flatten_destructuring_assignment(node, cv(t), t.ctx, .All, !value_is_discarded, create_all_export_expressions, t)
	}
	return visit_each_child(node, cv(t), t.ctx)
}

@(private = "file")
visit_for_statement :: proc(t: ^M, node: ^Node, is_top_level: bool) -> ^Node {
	d := node.data.(ast.For_Like)
	if is_top_level && d.initializer != nil && d.initializer.kind == .Variable_Declaration_List && d.initializer.flags & ast.BLOCK_SCOPED_FLAGS == {} {
		export_statements := make([dynamic]^Node)
		append_exports_of_variable_declaration_list(t, &export_statements, d.initializer, false)
		if len(export_statements) > 0 {
			statements := make([dynamic]^Node)
			var_decl_list := visit_node(d.initializer, dv(t))
			append(&statements, ef.create_variable_statement(nil, var_decl_list))
			append(&statements, ..export_statements[:])
			nd := d
			nd.initializer = nil
			nd.condition = visit_node(d.condition, cv(t))
			nd.incrementor = visit_node(d.incrementor, dv(t))
			nd.statement = visit_iteration_body(d.statement, tlnv(t), t.ctx)
			append(&statements, ef.update_node(node, nd))
			return many(statements)
		}
	}
	nd := d
	nd.initializer = visit_node(d.initializer, dv(t))
	nd.condition = visit_node(d.condition, cv(t))
	nd.incrementor = visit_node(d.incrementor, dv(t))
	nd.statement = visit_iteration_body(d.statement, is_top_level ? tlnv(t) : cv(t), t.ctx)
	return ef.update_node(node, nd)
}

@(private = "file")
visit_for_in_or_of_statement :: proc(t: ^M, node: ^Node) -> ^Node {
	d := node.data.(ast.For_Like)
	if d.initializer.kind == .Variable_Declaration_List && d.initializer.flags & ast.BLOCK_SCOPED_FLAGS == {} {
		export_statements := make([dynamic]^Node)
		append_exports_of_variable_declaration_list(t, &export_statements, d.initializer, true)
		if node.kind == .For_Of_Statement || len(export_statements) > 0 {
			nd := d
			nd.initializer = visit_node(d.initializer, dv(t))
			nd.condition = visit_node(d.condition, cv(t))
			body := visit_iteration_body(d.statement, tlnv(t), t.ctx)
			if len(export_statements) > 0 {
				if body.kind == .Block {
					s := make([dynamic]^Node)
					append(&s, ..export_statements[:])
					append(&s, ..list_nodes(statements_of(body)))
					body = ef.update_block(body, ef.list_of(s))
				} else {
					append(&export_statements, body)
					body = ef.create_block(ef.list_of(export_statements), true)
				}
			}
			nd.statement = body
			return ef.update_node(node, nd)
		}
	}
	nd := d
	nd.initializer = visit_node(d.initializer, dv(t))
	nd.condition = visit_node(d.condition, cv(t))
	nd.statement = visit_iteration_body(d.statement, tlnv(t), t.ctx)
	return ef.update_node(node, nd)
}

@(private = "file")
is_declaration_name_of_enum_or_namespace :: proc(node: ^Node) -> bool {
	parse := ast.get_parse_tree_node(node)
	if parse != nil && parse.parent != nil {
		#partial switch parse.parent.kind {
		case .Enum_Declaration, .Module_Declaration:
			return parse == parse.parent.data.(ast.Declaration).name
		}
	}
	return false
}

@(private = "file")
visit_pre_or_postfix_unary_expression :: proc(t: ^M, node: ^Node, value_is_discarded: bool) -> ^Node {
	d := node.data.(ast.Single)
	operand := d.child
	if (d.op == .Plus_Plus_Token || d.op == .Minus_Minus_Token) && operand.kind == .Identifier && !ast.is_generated_identifier(operand) &&
	   .Local_Name not_in ast.get_emit_flags(operand) && !is_declaration_name_of_enum_or_namespace(operand) {
		exported_names := get_exports(t, operand)
		if len(exported_names) > 0 {
			temp: ^Node
			expression := visit_node(operand, cv(t))
			nd := d
			nd.child = expression
			expression = ef.update_node(node, nd)
			if node.kind == .Postfix_Unary_Expression {
				if !value_is_discarded {
					temp = ef.create_temp_variable(hoist_temp, t.ctx)
					expression = ef.set_text_range(ef.create_assignment(temp, expression), node)
				}
				expression = ef.set_text_range(ef.create_comma(expression, ef.clone_node(operand)), node)
			}
			for export_name in exported_names {
				t.no_substitution[expression] = true
				expression = ef.set_text_range(create_export_expression(export_name, expression), node)
			}
			if temp != nil {
				t.no_substitution[expression] = true
				expression = ef.set_text_range(ef.create_comma(expression, temp), node)
			}
			return expression
		}
	}
	return visit_each_child(node, cv(t), t.ctx)
}

@(private = "file")
visit_import_call_expression :: proc(t: ^M, node: ^Node) -> ^Node {
	if t.module_kind == .None && t.language_version >= .ES2020 { return visit_each_child(node, cv(t), t.ctx) }
	external_module_name := get_external_module_name_literal(node, t.resolver)
	args := node.data.(ast.Call).arguments
	first_argument := len(list_nodes(args)) > 0 ? visit_node(args.nodes[0], cv(t)) : nil
	argument := first_argument
	if external_module_name != nil && (first_argument == nil || first_argument.kind != .String_Literal || first_argument.data.(ast.Literal).text != external_module_name.data.(ast.Literal).text) {
		argument = external_module_name
	} else if first_argument != nil && should_rewrite_or_shim_call(ast.get_original_node(node), t.options) {
		argument = first_argument.kind == .String_Literal ? rewrite_module_specifier(first_argument, t.options) : create_rewrite_relative_import_extensions_helper(t.ctx, first_argument)
	}
	contains_lexical_this := ast.get_transform_flags(node) & ast.TF_CONTAINS_LEXICAL_THIS != 0
	if m, ok := t.options.module.?; ok {
		#partial switch m {
		case .AMD: return create_import_call_expression_amd(t, argument, contains_lexical_this)
		case .UMD: return create_import_call_expression_umd(t, argument != nil ? argument : ef.create_void_zero(), contains_lexical_this)
		}
	}
	return create_import_call_expression_common_js(t, argument)
}

@(private = "file")
create_import_call_expression_umd :: proc(t: ^M, arg: ^Node, contains_lexical_this: bool) -> ^Node {
	t.need_umd_dynamic_import_helper = true
	if is_simple_copiable_expression(arg) {
		arg_clone: ^Node
		if ast.is_generated_identifier(arg) {
			arg_clone = arg
		} else if arg.kind == .String_Literal {
			arg_clone = ef.create_string_literal_from_node(arg)
		} else {
			arg_clone = ast.set_emit_flags(ef.set_text_range(ef.clone_node(arg), arg), ast.EF_NO_COMMENTS)
		}
		return ef.create_conditional(ef.create_identifier("__syncRequire"), create_import_call_expression_common_js(t, arg), create_import_call_expression_amd(t, arg_clone, contains_lexical_this))
	}
	temp := ef.create_temp_variable(hoist_temp, t.ctx)
	return ef.create_comma(ef.create_assignment(temp, arg), ef.create_conditional(ef.create_identifier("__syncRequire"),
		create_import_call_expression_common_js(t, temp, true), create_import_call_expression_amd(t, temp, contains_lexical_this)))
}

@(private = "file")
create_import_call_expression_amd :: proc(t: ^M, arg: ^Node, contains_lexical_this: bool) -> ^Node {
	resolve := ef.create_unique_name("resolve")
	reject := ef.create_unique_name("reject")
	parameters := ef.lists(ef.create_parameter(nil, nil, resolve), ef.create_parameter(nil, nil, reject))
	body := ef.create_block(ef.list1(ef.create_expression_statement(ef.create_call(ef.create_identifier("require"), nil,
		ef.lists(ef.create_array_literal(ef.list1(arg != nil ? arg : ef.create_omitted_expression())), resolve, reject)))))
	fn: ^Node
	if t.language_version >= .ES2015 {
		fn = ef.create_arrow_function(nil, nil, parameters, nil, body)
	} else {
		fn = ef.create_function_expression(nil, nil, nil, nil, parameters, nil, body)
		if contains_lexical_this { ast.set_emit_flags(fn, {.Captures_This}) }
	}
	promise := ef.create_new(ef.create_identifier("Promise"), nil, ef.list1(fn))
	if core.get_es_module_interop(t.options) {
		request_emit_helper(t.ctx, &IMPORT_STAR_HELPER)
		return ef.create_call(ef.create_property_access(promise, ef.create_identifier("then")), nil, ef.list1(get_unscoped_helper_name("__importStar")))
	}
	return promise
}

@(private = "file")
create_import_call_expression_common_js :: proc(t: ^M, arg: ^Node, is_inlineable := false) -> ^Node {
	need_sync_eval := arg != nil && !is_simple_inlineable_expression(arg) && !is_inlineable
	resolve_args: ^List
	if need_sync_eval {
		if t.language_version >= .ES2015 {
			resolve_args = ef.list1(ef.create_template_expression(ef.create_template_head(""), ef.list1(ef.create_template_span(arg, ef.create_template_tail("")))))
		} else {
			resolve_args = ef.list1(ef.create_call(ef.create_property_access_name(ef.create_string_literal(""), "concat"), nil, ef.list1(arg)))
		}
	} else {
		resolve_args = ef.create_node_array(nil)
	}
	promise_resolve_call := ef.create_call(ef.create_property_access_name(ef.create_identifier("Promise"), "resolve"), nil, resolve_args)
	require_args := need_sync_eval ? ef.list1(ef.create_identifier("s")) : arg != nil ? ef.list1(arg) : ef.create_node_array(nil)
	require_call := ef.create_call(ef.create_identifier("require"), nil, require_args)
	if core.get_es_module_interop(t.options) { require_call = create_import_star_helper(t.ctx, require_call) }
	parameters := need_sync_eval ? ef.list1(ef.create_parameter_name("s")) : ef.create_node_array(nil)
	fn: ^Node
	if t.language_version >= .ES2015 {
		fn = ef.create_arrow_function(nil, nil, parameters, nil, require_call)
	} else {
		fn = ef.create_function_expression(nil, nil, nil, nil, parameters, nil, ef.create_block(ef.list1(ef.create_return(require_call))))
	}
	return ef.create_call(ef.create_property_access_name(promise_resolve_call, "then"), nil, ef.list1(fn))
}

@(private = "file")
get_helper_expression_for_export :: proc(t: ^M, node: ^Node, inner: ^Node) -> ^Node {
	if !core.get_es_module_interop(t.options) || .Never_Apply_Import_Helper in ast.get_internal_emit_flags(node) { return inner }
	if get_export_needs_import_star_helper(node) { return create_import_star_helper(t.ctx, inner) }
	return inner
}

@(private = "file")
get_helper_expression_for_import :: proc(t: ^M, node: ^Node, inner: ^Node) -> ^Node {
	if !core.get_es_module_interop(t.options) || .Never_Apply_Import_Helper in ast.get_internal_emit_flags(node) { return inner }
	if get_import_needs_import_star_helper(node) { return create_import_star_helper(t.ctx, inner) }
	if get_import_needs_import_default_helper(node) { return create_import_default_helper(t.ctx, inner) }
	return inner
}

// get_external_module_name_literal: TS getExternalModuleNameLiteral (an
// `/// <amd-module name>` of the imported file renames the specifier).
get_external_module_name_literal :: proc(import_node: ^Node, resolver: ^checker.Checker = nil) -> ^Node {
	module_name := get_external_module_name(import_node)
	if module_name != nil && module_name.kind == .String_Literal {
		if file := checker.resolver_get_external_module_file_from_declaration(resolver, import_node); file != nil && file.module_name != "" {
			return ef.create_string_literal(file.module_name)
		}
		return ef.create_string_literal(module_name.data.(ast.Literal).text)
	}
	return nil
}

get_local_name_for_external_import :: proc(node: ^Node, sf: ^ast.Source_File) -> ^Node {
	ns := get_namespace_declaration_node(node)
	if ns != nil && !is_default_import(node) && !is_export_namespace_as_default_declaration(node) {
		name := ast.node_name(ns)
		if ns.kind == .Namespace_Import || ns.kind == .Namespace_Export { name = ns.data.(ast.Single).child }
		if name.kind == .String_Literal { return ef.get_generated_name_for_node(node) }
		if ast.is_generated_identifier(name) { return name }
		text := get_source_text_of_node(name)
		return ef.create_identifier(text != "" ? text : ast.identifier_text(name))
	}
	if node.kind == .Import_Declaration && node.data.(ast.Module_Import_Export).clause != nil { return ef.get_generated_name_for_node(node) }
	if node.kind == .Export_Declaration && node.data.(ast.Module_Import_Export).module_specifier != nil { return ef.get_generated_name_for_node(node) }
	return nil
}

is_export_namespace_as_default_declaration :: proc(node: ^Node) -> bool {
	if node.kind != .Export_Declaration { return false }
	clause := node.data.(ast.Module_Import_Export).clause
	return clause != nil && clause.kind == .Namespace_Export && module_export_name_text(clause.data.(ast.Single).child) == "default"
}

@(private = "file")
const_flags :: proc(t: ^M) -> ast.Node_Flags { return t.language_version >= .ES2015 ? {.Const} : {} }

@(private = "file")
visit_top_level_import_declaration :: proc(t: ^M, node: ^Node) -> ^Node {
	statements := make([dynamic]^Node)
	namespace_declaration := get_namespace_declaration_node(node)
	d := node.data.(ast.Module_Import_Export)
	if t.module_kind != .AMD {
		if d.clause == nil {
			return ast.set_original_node(ef.set_text_range(ef.create_expression_statement(create_require_call(t, node)), node), node)
		}
		variables := make([dynamic]^Node)
		if namespace_declaration != nil && !is_default_import(node) {
			append(&variables, ef.create_variable_declaration(ef.clone_node(namespace_declaration.data.(ast.Single).child), nil, nil, get_helper_expression_for_import(t, node, create_require_call(t, node))))
		} else {
			append(&variables, ef.create_variable_declaration(ef.get_generated_name_for_node(node), nil, nil, get_helper_expression_for_import(t, node, create_require_call(t, node))))
			if namespace_declaration != nil && is_default_import(node) {
				append(&variables, ef.create_variable_declaration(ef.clone_node(namespace_declaration.data.(ast.Single).child), nil, nil, ef.get_generated_name_for_node(node)))
			}
		}
		append(&statements, ast.set_original_node(ef.set_text_range(ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list_of(variables), const_flags(t))), node), node))
	} else if namespace_declaration != nil && is_default_import(node) {
		decl := ast.set_original_node(ef.set_text_range(ef.create_variable_declaration(ef.clone_node(namespace_declaration.data.(ast.Single).child), nil, nil, ef.get_generated_name_for_node(node)), node), node)
		append(&statements, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(decl), const_flags(t))))
	}
	append_exports_of_import_declaration(t, &statements, node)
	return many(statements)
}

@(private = "file")
create_require_call :: proc(t: ^M, import_node: ^Node) -> ^Node {
	module_name := get_external_module_name_literal(import_node, t.resolver)
	args := module_name != nil ? ef.list1(rewrite_module_specifier(module_name, t.options)) : ef.create_node_array(nil)
	return ef.create_call(ef.create_identifier("require"), nil, args)
}

@(private = "file")
visit_top_level_import_equals_declaration :: proc(t: ^M, node: ^Node) -> ^Node {
	statements := make([dynamic]^Node)
	d := node.data.(ast.Declaration)
	if t.module_kind != .AMD {
		if ast.has_syntactic_modifier(node, .Export) {
			append(&statements, ast.set_original_node(ef.set_text_range(ef.create_expression_statement(create_export_expression(d.name, create_require_call(t, node))), node), node))
		} else {
			append(&statements, ast.set_original_node(ef.set_text_range(ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(
				ef.create_variable_declaration(ef.clone_node(d.name), nil, nil, create_require_call(t, node))), const_flags(t))), node), node))
		}
	} else if ast.has_syntactic_modifier(node, .Export) {
		append(&statements, ast.set_original_node(ef.set_text_range(ef.create_expression_statement(create_export_expression(ef.get_export_name(node), ef.get_local_name(node))), node), node))
	}
	append_exports_of_import_equals_declaration(t, &statements, node)
	return many(statements)
}

@(private = "file")
visit_top_level_export_declaration :: proc(t: ^M, node: ^Node) -> ^Node {
	d := node.data.(ast.Module_Import_Export)
	if d.module_specifier == nil { return nil }
	generated_name := ef.get_generated_name_for_node(node)
	if d.clause != nil && d.clause.kind == .Named_Exports {
		statements := make([dynamic]^Node)
		if t.module_kind != .AMD {
			append(&statements, ast.set_original_node(ef.set_text_range(ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(
				ef.create_variable_declaration(generated_name, nil, nil, create_require_call(t, node))))), node), node))
		}
		for specifier in list_nodes(d.clause.data.(ast.List_Node).list) {
			sd := specifier.data.(ast.Pair)
			specifier_name := sd.first != nil ? sd.first : sd.second
			export_needs_import_default := core.get_es_module_interop(t.options) && .Never_Apply_Import_Helper not_in ast.get_internal_emit_flags(node) && module_export_name_text(specifier_name) == "default"
			target := export_needs_import_default ? create_import_default_helper(t.ctx, generated_name) : generated_name
			exported_value := specifier_name.kind == .String_Literal ? ef.create_element_access(target, specifier_name) : ef.create_property_access(target, specifier_name)
			export_name := sd.second.kind == .String_Literal ? ef.clone_node(sd.second) : ef.get_export_name(specifier)
			append(&statements, ast.set_original_node(ef.set_text_range(ef.create_expression_statement(create_export_expression(export_name, exported_value, nil, true)), specifier), specifier))
		}
		return many(statements)
	} else if d.clause != nil {
		name := d.clause.data.(ast.Single).child
		inner: ^Node
		if t.module_kind != .AMD {
			inner = create_require_call(t, node)
		} else if is_export_namespace_as_default_declaration(node) || name.kind == .String_Literal {
			inner = generated_name
		} else {
			inner = ef.create_identifier(ast.identifier_text(name))
		}
		s := ef.create_expression_statement(create_export_expression(ef.clone_node(name), get_helper_expression_for_export(t, node, inner)))
		return ast.set_original_node(ef.set_text_range(s, node), node)
	}
	s := ef.create_expression_statement(create_export_star_helper(t.ctx, t.module_kind != .AMD ? create_require_call(t, node) : generated_name))
	return ast.set_original_node(ef.set_text_range(s, node), node)
}

@(private = "file")
visit_top_level_export_assignment :: proc(t: ^M, node: ^Node) -> ^Node {
	d := node.data.(ast.Statement_Like)
	if d.is_export_equals { return nil }
	return create_export_statement(ef.create_identifier("default"), visit_node(d.child, cv(t)), node, true)
}

@(private = "file")
cjs_modifier_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Export_Keyword, .Default_Keyword: return nil
	}
	return node
}

@(private = "file")
visit_function_declaration :: proc(t: ^M, node: ^Node) -> ^Node {
	statements := make([dynamic]^Node)
	if ast.has_syntactic_modifier(node, .Export) {
		d := node.data.(ast.Function_Like)
		f := ef.create_function_declaration(visit_nodes(d.modifiers, Visitor{cjs_modifier_visitor, t}), d.asterisk_token,
			ef.get_declaration_name(node, true, true), nil, visit_nodes(d.parameters, cv(t)), nil, visit_each_child(d.body, cv(t), t.ctx))
		append(&statements, ast.set_original_node(ef.set_text_range(f, node), node))
	} else {
		append(&statements, visit_each_child(node, cv(t), t.ctx))
	}
	return many(statements)
}

@(private = "file")
visit_class_declaration :: proc(t: ^M, node: ^Node) -> ^Node {
	statements := make([dynamic]^Node)
	if ast.has_syntactic_modifier(node, .Export) {
		d := node.data.(ast.Class_Like)
		c := ef.create_class_declaration(visit_nodes(d.modifiers, Visitor{cjs_modifier_visitor, t}), ef.get_declaration_name(node, true, true), nil,
			visit_nodes(d.heritage_clauses, cv(t)), visit_nodes(d.members, cv(t)))
		append(&statements, ast.set_original_node(ef.set_text_range(c, node), node))
	} else {
		append(&statements, visit_each_child(node, cv(t), t.ctx))
	}
	append_exports_of_hoisted_declaration(t, &statements, node)
	return many(statements)
}

@(private = "file")
visit_variable_statement :: proc(t: ^M, node: ^Node) -> ^Node {
	statements := make([dynamic]^Node)
	d := node.data.(ast.Statement_Like)
	if ast.has_syntactic_modifier(node, .Export) {
		variables := make([dynamic]^Node)
		expressions := make([dynamic]^Node)
		modifiers: ^List
		have_modifiers := false
		remove_comments_on_expressions := false
		for variable in list_nodes(d.child.data.(ast.List_Node).list) {
			vd := variable.data.(ast.Variable_Like)
			if vd.name.kind == .Identifier && .Local_Name in ast.get_emit_flags(vd.name) {
				if !have_modifiers {
					modifiers = visit_nodes(d.modifiers, Visitor{cjs_modifier_visitor, t})
					have_modifiers = true
				}
				if vd.initializer != nil {
					nvd := vd
					nvd.exclamation_token = nil
					nvd.type = nil
					nvd.initializer = create_export_expression(vd.name, visit_node(vd.initializer, cv(t)))
					append(&variables, ef.update_node(variable, nvd))
				} else {
					append(&variables, variable)
				}
			} else if vd.initializer != nil {
				ik := vd.initializer.kind
				if !ast.is_binding_pattern(vd.name) && (ik == .Arrow_Function || ik == .Function_Expression || ik == .Class_Expression) {
					expression := ef.create_assignment(ef.set_text_range(ef.create_property_access(ef.create_identifier("exports"), vd.name), vd.name),
						ef.create_identifier(ast.identifier_text(vd.name)))
					updated_variable := ef.create_variable_declaration(vd.name, vd.exclamation_token, vd.type, visit_node(vd.initializer, cv(t)))
					append(&variables, updated_variable)
					append(&expressions, expression)
					remove_comments_on_expressions = true
				} else {
					append(&expressions, transform_initialized_variable(t, variable))
				}
			}
		}
		if len(variables) > 0 {
			list := d.child
			ld := list.data.(ast.List_Node)
			nld := ld
			nld.list = ef.list_of(variables)
			new_list := ef.update_node(list, nld)
			nd := d
			nd.modifiers = modifiers
			nd.child = new_list
			append(&statements, ef.update_node(node, nd))
		}
		if len(expressions) > 0 {
			s := ast.set_original_node(ef.set_text_range(ef.create_expression_statement(ef.inline_expressions(expressions[:])), node), node)
			if remove_comments_on_expressions { remove_all_comments(s) }
			append(&statements, s)
		}
	} else {
		append(&statements, visit_each_child(node, cv(t), t.ctx))
	}
	append_exports_of_variable_declaration_list(t, &statements, d.child, false)
	return many(statements)
}

@(private = "file")
create_all_export_expressions :: proc(user: rawptr, name, value: ^Node, location: ^Node) -> ^Node {
	t := cast(^M)user
	exported_names := get_exports(t, name)
	if len(exported_names) > 0 {
		expression := .Export_Name in ast.get_emit_flags(name) ? value : ef.create_assignment(name, value)
		for export_name in exported_names {
			ast.set_emit_flags(expression, ast.get_emit_flags(expression) + {.No_Substitution})
			expression = create_export_expression(export_name, expression, location)
		}
		return expression
	}
	return ef.create_assignment(name, value)
}

@(private = "file")
transform_initialized_variable :: proc(t: ^M, node: ^Node) -> ^Node {
	d := node.data.(ast.Variable_Like)
	if ast.is_binding_pattern(d.name) {
		return flatten_destructuring_assignment(visit_node(node, cv(t)), cv(t), t.ctx, .All, false, create_all_export_expressions, t)
	}
	init := d.initializer != nil ? visit_node(d.initializer, cv(t)) : ef.create_void_zero()
	return ef.create_assignment(ef.set_text_range(ef.create_property_access(ef.create_identifier("exports"), d.name), d.name), init)
}

@(private = "file")
append_exports_of_import_declaration :: proc(t: ^M, statements: ^[dynamic]^Node, decl: ^Node) {
	if t.current_module_info.export_equals != nil { return }
	clause := decl.data.(ast.Module_Import_Export).clause
	if clause == nil { return }
	seen := make(map[string]bool)
	cd := clause.data.(ast.Pair)
	if cd.first != nil { append_exports_of_declaration(t, statements, &seen, clause) }
	if nb := cd.second; nb != nil {
		#partial switch nb.kind {
		case .Namespace_Import:
			append_exports_of_declaration(t, statements, &seen, nb)
		case .Named_Imports:
			for b in list_nodes(nb.data.(ast.List_Node).list) { append_exports_of_declaration(t, statements, &seen, b, true) }
		}
	}
}

@(private = "file")
append_exports_of_import_equals_declaration :: proc(t: ^M, statements: ^[dynamic]^Node, decl: ^Node) {
	if t.current_module_info.export_equals != nil { return }
	seen := make(map[string]bool)
	append_exports_of_declaration(t, statements, &seen, decl)
}

@(private = "file")
append_exports_of_variable_declaration_list :: proc(t: ^M, statements: ^[dynamic]^Node, node: ^Node, is_for_in_or_of_initializer: bool) {
	if t.current_module_info.export_equals != nil { return }
	for decl in list_nodes(node.data.(ast.List_Node).list) {
		append_exports_of_binding_element(t, statements, decl, is_for_in_or_of_initializer)
	}
}

@(private = "file")
append_exports_of_binding_element :: proc(t: ^M, statements: ^[dynamic]^Node, decl: ^Node, is_for_in_or_of_initializer: bool) {
	if t.current_module_info.export_equals != nil { return }
	d := decl.data.(ast.Variable_Like)
	if ast.is_binding_pattern(d.name) {
		for e in list_nodes(d.name.data.(ast.List_Node).list) {
			if e.kind != .Omitted_Expression { append_exports_of_binding_element(t, statements, e, is_for_in_or_of_initializer) }
		}
	} else if !ast.is_generated_identifier(d.name) && (decl.kind != .Variable_Declaration || d.initializer != nil || is_for_in_or_of_initializer) {
		seen := make(map[string]bool)
		append_exports_of_declaration(t, statements, &seen, decl)
	}
}

@(private = "file")
append_exports_of_hoisted_declaration :: proc(t: ^M, statements: ^[dynamic]^Node, decl: ^Node) {
	if t.current_module_info.export_equals != nil { return }
	seen := make(map[string]bool)
	if ast.has_syntactic_modifier(decl, .Export) {
		export_name := ast.has_syntactic_modifier(decl, .Default) ? ef.create_identifier("default") : ef.get_declaration_name(decl)
		append_export_statement(t, statements, &seen, export_name, ef.get_local_name(decl), decl)
	}
	if ast.node_name(decl) != nil { append_exports_of_declaration(t, statements, &seen, decl) }
}

@(private = "file")
append_exports_of_declaration :: proc(t: ^M, statements: ^[dynamic]^Node, seen: ^map[string]bool, decl: ^Node, live_binding := false) {
	name := ef.get_declaration_name(decl)
	if name == nil { return }
	if specs, ok := t.current_module_info.export_specifiers[identifier_name_key(name)]; ok {
		for spec in specs {
			spec_name := spec.data.(ast.Pair).second
			append_export_statement(t, statements, seen, spec_name, name, spec_name, false, live_binding)
		}
	}
}

@(private = "file")
append_export_statement :: proc(t: ^M, statements: ^[dynamic]^Node, seen: ^map[string]bool, export_name: ^Node, expression: ^Node, location: ^Node, allow_comments := false, live_binding := false) {
	if export_name.kind != .String_Literal {
		key := identifier_name_key(export_name)
		if seen[key] { return }
		seen[key] = true
	}
	append(statements, create_export_statement(export_name, expression, location, allow_comments, live_binding))
}

@(private = "file")
create_underscore_underscore_es_module :: proc() -> ^Node {
	s := ef.create_expression_statement(ef.create_call(ef.create_property_access_name(ef.create_identifier("Object"), "defineProperty"), nil,
		ef.lists(ef.create_identifier("exports"), ef.create_string_literal("__esModule"),
			ef.create_object_literal(ef.list1(ef.create_property_assignment(ef.create_identifier("value"), ef.create_true()))))))
	ast.set_emit_flags(s, {.Custom_Prologue})
	return s
}

@(private = "file")
create_export_statement :: proc(name: ^Node, value: ^Node, location: ^Node, allow_comments := false, live_binding := false) -> ^Node {
	s := ef.create_expression_statement(create_export_expression(name, value, nil, live_binding))
	if location != nil { ef.set_text_range(s, location) }
	start_on_new_line(s)
	if !allow_comments { ast.set_emit_flags(s, ast.get_emit_flags(s) + ast.EF_NO_COMMENTS) }
	return s
}

@(private = "file")
create_export_expression :: proc(name: ^Node, value: ^Node, location: ^Node = nil, live_binding := false) -> ^Node {
	r: ^Node
	if live_binding {
		r = ef.create_call(ef.create_property_access_name(ef.create_identifier("Object"), "defineProperty"), nil, ef.lists(
			ef.create_identifier("exports"), ef.create_string_literal_from_node(name),
			ef.create_object_literal(ef.lists(
				ef.create_property_assignment(ef.create_identifier("enumerable"), ef.create_true()),
				ef.create_property_assignment(ef.create_identifier("get"), ef.create_function_expression(nil, nil, nil, nil, ef.create_node_array(nil), nil,
					ef.create_block(ef.list1(ef.create_return(value)))))))))
	} else {
		target := name.kind == .String_Literal ? ef.create_element_access(ef.create_identifier("exports"), ef.clone_node(name)) : ef.create_property_access(ef.create_identifier("exports"), ef.clone_node(name))
		r = ef.create_assignment(target, value)
	}
	if location != nil { ef.set_text_range(r, location) }
	return r
}

// ---------------------------------------------------------------------------
// Hooks

@(private = "file")
cjs_on_emit_node :: proc(user: rawptr, ctx: ^Context, prev: int, p: ^ef.Printer, hint: Emit_Hint, node: ^Node) {
	t := cast(^M)user
	if t.inactive { ctx_emit_prev(ctx, prev, p, hint, node); return }
	if node.kind == .Source_File {
		t.current_source_file = node
		t.current_module_info = t.module_info_map[ast.get_original_node(node)]
		ctx_emit_prev(ctx, prev, p, hint, node)
		t.current_source_file = nil
		t.current_module_info = nil
		return
	}
	ctx_emit_prev(ctx, prev, p, hint, node)
}

@(private = "file")
cjs_on_substitute_node :: proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node_in: ^Node) -> ^Node {
	t := cast(^M)user
	if t.inactive { return ctx_substitute_prev(ctx, prev, hint, node_in) }
	node := ctx_substitute_prev(ctx, prev, hint, node_in)
	if t.no_substitution[node] { return node }
	if hint == .Expression {
		#partial switch node.kind {
		case .Identifier:               return substitute_expression_identifier(t, node)
		case .Call_Expression:          return substitute_call_expression(t, node)
		case .Tagged_Template_Expression: return substitute_tagged_template_expression(t, node)
		case .Binary_Expression:        return substitute_binary_expression(t, node)
		}
		return node
	}
	if node.kind == .Shorthand_Property_Assignment {
		d := node.data.(ast.Variable_Like)
		name := d.name
		exported := substitute_expression_identifier(t, name)
		if exported != name {
			if d.initializer != nil {
				return ef.set_text_range(ef.create_property_assignment(name, ef.create_assignment(exported, d.initializer)), node)
			}
			return ef.set_text_range(ef.create_property_assignment(name, exported), node)
		}
	}
	return node
}

@(private = "file")
substitute_call_expression :: proc(t: ^M, node: ^Node) -> ^Node {
	d := node.data.(ast.Call)
	if d.expression.kind == .Identifier {
		expression := substitute_expression_identifier(t, d.expression)
		t.no_substitution[expression] = true
		if expression.kind != .Identifier && .Helper_Name not_in ast.get_emit_flags(d.expression) {
			nd := d
			nd.expression = expression
			nd.type_arguments = nil
			return ast.add_internal_emit_flags(ef.update_node(node, nd), {.Indirect_Call})
		}
	}
	return node
}

@(private = "file")
substitute_tagged_template_expression :: proc(t: ^M, node: ^Node) -> ^Node {
	d := node.data.(ast.Tagged_Template)
	if d.tag.kind == .Identifier {
		tag := substitute_expression_identifier(t, d.tag)
		t.no_substitution[tag] = true
		if tag.kind != .Identifier && .Helper_Name not_in ast.get_emit_flags(d.tag) {
			nd := d
			nd.tag = tag
			nd.type_arguments = nil
			return ast.add_internal_emit_flags(ef.update_node(node, nd), {.Indirect_Call})
		}
	}
	return node
}

@(private = "file")
substitute_expression_identifier :: proc(t: ^M, node: ^Node) -> ^Node {
	flags := ast.get_emit_flags(node)
	if .Helper_Name in flags {
		if t.current_source_file != nil {
			orig := ast.get_original_node(t.current_source_file)
			if orig.emit_node != nil && orig.emit_node.external_helpers_module_name != nil {
				return ef.create_property_access(orig.emit_node.external_helpers_module_name, node)
			}
		}
		return node
	}
	is_gen := ast.is_generated_identifier(node)
	if !(is_gen && .Allow_Name_Substitution not_in node.emit_node.auto_generate.flags) && .Local_Name not_in flags {
		export_container := checker.resolver_get_referenced_export_container(t.resolver, node, .Export_Name in flags)
		if export_container != nil && export_container.kind == .Source_File {
			return ef.set_text_range(ef.create_property_access(ef.create_identifier("exports"), ef.clone_node(node)), node)
		}
		import_declaration := checker.resolver_get_referenced_import_declaration(t.resolver, node)
		if import_declaration != nil {
			if import_declaration.kind == .Import_Clause {
				return ef.set_text_range(ef.create_property_access(ef.get_generated_name_for_node(import_declaration.parent), ef.create_identifier("default")), node)
			} else if import_declaration.kind == .Import_Specifier {
				sd := import_declaration.data.(ast.Pair)
				name := sd.first != nil ? sd.first : sd.second
				target_node := import_declaration
				if p := import_declaration.parent; p != nil && p.parent != nil && p.parent.parent != nil { target_node = p.parent.parent }
				target := ef.get_generated_name_for_node(target_node)
				r := name.kind == .String_Literal ? ef.create_element_access(target, ef.clone_node(name)) : ef.create_property_access(target, ef.clone_node(name))
				return ef.set_text_range(r, node)
			}
		}
	}
	return node
}

is_file_level_reserved_generated_identifier :: proc(n: ^Node) -> bool {
	return ast.is_generated_identifier(n) && .File_Level in n.emit_node.auto_generate.flags
}

@(private = "file")
substitute_binary_expression :: proc(t: ^M, node: ^Node) -> ^Node {
	d := node.data.(ast.Binary)
	if ast.is_assignment_operator(d.operator_token.kind) && d.left.kind == .Identifier &&
	   (!ast.is_generated_identifier(d.left) || is_file_level_reserved_generated_identifier(d.left)) && .Local_Name not_in ast.get_emit_flags(d.left) {
		exported_names := get_exports(t, d.left)
		if len(exported_names) > 0 {
			expression := node
			for export_name in exported_names {
				t.no_substitution[expression] = true
				expression = create_export_expression(export_name, expression, node)
			}
			return expression
		}
	}
	return node
}

@(private = "file")
get_exports :: proc(t: ^M, name: ^Node) -> []^Node {
	info := t.current_module_info
	if !ast.is_generated_identifier(name) {
		import_declaration := checker.resolver_get_referenced_import_declaration(t.resolver, name)
		if import_declaration != nil {
			if info == nil { return nil }
			if b, ok := info.exported_bindings[ast.get_original_node(import_declaration)]; ok { return b[:] }
			return nil
		}
		declarations := checker.resolver_get_referenced_value_declarations(t.resolver, name)
		if len(declarations) > 0 && info != nil {
			set := make([dynamic]^Node)
			for decl in declarations {
				if bindings, ok := info.exported_bindings[ast.get_original_node(decl)]; ok {
					for b in bindings {
						found := false
						for s in set { if s == b { found = true; break } }
						if !found { append(&set, b) }
					}
				}
			}
			return set[:]
		}
	} else if is_file_level_reserved_generated_identifier(name) && info != nil {
		if specs, ok := info.export_specifiers[identifier_name_key(name)]; ok {
			r := make([dynamic]^Node)
			for s in specs { append(&r, s.data.(ast.Pair).second) }
			return r[:]
		}
	}
	return nil
}

// ---------------------------------------------------------------------------
// Module helpers

create_import_star_helper :: proc(ctx: ^Context, expression: ^Node) -> ^Node {
	request_emit_helper(ctx, &IMPORT_STAR_HELPER)
	return ef.create_call(get_unscoped_helper_name("__importStar"), nil, ef.list1(expression))
}

create_import_default_helper :: proc(ctx: ^Context, expression: ^Node) -> ^Node {
	request_emit_helper(ctx, &IMPORT_DEFAULT_HELPER)
	return ef.create_call(get_unscoped_helper_name("__importDefault"), nil, ef.list1(expression))
}

create_export_star_helper :: proc(ctx: ^Context, module_expression: ^Node, exports_expression: ^Node = nil) -> ^Node {
	request_emit_helper(ctx, &EXPORT_STAR_HELPER)
	request_emit_helper(ctx, &CREATE_BINDING_HELPER)
	ee := exports_expression != nil ? exports_expression : ef.create_identifier("exports")
	return ef.create_call(get_unscoped_helper_name("__exportStar"), nil, ef.lists(module_expression, ee))
}
