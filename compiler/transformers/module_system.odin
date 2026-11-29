package transformers

// SystemJS module output (TS transformers/module/system.ts
// transformSystemModule).

import "../ast"
import "../checker"
import "../core"
import ef "../emitter"

System_Transformer :: struct {
	ctx:                 ^Context,
	options:             ^core.Compiler_Options,
	resolver:            ^checker.Checker,
	module_info_map:     map[^Node]^External_Module_Info,
	export_function_map: map[^Node]^Node,
	context_object_map:  map[^Node]^Node,
	current_source_file: ^Node,
	module_info:         ^External_Module_Info,
	export_function:     ^Node,
	context_object:      ^Node,
	hoisted_statements:  [dynamic]^Node,
	enclosing_block_scoped_container: ^Node,
	no_substitution:     map[^Node]bool,
}

@(private = "file")
SY :: System_Transformer

@(private = "file")
Dependency_Group :: struct {
	name:             ^Node,
	external_imports: [dynamic]^Node,
}

transform_system_module_create :: proc(ctx: ^Context) -> ^System_Transformer {
	t := new(System_Transformer)
	t.ctx = ctx
	t.options = ctx.options
	t.resolver = ctx.resolver
	add_substitute_hook(ctx, sys_on_substitute_node, t)
	add_emit_hook(ctx, sys_on_emit_node, t)
	enable_substitution(ctx, .Identifier)
	enable_substitution(ctx, .Shorthand_Property_Assignment)
	enable_substitution(ctx, .Binary_Expression)
	enable_substitution(ctx, .Meta_Property)
	enable_emit_notification(ctx, .Source_File)
	return t
}

transform_system_module_source_file :: proc(t: ^SY, node: ^Node) -> ^Node {
	sf := node.data.(ast.Source_File_Data).file
	if sf.is_declaration_file || !(is_effective_external_module(sf, t.options) || ast.get_transform_flags(node) & ast.TF_CONTAINS_DYNAMIC_IMPORT != 0) {
		return node
	}
	id := ast.get_original_node(node)
	t.current_source_file = node
	t.enclosing_block_scoped_container = node
	t.module_info = collect_external_module_info(t.ctx, node)
	t.module_info_map[id] = t.module_info
	t.export_function = ef.create_unique_name("exports")
	t.export_function_map[id] = t.export_function
	t.context_object = ef.create_unique_name("context")
	t.context_object_map[id] = t.context_object
	dependency_groups := collect_dependency_groups(t, t.module_info.external_imports[:])
	module_body_block := create_system_module_body(t, node, dependency_groups[:])
	module_body_function := ef.create_function_expression(nil, nil, nil, nil, ef.lists(
		ef.create_parameter(nil, nil, t.export_function),
		ef.create_parameter(nil, nil, t.context_object)), nil, module_body_block)
	module_name := sf.module_name != "" ? ef.create_string_literal(sf.module_name) : nil
	deps := make([dynamic]^Node)
	for g in dependency_groups { append(&deps, g.name) }
	dependencies := ef.create_array_literal(ef.list_of(deps))
	args := make([dynamic]^Node)
	if module_name != nil { append(&args, module_name) }
	append(&args, dependencies, module_body_function)
	stmt := ef.create_expression_statement(ef.create_call(ef.create_property_access_name(ef.create_identifier("System"), "register"), nil, ef.list_of(args)))
	updated := ef.update_source_file_statements(node, ef.set_list_range(ef.list1(stmt), node.data.(ast.Source_File_Data).statements))
	ast.add_emit_helpers(updated, read_emit_helpers(t.ctx)[:])
	ast.set_emit_flags(updated, ast.get_emit_flags(updated) + {.No_Trailing_Comments})
	if t.options.out_file == nil || t.options.out_file.? == "" {
		// TS moveEmitHelpers(updated, moduleBodyBlock, helper => !helper.scoped)
		if updated.emit_node != nil {
			kept := make([dynamic]^ast.Emit_Helper)
			for h in updated.emit_node.helpers {
				if !h.scoped { ast.add_emit_helper(module_body_block, h) } else { append(&kept, h) }
			}
			updated.emit_node.helpers = kept
		}
	}
	t.current_source_file = nil
	t.module_info = nil
	t.export_function = nil
	t.context_object = nil
	t.hoisted_statements = nil
	t.enclosing_block_scoped_container = nil
	return updated
}

@(private = "file")
collect_dependency_groups :: proc(t: ^SY, external_imports: []^Node) -> [dynamic]Dependency_Group {
	group_indices := make(map[string]int)
	groups := make([dynamic]Dependency_Group)
	for external_import in external_imports {
		external_module_name := get_external_module_name_literal(external_import, t.resolver)
		if external_module_name != nil {
			text := external_module_name.data.(ast.Literal).text
			if gi, ok := group_indices[text]; ok {
				append(&groups[gi].external_imports, external_import)
			} else {
				group_indices[text] = len(groups)
				g := Dependency_Group{name = external_module_name, external_imports = make([dynamic]^Node)}
				append(&g.external_imports, external_import)
				append(&groups, g)
			}
		}
	}
	return groups
}

@(private = "file")
create_system_module_body :: proc(t: ^SY, node: ^Node, dependency_groups: []Dependency_Group) -> ^Node {
	statements := make([dynamic]^Node)
	start_lexical_environment(t.ctx)
	sf := node.data.(ast.Source_File_Data).file
	ensure_use_strict := core.get_strict_option_value(t.options, t.options.always_strict) || ast.is_external_module(sf)
	src := list_nodes(node.data.(ast.Source_File_Data).statements)
	statement_offset := copy_prologue(src, &statements, ensure_use_strict, Visitor{sys_top_level_visitor, t})
	append(&statements, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(
		ef.create_variable_declaration(ef.create_identifier("__moduleName"), nil, nil,
			ef.create_logical_and(t.context_object, ef.create_property_access_name(t.context_object, "id")))))))
	visit_node(t.module_info.external_helpers_import_declaration, Visitor{sys_top_level_visitor, t})
	execute_statements := visit_nodes(node.data.(ast.Source_File_Data).statements, Visitor{sys_top_level_visitor, t}, statement_offset)
	append(&statements, ..t.hoisted_statements[:])
	decls := end_lexical_environment(t.ctx)
	insert_statements_after_standard_prologue(&statements, decls[:])
	export_star_function := add_export_star_if_needed(t, &statements)
	modifiers: ^List
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_AWAIT != 0 { modifiers = ef.list1(ef.create_modifier(.Async_Keyword)) }
	module_object := ef.create_object_literal(ef.lists(
		ef.create_property_assignment(ef.create_identifier("setters"), create_setters_array(t, export_star_function, dependency_groups)),
		ef.create_property_assignment(ef.create_identifier("execute"), ef.create_function_expression(modifiers, nil, nil, nil, ef.create_node_array(nil), nil,
			ef.create_block(execute_statements, true)))), true)
	append(&statements, ef.create_return(module_object))
	return ef.create_block(ef.list_of(statements), true)
}

@(private = "file")
add_export_star_if_needed :: proc(t: ^SY, statements: ^[dynamic]^Node) -> ^Node {
	info := t.module_info
	if !info.has_export_stars_to_export_values { return nil }
	if len(info.exported_names) == 0 && len(info.exported_functions) == 0 && len(info.export_specifiers) == 0 {
		has_export_declaration_with_export_clause := false
		for external_import in info.external_imports {
			if external_import.kind == .Export_Declaration && external_import.data.(ast.Module_Import_Export).clause != nil {
				has_export_declaration_with_export_clause = true
				break
			}
		}
		if !has_export_declaration_with_export_clause {
			f := create_export_star_function(t, nil)
			append(statements, f)
			return f.data.(ast.Function_Like).name
		}
	}
	exported_names := make([dynamic]^Node)
	for exported_local_name in info.exported_names {
		if module_export_name_text(exported_local_name) == "default" { continue }
		append(&exported_names, ef.create_property_assignment(ef.create_string_literal_from_node(exported_local_name), ef.create_true()))
	}
	for f in info.exported_functions {
		if ast.has_syntactic_modifier(f, .Default) { continue }
		append(&exported_names, ef.create_property_assignment(ef.create_string_literal_from_node(f.data.(ast.Function_Like).name), ef.create_true()))
	}
	exported_names_storage_ref := ef.create_unique_name("exportedNames")
	append(statements, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(
		ef.create_variable_declaration(exported_names_storage_ref, nil, nil, ef.create_object_literal(ef.list_of(exported_names), true))))))
	f := create_export_star_function(t, exported_names_storage_ref)
	append(statements, f)
	return f.data.(ast.Function_Like).name
}

@(private = "file")
create_export_star_function :: proc(t: ^SY, local_names: ^Node) -> ^Node {
	export_star_function := ef.create_unique_name("exportStar")
	m := ef.create_identifier("m")
	n := ef.create_identifier("n")
	exports := ef.create_identifier("exports")
	condition := ef.create_strict_inequality(n, ef.create_string_literal("default"))
	if local_names != nil {
		condition = ef.create_logical_and(condition, ef.create_logical_not(ef.create_call(ef.create_property_access_name(local_names, "hasOwnProperty"), nil, ef.list1(n))))
	}
	if_stmt := ast.set_emit_flags(ef.create_if(condition, ef.create_expression_statement(ef.create_assignment(ef.create_element_access(exports, n), ef.create_element_access(m, n)))), {.Single_Line})
	for_in := ef.create_node(.For_In_Statement, ast.For_Like{
		initializer = ef.create_variable_declaration_list(ef.list1(ef.create_variable_declaration(n))),
		condition   = m,
		statement   = ef.create_block(ef.list1(if_stmt)),
	})
	body := ef.create_block(ef.lists(
		ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(ef.create_variable_declaration(exports, nil, nil, ef.create_object_literal(ef.create_node_array(nil)))))),
		for_in,
		ef.create_expression_statement(ef.create_call(t.export_function, nil, ef.list1(exports)))), true)
	return ef.create_function_declaration(nil, nil, export_star_function, nil, ef.list1(ef.create_parameter(nil, nil, m)), nil, body)
}

@(private = "file")
create_setters_array :: proc(t: ^SY, export_star_function: ^Node, dependency_groups: []Dependency_Group) -> ^Node {
	setters := make([dynamic]^Node)
	sf := t.current_source_file.data.(ast.Source_File_Data).file
	for group in dependency_groups {
		local_name: ^Node
		for i in group.external_imports {
			local_name = get_local_name_for_external_import(i, sf)
			if local_name != nil { break }
		}
		parameter_name := local_name != nil ? ef.get_generated_name_for_node(local_name) : ef.create_unique_name("")
		statements := make([dynamic]^Node)
		for entry in group.external_imports {
			import_variable_name := get_local_name_for_external_import(entry, sf)
			#partial switch entry.kind {
			case .Import_Declaration, .Import_Equals_Declaration:
				if entry.kind == .Import_Declaration && entry.data.(ast.Module_Import_Export).clause == nil { break }
				append(&statements, ef.create_expression_statement(ef.create_assignment(import_variable_name, parameter_name)))
				if ast.has_syntactic_modifier(entry, .Export) {
					append(&statements, ef.create_expression_statement(ef.create_call(t.export_function, nil, ef.lists(
						ef.create_string_literal(ast.identifier_text(import_variable_name)), parameter_name))))
				}
			case .Export_Declaration:
				clause := entry.data.(ast.Module_Import_Export).clause
				if clause != nil {
					if clause.kind == .Named_Exports {
						properties := make([dynamic]^Node)
						for e in list_nodes(clause.data.(ast.List_Node).list) {
							ed := e.data.(ast.Pair)
							prop := ed.first != nil ? ed.first : ed.second
							append(&properties, ef.create_property_assignment(ef.create_string_literal(module_export_name_text(ed.second)),
								ef.create_element_access(parameter_name, ef.create_string_literal(module_export_name_text(prop)))))
						}
						append(&statements, ef.create_expression_statement(ef.create_call(t.export_function, nil, ef.list1(ef.create_object_literal(ef.list_of(properties), true)))))
					} else {
						append(&statements, ef.create_expression_statement(ef.create_call(t.export_function, nil, ef.lists(
							ef.create_string_literal(module_export_name_text(clause.data.(ast.Single).child)), parameter_name))))
					}
				} else {
					append(&statements, ef.create_expression_statement(ef.create_call(export_star_function, nil, ef.list1(parameter_name))))
				}
			}
		}
		append(&setters, ef.create_function_expression(nil, nil, nil, nil, ef.list1(ef.create_parameter(nil, nil, parameter_name)), nil, ef.create_block(ef.list_of(statements), true)))
	}
	return ef.create_array_literal(ef.list_of(setters), true)
}

// ---------------------------------------------------------------------------
// Visitors

@(private = "file") tlv :: proc(t: ^SY) -> Visitor { return Visitor{sys_top_level_nested_visitor, t} }
@(private = "file") sv :: proc(t: ^SY) -> Visitor { return Visitor{sys_visitor, t} }
@(private = "file") sdv :: proc(t: ^SY) -> Visitor { return Visitor{sys_discarded_value_visitor, t} }

@(private = "file")
sys_top_level_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^SY)user
	sf := t.current_source_file.data.(ast.Source_File_Data).file
	#partial switch node.kind {
	case .Import_Declaration:
		statements := make([dynamic]^Node)
		if node.data.(ast.Module_Import_Export).clause != nil {
			hoist_variable_declaration(t.ctx, get_local_name_for_external_import(node, sf))
		}
		append_exports_of_import_declaration_s(t, &statements, node)
		return many(statements)
	case .Import_Equals_Declaration:
		statements := make([dynamic]^Node)
		hoist_variable_declaration(t.ctx, get_local_name_for_external_import(node, sf))
		if t.module_info.export_equals == nil { append_exports_of_declaration_s(t, &statements, node) }
		return many(statements)
	case .Export_Declaration:
		return nil
	case .Export_Assignment:
		d := node.data.(ast.Statement_Like)
		if d.is_export_equals { return nil }
		expression := visit_node(d.child, sv(t))
		return create_export_statement_s(t, ef.create_identifier("default"), expression, true)
	}
	return sys_top_level_nested_visitor(user, node)
}

@(private = "file")
sys_modifier_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Export_Keyword, .Default_Keyword: return nil
	}
	return node
}

@(private = "file")
visit_function_declaration_s :: proc(t: ^SY, node: ^Node) -> ^Node {
	if ast.has_syntactic_modifier(node, .Export) {
		d := node.data.(ast.Function_Like)
		nd := d
		nd.modifiers = visit_nodes(d.modifiers, Visitor{sys_modifier_visitor, t})
		nd.name = ef.get_declaration_name(node, true, true)
		nd.type_parameters = nil
		nd.parameters = visit_nodes(d.parameters, sv(t))
		nd.type = nil
		nd.body = visit_node(d.body, sv(t))
		append(&t.hoisted_statements, ef.update_node(node, nd))
	} else {
		append(&t.hoisted_statements, visit_each_child(node, sv(t), t.ctx))
	}
	append_exports_of_hoisted_declaration_s(t, &t.hoisted_statements, node)
	return nil
}

@(private = "file")
visit_class_declaration_s :: proc(t: ^SY, node: ^Node) -> ^Node {
	statements := make([dynamic]^Node)
	name := ef.get_local_name(node)
	hoist_variable_declaration(t.ctx, name)
	d := node.data.(ast.Class_Like)
	class_expr := ef.create_class_expression(visit_nodes(d.modifiers, Visitor{sys_modifier_visitor, t}), d.name, nil,
		visit_nodes(d.heritage_clauses, sv(t)), visit_nodes(d.members, sv(t)))
	ef.set_text_range(class_expr, node)
	append(&statements, ef.set_text_range(ef.create_expression_statement(ef.create_assignment(name, class_expr)), node))
	append_exports_of_hoisted_declaration_s(t, &statements, node)
	return many(statements)
}

@(private = "file")
visit_variable_statement_s :: proc(t: ^SY, node: ^Node) -> ^Node {
	d := node.data.(ast.Statement_Like)
	if !should_hoist_variable_declaration_list(t, d.child) { return visit_node(node, sv(t)) }
	statements := make([dynamic]^Node)
	list := d.child
	if list.flags & ast.BLOCK_SCOPED_FLAGS == {.Using} || list.flags & ast.BLOCK_SCOPED_FLAGS == ast.AWAIT_USING_FLAGS {
		modifiers := visit_nodes(d.modifiers, Visitor{sys_modifier_visitor, t})
		declarations := make([dynamic]^Node)
		for variable in list_nodes(list.data.(ast.List_Node).list) {
			vd := variable.data.(ast.Variable_Like)
			nvd := vd
			nvd.name = ef.get_generated_name_for_node(vd.name)
			nvd.exclamation_token = nil
			nvd.type = nil
			nvd.initializer = transform_initialized_variable_s(t, variable, false)
			append(&declarations, ef.update_node(variable, nvd))
		}
		ld := list.data.(ast.List_Node)
		nld := ld
		nld.list = ef.list_of(declarations)
		nd := d
		nd.modifiers = modifiers
		nd.child = ef.update_node(list, nld)
		append(&statements, ef.update_node(node, nd))
	} else {
		expressions := make([dynamic]^Node)
		is_exported_declaration := ast.has_syntactic_modifier(node, .Export)
		for variable in list_nodes(list.data.(ast.List_Node).list) {
			if variable.data.(ast.Variable_Like).initializer != nil {
				append(&expressions, transform_initialized_variable_s(t, variable, is_exported_declaration))
			} else {
				hoist_binding_element(t, variable)
			}
		}
		if len(expressions) > 0 {
			append(&statements, ef.set_text_range(ef.create_expression_statement(ef.inline_expressions(expressions[:])), node))
		}
	}
	if t.module_info.export_equals == nil {
		for decl in list_nodes(list.data.(ast.List_Node).list) {
			if decl.data.(ast.Variable_Like).initializer != nil {
				append_exports_of_binding_element_s(t, &statements, decl, false)
			}
		}
	}
	return many(statements)
}

@(private = "file")
hoist_binding_element :: proc(t: ^SY, node: ^Node) {
	name := node.data.(ast.Variable_Like).name
	if ast.is_binding_pattern(name) {
		for element in list_nodes(name.data.(ast.List_Node).list) {
			if element.kind != .Omitted_Expression { hoist_binding_element(t, element) }
		}
	} else {
		hoist_variable_declaration(t.ctx, ef.clone_node(name))
	}
}

@(private = "file")
should_hoist_variable_declaration_list :: proc(t: ^SY, node: ^Node) -> bool {
	return .No_Hoisting not_in ast.get_emit_flags(node) &&
		(t.enclosing_block_scoped_container.kind == .Source_File || ast.get_original_node(node).flags & ast.BLOCK_SCOPED_FLAGS == {})
}

@(private = "file")
create_exported_variable_assignment :: proc(user: rawptr, name, value: ^Node, location: ^Node) -> ^Node {
	return create_variable_assignment_s(cast(^SY)user, name, value, location, true)
}

@(private = "file")
create_non_exported_variable_assignment :: proc(user: rawptr, name, value: ^Node, location: ^Node) -> ^Node {
	return create_variable_assignment_s(cast(^SY)user, name, value, location, false)
}

@(private = "file")
create_variable_assignment_s :: proc(t: ^SY, name, value: ^Node, location: ^Node, is_exported_declaration: bool) -> ^Node {
	hoist_variable_declaration(t.ctx, ef.clone_node(name))
	a := ef.create_assignment(name, value)
	if location != nil { ef.set_text_range(a, location) }
	t.no_substitution[a] = true
	return is_exported_declaration ? create_export_expression_s(t, name, a) : a
}

@(private = "file")
transform_initialized_variable_s :: proc(t: ^SY, node: ^Node, is_exported_declaration: bool) -> ^Node {
	d := node.data.(ast.Variable_Like)
	cb: Create_Assignment_Callback = is_exported_declaration ? create_exported_variable_assignment : create_non_exported_variable_assignment
	if ast.is_binding_pattern(d.name) {
		return flatten_destructuring_assignment(node, sv(t), t.ctx, .All, false, cb, t)
	}
	if d.initializer != nil { return cb(t, d.name, visit_node(d.initializer, sv(t)), nil) }
	return d.name
}

@(private = "file")
append_exports_of_import_declaration_s :: proc(t: ^SY, statements: ^[dynamic]^Node, decl: ^Node) {
	if t.module_info.export_equals != nil { return }
	clause := decl.data.(ast.Module_Import_Export).clause
	if clause == nil { return }
	cd := clause.data.(ast.Pair)
	if cd.first != nil { append_exports_of_declaration_s(t, statements, clause) }
	if nb := cd.second; nb != nil {
		#partial switch nb.kind {
		case .Namespace_Import:
			append_exports_of_declaration_s(t, statements, nb)
		case .Named_Imports:
			for b in list_nodes(nb.data.(ast.List_Node).list) { append_exports_of_declaration_s(t, statements, b) }
		}
	}
}

@(private = "file")
append_exports_of_binding_element_s :: proc(t: ^SY, statements: ^[dynamic]^Node, decl: ^Node, export_self: bool) {
	if t.module_info.export_equals != nil { return }
	d := decl.data.(ast.Variable_Like)
	if ast.is_binding_pattern(d.name) {
		for e in list_nodes(d.name.data.(ast.List_Node).list) {
			if e.kind != .Omitted_Expression { append_exports_of_binding_element_s(t, statements, e, export_self) }
		}
	} else if !ast.is_generated_identifier(d.name) {
		exclude_name := ""
		has_exclude := false
		if export_self {
			append(statements, create_export_statement_s(t, d.name, ef.get_local_name(decl)))
			exclude_name = ast.identifier_text(d.name)
			has_exclude = true
		}
		append_exports_of_declaration_s(t, statements, decl, exclude_name, has_exclude)
	}
}

@(private = "file")
append_exports_of_hoisted_declaration_s :: proc(t: ^SY, statements: ^[dynamic]^Node, decl: ^Node) {
	if t.module_info.export_equals != nil { return }
	exclude_name := ""
	has_exclude := false
	if ast.has_syntactic_modifier(decl, .Export) {
		export_name := ast.has_syntactic_modifier(decl, .Default) ? ef.create_string_literal("default") : ast.node_name(decl)
		append(statements, create_export_statement_s(t, export_name, ef.get_local_name(decl)))
		exclude_name = export_name.kind == .String_Literal ? export_name.data.(ast.Literal).text : ast.identifier_text(export_name)
		has_exclude = true
	}
	if ast.node_name(decl) != nil { append_exports_of_declaration_s(t, statements, decl, exclude_name, has_exclude) }
}

@(private = "file")
append_exports_of_declaration_s :: proc(t: ^SY, statements: ^[dynamic]^Node, decl: ^Node, exclude_name := "", has_exclude := false) {
	if t.module_info.export_equals != nil { return }
	name := ef.get_declaration_name(decl)
	if name == nil { return }
	if specs, ok := t.module_info.export_specifiers[identifier_name_key(name)]; ok {
		for spec in specs {
			spec_name := spec.data.(ast.Pair).second
			if !has_exclude || module_export_name_text(spec_name) != exclude_name {
				append(statements, create_export_statement_s(t, spec_name, name))
			}
		}
	}
}

@(private = "file")
create_export_statement_s :: proc(t: ^SY, name: ^Node, value: ^Node, allow_comments := false) -> ^Node {
	statement := ef.create_expression_statement(create_export_expression_s(t, name, value))
	start_on_new_line(statement)
	if !allow_comments { ast.set_emit_flags(statement, ast.get_emit_flags(statement) + ast.EF_NO_COMMENTS) }
	return statement
}

@(private = "file")
create_export_expression_s :: proc(t: ^SY, name: ^Node, value: ^Node) -> ^Node {
	export_name := name.kind == .Identifier ? ef.create_string_literal_from_node(name) : name
	ast.set_emit_flags(value, ast.get_emit_flags(value) + ast.EF_NO_COMMENTS)
	call := ef.create_call(t.export_function, nil, ef.lists(export_name, value))
	ast.set_comment_range(call, comment_range_of(value))
	return call
}

@(private = "file")
comment_range_of :: proc(n: ^Node) -> ast.Text_Range {
	if n.emit_node != nil {
		if r, ok := n.emit_node.comment_range.?; ok { return r }
	}
	return {n.pos, n.end}
}

@(private = "file")
sys_top_level_nested_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^SY)user
	#partial switch node.kind {
	case .Variable_Statement:   return visit_variable_statement_s(t, node)
	case .Function_Declaration: return visit_function_declaration_s(t, node)
	case .Class_Declaration:    return visit_class_declaration_s(t, node)
	case .For_Statement:        return visit_for_statement_s(t, node, true)
	case .For_In_Statement, .For_Of_Statement:
		saved := t.enclosing_block_scoped_container
		t.enclosing_block_scoped_container = node
		d := node.data.(ast.For_Like)
		nd := d
		nd.initializer = visit_for_initializer(t, d.initializer)
		nd.condition = visit_node(d.condition, sv(t))
		nd.statement = visit_iteration_body(d.statement, tlv(t), t.ctx)
		r := ef.update_node(node, nd)
		t.enclosing_block_scoped_container = saved
		return r
	case .Do_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.first = visit_iteration_body(d.first, tlv(t), t.ctx)
		nd.second = visit_node(d.second, sv(t))
		return ef.update_node(node, nd)
	case .While_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.first = visit_node(d.first, sv(t))
		nd.second = visit_iteration_body(d.second, tlv(t), t.ctx)
		return ef.update_node(node, nd)
	case .Labeled_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.second = visit_node(d.second, tlv(t), .Block)
		if nd.second == nil { nd.second = ef.create_expression_statement(ef.create_identifier("")) }
		return ef.update_node(node, nd)
	case .With_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.first = visit_node(d.first, sv(t))
		nd.second = visit_node(d.second, tlv(t), .Block)
		return ef.update_node(node, nd)
	case .If_Statement:
		d := node.data.(ast.Triple)
		nd := d
		nd.first = visit_node(d.first, sv(t))
		nd.second = visit_node(d.second, tlv(t), .Block)
		if nd.second == nil { nd.second = ef.create_block(ef.create_node_array(nil)) }
		nd.third = visit_node(d.third, tlv(t), .Block)
		return ef.update_node(node, nd)
	case .Switch_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.first = visit_node(d.first, sv(t))
		nd.second = visit_node(d.second, tlv(t))
		return ef.update_node(node, nd)
	case .Case_Block:
		saved := t.enclosing_block_scoped_container
		t.enclosing_block_scoped_container = node
		d := node.data.(ast.List_Node)
		nd := d
		nd.list = visit_nodes(d.list, tlv(t))
		r := ef.update_node(node, nd)
		t.enclosing_block_scoped_container = saved
		return r
	case .Case_Clause:
		d := node.data.(ast.Case_Clause)
		nd := d
		nd.expression = visit_node(d.expression, sv(t))
		nd.statements = visit_nodes(d.statements, tlv(t))
		return ef.update_node(node, nd)
	case .Default_Clause, .Try_Statement:
		return visit_each_child(node, tlv(t), t.ctx)
	case .Catch_Clause:
		saved := t.enclosing_block_scoped_container
		t.enclosing_block_scoped_container = node
		d := node.data.(ast.Pair)
		nd := d
		nd.second = visit_node(d.second, tlv(t))
		r := ef.update_node(node, nd)
		t.enclosing_block_scoped_container = saved
		return r
	case .Block:
		saved := t.enclosing_block_scoped_container
		t.enclosing_block_scoped_container = node
		r := visit_each_child(node, tlv(t), t.ctx)
		t.enclosing_block_scoped_container = saved
		return r
	}
	return sys_visitor(user, node)
}

@(private = "file")
visit_for_statement_s :: proc(t: ^SY, node: ^Node, is_top_level: bool) -> ^Node {
	saved := t.enclosing_block_scoped_container
	t.enclosing_block_scoped_container = node
	d := node.data.(ast.For_Like)
	nd := d
	if is_top_level {
		nd.initializer = d.initializer != nil ? visit_for_initializer(t, d.initializer) : nil
	} else {
		nd.initializer = visit_node(d.initializer, sdv(t))
	}
	nd.condition = visit_node(d.condition, sv(t))
	nd.incrementor = visit_node(d.incrementor, sdv(t))
	nd.statement = visit_iteration_body(d.statement, is_top_level ? tlv(t) : sv(t), t.ctx)
	r := ef.update_node(node, nd)
	t.enclosing_block_scoped_container = saved
	return r
}

@(private = "file")
visit_for_initializer :: proc(t: ^SY, node: ^Node) -> ^Node {
	if node.kind == .Variable_Declaration_List && should_hoist_variable_declaration_list(t, node) {
		expressions := make([dynamic]^Node)
		for variable in list_nodes(node.data.(ast.List_Node).list) {
			append(&expressions, transform_initialized_variable_s(t, variable, false))
			if variable.data.(ast.Variable_Like).initializer == nil { hoist_binding_element(t, variable) }
		}
		return len(expressions) > 0 ? ef.inline_expressions(expressions[:]) : ef.create_omitted_expression()
	}
	return visit_node(node, sdv(t))
}

@(private = "file")
sys_visitor :: proc(user: rawptr, node: ^Node) -> ^Node { return sys_visitor_worker(cast(^SY)user, node, false) }

@(private = "file")
sys_discarded_value_visitor :: proc(user: rawptr, node: ^Node) -> ^Node { return sys_visitor_worker(cast(^SY)user, node, true) }

@(private = "file")
sys_visitor_worker :: proc(t: ^SY, node: ^Node, value_is_discarded: bool) -> ^Node {
	if ast.get_transform_flags(node) & (ast.TF_CONTAINS_DESTRUCTURING_ASSIGNMENT | ast.TF_CONTAINS_DYNAMIC_IMPORT | ast.TF_CONTAINS_UPDATE_EXPRESSION_FOR_IDENTIFIER) == 0 {
		return node
	}
	#partial switch node.kind {
	case .For_Statement:
		return visit_for_statement_s(t, node, false)
	case .Expression_Statement:
		return ef.update_node(node, ast.Single{child = visit_node(node.data.(ast.Single).child, sdv(t))})
	case .Parenthesized_Expression, .Partially_Emitted_Expression:
		d := node.data.(ast.Single)
		nd := d
		nd.child = visit_node(d.child, value_is_discarded ? sdv(t) : sv(t))
		return ef.update_node(node, nd)
	case .Binary_Expression:
		if is_destructuring_assignment(node) {
			if has_exported_reference_in_destructuring_target(t, node.data.(ast.Binary).left) {
				return flatten_destructuring_assignment(node, sv(t), t.ctx, .All, !value_is_discarded)
			}
			return visit_each_child(node, sv(t), t.ctx)
		}
	case .Call_Expression:
		if is_import_call(node) { return visit_import_call_expression_s(t, node) }
	case .Prefix_Unary_Expression, .Postfix_Unary_Expression:
		return visit_prefix_or_postfix_unary_expression_s(t, node, value_is_discarded)
	}
	return visit_each_child(node, sv(t), t.ctx)
}

@(private = "file")
visit_import_call_expression_s :: proc(t: ^SY, node: ^Node) -> ^Node {
	external_module_name := get_external_module_name_literal(node, t.resolver)
	args := node.data.(ast.Call).arguments
	first_argument := len(list_nodes(args)) > 0 ? visit_node(args.nodes[0], sv(t)) : nil
	argument := first_argument
	if external_module_name != nil && (first_argument == nil || first_argument.kind != .String_Literal || first_argument.data.(ast.Literal).text != external_module_name.data.(ast.Literal).text) {
		argument = external_module_name
	}
	return ef.create_call(ef.create_property_access(t.context_object, ef.create_identifier("import")), nil, argument != nil ? ef.list1(argument) : ef.create_node_array(nil))
}

@(private = "file")
has_exported_reference_in_destructuring_target :: proc(t: ^SY, node: ^Node) -> bool {
	#partial switch node.kind {
	case .Binary_Expression:
		if node.data.(ast.Binary).operator_token.kind == .Equals_Token {
			return has_exported_reference_in_destructuring_target(t, node.data.(ast.Binary).left)
		}
	case .Spread_Element, .Spread_Assignment:
		if node.kind == .Spread_Element { return has_exported_reference_in_destructuring_target(t, node.data.(ast.Single).child) }
	case .Object_Literal_Expression, .Array_Literal_Expression:
		for e in list_nodes(node.data.(ast.List_Node).list) {
			if has_exported_reference_in_destructuring_target(t, e) { return true }
		}
	case .Shorthand_Property_Assignment:
		return has_exported_reference_in_destructuring_target(t, node.data.(ast.Variable_Like).name)
	case .Property_Assignment:
		return has_exported_reference_in_destructuring_target(t, node.data.(ast.Variable_Like).initializer)
	case .Identifier:
		container := checker.resolver_get_referenced_export_container(t.resolver, node)
		return container != nil && container.kind == .Source_File
	}
	return false
}

@(private = "file")
visit_prefix_or_postfix_unary_expression_s :: proc(t: ^SY, node: ^Node, value_is_discarded: bool) -> ^Node {
	d := node.data.(ast.Single)
	operand := d.child
	if (d.op == .Plus_Plus_Token || d.op == .Minus_Minus_Token) && operand.kind == .Identifier && !ast.is_generated_identifier(operand) &&
	   .Local_Name not_in ast.get_emit_flags(operand) && !is_declaration_name_of_enum_or_namespace_s(operand) {
		exported_names := get_exports_s(t, operand)
		if len(exported_names) > 0 {
			temp: ^Node
			expression := visit_node(operand, sv(t))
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
				expression = create_export_expression_s(t, export_name, expression)
			}
			if temp != nil {
				expression = ef.set_text_range(ef.create_comma(expression, temp), node)
			}
			return expression
		}
	}
	return visit_each_child(node, sv(t), t.ctx)
}

@(private = "file")
is_declaration_name_of_enum_or_namespace_s :: proc(node: ^Node) -> bool {
	parse := ast.get_parse_tree_node(node)
	if parse != nil && parse.parent != nil {
		#partial switch parse.parent.kind {
		case .Enum_Declaration, .Module_Declaration:
			return parse == parse.parent.data.(ast.Declaration).name
		}
	}
	return false
}

// ---------------------------------------------------------------------------
// Hooks

@(private = "file")
sys_on_emit_node :: proc(user: rawptr, ctx: ^Context, prev: int, p: ^ef.Printer, hint: Emit_Hint, node: ^Node) {
	t := cast(^SY)user
	if node.kind == .Source_File {
		id := ast.get_original_node(node)
		t.current_source_file = node
		t.module_info = t.module_info_map[id]
		t.export_function = t.export_function_map[id]
		t.context_object = t.context_object_map[id]
		ctx_emit_prev(ctx, prev, p, hint, node)
		t.current_source_file = nil
		t.module_info = nil
		t.export_function = nil
		t.context_object = nil
		return
	}
	ctx_emit_prev(ctx, prev, p, hint, node)
}

@(private = "file")
sys_on_substitute_node :: proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node_in: ^Node) -> ^Node {
	t := cast(^SY)user
	node := ctx_substitute_prev(ctx, prev, hint, node_in)
	if t.no_substitution[node] { return node }
	if hint == .Expression {
		#partial switch node.kind {
		case .Identifier:        return substitute_expression_identifier_s(t, node)
		case .Binary_Expression: return substitute_binary_expression_s(t, node)
		case .Meta_Property:
			if node.data.(ast.Single).op == .Import_Keyword {
				return ef.create_property_access(t.context_object, ef.create_identifier("meta"))
			}
		}
		return node
	}
	if hint == .Unspecified && node.kind == .Shorthand_Property_Assignment {
		name := node.data.(ast.Variable_Like).name
		if !ast.is_generated_identifier(name) && .Local_Name not_in ast.get_emit_flags(name) {
			if r := substitute_import_reference(t, name); r != nil {
				return ef.set_text_range(ef.create_property_assignment(ef.clone_node(name), r), node)
			}
		}
	}
	return node
}

@(private = "file")
substitute_import_reference :: proc(t: ^SY, node: ^Node) -> ^Node {
	import_declaration := checker.resolver_get_referenced_import_declaration(t.resolver, node)
	if import_declaration == nil { return nil }
	if import_declaration.kind == .Import_Clause {
		return ef.create_property_access(ef.get_generated_name_for_node(import_declaration.parent), ef.create_identifier("default"))
	} else if import_declaration.kind == .Import_Specifier {
		sd := import_declaration.data.(ast.Pair)
		imported_name := sd.first != nil ? sd.first : sd.second
		target_node := import_declaration
		if p := import_declaration.parent; p != nil && p.parent != nil && p.parent.parent != nil { target_node = p.parent.parent }
		target := ef.get_generated_name_for_node(target_node)
		return imported_name.kind == .String_Literal ? ef.create_element_access(target, ef.clone_node(imported_name)) : ef.create_property_access(target, ef.clone_node(imported_name))
	}
	return nil
}

@(private = "file")
substitute_expression_identifier_s :: proc(t: ^SY, node: ^Node) -> ^Node {
	if .Helper_Name in ast.get_emit_flags(node) {
		if t.current_source_file != nil {
			orig := ast.get_original_node(t.current_source_file)
			if orig.emit_node != nil && orig.emit_node.external_helpers_module_name != nil {
				return ef.create_property_access(orig.emit_node.external_helpers_module_name, node)
			}
		}
		return node
	}
	if !ast.is_generated_identifier(node) && .Local_Name not_in ast.get_emit_flags(node) {
		if r := substitute_import_reference(t, node); r != nil { return ef.set_text_range(r, node) }
	}
	return node
}

@(private = "file")
substitute_binary_expression_s :: proc(t: ^SY, node: ^Node) -> ^Node {
	d := node.data.(ast.Binary)
	if ast.is_assignment_operator(d.operator_token.kind) && d.left.kind == .Identifier &&
	   (!ast.is_generated_identifier(d.left) || is_file_level_reserved_generated_identifier(d.left)) && .Local_Name not_in ast.get_emit_flags(d.left) {
		exported_names := get_exports_s(t, d.left)
		if len(exported_names) > 0 {
			expression := node
			for export_name in exported_names {
				t.no_substitution[expression] = true
				expression = create_export_expression_s(t, export_name, expression)
			}
			return expression
		}
	}
	return node
}

@(private = "file")
get_exports_s :: proc(t: ^SY, name: ^Node) -> []^Node {
	exported_names := make([dynamic]^Node)
	info := t.module_info
	value_declaration := get_referenced_declaration_s(t, name)
	if value_declaration != nil {
		export_container := checker.resolver_get_referenced_export_container(t.resolver, name, false)
		if export_container != nil && export_container.kind == .Source_File {
			append(&exported_names, ef.get_declaration_name(value_declaration))
		}
		if info != nil {
			if b, ok := info.exported_bindings[ast.get_original_node(value_declaration)]; ok { append(&exported_names, ..b[:]) }
		}
	} else if ast.is_generated_identifier(name) && is_file_level_reserved_generated_identifier(name) && info != nil {
		if specs, ok := info.export_specifiers[identifier_name_key(name)]; ok {
			for s in specs { append(&exported_names, s.data.(ast.Pair).second) }
		}
	}
	return exported_names[:]
}

@(private = "file")
get_referenced_declaration_s :: proc(t: ^SY, name: ^Node) -> ^Node {
	if ast.is_generated_identifier(name) { return nil }
	import_declaration := checker.resolver_get_referenced_import_declaration(t.resolver, name)
	if import_declaration != nil { return import_declaration }
	value_declaration := checker.resolver_get_referenced_value_declaration(t.resolver, name)
	info := t.module_info
	if value_declaration != nil && info != nil && ast.get_original_node(value_declaration) in info.exported_bindings { return value_declaration }
	declarations := checker.resolver_get_referenced_value_declarations(t.resolver, name)
	for declaration in declarations {
		if declaration != value_declaration && info != nil && ast.get_original_node(declaration) in info.exported_bindings { return declaration }
	}
	return value_declaration
}
