package transformers

// `using` / `await using` declarations downlevel (TS transformers/esnext.ts
// transformESNext).

import "../ast"
import ef "../emitter"

@(private = "file")
Using_Kind :: enum u8 { None, Sync, Async }

ESNext_Transformer :: struct {
	ctx:                    ^Context,
	export_bindings:        map[string]^Node,
	export_binding_order:   [dynamic]string,
	export_vars:            [dynamic]^Node,
	default_export_binding: ^Node,
	export_equals_binding:  ^Node,
}

@(private = "file")
TN :: ESNext_Transformer

transform_esnext_create :: proc(ctx: ^Context) -> ^ESNext_Transformer {
	t := new(ESNext_Transformer)
	t.ctx = ctx
	return t
}

transform_esnext_source_file :: proc(t: ^TN, node: ^Node) -> ^Node {
	sf := node.data.(ast.Source_File_Data).file
	if sf.is_declaration_file { return node }
	visited := esn_visitor(t, node)
	ast.add_emit_helpers(visited, read_emit_helpers(t.ctx)[:])
	t.export_vars = nil
	t.export_bindings = nil
	t.export_binding_order = nil
	t.default_export_binding = nil
	return visited
}

@(private = "file") vn :: proc(t: ^TN) -> Visitor { return Visitor{esn_visitor, t} }

@(private = "file")
esn_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^TN)user
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_ESNEXT == 0 { return node }
	#partial switch node.kind {
	case .Source_File:    return visit_source_file_n(t, node)
	case .Block:          return visit_block_n(t, node)
	case .For_Statement:  return visit_for_statement_n(t, node)
	case .For_Of_Statement: return visit_for_of_statement_n(t, node)
	case .Switch_Statement: return visit_switch_statement_n(t, node)
	}
	return visit_each_child(node, vn(t), t.ctx)
}

@(private = "file")
count_prologue_statements :: proc(statements: []^Node) -> int {
	for s, i in statements {
		if !ast.is_prologue_directive(s) && .Custom_Prologue not_in ast.get_emit_flags(s) { return i }
	}
	return 0
}

@(private = "file")
get_using_kind_of_variable_declaration_list :: proc(node: ^Node) -> Using_Kind {
	f := node.flags & ast.BLOCK_SCOPED_FLAGS
	if f == ast.AWAIT_USING_FLAGS { return .Async }
	if f == {.Using} { return .Sync }
	return .None
}

@(private = "file")
get_using_kind :: proc(statement: ^Node) -> Using_Kind {
	if statement.kind == .Variable_Statement { return get_using_kind_of_variable_declaration_list(statement.data.(ast.Statement_Like).child) }
	return .None
}

@(private = "file")
get_using_kind_of_statements :: proc(statements: []^Node) -> Using_Kind {
	result := Using_Kind.None
	for s in statements {
		k := get_using_kind(s)
		if k == .Async { return .Async }
		if k > result { result = k }
	}
	return result
}

@(private = "file")
visit_array_range :: proc(t: ^TN, out: ^[dynamic]^Node, statements: []^Node, start, count: int) {
	for s in statements[start:start + count] {
		r := esn_visitor(t, s)
		if r == nil { continue }
		if r.kind == .Syntax_List {
			append(out, ..r.data.(ast.List_Node).list.nodes)
		} else {
			append(out, r)
		}
	}
}

@(private = "file")
visit_source_file_n :: proc(t: ^TN, node: ^Node) -> ^Node {
	stmts := list_nodes(node.data.(ast.Source_File_Data).statements)
	using_kind := get_using_kind_of_statements(stmts)
	if using_kind == .None { return visit_each_child(node, vn(t), t.ctx) }
	start_lexical_environment(t.ctx)
	t.export_bindings = make(map[string]^Node)
	t.export_binding_order = make([dynamic]string)
	t.export_vars = make([dynamic]^Node)
	prologue_count := count_prologue_statements(stmts)
	top_level := make([dynamic]^Node)
	visit_array_range(t, &top_level, stmts, 0, prologue_count)
	pos := prologue_count
	for pos < len(stmts) {
		if get_using_kind(stmts[pos]) != .None {
			if pos > prologue_count { visit_array_range(t, &top_level, stmts, prologue_count, pos - prologue_count) }
			break
		}
		pos += 1
	}
	env_binding := ef.create_unique_name("env")
	body_statements := transform_using_declarations(t, stmts, pos, len(stmts), env_binding, &top_level)
	if len(t.export_binding_order) > 0 {
		specs := make([dynamic]^Node)
		for k in t.export_binding_order { append(&specs, t.export_bindings[k]) }
		append(&top_level, ef.create_export_declaration(nil, false, ef.create_named_exports(ef.list_of(specs))))
	}
	append(&top_level, ..end_lexical_environment(t.ctx)[:])
	if len(t.export_vars) > 0 {
		append(&top_level, ef.create_variable_statement(ef.list1(ef.create_modifier(.Export_Keyword)), ef.create_variable_declaration_list(ef.list_of(t.export_vars), {.Let})))
	}
	append(&top_level, ..create_downlevel_using_statements(t, body_statements[:], env_binding, using_kind == .Async)[:])
	if t.export_equals_binding != nil {
		append(&top_level, ef.create_export_assignment(nil, true, t.export_equals_binding))
	}
	return ef.update_source_file_statements(node, ef.list_of(top_level))
}

@(private = "file")
visit_block_n :: proc(t: ^TN, node: ^Node) -> ^Node {
	stmts := list_nodes(node.data.(ast.List_Node).list)
	using_kind := get_using_kind_of_statements(stmts)
	if using_kind == .None { return visit_each_child(node, vn(t), t.ctx) }
	prologue_count := count_prologue_statements(stmts)
	env_binding := ef.create_unique_name("env")
	out := make([dynamic]^Node)
	visit_array_range(t, &out, stmts, 0, prologue_count)
	body := transform_using_declarations(t, stmts, prologue_count, len(stmts), env_binding, nil)
	append(&out, ..create_downlevel_using_statements(t, body[:], env_binding, using_kind == .Async)[:])
	return ef.update_block(node, ef.list_of(out))
}

@(private = "file")
visit_for_statement_n :: proc(t: ^TN, node: ^Node) -> ^Node {
	d := node.data.(ast.For_Like)
	if d.initializer != nil && d.initializer.kind == .Variable_Declaration_List && get_using_kind_of_variable_declaration_list(d.initializer) != .None {
		nd := d
		nd.initializer = nil
		block := ef.create_block(ef.lists(ef.create_variable_statement(nil, d.initializer), ef.update_node(node, nd)))
		return visit_node(block, vn(t))
	}
	return visit_each_child(node, vn(t), t.ctx)
}

@(private = "file")
visit_for_of_statement_n :: proc(t: ^TN, node: ^Node) -> ^Node {
	d := node.data.(ast.For_Like)
	init := d.initializer
	if init.kind == .Variable_Declaration_List && get_using_kind_of_variable_declaration_list(init) != .None {
		decls := list_nodes(init.data.(ast.List_Node).list)
		for_decl := len(decls) > 0 ? decls[0] : ef.create_variable_declaration(ef.create_temp_variable(nil, nil))
		is_await_using := get_using_kind_of_variable_declaration_list(init) == .Async
		fd := for_decl.data.(ast.Variable_Like)
		temp := ef.get_generated_name_for_node(fd.name)
		nfd := fd
		nfd.exclamation_token = nil
		nfd.type = nil
		nfd.initializer = temp
		using_var := ef.update_node(for_decl, nfd)
		using_var_list := ef.create_variable_declaration_list(ef.list1(using_var), is_await_using ? ast.AWAIT_USING_FLAGS : {.Using})
		using_var_statement := ef.create_variable_statement(nil, using_var_list)
		body: ^Node
		if d.statement.kind == .Block {
			s := make([dynamic]^Node)
			append(&s, using_var_statement)
			append(&s, ..list_nodes(d.statement.data.(ast.List_Node).list))
			body = ef.update_block(d.statement, ef.list_of(s))
		} else {
			body = ef.create_block(ef.lists(using_var_statement, d.statement), true)
		}
		nd := d
		nd.initializer = ef.create_variable_declaration_list(ef.list1(ef.create_variable_declaration(temp)), {.Const})
		nd.statement = body
		updated := ef.update_node(node, nd)
		return visit_node(updated, vn(t))
	}
	return visit_each_child(node, vn(t), t.ctx)
}

@(private = "file")
visit_switch_statement_n :: proc(t: ^TN, node: ^Node) -> ^Node {
	d := node.data.(ast.Pair)
	clauses := list_nodes(d.second.data.(ast.List_Node).list)
	using_kind := Using_Kind.None
	for c in clauses {
		k := get_using_kind_of_statements(list_nodes(c.data.(ast.Case_Clause).statements))
		if k == .Async { using_kind = .Async; break }
		if k > using_kind { using_kind = k }
	}
	if using_kind == .None { return visit_each_child(node, vn(t), t.ctx) }
	env_binding := ef.create_unique_name("env")
	new_clauses := make([dynamic]^Node)
	for c in clauses {
		cd := c.data.(ast.Case_Clause)
		cs := list_nodes(cd.statements)
		if get_using_kind_of_statements(cs) != .None {
			ncd := cd
			if c.kind == .Case_Clause { ncd.expression = visit_node(cd.expression, vn(t)) }
			ncd.statements = ef.list_of(transform_using_declarations(t, cs, 0, len(cs), env_binding, nil))
			append(&new_clauses, ef.update_node(c, ncd))
		} else {
			append(&new_clauses, visit_each_child(c, vn(t), t.ctx))
		}
	}
	cbd := d.second.data.(ast.List_Node)
	ncbd := cbd
	ncbd.list = ef.list_of(new_clauses)
	nd := d
	nd.first = visit_node(d.first, vn(t))
	nd.second = ef.update_node(d.second, ncbd)
	stmts := create_downlevel_using_statements(t, []^Node{ef.update_node(node, nd)}, env_binding, using_kind == .Async)
	return many(stmts)
}

@(private = "file")
transform_using_declarations :: proc(t: ^TN, statements_in: []^Node, start, end: int, env_binding: ^Node, top_level: ^[dynamic]^Node) -> [dynamic]^Node {
	statements := make([dynamic]^Node)
	for i in start ..< end {
		statement := statements_in[i]
		using_kind := get_using_kind(statement)
		if using_kind != .None {
			sd := statement.data.(ast.Statement_Like)
			declarations := make([dynamic]^Node)
			for declaration_in in list_nodes(sd.child.data.(ast.List_Node).list) {
				declaration := declaration_in
				if declaration.data.(ast.Variable_Like).name.kind != .Identifier {
					clear(&declarations)
					break
				}
				if is_named_evaluation(declaration) { declaration = transform_named_evaluation(t.ctx, declaration) }
				dd := declaration.data.(ast.Variable_Like)
				initializer := visit_node(dd.initializer, vn(t))
				if initializer == nil { initializer = ef.create_void_zero() }
				ndd := dd
				ndd.exclamation_token = nil
				ndd.type = nil
				ndd.initializer = create_add_disposable_resource_helper(t.ctx, env_binding, initializer, using_kind == .Async)
				append(&declarations, ef.update_node(declaration, ndd))
			}
			if len(declarations) > 0 {
				var_list := ef.create_variable_declaration_list(ef.list_of(declarations), {.Const})
				ast.set_original_node(var_list, sd.child)
				ef.set_text_range(var_list, sd.child)
				nsd := sd
				nsd.modifiers = nil
				nsd.child = var_list
				hoist_or_append(t, &statements, ef.update_node(statement, nsd), top_level)
				continue
			}
		}
		result := esn_visitor(t, statement)
		if result == nil { continue }
		if result.kind == .Syntax_List {
			for r in result.data.(ast.List_Node).list.nodes { hoist_or_append(t, &statements, r, top_level) }
		} else {
			hoist_or_append(t, &statements, result, top_level)
		}
	}
	return statements
}

@(private = "file")
hoist_or_append :: proc(t: ^TN, statements: ^[dynamic]^Node, node: ^Node, top_level: ^[dynamic]^Node) {
	r := node
	if top_level != nil {
		#partial switch node.kind {
		case .Import_Declaration, .Import_Equals_Declaration, .Export_Declaration, .Function_Declaration:
			append(top_level, node)
			r = nil
		case .Export_Assignment:
			r = node.data.(ast.Statement_Like).is_export_equals ? hoist_export_equals(t, node) : hoist_export_default(t, node)
		case .Class_Declaration:
			r = hoist_class_declaration(t, node)
		case .Variable_Statement:
			r = hoist_variable_statement(t, node)
		}
	}
	if r != nil { append(statements, r) }
}

@(private = "file")
default_binding_name :: proc() -> ^Node {
	return ef.create_unique_name("_default", {.Reserved_In_Nested_Scopes, .File_Level, .Optimistic})
}

@(private = "file")
hoist_export_default :: proc(t: ^TN, node: ^Node) -> ^Node {
	if t.default_export_binding != nil { return node }
	t.default_export_binding = default_binding_name()
	hoist_binding_identifier(t, t.default_export_binding, true, "default", true, node)
	expression := node.data.(ast.Statement_Like).child
	inner := ef.skip_outer_expressions(expression)
	if is_named_evaluation(inner) {
		inner = transform_named_evaluation(t.ctx, inner, false, "default")
		expression = ef.restore_outer_expressions(expression, inner)
	}
	return ef.create_expression_statement(ef.create_assignment(t.default_export_binding, expression))
}

@(private = "file")
hoist_export_equals :: proc(t: ^TN, node: ^Node) -> ^Node {
	if t.export_equals_binding != nil { return node }
	t.export_equals_binding = default_binding_name()
	hoist_variable_declaration(t.ctx, t.export_equals_binding)
	return ef.create_expression_statement(ef.create_assignment(t.export_equals_binding, node.data.(ast.Statement_Like).child))
}

@(private = "file")
convert_to_class_expression :: proc(node: ^Node) -> ^Node {
	d := node.data.(ast.Class_Like)
	ms := make([dynamic]^Node)
	for m in list_nodes(d.modifiers) {
		if m.kind != .Export_Keyword && m.kind != .Default_Keyword { append(&ms, m) }
	}
	mods: ^List = d.modifiers != nil ? ef.list_of(ms) : nil
	updated := ef.create_class_expression(mods, d.name, d.type_parameters, d.heritage_clauses, d.members)
	ast.set_original_node(updated, node)
	ef.set_text_range(updated, node)
	if snl, _ := ast.get_starts_on_new_line(node); snl { start_on_new_line(updated) }
	return updated
}

@(private = "file")
hoist_class_declaration :: proc(t: ^TN, node: ^Node) -> ^Node {
	d := node.data.(ast.Class_Like)
	if d.name == nil && t.default_export_binding != nil { return node }
	is_exported := ast.has_syntactic_modifier(node, .Export)
	is_default := ast.has_syntactic_modifier(node, .Default)
	expression := convert_to_class_expression(node)
	if d.name != nil {
		hoist_binding_identifier(t, ef.get_local_name(node), is_exported && !is_default, "", false, node)
		expression = ef.create_assignment(ef.get_declaration_name(node), expression)
		if is_named_evaluation(expression) { expression = transform_named_evaluation(t.ctx, expression, false) }
		ast.set_original_node(expression, node)
		ast.set_source_map_range(expression, source_map_range(node_text_range(node)))
		ast.set_comment_range(expression, node_text_range(node))
	}
	if is_default && t.default_export_binding == nil {
		t.default_export_binding = default_binding_name()
		hoist_binding_identifier(t, t.default_export_binding, true, "default", true, node)
		expression = ef.create_assignment(t.default_export_binding, expression)
		if is_named_evaluation(expression) { expression = transform_named_evaluation(t.ctx, expression, false, "default") }
		ast.set_original_node(expression, node)
	}
	return ef.create_expression_statement(expression)
}

@(private = "file")
hoist_variable_statement :: proc(t: ^TN, node: ^Node) -> ^Node {
	expressions := make([dynamic]^Node)
	is_exported := ast.has_syntactic_modifier(node, .Export)
	for variable in list_nodes(node.data.(ast.Statement_Like).child.data.(ast.List_Node).list) {
		hoist_binding_element_n(t, variable, is_exported, variable)
		if variable.data.(ast.Variable_Like).initializer != nil {
			append(&expressions, hoist_initialized_variable(variable))
		}
	}
	if len(expressions) > 0 {
		statement := ef.create_expression_statement(ef.inline_expressions(expressions[:]))
		ast.set_original_node(statement, node)
		ast.set_comment_range(statement, node_text_range(node))
		ast.set_source_map_range(statement, source_map_range(node_text_range(node)))
		return statement
	}
	return nil
}

@(private = "file")
hoist_initialized_variable :: proc(node: ^Node) -> ^Node {
	d := node.data.(ast.Variable_Like)
	target: ^Node
	if d.name.kind == .Identifier {
		target = ef.clone_node(d.name)
		ast.set_emit_flags(target, ast.get_emit_flags(target) - {.Local_Name, .Export_Name, .Internal_Name})
	} else {
		target = convert_to_assignment_element_target(d.name)
	}
	assignment := ef.create_assignment(target, d.initializer)
	ast.set_original_node(assignment, node)
	ast.set_comment_range(assignment, node_text_range(node))
	ast.set_source_map_range(assignment, source_map_range(node_text_range(node)))
	return assignment
}

@(private = "file")
hoist_binding_element_n :: proc(t: ^TN, node: ^Node, is_exported_declaration: bool, original: ^Node) {
	name := node.data.(ast.Variable_Like).name
	if ast.is_binding_pattern(name) {
		for element in list_nodes(name.data.(ast.List_Node).list) {
			if element.kind != .Omitted_Expression { hoist_binding_element_n(t, element, is_exported_declaration, original) }
		}
	} else {
		hoist_binding_identifier(t, name, is_exported_declaration, "", false, original)
	}
}

@(private = "file")
hoist_binding_identifier :: proc(t: ^TN, node: ^Node, is_export: bool, export_alias: string, has_alias: bool, original: ^Node) {
	name := ast.is_generated_identifier(node) ? node : ef.clone_node(node)
	if is_export {
		if !has_alias && .Local_Name not_in ast.get_emit_flags(name) {
			var_decl := ef.create_variable_declaration(name)
			if original != nil { ast.set_original_node(var_decl, original) }
			append(&t.export_vars, var_decl)
			return
		}
		local_name := has_alias ? name : nil
		export_name := has_alias ? ef.create_identifier(export_alias) : name
		specifier := ef.create_export_specifier(false, local_name, export_name)
		if original != nil { ast.set_original_node(specifier, original) }
		key := identifier_name_key(name)
		if !(key in t.export_bindings) { append(&t.export_binding_order, key) }
		t.export_bindings[key] = specifier
	}
	hoist_variable_declaration(t.ctx, name)
}

@(private = "file")
create_downlevel_using_statements :: proc(t: ^TN, body_statements: []^Node, env_binding: ^Node, async: bool) -> [dynamic]^Node {
	statements := make([dynamic]^Node)
	env_object := ef.create_object_literal(ef.lists(
		ef.create_property_assignment(ef.create_identifier("stack"), ef.create_array_literal(ef.create_node_array(nil))),
		ef.create_property_assignment(ef.create_identifier("error"), ef.create_void_zero()),
		ef.create_property_assignment(ef.create_identifier("hasError"), ef.create_false())))
	env_var := ef.create_variable_declaration(env_binding, nil, nil, env_object)
	append(&statements, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(env_var), {.Const})))
	bs := make([dynamic]^Node)
	append(&bs, ..body_statements)
	try_block := ef.create_block(ef.list_of(bs), true)
	body_catch_binding := ef.create_unique_name("e")
	catch_clause := create_catch_clause(ef.create_variable_declaration(body_catch_binding), ef.create_block(ef.lists(
		ef.create_expression_statement(ef.create_assignment(ef.create_property_access_name(env_binding, "error"), body_catch_binding)),
		ef.create_expression_statement(ef.create_assignment(ef.create_property_access_name(env_binding, "hasError"), ef.create_true()))), true))
	finally_block: ^Node
	if async {
		result := ef.create_unique_name("result")
		finally_block = ef.create_block(ef.lists(
			ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(
				ef.create_variable_declaration(result, nil, nil, create_dispose_resources_helper(t.ctx, env_binding))), {.Const})),
			ef.create_if(result, ef.create_expression_statement(ef.create_await(result)))), true)
	} else {
		finally_block = ef.create_block(ef.list1(ef.create_expression_statement(create_dispose_resources_helper(t.ctx, env_binding))), true)
	}
	append(&statements, create_try_statement(try_block, catch_clause, finally_block))
	return statements
}

create_add_disposable_resource_helper :: proc(ctx: ^Context, env_binding, value: ^Node, async: bool) -> ^Node {
	request_emit_helper(ctx, &ADD_DISPOSABLE_RESOURCE_HELPER)
	return ef.create_call(get_unscoped_helper_name("__addDisposableResource"), nil, ef.lists(env_binding, value, async ? ef.create_true() : ef.create_false()))
}

create_dispose_resources_helper :: proc(ctx: ^Context, env_binding: ^Node) -> ^Node {
	request_emit_helper(ctx, &DISPOSE_RESOURCES_HELPER)
	return ef.create_call(get_unscoped_helper_name("__disposeResources"), nil, ef.list1(env_binding))
}
