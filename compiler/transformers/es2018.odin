package transformers

// ES2018 downlevel (TS transformers/es2018.ts transformES2018): object
// rest/spread, async generators, for-await-of and template literal
// revision. Also TS transformers/taggedTemplate.ts.

import "core:strings"
import "../ast"
import "../checker"
import "../core"
import ef "../emitter"
import "../scanner"

ES2018_Transformer :: struct {
	ctx:                                 ^Context,
	resolver:                            ^checker.Checker,
	options:                             ^core.Compiler_Options,
	language_version:                    core.Script_Target,
	exported_variable_statement:         bool,
	async_methods_with_super_enabled:    bool,
	enclosing_function_flags:            int,
	parameters_with_preceding_rest:      map[^Node]bool,
	has_parameters_with_preceding_rest:  bool,
	enclosing_super_container_flags:     checker.Node_Check_Flags,
	has_lexical_this:                    bool,
	iteration_container:                 bool,
	current_source_file:                 ^Node,
	tagged_template_string_declarations: [dynamic]^Node,
	captured_super_properties:           ^[dynamic]string,
	has_super_element_access:            bool,
	substituted_super_accessors:         map[^Node]bool,
}

@(private = "file")
T18 :: ES2018_Transformer

transform_es2018_create :: proc(ctx: ^Context) -> ^ES2018_Transformer {
	t := new(ES2018_Transformer)
	t.ctx = ctx
	t.resolver = ctx.resolver
	t.options = ctx.options
	t.language_version = ctx.target
	add_emit_hook(ctx, es2018_on_emit_node, t)
	add_substitute_hook(ctx, es2018_on_substitute_node, t)
	return t
}

// Hierarchy facts: has_lexical_this, iteration_container.
@(private = "file")
Facts :: struct { has_lexical_this, iteration_container: bool }

@(private = "file")
enter :: proc(t: ^T18, has_lexical_this: Maybe(bool), iteration_container: bool) -> Facts {
	saved := Facts{t.has_lexical_this, t.iteration_container}
	if v, ok := has_lexical_this.?; ok { t.has_lexical_this = v }
	t.iteration_container = iteration_container
	return saved
}

@(private = "file")
exit :: proc(t: ^T18, f: Facts) {
	t.has_lexical_this = f.has_lexical_this
	t.iteration_container = f.iteration_container
}

transform_es2018_source_file :: proc(t: ^T18, node: ^Node) -> ^Node {
	if node.data.(ast.Source_File_Data).file.is_declaration_file { return node }
	t.current_source_file = node
	t.tagged_template_string_declarations = nil
	saved := enter(t, !is_effective_strict_mode_source_file(node, t.options), false)
	t.exported_variable_statement = false
	visited := visit_each_child(node, v18(t), t.ctx)
	if len(t.tagged_template_string_declarations) > 0 {
		statements := make([dynamic]^Node)
		append(&statements, ..list_nodes(visited.data.(ast.Source_File_Data).statements))
		append(&statements, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list_of(t.tagged_template_string_declarations))))
		visited = ef.update_source_file_statements(visited, ef.set_list_range(ef.list_of(statements), node.data.(ast.Source_File_Data).statements))
	}
	exit(t, saved)
	ast.add_emit_helpers(visited, read_emit_helpers(t.ctx)[:])
	t.current_source_file = nil
	t.tagged_template_string_declarations = nil
	return visited
}

@(private = "file")
v18 :: proc(t: ^T18) -> Visitor { return Visitor{es2018_visitor, t} }
@(private = "file")
vu18 :: proc(t: ^T18) -> Visitor { return Visitor{es2018_visitor_unused, t} }

@(private = "file")
es2018_visitor :: proc(user: rawptr, node: ^Node) -> ^Node { return es2018_visitor_worker(cast(^T18)user, node, false) }
@(private = "file")
es2018_visitor_unused :: proc(user: rawptr, node: ^Node) -> ^Node { return es2018_visitor_worker(cast(^T18)user, node, true) }

@(private = "file")
visitor_no_async_modifier :: proc(user: rawptr, node: ^Node) -> ^Node {
	return node.kind == .Async_Keyword ? nil : node
}

@(private = "file")
is_async_generator_context :: proc(t: ^T18) -> bool {
	return t.enclosing_function_flags & checker.FF_Async != 0 && t.enclosing_function_flags & checker.FF_Generator != 0
}

@(private = "file")
es2018_visitor_worker :: proc(t: ^T18, node: ^Node, unused: bool) -> ^Node {
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_ES2018 == 0 { return node }
	#partial switch node.kind {
	case .Await_Expression:
		if is_async_generator_context(t) {
			r := ef.create_yield(nil, create_await_helper(t.ctx, visit_node(node.data.(ast.Single).child, v18(t))))
			return ast.set_original_node(ef.set_text_range(r, node), node)
		}
	case .Yield_Expression:
		if is_async_generator_context(t) {
			d := node.data.(ast.Pair)
			if d.first != nil {
				expression := visit_node(d.second, v18(t))
				inner := ef.set_text_range(create_async_delegator_helper(t.ctx, ef.set_text_range(create_async_values_helper(t.ctx, expression), expression)), expression)
				nd := d
				nd.second = inner
				r := ef.create_yield(nil, create_await_helper(t.ctx, ef.update_node(node, nd)))
				return ast.set_original_node(ef.set_text_range(r, node), node)
			}
			r := ef.create_yield(nil, create_downlevel_await(t, d.second != nil ? visit_node(d.second, v18(t)) : ef.create_void_zero()))
			return ast.set_original_node(ef.set_text_range(r, node), node)
		}
	case .Return_Statement:
		if is_async_generator_context(t) {
			d := node.data.(ast.Single)
			nd := d
			nd.child = create_downlevel_await(t, d.child != nil ? visit_node(d.child, v18(t)) : ef.create_void_zero())
			return ef.update_node(node, nd)
		}
	case .Labeled_Statement:
		if t.enclosing_function_flags & checker.FF_Async != 0 {
			statement := unwrap_innermost_statement_of_label(node)
			if statement.kind == .For_Of_Statement && statement.data.(ast.For_Like).await_modifier != nil {
				return visit_for_of_statement(t, statement, node)
			}
			return restore_enclosing_label(visit_node(statement, v18(t), .Block), node)
		}
	case .Object_Literal_Expression:
		return visit_object_literal_expression(t, node)
	case .Binary_Expression:
		return visit_binary_expression(t, node, unused)
	case .Comma_List_Expression:
		if unused { return visit_each_child(node, vu18(t), t.ctx) }
		d := node.data.(ast.List_Node)
		elements := list_nodes(d.list)
		result: [dynamic]^Node
		have := false
		for element, i in elements {
			visited := visit_node(element, i < len(elements) - 1 ? vu18(t) : v18(t))
			if have || visited != element {
				if !have { append(&result, ..elements[:i]); have = true }
				append(&result, visited)
			}
		}
		if !have { return node }
		nd := d
		nd.list = ef.set_list_range(ef.list_of(result), d.list)
		return ef.update_node(node, nd)
	case .Catch_Clause:
		return visit_catch_clause(t, node)
	case .Variable_Statement:
		if ast.has_syntactic_modifier(node, .Export) {
			saved := t.exported_variable_statement
			t.exported_variable_statement = true
			r := visit_each_child(node, v18(t), t.ctx)
			t.exported_variable_statement = saved
			return r
		}
	case .Variable_Declaration:
		exported := t.exported_variable_statement
		if exported { t.exported_variable_statement = false }
		defer if exported { t.exported_variable_statement = true }
		d := node.data.(ast.Variable_Like)
		if ast.is_binding_pattern(d.name) && ast.get_transform_flags(d.name) & ast.TF_CONTAINS_OBJECT_REST_OR_SPREAD != 0 {
			return many(flatten_destructuring_binding(node, v18(t), t.ctx, .Object_Rest, nil, exported))
		}
		return visit_each_child(node, v18(t), t.ctx)
	case .Do_Statement, .While_Statement, .For_In_Statement:
		saved := enter(t, nil, true)
		r := visit_each_child(node, v18(t), t.ctx)
		exit(t, saved)
		return r
	case .For_Of_Statement:
		return visit_for_of_statement(t, node, nil)
	case .For_Statement:
		saved := enter(t, nil, true)
		d := node.data.(ast.For_Like)
		nd := d
		nd.initializer = visit_node(d.initializer, vu18(t))
		nd.condition = visit_node(d.condition, v18(t))
		nd.incrementor = visit_node(d.incrementor, vu18(t))
		nd.statement = visit_iteration_body(d.statement, v18(t), t.ctx)
		r := ef.update_node(node, nd)
		exit(t, saved)
		return r
	case .Void_Expression:
		return visit_each_child(node, vu18(t), t.ctx)
	case .Constructor, .Method_Declaration, .Get_Accessor, .Set_Accessor, .Function_Declaration, .Function_Expression:
		saved := enter(t, true, false)
		r := visit_function_like_18(t, node)
		exit(t, saved)
		return r
	case .Arrow_Function:
		saved := enter(t, nil, false)
		r := visit_function_like_18(t, node)
		exit(t, saved)
		return r
	case .Parameter:
		return visit_parameter(t, node)
	case .Expression_Statement:
		return visit_each_child(node, vu18(t), t.ctx)
	case .Parenthesized_Expression:
		return visit_each_child(node, unused ? vu18(t) : v18(t), t.ctx)
	case .Tagged_Template_Expression:
		return process_tagged_template_expression(t.ctx, node, v18(t), t.current_source_file, record_tagged_template_string, t, .Lift_Restriction)
	case .Property_Access_Expression:
		if t.captured_super_properties != nil && node.data.(ast.Access).expression.kind == .Super_Keyword {
			name := ast.identifier_text(node.data.(ast.Access).name)
			found := false
			for n in t.captured_super_properties { if n == name { found = true; break } }
			if !found { append(t.captured_super_properties, name) }
		}
	case .Element_Access_Expression:
		if t.captured_super_properties != nil && node.data.(ast.Access).expression.kind == .Super_Keyword {
			t.has_super_element_access = true
		}
	case .Class_Declaration, .Class_Expression:
		saved := enter(t, true, false)
		r := visit_each_child(node, v18(t), t.ctx)
		exit(t, saved)
		return r
	}
	return visit_each_child(node, v18(t), t.ctx)
}

@(private = "file")
record_tagged_template_string :: proc(user: rawptr, temp: ^Node) {
	t := cast(^T18)user
	append(&t.tagged_template_string_declarations, ef.create_variable_declaration(temp))
}

unwrap_innermost_statement_of_label :: proc(node: ^Node) -> ^Node {
	n := node
	for {
		s := n.data.(ast.Pair).second
		if s.kind != .Labeled_Statement { return s }
		n = s
	}
}

restore_enclosing_label :: proc(node: ^Node, outermost: ^Node) -> ^Node {
	if outermost == nil { return node }
	d := outermost.data.(ast.Pair)
	nd := d
	nd.second = d.second.kind == .Labeled_Statement ? restore_enclosing_label(node, d.second) : node
	return ef.update_node(outermost, nd)
}

@(private = "file")
chunk_object_literal_elements :: proc(t: ^T18, elements: []^Node) -> [dynamic]^Node {
	chunk: [dynamic]^Node
	objects := make([dynamic]^Node)
	for e in elements {
		if e.kind == .Spread_Assignment {
			if len(chunk) > 0 {
				append(&objects, ef.create_object_literal(ef.list_of(chunk)))
				chunk = nil
			}
			append(&objects, visit_node(e.data.(ast.Single).child, v18(t)))
		} else if e.kind == .Property_Assignment {
			d := e.data.(ast.Variable_Like)
			append(&chunk, ef.create_property_assignment(d.name, visit_node(d.initializer, v18(t))))
		} else {
			append(&chunk, visit_node(e, v18(t)))
		}
	}
	if len(chunk) > 0 { append(&objects, ef.create_object_literal(ef.list_of(chunk))) }
	return objects
}

create_assign_helper :: proc(ctx: ^Context, segments: []^Node) -> ^Node {
	args := make([dynamic]^Node)
	append(&args, ..segments)
	if ctx.target >= .ES2015 {
		return ef.create_call(ef.create_property_access_name(ef.create_identifier("Object"), "assign"), nil, ef.list_of(args))
	}
	request_emit_helper(ctx, &ASSIGN_HELPER)
	return ef.create_call(get_unscoped_helper_name("__assign"), nil, ef.list_of(args))
}

create_await_helper :: proc(ctx: ^Context, expression: ^Node) -> ^Node {
	request_emit_helper(ctx, &AWAIT_HELPER)
	return ef.create_call(get_unscoped_helper_name("__await"), nil, ef.list1(expression))
}

create_async_generator_helper :: proc(ctx: ^Context, generator_func: ^Node, has_lexical_this: bool) -> ^Node {
	request_emit_helper(ctx, &AWAIT_HELPER)
	request_emit_helper(ctx, &ASYNC_GENERATOR_HELPER)
	ast.add_emit_flags(generator_func, {.Async_Function_Body, .Reuse_Temp_Variable_Scope})
	return ef.create_call(get_unscoped_helper_name("__asyncGenerator"), nil, ef.lists(
		has_lexical_this ? ef.create_this() : ef.create_void_zero(), ef.create_identifier("arguments"), generator_func))
}

create_async_delegator_helper :: proc(ctx: ^Context, expression: ^Node) -> ^Node {
	request_emit_helper(ctx, &AWAIT_HELPER)
	request_emit_helper(ctx, &ASYNC_DELEGATOR)
	return ef.create_call(get_unscoped_helper_name("__asyncDelegator"), nil, ef.list1(expression))
}

create_async_values_helper :: proc(ctx: ^Context, expression: ^Node) -> ^Node {
	request_emit_helper(ctx, &ASYNC_VALUES)
	return ef.create_call(get_unscoped_helper_name("__asyncValues"), nil, ef.list1(expression))
}

create_template_object_helper :: proc(ctx: ^Context, cooked, raw: ^Node) -> ^Node {
	request_emit_helper(ctx, &TEMPLATE_OBJECT_HELPER)
	return ef.create_call(get_unscoped_helper_name("__makeTemplateObject"), nil, ef.lists(cooked, raw))
}

@(private = "file")
visit_object_literal_expression :: proc(t: ^T18, node: ^Node) -> ^Node {
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_OBJECT_REST_OR_SPREAD != 0 {
		objects := chunk_object_literal_elements(t, list_nodes(node.data.(ast.List_Node).list))
		if len(objects) > 0 && objects[0].kind != .Object_Literal_Expression {
			inject_at(&objects, 0, ef.create_object_literal(ef.create_node_array(nil)))
		}
		expression := objects[0]
		if len(objects) > 1 {
			for i in 1 ..< len(objects) {
				expression = create_assign_helper(t.ctx, {expression, objects[i]})
			}
			return expression
		}
		return create_assign_helper(t.ctx, objects[:])
	}
	return visit_each_child(node, v18(t), t.ctx)
}

@(private = "file")
visit_binary_expression :: proc(t: ^T18, node: ^Node, unused: bool) -> ^Node {
	d := node.data.(ast.Binary)
	if is_destructuring_assignment(node) && ast.contains_object_rest_or_spread(d.left) {
		return flatten_destructuring_assignment(node, v18(t), t.ctx, .Object_Rest, !unused)
	}
	if d.operator_token.kind == .Comma_Token {
		nd := d
		nd.left = visit_node(d.left, vu18(t))
		nd.right = visit_node(d.right, unused ? vu18(t) : v18(t))
		return ef.update_node(node, nd)
	}
	return visit_each_child(node, v18(t), t.ctx)
}

@(private = "file")
visit_catch_clause :: proc(t: ^T18, node: ^Node) -> ^Node {
	d := node.data.(ast.Pair)
	vd := d.first
	if vd != nil {
		vdd := vd.data.(ast.Variable_Like)
		if ast.is_binding_pattern(vdd.name) && ast.get_transform_flags(vdd.name) & ast.TF_CONTAINS_OBJECT_REST_OR_SPREAD != 0 {
			name := ef.get_generated_name_for_node(vdd.name)
			nvdd := vdd
			nvdd.exclamation_token = nil
			nvdd.type = nil
			nvdd.initializer = name
			updated_decl := ef.update_node(vd, nvdd)
			visited_bindings := flatten_destructuring_binding(updated_decl, v18(t), t.ctx, .Object_Rest)
			block := visit_node(d.second, v18(t))
			if len(visited_bindings) > 0 {
				s := make([dynamic]^Node)
				append(&s, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list_of(visited_bindings))))
				append(&s, ..list_nodes(statements_of(block)))
				block = ef.update_block(block, ef.list_of(s))
			}
			nvdd2 := vdd
			nvdd2.name = name
			nvdd2.exclamation_token = nil
			nvdd2.type = nil
			nvdd2.initializer = nil
			nd := d
			nd.first = ef.update_node(vd, nvdd2)
			nd.second = block
			return ef.update_node(node, nd)
		}
	}
	return visit_each_child(node, v18(t), t.ctx)
}

is_assignment_pattern :: proc(n: ^Node) -> bool {
	return n.kind == .Array_Literal_Expression || n.kind == .Object_Literal_Expression
}

create_for_of_binding_statement :: proc(node: ^Node, bound_value: ^Node) -> ^Node {
	if node.kind == .Variable_Declaration_List {
		ld := node.data.(ast.List_Node)
		first := ld.list.nodes[0]
		fd := first.data.(ast.Variable_Like)
		nfd := fd
		nfd.exclamation_token = nil
		nfd.type = nil
		nfd.initializer = bound_value
		updated := ef.update_node(first, nfd)
		nld := ld
		nld.list = ef.list1(updated)
		return ef.set_text_range(ef.create_variable_statement(nil, ef.update_node(node, nld)), node)
	}
	updated_expression := ef.set_text_range(ef.create_assignment(node, bound_value), node)
	return ef.set_text_range(ef.create_expression_statement(updated_expression), node)
}

@(private = "file")
visit_for_of_statement :: proc(t: ^T18, node_in: ^Node, outermost_labeled_statement: ^Node) -> ^Node {
	ancestor := enter(t, nil, true)
	node := node_in
	init := node.data.(ast.For_Like).initializer
	if ast.get_transform_flags(init) & ast.TF_CONTAINS_OBJECT_REST_OR_SPREAD != 0 || is_assignment_pattern(init) && ast.contains_object_rest_or_spread(init) {
		node = transform_for_of_statement_with_object_rest(t, node)
	}
	result: ^Node
	if node.data.(ast.For_Like).await_modifier != nil {
		result = transform_for_await_of_statement(t, node, outermost_labeled_statement, ancestor)
	} else {
		result = restore_enclosing_label(visit_each_child(node, v18(t), t.ctx), outermost_labeled_statement)
	}
	exit(t, ancestor)
	return result
}

@(private = "file")
transform_for_of_statement_with_object_rest :: proc(t: ^T18, node: ^Node) -> ^Node {
	d := node.data.(ast.For_Like)
	initializer := ast.skip_parentheses(d.initializer)
	if initializer.kind == .Variable_Declaration_List || is_assignment_pattern(initializer) {
		body_location, statements_location: ast.Text_Range = {-1, -1}, {-1, -1}
		temp := ef.create_temp_variable()
		statements := make([dynamic]^Node)
		append(&statements, create_for_of_binding_statement(initializer, temp))
		if d.statement.kind == .Block {
			append(&statements, ..list_nodes(statements_of(d.statement)))
			body_location = node_text_range(d.statement)
			sl := statements_of(d.statement)
			statements_location = {sl.pos, sl.end}
		} else if d.statement != nil {
			append(&statements, d.statement)
			body_location = node_text_range(d.statement)
			statements_location = node_text_range(d.statement)
		}
		nd := d
		nd.initializer = ef.set_text_range(ef.create_variable_declaration_list(ef.list1(ef.set_text_range(ef.create_variable_declaration(temp), d.initializer)), {.Let}), d.initializer)
		list := ef.list_of(statements)
		list.pos, list.end = statements_location.pos, statements_location.end
		block := ef.create_block(list, true)
		set_range(block, body_location)
		nd.statement = block
		return ef.update_node(node, nd)
	}
	return node
}

@(private = "file")
convert_for_of_statement_head :: proc(t: ^T18, node: ^Node, bound_value: ^Node, non_user_code: ^Node) -> ^Node {
	d := node.data.(ast.For_Like)
	value := create_temp_variable(t.ctx)
	iterator_value_statement := ef.create_expression_statement(ef.create_assignment(value, bound_value))
	ast.set_source_map_range(iterator_value_statement, source_map_range(node_text_range(d.condition)))
	exit_non_user_code_statement := ef.create_expression_statement(ef.create_assignment(non_user_code, ef.create_false()))
	ast.set_source_map_range(exit_non_user_code_statement, source_map_range(node_text_range(d.condition)))
	statements := make([dynamic]^Node)
	append(&statements, iterator_value_statement, exit_non_user_code_statement)
	binding := create_for_of_binding_statement(d.initializer, value)
	append(&statements, visit_node(binding, v18(t)))
	body_location, statements_location: ast.Text_Range = {-1, -1}, {-1, -1}
	statement := visit_iteration_body(d.statement, v18(t), t.ctx)
	if statement.kind == .Block {
		append(&statements, ..list_nodes(statements_of(statement)))
		body_location = node_text_range(statement)
		sl := statements_of(statement)
		statements_location = {sl.pos, sl.end}
	} else {
		append(&statements, statement)
	}
	list := ef.list_of(statements)
	list.pos, list.end = statements_location.pos, statements_location.end
	block := ef.create_block(list, true)
	set_range(block, body_location)
	return block
}

@(private = "file")
create_downlevel_await :: proc(t: ^T18, expression: ^Node) -> ^Node {
	if t.enclosing_function_flags & checker.FF_Generator != 0 {
		return ef.create_yield(nil, create_await_helper(t.ctx, expression))
	}
	return ef.create_await(expression)
}

create_for_statement :: proc(initializer, condition, incrementor, statement: ^Node) -> ^Node {
	return ef.create_node(.For_Statement, ast.For_Like{initializer = initializer, condition = condition, incrementor = incrementor, statement = statement})
}

create_try_statement :: proc(try_block, catch_clause, finally_block: ^Node) -> ^Node {
	return ef.create_node(.Try_Statement, ast.Triple{first = try_block, second = catch_clause, third = finally_block})
}

create_catch_clause :: proc(variable_declaration, block: ^Node) -> ^Node {
	return ef.create_node(.Catch_Clause, ast.Pair{first = variable_declaration, second = block})
}

@(private = "file")
transform_for_await_of_statement :: proc(t: ^T18, node: ^Node, outermost_labeled_statement: ^Node, ancestor: Facts) -> ^Node {
	d := node.data.(ast.For_Like)
	expression := visit_node(d.condition, v18(t))
	iterator := expression.kind == .Identifier ? ef.get_generated_name_for_node(expression) : ef.create_temp_variable()
	result := expression.kind == .Identifier ? ef.get_generated_name_for_node(iterator) : ef.create_temp_variable()
	non_user_code := ef.create_temp_variable()
	done := create_temp_variable(t.ctx)
	error_record := ef.create_unique_name("e")
	catch_variable := ef.get_generated_name_for_node(error_record)
	return_method := ef.create_temp_variable()
	call_values := ef.set_text_range(create_async_values_helper(t.ctx, expression), d.condition)
	call_next := ef.create_call(ef.create_property_access_name(iterator, "next"), nil, ef.create_node_array(nil))
	get_done := ef.create_property_access_name(result, "done")
	get_value := ef.create_property_access_name(result, "value")
	call_return := ef.create_function_call_call(return_method, iterator, {})
	hoist_variable_declaration(t.ctx, error_record)
	hoist_variable_declaration(t.ctx, return_method)
	initializer := ancestor.iteration_container ? ef.inline_expressions({ef.create_assignment(error_record, ef.create_void_zero()), call_values}) : call_values
	decl_list := ef.set_text_range(ef.create_variable_declaration_list(ef.lists(
		ef.create_variable_declaration(non_user_code, nil, nil, ef.create_true()),
		ef.set_text_range(ef.create_variable_declaration(iterator, nil, nil, initializer), d.condition),
		ef.create_variable_declaration(result))), d.condition)
	ast.add_emit_flags(decl_list, {.No_Hoisting})
	for_statement := create_for_statement(decl_list,
		ef.inline_expressions({ef.create_assignment(result, create_downlevel_await(t, call_next)), ef.create_assignment(done, get_done), ef.create_logical_not(done)}),
		ef.create_assignment(non_user_code, ef.create_true()),
		convert_for_of_statement_head(t, node, get_value, non_user_code))
	ef.set_text_range(for_statement, node)
	ast.add_emit_flags(for_statement, {.No_Token_Trailing_Source_Maps})
	ast.set_original_node(for_statement, node)
	catch_block := ef.create_block(ef.list1(ef.create_expression_statement(ef.create_assignment(error_record,
		ef.create_object_literal(ef.list1(ef.create_property_assignment(ef.create_identifier("error"), catch_variable)))))))
	ast.add_emit_flags(catch_block, {.Single_Line})
	if_return := ef.create_if(ef.create_logical_and(ef.create_logical_and(ef.create_logical_not(non_user_code), ef.create_logical_not(done)),
		ef.create_assignment(return_method, ef.create_property_access_name(iterator, "return"))), ef.create_expression_statement(create_downlevel_await(t, call_return)))
	ast.add_emit_flags(if_return, {.Single_Line})
	if_throw := ef.create_if(error_record, ef.create_throw(ef.create_property_access_name(error_record, "error")))
	ast.add_emit_flags(if_throw, {.Single_Line})
	finally_inner := ef.create_block(ef.list1(if_throw))
	ast.add_emit_flags(finally_inner, {.Single_Line})
	return create_try_statement(
		ef.create_block(ef.list1(restore_enclosing_label(for_statement, outermost_labeled_statement))),
		create_catch_clause(ef.create_variable_declaration(catch_variable), catch_block),
		ef.create_block(ef.list1(create_try_statement(ef.create_block(ef.list1(if_return)), nil, finally_inner))))
}

@(private = "file")
visit_parameter :: proc(t: ^T18, node: ^Node) -> ^Node {
	d := node.data.(ast.Variable_Like)
	if t.has_parameters_with_preceding_rest && t.parameters_with_preceding_rest[node] {
		nd := d
		nd.modifiers = nil
		nd.name = ast.is_binding_pattern(d.name) ? ef.get_generated_name_for_node(node) : d.name
		nd.question_token = nil
		nd.type = nil
		nd.initializer = nil
		return ef.update_node(node, nd)
	}
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_OBJECT_REST_OR_SPREAD != 0 {
		nd := d
		nd.modifiers = nil
		nd.name = ef.get_generated_name_for_node(node)
		nd.question_token = nil
		nd.type = nil
		nd.initializer = visit_node(d.initializer, v18(t))
		return ef.update_node(node, nd)
	}
	return visit_each_child(node, v18(t), t.ctx)
}

@(private = "file")
collect_parameters_with_preceding_object_rest_or_spread :: proc(node: ^Node) -> (map[^Node]bool, bool) {
	parameters: map[^Node]bool
	have := false
	for parameter in list_nodes(node.data.(ast.Function_Like).parameters) {
		if have {
			parameters[parameter] = true
		} else if ast.get_transform_flags(parameter) & ast.TF_CONTAINS_OBJECT_REST_OR_SPREAD != 0 {
			parameters = make(map[^Node]bool)
			have = true
		}
	}
	return parameters, have
}

@(private = "file")
parameter_visitor :: proc(user: rawptr, node: ^Node) -> ^Node { return visit_parameter(cast(^T18)user, node) }

@(private = "file")
visit_function_like_18 :: proc(t: ^T18, node: ^Node) -> ^Node {
	saved_flags := t.enclosing_function_flags
	saved_params, saved_have := t.parameters_with_preceding_rest, t.has_parameters_with_preceding_rest
	t.enclosing_function_flags = checker.get_function_flags(node)
	t.parameters_with_preceding_rest, t.has_parameters_with_preceding_rest = collect_parameters_with_preceding_object_rest_or_spread(node)
	defer {
		t.enclosing_function_flags = saved_flags
		t.parameters_with_preceding_rest, t.has_parameters_with_preceding_rest = saved_params, saved_have
	}
	pv := Visitor{parameter_visitor, t}
	d := node.data.(ast.Function_Like)
	nd := d
	flags := t.enclosing_function_flags
	async_gen := flags & checker.FF_Async != 0 && flags & checker.FF_Generator != 0
	#partial switch node.kind {
	case .Constructor:
		nd.parameters = visit_parameter_list(d.parameters, pv, t.ctx)
		nd.body = transform_function_body(t, node)
	case .Get_Accessor, .Set_Accessor:
		nd.name = visit_node(d.name, v18(t))
		nd.parameters = visit_parameter_list(d.parameters, pv, t.ctx)
		nd.type = nil
		nd.body = transform_function_body(t, node)
	case .Arrow_Function:
		nd.type_parameters = nil
		nd.parameters = visit_parameter_list(d.parameters, pv, t.ctx)
		nd.type = nil
		nd.body = transform_function_body(t, node)
	case .Method_Declaration, .Function_Declaration, .Function_Expression:
		if flags & checker.FF_Generator != 0 { nd.modifiers = visit_nodes(d.modifiers, Visitor{visitor_no_async_modifier, t}) }
		if flags & checker.FF_Async != 0 { nd.asterisk_token = nil }
		if node.kind == .Method_Declaration {
			nd.name = visit_node(d.name, v18(t))
			nd.question_token = nil
		}
		nd.type_parameters = nil
		nd.type = nil
		if async_gen {
			nd.parameters = transform_async_generator_function_parameter_list(t, node)
			nd.body = transform_async_generator_function_body(t, node)
		} else {
			nd.parameters = visit_parameter_list(d.parameters, pv, t.ctx)
			nd.body = transform_function_body(t, node)
		}
	}
	return ef.update_node(node, nd)
}

@(private = "file")
transform_async_generator_function_parameter_list :: proc(t: ^T18, node: ^Node) -> ^List {
	params := node.data.(ast.Function_Like).parameters
	if is_simple_parameter_list(params) { return visit_parameter_list(params, v18(t), t.ctx) }
	new_parameters := make([dynamic]^Node)
	for parameter in list_nodes(params) {
		pd := parameter.data.(ast.Variable_Like)
		if pd.initializer != nil || pd.dot_dot_dot_token != nil { break }
		append(&new_parameters, ef.create_parameter(nil, nil, ef.get_generated_name_for_node(pd.name, {.Reserved_In_Nested_Scopes})))
	}
	return ef.set_list_range(ef.list_of(new_parameters), params)
}

@(private = "file")
transform_async_generator_function_body :: proc(t: ^T18, node: ^Node) -> ^Node {
	d := node.data.(ast.Function_Like)
	inner_parameters: ^List
	if !is_simple_parameter_list(d.parameters) { inner_parameters = visit_parameter_list(d.parameters, v18(t), t.ctx) }
	resume_lexical_environment(t.ctx)
	saved_captured := t.captured_super_properties
	saved_has_element := t.has_super_element_access
	t.captured_super_properties = new([dynamic]string)
	t.has_super_element_access = false
	outer_statements := make([dynamic]^Node)
	async_body := ef.update_block(d.body, visit_nodes(statements_of(d.body), v18(t)))
	decls := end_lexical_environment(t.ctx)
	rest := append_object_rest_assignments_if_needed(t, decls, node)
	async_body = ef.update_block(async_body, ef.merge_lexical_environment_list(statements_of(async_body), rest[:]))
	gen_name: ^Node
	if d.name != nil { gen_name = ef.get_generated_name_for_node(d.name) }
	return_statement := ef.create_return(create_async_generator_helper(t.ctx,
		ef.create_function_expression(nil, ef.create_token(.Asterisk_Token), gen_name, nil, inner_parameters != nil ? inner_parameters : ef.create_node_array(nil), nil, async_body),
		t.has_lexical_this))
	emit_super_helpers := t.language_version >= .ES2015 &&
		(checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Assignment_In_Async) ||
		 checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Access_In_Async))
	if emit_super_helpers {
		enable_substitution_for_async_methods_with_super_18(t)
		variable_statement := create_super_access_variable_statement(t.resolver, node, t.captured_super_properties[:])
		t.substituted_super_accessors[variable_statement] = true
		insert_statements_after_standard_prologue(&outer_statements, {variable_statement})
	}
	append(&outer_statements, return_statement)
	block := ef.update_block(d.body, ef.list_of(outer_statements))
	if emit_super_helpers && t.has_super_element_access {
		if checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Assignment_In_Async) {
			ast.add_emit_helper(block, &ADVANCED_ASYNC_SUPER_HELPER)
		} else if checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Access_In_Async) {
			ast.add_emit_helper(block, &ASYNC_SUPER_HELPER)
		}
	}
	t.captured_super_properties = saved_captured
	t.has_super_element_access = saved_has_element
	return block
}

@(private = "file")
transform_function_body :: proc(t: ^T18, node: ^Node) -> ^Node {
	d := node.data.(ast.Function_Like)
	resume_lexical_environment(t.ctx)
	statement_offset := 0
	statements := make([dynamic]^Node)
	body := visit_node(d.body, v18(t))
	if body == nil { body = ef.create_block(ef.create_node_array(nil)) }
	if body.kind == .Block {
		statement_offset = copy_prologue(list_nodes(statements_of(body)), &statements, false, v18(t))
	}
	rest := append_object_rest_assignments_if_needed(t, nil, node)
	append(&statements, ..rest[:])
	leading_statements := end_lexical_environment(t.ctx)
	if statement_offset > 0 || len(statements) > 0 || len(leading_statements) > 0 {
		block := ef.convert_to_function_block(body, true)
		insert_statements_after_standard_prologue(&statements, leading_statements[:])
		append(&statements, ..list_nodes(statements_of(block))[statement_offset:])
		return ef.update_block(block, ef.set_list_range(ef.list_of(statements), statements_of(block)))
	}
	return body
}

@(private = "file")
append_object_rest_assignments_if_needed :: proc(t: ^T18, statements_in: [dynamic]^Node, node: ^Node) -> [dynamic]^Node {
	statements := statements_in
	contains_preceding := false
	for parameter in list_nodes(node.data.(ast.Function_Like).parameters) {
		pd := parameter.data.(ast.Variable_Like)
		if contains_preceding {
			if ast.is_binding_pattern(pd.name) {
				if len(list_nodes(pd.name.data.(ast.List_Node).list)) > 0 {
					declarations := flatten_destructuring_binding(parameter, v18(t), t.ctx, .All, ef.get_generated_name_for_node(parameter))
					if len(declarations) > 0 {
						statement := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list_of(declarations)))
						ast.set_emit_flags(statement, {.Custom_Prologue})
						append(&statements, statement)
					}
				} else if pd.initializer != nil {
					name := ef.get_generated_name_for_node(parameter)
					initializer := visit_node(pd.initializer, v18(t))
					statement := ef.create_expression_statement(ef.create_assignment(name, initializer))
					ast.set_emit_flags(statement, {.Custom_Prologue})
					append(&statements, statement)
				}
			} else if pd.initializer != nil {
				name := ef.clone_node(pd.name)
				ef.set_text_range(name, pd.name)
				ast.set_emit_flags(name, ast.EF_NO_SOURCE_MAP)
				initializer := visit_node(pd.initializer, v18(t))
				ast.add_emit_flags(initializer, ast.EF_NO_SOURCE_MAP + ast.EF_NO_COMMENTS)
				assignment := ef.create_assignment(name, initializer)
				ef.set_text_range(assignment, parameter)
				ast.set_emit_flags(assignment, ast.EF_NO_COMMENTS)
				block := ef.create_block(ef.list1(ef.create_expression_statement(assignment)))
				ef.set_text_range(block, parameter)
				ast.set_emit_flags(block, {.Single_Line, .No_Trailing_Source_Map} + ast.EF_NO_TOKEN_SOURCE_MAPS + ast.EF_NO_COMMENTS)
				type_check := ef.create_type_check(ef.clone_node(pd.name), "undefined")
				statement := ef.create_if(type_check, block)
				start_on_new_line(statement)
				ef.set_text_range(statement, parameter)
				ast.set_emit_flags(statement, ast.EF_NO_TOKEN_SOURCE_MAPS + {.No_Trailing_Source_Map, .Custom_Prologue} + ast.EF_NO_COMMENTS)
				append(&statements, statement)
			}
		} else if ast.get_transform_flags(parameter) & ast.TF_CONTAINS_OBJECT_REST_OR_SPREAD != 0 {
			contains_preceding = true
			declarations := flatten_destructuring_binding(parameter, v18(t), t.ctx, .Object_Rest, ef.get_generated_name_for_node(parameter), false, true)
			if len(declarations) > 0 {
				statement := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list_of(declarations)))
				ast.set_emit_flags(statement, {.Custom_Prologue})
				append(&statements, statement)
			}
		}
	}
	return statements
}

@(private = "file")
enable_substitution_for_async_methods_with_super_18 :: proc(t: ^T18) {
	if t.async_methods_with_super_enabled { return }
	t.async_methods_with_super_enabled = true
	enable_substitution(t.ctx, .Call_Expression)
	enable_substitution(t.ctx, .Property_Access_Expression)
	enable_substitution(t.ctx, .Element_Access_Expression)
	enable_emit_notification(t.ctx, .Class_Declaration)
	enable_emit_notification(t.ctx, .Method_Declaration)
	enable_emit_notification(t.ctx, .Get_Accessor)
	enable_emit_notification(t.ctx, .Set_Accessor)
	enable_emit_notification(t.ctx, .Constructor)
	enable_emit_notification(t.ctx, .Variable_Statement)
}

@(private = "file")
es2018_on_emit_node :: proc(user: rawptr, ctx: ^Context, prev: int, p: ^ef.Printer, hint: Emit_Hint, node: ^Node) {
	t := cast(^T18)user
	#partial switch node.kind {
	case .Class_Declaration, .Constructor, .Method_Declaration, .Get_Accessor, .Set_Accessor:
		if t.async_methods_with_super_enabled {
			flags: checker.Node_Check_Flags
			if checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Access_In_Async) { flags |= checker.NCF_Method_With_Super_Property_Access_In_Async }
			if checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Assignment_In_Async) { flags |= checker.NCF_Method_With_Super_Property_Assignment_In_Async }
			if flags != t.enclosing_super_container_flags {
				saved := t.enclosing_super_container_flags
				t.enclosing_super_container_flags = flags
				ctx_emit_prev(ctx, prev, p, hint, node)
				t.enclosing_super_container_flags = saved
				return
			}
		}
	case:
		if t.async_methods_with_super_enabled && t.substituted_super_accessors[node] {
			saved := t.enclosing_super_container_flags
			t.enclosing_super_container_flags = {}
			ctx_emit_prev(ctx, prev, p, hint, node)
			t.enclosing_super_container_flags = saved
			return
		}
	}
	ctx_emit_prev(ctx, prev, p, hint, node)
}

@(private = "file")
es2018_on_substitute_node :: proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node_in: ^Node) -> ^Node {
	t := cast(^T18)user
	node := ctx_substitute_prev(ctx, prev, hint, node_in)
	if hint == .Expression && t.enclosing_super_container_flags != {} {
		#partial switch node.kind {
		case .Property_Access_Expression: return substitute_super_property_access(node)
		case .Element_Access_Expression:  return substitute_super_element_access(t, node)
		case .Call_Expression:
			expression := node.data.(ast.Call).expression
			if checker.is_super_property(expression) {
				argument_expression := expression.kind == .Property_Access_Expression ? substitute_super_property_access(expression) : substitute_super_element_access(t, expression)
				args := make([dynamic]^Node)
				append(&args, ef.create_this())
				append(&args, ..list_nodes(node.data.(ast.Call).arguments))
				return ef.create_call(ef.create_property_access_name(argument_expression, "call"), nil, ef.list_of(args))
			}
		}
	}
	return node
}

@(private = "file")
substitute_super_property_access :: proc(node: ^Node) -> ^Node {
	d := node.data.(ast.Access)
	if d.expression.kind == .Super_Keyword {
		return ef.set_text_range(ef.create_property_access(ef.create_unique_name("_super", {.Optimistic, .File_Level}), d.name), node)
	}
	return node
}

@(private = "file")
substitute_super_element_access :: proc(t: ^T18, node: ^Node) -> ^Node {
	d := node.data.(ast.Access)
	if d.expression.kind == .Super_Keyword {
		call := ef.create_call(ef.create_identifier("_superIndex"), nil, ef.list1(d.name))
		if t.enclosing_super_container_flags & checker.NCF_Method_With_Super_Property_Assignment_In_Async != {} {
			return ef.set_text_range(ef.create_property_access_name(call, "value"), node)
		}
		return ef.set_text_range(call, node)
	}
	return node
}

// ---------------------------------------------------------------------------
// Tagged templates (TS transformers/taggedTemplate.ts)

Process_Level :: enum u8 { Lift_Restriction, All }

@(private = "file")
literal_has_invalid_escape :: proc(n: ^Node) -> bool {
	return .Contains_Invalid_Escape in transmute(scanner.Token_Flags)n.data.(ast.Literal).token_flags
}

has_invalid_escape :: proc(template: ^Node) -> bool {
	if template == nil { return false }
	if template.kind == .No_Substitution_Template_Literal { return literal_has_invalid_escape(template) }
	d := template.data.(ast.Template)
	if literal_has_invalid_escape(d.head) { return true }
	for span in list_nodes(d.spans) {
		if literal_has_invalid_escape(span.data.(ast.Pair).second) { return true }
	}
	return false
}

process_tagged_template_expression :: proc(ctx: ^Context, node: ^Node, v: Visitor, current_source_file: ^Node, record: proc(user: rawptr, temp: ^Node), record_user: rawptr, level: Process_Level) -> ^Node {
	d := node.data.(ast.Tagged_Template)
	tag := visit_node(d.tag, v)
	template_arguments := make([dynamic]^Node)
	append(&template_arguments, nil)
	cooked_strings := make([dynamic]^Node)
	raw_strings := make([dynamic]^Node)
	template := d.template
	if level == .Lift_Restriction && !has_invalid_escape(template) {
		return visit_each_child(node, v, ctx)
	}
	sf := current_source_file.data.(ast.Source_File_Data).file
	if template.kind == .No_Substitution_Template_Literal {
		append(&cooked_strings, create_template_cooked(template))
		append(&raw_strings, get_raw_literal(template, sf))
	} else {
		td := template.data.(ast.Template)
		append(&cooked_strings, create_template_cooked(td.head))
		append(&raw_strings, get_raw_literal(td.head, sf))
		for span in list_nodes(td.spans) {
			sd := span.data.(ast.Pair)
			append(&cooked_strings, create_template_cooked(sd.second))
			append(&raw_strings, get_raw_literal(sd.second, sf))
			append(&template_arguments, visit_node(sd.first, v))
		}
	}
	helper_call := create_template_object_helper(ctx, ef.create_array_literal(ef.list_of(cooked_strings)), ef.create_array_literal(ef.list_of(raw_strings)))
	if ast.is_external_module(sf) {
		temp_var := ef.create_unique_name("templateObject")
		record(record_user, temp_var)
		template_arguments[0] = ef.create_logical_or(temp_var, ef.create_assignment(temp_var, helper_call))
	} else {
		template_arguments[0] = helper_call
	}
	return ef.create_call(tag, nil, ef.list_of(template_arguments))
}

@(private = "file")
create_template_cooked :: proc(template: ^Node) -> ^Node {
	if literal_has_invalid_escape(template) { return ef.create_void_zero() }
	return ef.create_string_literal(template.data.(ast.Literal).text)
}

@(private = "file")
get_raw_literal :: proc(node: ^Node, sf: ^ast.Source_File) -> ^Node {
	text := node.data.(ast.Literal).raw
	if text == "" && node.pos >= 0 {
		src := get_source_text_of_node(node)
		is_last := node.kind == .No_Substitution_Template_Literal || node.kind == .Template_Tail
		if len(src) >= (is_last ? 2 : 3) { text = src[1:len(src) - (is_last ? 1 : 2)] }
	}
	text, _ = strings.replace_all(text, "\r\n", "\n")
	text, _ = strings.replace_all(text, "\r", "\n")
	return ef.set_text_range(ef.create_string_literal(text), node)
}
