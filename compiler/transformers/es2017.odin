package transformers

// async/await downlevel (TS transformers/es2017.ts transformES2017).

import "../ast"
import "../checker"
import "../core"
import ef "../emitter"

ES2017_Transformer :: struct {
	ctx:                                ^Context,
	resolver:                           ^checker.Checker,
	options:                            ^core.Compiler_Options,
	language_version:                   core.Script_Target,
	async_methods_with_super_enabled:   bool,
	enclosing_super_container_flags:    checker.Node_Check_Flags,
	enclosing_function_parameter_names: map[string]bool,
	captured_super_properties:          ^[dynamic]string,
	has_super_element_access:           bool,
	lexical_arguments_binding:          ^Node,
	substituted_super_accessors:        map[^Node]bool,
	non_top_level:                      bool,
	has_lexical_this:                   bool,
}

@(private = "file")
T17 :: ES2017_Transformer

transform_es2017_create :: proc(ctx: ^Context) -> ^ES2017_Transformer {
	t := new(ES2017_Transformer)
	t.ctx = ctx
	t.resolver = ctx.resolver
	t.options = ctx.options
	t.language_version = ctx.target
	add_substitute_hook(ctx, es2017_on_substitute_node, t)
	add_emit_hook(ctx, es2017_on_emit_node, t)
	return t
}

// is_effective_strict_mode_source_file: TS isEffectiveStrictModeSourceFile.
is_effective_strict_mode_source_file :: proc(node: ^Node, options: ^core.Compiler_Options) -> bool {
	sf := node.data.(ast.Source_File_Data).file
	if sf.is_json || sf.is_declaration_file { return false }
	if core.get_strict_option_value(options, options.always_strict) { return true }
	stmts := list_nodes(node.data.(ast.Source_File_Data).statements)
	if len(stmts) > 0 && ast.is_prologue_directive(stmts[0]) {
		for s in stmts {
			if !ast.is_prologue_directive(s) { break }
			if ef.is_use_strict_prologue(s) { return true }
		}
	}
	if ast.is_external_module(sf) || core.get_isolated_modules(options) {
		return true
	}
	return false
}

transform_es2017_source_file :: proc(t: ^T17, node: ^Node) -> ^Node {
	if node.data.(ast.Source_File_Data).file.is_declaration_file { return node }
	t.non_top_level = false
	t.has_lexical_this = !is_effective_strict_mode_source_file(node, t.options)
	visited := visit_each_child(node, Visitor{es2017_visitor, t}, t.ctx)
	ast.add_emit_helpers(visited, read_emit_helpers(t.ctx)[:])
	return visited
}

is_simple_parameter_list :: proc(params: ^List) -> bool {
	for p in list_nodes(params) {
		d := p.data.(ast.Variable_Like)
		if d.initializer != nil || d.name.kind != .Identifier { return false }
	}
	return true
}

is_node_with_possible_hoisted_declaration :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Block, .Variable_Statement, .With_Statement, .If_Statement, .Switch_Statement, .Case_Block, .Case_Clause,
	     .Default_Clause, .Labeled_Statement, .For_Statement, .For_In_Statement, .For_Of_Statement, .Do_Statement,
	     .While_Statement, .Try_Statement, .Catch_Clause:
		return true
	}
	return false
}

@(private = "file")
v17 :: proc(t: ^T17) -> Visitor { return Visitor{es2017_visitor, t} }
@(private = "file")
abv :: proc(t: ^T17) -> Visitor { return Visitor{async_body_visitor, t} }

// with_context: TS doWithContext. Returns the saved flags to restore.
@(private = "file")
Saved_Context :: struct { non_top_level, has_lexical_this: bool }

@(private = "file")
enter_context :: proc(t: ^T17, non_top_level, has_lexical_this: bool) -> Saved_Context {
	saved := Saved_Context{t.non_top_level, t.has_lexical_this}
	if non_top_level { t.non_top_level = true }
	if has_lexical_this { t.has_lexical_this = true }
	return saved
}

@(private = "file")
leave_context :: proc(t: ^T17, s: Saved_Context) {
	t.non_top_level = s.non_top_level
	t.has_lexical_this = s.has_lexical_this
}

@(private = "file")
arguments_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^T17)user
	#partial switch node.kind {
	case .Function_Expression, .Function_Declaration, .Method_Declaration, .Get_Accessor, .Set_Accessor, .Constructor:
		return node
	case .Identifier:
		if t.lexical_arguments_binding != nil && checker.resolver_is_arguments_local_binding(t.resolver, node) {
			return t.lexical_arguments_binding
		}
	}
	return visit_each_child(node, Visitor{arguments_visitor, t}, t.ctx)
}

@(private = "file")
es2017_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^T17)user
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_ES2017 == 0 {
		return t.lexical_arguments_binding != nil ? arguments_visitor(user, node) : node
	}
	#partial switch node.kind {
	case .Async_Keyword:
		return nil
	case .Await_Expression:
		if !t.non_top_level { return visit_each_child(node, v17(t), t.ctx) }
		r := ef.create_yield(nil, visit_node(node.data.(ast.Single).child, v17(t)))
		return ast.set_original_node(ef.set_text_range(r, node), node)
	case .Method_Declaration, .Function_Declaration, .Function_Expression, .Get_Accessor, .Set_Accessor, .Constructor:
		s := enter_context(t, true, true)
		r := visit_function_like(t, node)
		leave_context(t, s)
		return r
	case .Arrow_Function:
		s := enter_context(t, true, false)
		r := visit_function_like(t, node)
		leave_context(t, s)
		return r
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
		s := enter_context(t, true, true)
		r := visit_each_child(node, v17(t), t.ctx)
		leave_context(t, s)
		return r
	}
	return visit_each_child(node, v17(t), t.ctx)
}

@(private = "file")
async_body_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^T17)user
	if is_node_with_possible_hoisted_declaration(node) {
		#partial switch node.kind {
		case .Variable_Statement:
			list := node.data.(ast.Statement_Like).child
			if is_variable_declaration_list_with_colliding_name(t, list) {
				expression := visit_variable_declaration_list_with_colliding_names(t, list, false)
				return expression != nil ? ef.create_expression_statement(expression) : nil
			}
			return visit_each_child(node, v17(t), t.ctx)
		case .For_Statement:
			d := node.data.(ast.For_Like)
			nd := d
			if is_variable_declaration_list_with_colliding_name(t, d.initializer) {
				nd.initializer = visit_variable_declaration_list_with_colliding_names(t, d.initializer, false)
			} else {
				nd.initializer = visit_node(d.initializer, v17(t))
			}
			nd.condition = visit_node(d.condition, v17(t))
			nd.incrementor = visit_node(d.incrementor, v17(t))
			nd.statement = visit_iteration_body(d.statement, abv(t), t.ctx)
			return ef.update_node(node, nd)
		case .For_In_Statement, .For_Of_Statement:
			d := node.data.(ast.For_Like)
			nd := d
			if node.kind == .For_Of_Statement { nd.await_modifier = visit_node(d.await_modifier, v17(t)) }
			if is_variable_declaration_list_with_colliding_name(t, d.initializer) {
				nd.initializer = visit_variable_declaration_list_with_colliding_names(t, d.initializer, true)
			} else {
				nd.initializer = visit_node(d.initializer, v17(t))
			}
			nd.condition = visit_node(d.condition, v17(t))
			nd.statement = visit_iteration_body(d.statement, abv(t), t.ctx)
			return ef.update_node(node, nd)
		case .Catch_Clause:
			return visit_catch_clause_in_async_body(t, node)
		}
		return visit_each_child(node, abv(t), t.ctx)
	}
	return es2017_visitor(user, node)
}

@(private = "file")
record_declaration_name :: proc(node: ^Node, names: ^map[string]bool) {
	name := node.data.(ast.Variable_Like).name
	if name.kind == .Identifier {
		names[ast.identifier_text(name)] = true
	} else {
		for e in list_nodes(name.data.(ast.List_Node).list) {
			if e.kind != .Omitted_Expression { record_declaration_name(e, names) }
		}
	}
}

@(private = "file")
visit_catch_clause_in_async_body :: proc(t: ^T17, node: ^Node) -> ^Node {
	catch_clause_names := make(map[string]bool)
	vd := node.data.(ast.Pair).first
	if vd != nil { record_declaration_name(vd, &catch_clause_names) }
	unshadowed: map[string]bool
	have := false
	for name in catch_clause_names {
		if t.enclosing_function_parameter_names[name] {
			if !have {
				unshadowed = make(map[string]bool)
				for k, v in t.enclosing_function_parameter_names { unshadowed[k] = v }
				have = true
			}
			delete_key(&unshadowed, name)
		}
	}
	if have {
		saved := t.enclosing_function_parameter_names
		t.enclosing_function_parameter_names = unshadowed
		r := visit_each_child(node, abv(t), t.ctx)
		t.enclosing_function_parameter_names = saved
		return r
	}
	return visit_each_child(node, abv(t), t.ctx)
}

@(private = "file")
collides_with_parameter_name :: proc(t: ^T17, node: ^Node) -> bool {
	name := node.data.(ast.Variable_Like).name
	if name.kind == .Identifier { return t.enclosing_function_parameter_names[ast.identifier_text(name)] }
	for e in list_nodes(name.data.(ast.List_Node).list) {
		if e.kind != .Omitted_Expression && collides_with_parameter_name(t, e) { return true }
	}
	return false
}

@(private = "file")
is_variable_declaration_list_with_colliding_name :: proc(t: ^T17, node: ^Node) -> bool {
	if node == nil || node.kind != .Variable_Declaration_List || node.flags & ast.BLOCK_SCOPED_FLAGS != {} { return false }
	for d in list_nodes(node.data.(ast.List_Node).list) {
		if collides_with_parameter_name(t, d) { return true }
	}
	return false
}

@(private = "file")
hoist_variable :: proc(t: ^T17, node: ^Node) {
	name := node.data.(ast.Variable_Like).name
	if name.kind == .Identifier {
		hoist_variable_declaration(t.ctx, name)
	} else {
		for e in list_nodes(name.data.(ast.List_Node).list) {
			if e.kind != .Omitted_Expression { hoist_variable(t, e) }
		}
	}
}

@(private = "file")
visit_variable_declaration_list_with_colliding_names :: proc(t: ^T17, node: ^Node, has_receiver: bool) -> ^Node {
	decls := list_nodes(node.data.(ast.List_Node).list)
	for d in decls { hoist_variable(t, d) }
	variables := make([dynamic]^Node)
	for d in decls { if d.data.(ast.Variable_Like).initializer != nil { append(&variables, d) } }
	if len(variables) == 0 {
		if has_receiver { return visit_node(convert_to_assignment_element_target(decls[0].data.(ast.Variable_Like).name), v17(t)) }
		return nil
	}
	exprs := make([dynamic]^Node)
	for v in variables {
		vd := v.data.(ast.Variable_Like)
		converted := ef.create_assignment(convert_to_assignment_element_target(vd.name), vd.initializer)
		ast.set_source_map_range(converted, source_map_range(node_text_range(v)))
		append(&exprs, visit_node(converted, v17(t)))
	}
	return ef.inline_expressions(exprs[:])
}

@(private = "file")
visit_function_like :: proc(t: ^T17, node: ^Node) -> ^Node {
	saved_lexical_arguments_binding := t.lexical_arguments_binding
	if node.kind != .Arrow_Function { t.lexical_arguments_binding = nil }
	defer if node.kind != .Arrow_Function { t.lexical_arguments_binding = saved_lexical_arguments_binding }
	d := node.data.(ast.Function_Like)
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, v17(t))
	function_flags := checker.get_function_flags(node)
	is_async := function_flags & checker.FF_Async != 0
	#partial switch node.kind {
	case .Constructor, .Get_Accessor, .Set_Accessor:
		nd.parameters = visit_parameter_list(d.parameters, v17(t), t.ctx)
		nd.body = transform_method_body(t, node)
		if node.kind == .Get_Accessor { nd.type = nil }
		return ef.update_node(node, nd)
	}
	nd.type_parameters = nil
	nd.type = nil
	if node.kind == .Method_Declaration || node.kind == .Function_Declaration || node.kind == .Function_Expression {
		nd.question_token = nil
		nd.exclamation_token = nil
	}
	if is_async {
		nd.parameters = transform_async_function_parameter_list(t, node)
		nd.body = transform_async_function_body(t, node, nd.parameters)
	} else {
		nd.parameters = visit_parameter_list(d.parameters, v17(t), t.ctx)
		if node.kind == .Method_Declaration {
			nd.body = transform_method_body(t, node)
		} else {
			nd.body = visit_function_body(d.body, v17(t), t.ctx)
		}
	}
	return ef.update_node(node, nd)
}

@(private = "file")
transform_method_body :: proc(t: ^T17, node: ^Node) -> ^Node {
	saved_captured := t.captured_super_properties
	saved_has_element := t.has_super_element_access
	captured := new([dynamic]string)
	t.captured_super_properties = captured
	t.has_super_element_access = false
	updated := visit_function_body(node.data.(ast.Function_Like).body, v17(t), t.ctx)
	original_method := ast.get_original_node(node)
	emit_super_helpers := t.language_version >= .ES2015 &&
		(checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Assignment_In_Async) ||
		 checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Access_In_Async)) &&
		checker.get_function_flags(original_method) & checker.FF_Async_Generator != checker.FF_Async_Generator
	if emit_super_helpers {
		enable_substitution_for_async_methods_with_super(t)
		if len(captured) > 0 {
			variable_statement := create_super_access_variable_statement(t.resolver, node, captured[:])
			t.substituted_super_accessors[variable_statement] = true
			statements := make([dynamic]^Node)
			append(&statements, ..list_nodes(statements_of(updated)))
			insert_statements_after_standard_prologue(&statements, {variable_statement})
			updated = ef.update_block(updated, ef.list_of(statements))
		}
		if t.has_super_element_access {
			if checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Assignment_In_Async) {
				ast.add_emit_helper(updated, &ADVANCED_ASYNC_SUPER_HELPER)
			} else if checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Access_In_Async) {
				ast.add_emit_helper(updated, &ASYNC_SUPER_HELPER)
			}
		}
	}
	t.captured_super_properties = saved_captured
	t.has_super_element_access = saved_has_element
	return updated
}

@(private = "file")
create_capture_arguments_statement :: proc(t: ^T17) -> ^Node {
	variable := ef.create_variable_declaration(t.lexical_arguments_binding, nil, nil, ef.create_identifier("arguments"))
	statement := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(variable)))
	start_on_new_line(statement)
	ast.add_emit_flags(statement, {.Custom_Prologue})
	return statement
}

@(private = "file")
transform_async_function_parameter_list :: proc(t: ^T17, node: ^Node) -> ^List {
	params := node.data.(ast.Function_Like).parameters
	if is_simple_parameter_list(params) { return visit_parameter_list(params, v17(t), t.ctx) }
	new_parameters := make([dynamic]^Node)
	for parameter in list_nodes(params) {
		pd := parameter.data.(ast.Variable_Like)
		if pd.initializer != nil || pd.dot_dot_dot_token != nil {
			if node.kind == .Arrow_Function {
				append(&new_parameters, ef.create_parameter(nil, ef.create_token(.Dot_Dot_Dot_Token), ef.create_unique_name("args", {.Reserved_In_Nested_Scopes})))
			}
			break
		}
		append(&new_parameters, ef.create_parameter(nil, nil, ef.get_generated_name_for_node(pd.name, {.Reserved_In_Nested_Scopes})))
	}
	return ef.set_list_range(ef.list_of(new_parameters), params)
}

@(private = "file")
get_promise_constructor :: proc(t: ^T17, type: ^Node) -> ^Node {
	type_name := type != nil ? checker.get_entity_name_from_type_node(type) : nil
	if type_name != nil && (type_name.kind == .Identifier || type_name.kind == .Qualified_Name) {
		kind := checker.resolver_get_type_reference_serialization_kind(t.resolver, type_name)
		if kind == .Type_With_Construct_Signature_And_Value || kind == .Unknown { return type_name }
	}
	return nil
}

create_awaiter_helper :: proc(ctx: ^Context, has_lexical_this: bool, arguments_expression: ^Node, promise_constructor: ^Node, parameters: ^List, body: ^Node) -> ^Node {
	request_emit_helper(ctx, &AWAITER_HELPER)
	generator_func := ef.create_function_expression(nil, ef.create_token(.Asterisk_Token), nil, nil, parameters != nil ? parameters : ef.create_node_array(nil), nil, body)
	ast.add_emit_flags(generator_func, {.Async_Function_Body, .Reuse_Temp_Variable_Scope})
	return ef.create_call(get_unscoped_helper_name("__awaiter"), nil, ef.lists(
		has_lexical_this ? ef.create_this() : ef.create_void_zero(),
		arguments_expression != nil ? arguments_expression : ef.create_void_zero(),
		promise_constructor != nil ? create_expression_from_entity_name(promise_constructor) : ef.create_void_zero(),
		generator_func))
}

@(private = "file")
transform_async_function_body :: proc(t: ^T17, node: ^Node, outer_parameters: ^List) -> ^Node {
	d := node.data.(ast.Function_Like)
	inner_parameters: ^List
	if !is_simple_parameter_list(d.parameters) { inner_parameters = visit_parameter_list(d.parameters, v17(t), t.ctx) }
	resume_lexical_environment(t.ctx)
	original := ast.get_original_node(node)
	node_type: ^Node
	if fl, ok := original.data.(ast.Function_Like); ok { node_type = fl.type }
	promise_constructor := t.language_version < .ES2015 ? get_promise_constructor(t, node_type) : nil
	is_arrow_function := node.kind == .Arrow_Function
	saved_lexical_arguments_binding := t.lexical_arguments_binding
	has_lexical_arguments := checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Capture_Arguments)
	capture_lexical_arguments := has_lexical_arguments && t.lexical_arguments_binding == nil
	if capture_lexical_arguments { t.lexical_arguments_binding = ef.create_unique_name("arguments") }
	arguments_expression: ^Node
	if inner_parameters != nil {
		if is_arrow_function {
			parameter_bindings := make([dynamic]^Node)
			outer := list_nodes(outer_parameters)
			for original_parameter, i in list_nodes(d.parameters) {
				op := original_parameter.data.(ast.Variable_Like)
				outer_name := outer[i].data.(ast.Variable_Like).name
				if op.initializer != nil || op.dot_dot_dot_token != nil {
					append(&parameter_bindings, ef.create_spread_element(outer_name))
					break
				}
				append(&parameter_bindings, outer_name)
			}
			arguments_expression = ef.create_array_literal(ef.list_of(parameter_bindings))
		} else {
			arguments_expression = ef.create_identifier("arguments")
		}
	}
	saved_names := t.enclosing_function_parameter_names
	t.enclosing_function_parameter_names = make(map[string]bool)
	for p in list_nodes(d.parameters) { record_declaration_name(p, &t.enclosing_function_parameter_names) }
	saved_captured := t.captured_super_properties
	saved_has_element := t.has_super_element_access
	if !is_arrow_function {
		t.captured_super_properties = new([dynamic]string)
		t.has_super_element_access = false
	}
	has_lexical_this := t.has_lexical_this
	async_body := transform_async_function_body_worker(t, d.body)
	decls := end_lexical_environment(t.ctx)
	async_body = ef.update_block(async_body, ef.merge_lexical_environment_list(statements_of(async_body), decls[:]))
	result: ^Node
	if !is_arrow_function {
		statements := make([dynamic]^Node)
		append(&statements, ef.create_return(create_awaiter_helper(t.ctx, has_lexical_this, arguments_expression, promise_constructor, inner_parameters, async_body)))
		emit_super_helpers := t.language_version >= .ES2015 &&
			(checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Assignment_In_Async) ||
			 checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Access_In_Async))
		if emit_super_helpers {
			enable_substitution_for_async_methods_with_super(t)
			if len(t.captured_super_properties) > 0 {
				variable_statement := create_super_access_variable_statement(t.resolver, node, t.captured_super_properties[:])
				t.substituted_super_accessors[variable_statement] = true
				insert_statements_after_standard_prologue(&statements, {variable_statement})
			}
		}
		if capture_lexical_arguments {
			insert_statements_after_standard_prologue(&statements, {create_capture_arguments_statement(t)})
		}
		block := ef.create_block(ef.list_of(statements), true)
		ef.set_text_range(block, d.body)
		if emit_super_helpers && t.has_super_element_access {
			if checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Assignment_In_Async) {
				ast.add_emit_helper(block, &ADVANCED_ASYNC_SUPER_HELPER)
			} else if checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Method_With_Super_Property_Access_In_Async) {
				ast.add_emit_helper(block, &ASYNC_SUPER_HELPER)
			}
		}
		result = block
	} else {
		result = create_awaiter_helper(t.ctx, has_lexical_this, arguments_expression, promise_constructor, inner_parameters, async_body)
		if capture_lexical_arguments {
			block := ef.convert_to_function_block(result)
			result = ef.update_block(block, ef.merge_lexical_environment_list(statements_of(block), {create_capture_arguments_statement(t)}))
		}
	}
	t.enclosing_function_parameter_names = saved_names
	if !is_arrow_function {
		t.captured_super_properties = saved_captured
		t.has_super_element_access = saved_has_element
		t.lexical_arguments_binding = saved_lexical_arguments_binding
	}
	return result
}

@(private = "file")
transform_async_function_body_worker :: proc(t: ^T17, body: ^Node) -> ^Node {
	if body.kind == .Block {
		return ef.update_block(body, visit_nodes(statements_of(body), abv(t)))
	}
	return ef.convert_to_function_block(visit_node(body, abv(t)))
}

@(private = "file")
enable_substitution_for_async_methods_with_super :: proc(t: ^T17) {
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
is_super_container :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Class_Declaration, .Constructor, .Method_Declaration, .Get_Accessor, .Set_Accessor: return true
	}
	return false
}

@(private = "file")
es2017_on_emit_node :: proc(user: rawptr, ctx: ^Context, prev: int, p: ^ef.Printer, hint: Emit_Hint, node: ^Node) {
	t := cast(^T17)user
	if t.async_methods_with_super_enabled && is_super_container(node) {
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
	} else if t.async_methods_with_super_enabled && t.substituted_super_accessors[node] {
		saved := t.enclosing_super_container_flags
		t.enclosing_super_container_flags = {}
		ctx_emit_prev(ctx, prev, p, hint, node)
		t.enclosing_super_container_flags = saved
		return
	}
	ctx_emit_prev(ctx, prev, p, hint, node)
}

@(private = "file")
es2017_on_substitute_node :: proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node_in: ^Node) -> ^Node {
	t := cast(^T17)user
	node := ctx_substitute_prev(ctx, prev, hint, node_in)
	if hint == .Expression && t.enclosing_super_container_flags != {} {
		#partial switch node.kind {
		case .Property_Access_Expression: return substitute_property_access_expression(t, node)
		case .Element_Access_Expression:  return substitute_element_access_expression(t, node)
		case .Call_Expression:
			expression := node.data.(ast.Call).expression
			if checker.is_super_property(expression) {
				argument_expression := expression.kind == .Property_Access_Expression ? substitute_property_access_expression(t, expression) : substitute_element_access_expression(t, expression)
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
substitute_property_access_expression :: proc(t: ^T17, node: ^Node) -> ^Node {
	d := node.data.(ast.Access)
	if d.expression.kind == .Super_Keyword {
		return ef.set_text_range(ef.create_property_access(ef.create_unique_name("_super", {.Optimistic, .File_Level}), d.name), node)
	}
	return node
}

@(private = "file")
substitute_element_access_expression :: proc(t: ^T17, node: ^Node) -> ^Node {
	d := node.data.(ast.Access)
	if d.expression.kind == .Super_Keyword {
		return create_super_element_access_in_async_method(t, d.name, node)
	}
	return node
}

@(private = "file")
create_super_element_access_in_async_method :: proc(t: ^T17, argument_expression: ^Node, location: ^Node) -> ^Node {
	call := ef.create_call(ef.create_unique_name("_superIndex", {.Optimistic, .File_Level}), nil, ef.list1(argument_expression))
	if t.enclosing_super_container_flags & checker.NCF_Method_With_Super_Property_Assignment_In_Async != {} {
		return ef.set_text_range(ef.create_property_access_name(call, "value"), location)
	}
	return ef.set_text_range(call, location)
}

create_super_access_variable_statement :: proc(resolver: ^checker.Checker, node: ^Node, names: []string) -> ^Node {
	has_binding := checker.resolver_has_node_check_flag(resolver, node, checker.NCF_Method_With_Super_Property_Assignment_In_Async)
	accessors := make([dynamic]^Node)
	for name in names {
		getter_and_setter := make([dynamic]^Node)
		super_get := ast.set_emit_flags(ef.create_property_access_name(ast.set_emit_flags(ef.create_super(), {.No_Substitution}), name), {.No_Substitution})
		append(&getter_and_setter, ef.create_property_assignment(ef.create_identifier("get"), ef.create_arrow_function(nil, nil, ef.create_node_array(nil), nil, super_get)))
		if has_binding {
			super_set := ast.set_emit_flags(ef.create_property_access_name(ast.set_emit_flags(ef.create_super(), {.No_Substitution}), name), {.No_Substitution})
			append(&getter_and_setter, ef.create_property_assignment(ef.create_identifier("set"), ef.create_arrow_function(nil, nil,
				ef.list1(ef.create_parameter_name("v")), nil, ef.create_assignment(super_set, ef.create_identifier("v")))))
		}
		append(&accessors, ef.create_property_assignment(ef.create_identifier(name), ef.create_object_literal(ef.list_of(getter_and_setter))))
	}
	return ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(
		ef.create_variable_declaration(ef.create_unique_name("_super", {.Optimistic, .File_Level}), nil, nil,
			ef.create_call(ef.create_property_access_name(ef.create_identifier("Object"), "create"), nil, ef.lists(
				ef.create_null(), ef.create_object_literal(ef.list_of(accessors), true))))), {.Const}))
}
