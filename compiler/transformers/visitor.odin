package transformers

// Visitor utilities (TS visitorPublic.ts): visit_node, visit_nodes,
// visit_each_child and the lexical-environment-aware helpers.

import "../ast"
import "../core"
import ef "../emitter"

// Visitor: a transform callback. Returning nil removes the node; returning a
// Syntax_List node (see many) replaces it with several nodes.
Visitor :: struct {
	fn:   proc(user: rawptr, node: ^Node) -> ^Node,
	user: rawptr,
}

visit :: #force_inline proc(v: Visitor, n: ^Node) -> ^Node { return v.fn(v.user, n) }

// many wraps several visitor results.
many :: proc(nodes: [dynamic]^Node) -> ^Node {
	if len(nodes) == 0 { return nil }
	if len(nodes) == 1 { return nodes[0] }
	return ef.create_node(.Syntax_List, ast.List_Node{list = ef.list_of(nodes)})
}

many_of :: proc(ns: ..^Node) -> ^Node {
	d := make([dynamic]^Node)
	for n in ns { if n != nil { append(&d, n) } }
	return many(d)
}

Lift :: enum u8 { Single, Block }

visit_node :: proc(node: ^Node, v: Visitor, lift := Lift.Single) -> ^Node {
	if node == nil { return nil }
	visited := visit(v, node)
	if visited == nil { return nil }
	if visited.kind == .Syntax_List {
		nodes := visited.data.(ast.List_Node).list.nodes
		if lift == .Block { return ef.lift_to_block(nodes) }
		assert(len(nodes) <= 1, "Too many nodes written to output.")
		return len(nodes) == 1 ? nodes[0] : nil
	}
	return visited
}

// visit_nodes: TS visitNodes. Returns `nodes` itself when nothing changed.
visit_nodes :: proc(nodes: ^List, v: Visitor, start := 0, count := -1) -> ^List {
	if nodes == nil { return nil }
	length := len(nodes.nodes)
	count := count
	if count < 0 || count > length - start { count = length - start }
	pos, end := -1, -1
	has_trailing_comma := false
	if start > 0 || count < length {
		has_trailing_comma = nodes.has_trailing_comma && start + count == length
	} else {
		pos, end = nodes.pos, nodes.end
		has_trailing_comma = nodes.has_trailing_comma
	}
	updated, changed := visit_array_worker(nodes.nodes, v, start, count)
	if !changed { return nodes }
	l := ef.list_of(updated, has_trailing_comma)
	l.pos, l.end = pos, end
	return l
}

visit_array_worker :: proc(nodes: []^Node, v: Visitor, start, count: int) -> ([dynamic]^Node, bool) {
	updated: [dynamic]^Node
	have := false
	if start > 0 || count < len(nodes) {
		updated = make([dynamic]^Node)
		have = true
	}
	for i in 0 ..< count {
		node := nodes[i + start]
		visited := node != nil ? visit(v, node) : nil
		if have || visited == nil || visited != node {
			if !have {
				updated = make([dynamic]^Node, 0, len(nodes))
				append(&updated, ..nodes[:i])
				have = true
			}
			if visited != nil {
				if visited.kind == .Syntax_List {
					append(&updated, ..visited.data.(ast.List_Node).list.nodes)
				} else {
					append(&updated, visited)
				}
			}
		}
	}
	return updated, have
}

visit_lexical_environment :: proc(statements: ^List, v: Visitor, ctx: ^Context, start := 0, ensure_use_strict := false) -> ^List {
	start_lexical_environment(ctx)
	s := visit_nodes(statements, v, start)
	if ensure_use_strict { s = ef.ensure_use_strict(s) }
	decls := end_lexical_environment(ctx)
	return ef.merge_lexical_environment_list(s, decls[:])
}

visit_parameter_list :: proc(nodes: ^List, v: Visitor, ctx: ^Context) -> ^List {
	updated: ^List
	start_lexical_environment(ctx)
	if nodes != nil {
		set_lexical_environment_flags(ctx, {.In_Parameters}, true)
		updated = visit_nodes(nodes, v)
		if .Variables_Hoisted_In_Parameters in get_lexical_environment_flags(ctx) && ctx.target >= .ES2015 {
			updated = add_default_value_assignments_if_needed(updated, ctx)
		}
		set_lexical_environment_flags(ctx, {.In_Parameters}, false)
	}
	suspend_lexical_environment(ctx)
	return updated
}

@(private)
add_default_value_assignments_if_needed :: proc(parameters: ^List, ctx: ^Context) -> ^List {
	result: [dynamic]^Node
	have := false
	for p, i in parameters.nodes {
		u := add_default_value_assignment_if_needed(p, ctx)
		if have || u != p {
			if !have {
				append(&result, ..parameters.nodes[:i])
				have = true
			}
			append(&result, u)
		}
	}
	if have { return ef.set_list_range(ef.list_of(result, parameters.has_trailing_comma), parameters) }
	return parameters
}

@(private)
add_default_value_assignment_if_needed :: proc(parameter: ^Node, ctx: ^Context) -> ^Node {
	d := parameter.data.(ast.Variable_Like)
	if d.dot_dot_dot_token != nil { return parameter }
	if ast.is_binding_pattern(d.name) {
		gen := ef.get_generated_name_for_node(parameter)
		init := d.initializer != nil ? ef.create_conditional(ef.create_strict_equality(ef.get_generated_name_for_node(parameter), ef.create_void_zero()), d.initializer, ef.get_generated_name_for_node(parameter)) : ef.get_generated_name_for_node(parameter)
		add_initialization_statement(ctx, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(ef.create_variable_declaration(d.name, nil, d.type, init)))))
		nd := d
		nd.name = gen
		nd.initializer = nil
		return ef.update_node(parameter, nd)
	}
	if d.initializer != nil {
		name := d.name
		assign := ef.create_assignment(ast.set_emit_flags(ef.clone_node(name), {.No_Leading_Source_Map, .No_Trailing_Source_Map}),
			ast.set_emit_flags(d.initializer, {.No_Leading_Source_Map, .No_Trailing_Source_Map, .No_Leading_Comments, .No_Trailing_Comments} + ast.get_emit_flags(d.initializer)))
		stmt := ast.set_emit_flags(ef.create_expression_statement(ef.set_text_range(assign, parameter)), {.No_Leading_Comments, .No_Trailing_Comments})
		block := ast.set_emit_flags(ef.set_text_range(ef.create_block(ef.list1(stmt)), parameter), {.Single_Line, .No_Trailing_Source_Map, .No_Token_Leading_Source_Maps, .No_Token_Trailing_Source_Maps, .No_Leading_Comments, .No_Trailing_Comments})
		add_initialization_statement(ctx, ef.create_if(ef.create_type_check(ef.clone_node(name), "undefined"), block))
		nd := d
		nd.initializer = nil
		return ef.update_node(parameter, nd)
	}
	return parameter
}

visit_function_body :: proc(node: ^Node, v: Visitor, ctx: ^Context) -> ^Node {
	resume_lexical_environment(ctx)
	updated := visit_node(node, v)
	declarations := end_lexical_environment(ctx)
	if len(declarations) > 0 {
		if updated == nil { return ef.create_block(ef.list_of(declarations)) }
		block := ef.convert_to_function_block(updated)
		statements := ef.merge_lexical_environment_list(block.data.(ast.List_Node).list, declarations[:])
		return ef.update_block(block, statements)
	}
	return updated
}

visit_iteration_body :: proc(body: ^Node, v: Visitor, ctx: ^Context) -> ^Node {
	start_block_scope(ctx)
	updated := visit_node(body, v, .Block)
	declarations := end_block_scope(ctx)
	if len(declarations) > 0 {
		if updated.kind == .Block {
			append(&declarations, ..updated.data.(ast.List_Node).list.nodes)
			return ef.update_block(updated, ef.list_of(declarations))
		}
		append(&declarations, updated)
		return ef.create_block(ef.list_of(declarations))
	}
	return updated
}

@(private)
is_function_like_with_body_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Function_Declaration, .Function_Expression, .Arrow_Function, .Method_Declaration, .Constructor,
	     .Get_Accessor, .Set_Accessor:
		return true
	}
	return false
}

// visit_each_child: TS visitEachChild. Tokens (question marks, operators,
// `...`) are kept as they are.
visit_each_child :: proc(node: ^Node, v: Visitor, ctx: ^Context) -> ^Node {
	if node == nil { return nil }
	vn :: visit_node
	vl :: visit_nodes
	switch d in node.data {
	case ast.Identifier, ast.Literal, ast.Synthetic, ast.JSDoc_Data, ast.JSDoc_Tag, ast.JSDoc_Type_Literal_Data:
		return node
	case ast.Single:
		nd := d
		nd.child = vn(d.child, v)
		return ef.update_node(node, nd)
	case ast.Pair:
		nd := d
		#partial switch node.kind {
		case .Yield_Expression, .Jsx_Expression:
			nd.second = vn(d.second, v)
		case .Do_Statement:
			nd.first = visit_iteration_body(d.first, v, ctx)
			nd.second = vn(d.second, v)
		case .While_Statement:
			nd.first = vn(d.first, v)
			nd.second = visit_iteration_body(d.second, v, ctx)
		case .With_Statement, .Labeled_Statement:
			nd.first = vn(d.first, v)
			nd.second = vn(d.second, v, .Block)
		case:
			nd.first = vn(d.first, v)
			nd.second = vn(d.second, v)
		}
		return ef.update_node(node, nd)
	case ast.Triple:
		nd := d
		#partial switch node.kind {
		case .If_Statement:
			nd.first = vn(d.first, v)
			nd.second = vn(d.second, v, .Block)
			nd.third = vn(d.third, v, .Block)
		case .Type_Predicate:
			nd.second = vn(d.second, v)
			nd.third = vn(d.third, v)
		case:
			nd.first = vn(d.first, v)
			nd.second = vn(d.second, v)
			nd.third = vn(d.third, v)
		}
		return ef.update_node(node, nd)
	case ast.List_Node:
		nd := d
		nd.list = vl(d.list, v)
		return ef.update_node(node, nd)
	case ast.Type_Parameter:
		nd := d
		nd.modifiers = vl(d.modifiers, v)
		nd.name = vn(d.name, v)
		nd.constraint = vn(d.constraint, v)
		nd.default_ = vn(d.default_, v)
		return ef.update_node(node, nd)
	case ast.Variable_Like:
		nd := d
		nd.modifiers = vl(d.modifiers, v)
		nd.property_name = vn(d.property_name, v)
		nd.name = vn(d.name, v)
		nd.type = vn(d.type, v)
		nd.initializer = vn(d.initializer, v)
		return ef.update_node(node, nd)
	case ast.Function_Like:
		nd := d
		if node.kind == .Class_Static_Block_Declaration {
			start_lexical_environment(ctx)
			suspend_lexical_environment(ctx)
			nd.body = visit_function_body(d.body, v, ctx)
			return ef.update_node(node, nd)
		}
		nd.modifiers = vl(d.modifiers, v)
		nd.name = vn(d.name, v)
		nd.type_parameters = vl(d.type_parameters, v)
		if is_function_like_with_body_kind(node.kind) {
			nd.parameters = visit_parameter_list(d.parameters, v, ctx)
			nd.type = vn(d.type, v)
			nd.body = visit_function_body(d.body, v, ctx)
		} else {
			nd.parameters = vl(d.parameters, v)
			nd.type = vn(d.type, v)
			nd.body = vn(d.body, v)
		}
		return ef.update_node(node, nd)
	case ast.Class_Like:
		nd := d
		nd.modifiers = vl(d.modifiers, v)
		nd.name = vn(d.name, v)
		nd.type_parameters = vl(d.type_parameters, v)
		nd.heritage_clauses = vl(d.heritage_clauses, v)
		nd.members = vl(d.members, v)
		return ef.update_node(node, nd)
	case ast.Type_Reference:
		nd := d
		nd.name = vn(d.name, v)
		nd.type_arguments = vl(d.type_arguments, v)
		return ef.update_node(node, nd)
	case ast.Conditional_Type:
		nd := d
		nd.check_type = vn(d.check_type, v)
		nd.extends_type = vn(d.extends_type, v)
		nd.true_type = vn(d.true_type, v)
		nd.false_type = vn(d.false_type, v)
		return ef.update_node(node, nd)
	case ast.Import_Type:
		nd := d
		nd.argument = vn(d.argument, v)
		nd.attributes = vn(d.attributes, v)
		nd.qualifier = vn(d.qualifier, v)
		nd.type_arguments = vl(d.type_arguments, v)
		return ef.update_node(node, nd)
	case ast.Mapped_Type:
		nd := d
		nd.type_parameter = vn(d.type_parameter, v)
		nd.name_type = vn(d.name_type, v)
		nd.type = vn(d.type, v)
		nd.members = vl(d.members, v)
		return ef.update_node(node, nd)
	case ast.Access:
		nd := d
		nd.expression = vn(d.expression, v)
		nd.name = vn(d.name, v)
		return ef.update_node(node, nd)
	case ast.Call:
		nd := d
		nd.expression = vn(d.expression, v)
		nd.type_arguments = vl(d.type_arguments, v)
		nd.arguments = vl(d.arguments, v)
		return ef.update_node(node, nd)
	case ast.Tagged_Template:
		nd := d
		nd.tag = vn(d.tag, v)
		nd.type_arguments = vl(d.type_arguments, v)
		nd.template = vn(d.template, v)
		return ef.update_node(node, nd)
	case ast.Binary:
		nd := d
		nd.left = vn(d.left, v)
		nd.right = vn(d.right, v)
		return ef.update_node(node, nd)
	case ast.Conditional_Expression:
		nd := d
		nd.condition = vn(d.condition, v)
		nd.when_true = vn(d.when_true, v)
		nd.when_false = vn(d.when_false, v)
		return ef.update_node(node, nd)
	case ast.For_Like:
		nd := d
		nd.initializer = vn(d.initializer, v)
		nd.condition = vn(d.condition, v)
		nd.incrementor = vn(d.incrementor, v)
		nd.statement = visit_iteration_body(d.statement, v, ctx)
		return ef.update_node(node, nd)
	case ast.Case_Clause:
		nd := d
		nd.expression = vn(d.expression, v)
		nd.statements = vl(d.statements, v)
		return ef.update_node(node, nd)
	case ast.Template:
		nd := d
		nd.head = vn(d.head, v)
		nd.spans = vl(d.spans, v)
		return ef.update_node(node, nd)
	case ast.Declaration:
		nd := d
		nd.modifiers = vl(d.modifiers, v)
		nd.name = vn(d.name, v)
		nd.type_parameters = vl(d.type_parameters, v)
		nd.members = vl(d.members, v)
		nd.body = vn(d.body, v)
		return ef.update_node(node, nd)
	case ast.Module_Import_Export:
		nd := d
		nd.modifiers = vl(d.modifiers, v)
		nd.clause = vn(d.clause, v)
		nd.module_specifier = vn(d.module_specifier, v)
		nd.attributes = vn(d.attributes, v)
		return ef.update_node(node, nd)
	case ast.Statement_Like:
		nd := d
		nd.modifiers = vl(d.modifiers, v)
		nd.child = vn(d.child, v)
		return ef.update_node(node, nd)
	case ast.Source_File_Data:
		return ef.update_source_file_statements(node, visit_lexical_environment(d.statements, v, ctx))
	case ast.Jsx_Element:
		nd := d
		nd.opening = vn(d.opening, v)
		nd.children = vl(d.children, v)
		nd.closing = vn(d.closing, v)
		return ef.update_node(node, nd)
	case ast.Jsx_Opening:
		nd := d
		nd.tag_name = vn(d.tag_name, v)
		nd.type_arguments = vl(d.type_arguments, v)
		nd.attributes = vn(d.attributes, v)
		return ef.update_node(node, nd)
	}
	return node
}

_ :: core
