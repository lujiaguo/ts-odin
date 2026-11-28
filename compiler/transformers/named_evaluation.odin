package transformers

// Named evaluation and class `this` helpers (TS transformers/namedEvaluation.ts
// and transformers/classThis.ts).

import "../ast"
import ef "../emitter"

// ---------------------------------------------------------------------------
// Helpers shared by the class transforms

create_set_function_name_helper :: proc(ctx: ^Context, f, name: ^Node, prefix := "") -> ^Node {
	request_emit_helper(ctx, &SET_FUNCTION_NAME_HELPER)
	args := prefix != "" ? ef.lists(f, name, ef.create_string_literal(prefix)) : ef.lists(f, name)
	return ef.create_call(get_unscoped_helper_name("__setFunctionName"), nil, args)
}

create_prop_key_helper :: proc(ctx: ^Context, expr: ^Node) -> ^Node {
	request_emit_helper(ctx, &PROP_KEY_HELPER)
	return ef.create_call(get_unscoped_helper_name("__propKey"), nil, ef.list1(expr))
}

// is_call_to_helper: TS isCallToHelper.
is_call_to_helper :: proc(n: ^Node, name: string) -> bool {
	if n == nil || n.kind != .Call_Expression { return false }
	e := n.data.(ast.Call).expression
	return e.kind == .Identifier && .Helper_Name in ast.get_emit_flags(e) && ast.identifier_text(e) == name
}

class_members_of :: proc(n: ^Node) -> []^Node { return list_nodes(n.data.(ast.Class_Like).members) }

single_statement_of_static_block :: proc(node: ^Node) -> ^Node {
	if node.kind != .Class_Static_Block_Declaration { return nil }
	body := node.data.(ast.Function_Like).body
	if body == nil { return nil }
	ss := list_nodes(statements_of(body))
	if len(ss) != 1 { return nil }
	return ss[0]
}

is_assignment_expression_eq :: proc(n: ^Node) -> bool {
	return n != nil && n.kind == .Binary_Expression && n.data.(ast.Binary).operator_token.kind == .Equals_Token
}

is_assignment_expression_any :: proc(n: ^Node) -> bool {
	return n != nil && n.kind == .Binary_Expression && ast.is_assignment_operator(n.data.(ast.Binary).operator_token.kind)
}

// ---------------------------------------------------------------------------
// classThis.ts

create_class_this_assignment_block :: proc(class_this: ^Node, this_expression: ^Node = nil) -> ^Node {
	te := this_expression != nil ? this_expression : ef.create_this()
	statement := ef.create_expression_statement(ef.create_assignment(class_this, te))
	block := ef.create_class_static_block_declaration(ef.create_block(ef.list1(statement), false))
	ast.get_or_create_emit_node(block).class_this = class_this
	return block
}

is_class_this_assignment_block :: proc(node: ^Node) -> bool {
	statement := single_statement_of_static_block(node)
	if statement == nil || statement.kind != .Expression_Statement { return false }
	e := statement.data.(ast.Single).child
	if !is_assignment_expression_eq(e) { return false }
	b := e.data.(ast.Binary)
	return b.left.kind == .Identifier && node.emit_node != nil && node.emit_node.class_this == b.left && b.right.kind == .This_Keyword
}

class_has_class_this_assignment :: proc(node: ^Node) -> bool {
	if node.emit_node == nil || node.emit_node.class_this == nil { return false }
	for m in class_members_of(node) { if is_class_this_assignment_block(m) { return true } }
	return false
}

update_class_members :: proc(node: ^Node, members: ^List) -> ^Node {
	d := node.data.(ast.Class_Like)
	nd := d
	nd.members = members
	return ef.update_node(node, nd)
}

inject_class_this_assignment_if_missing :: proc(node: ^Node, class_this: ^Node, this_expression: ^Node = nil) -> ^Node {
	if class_has_class_this_assignment(node) { return node }
	static_block := create_class_this_assignment_block(class_this, this_expression)
	d := node.data.(ast.Class_Like)
	if d.name != nil {
		ast.set_source_map_range(single_statement_of_static_block(static_block), source_map_range(node_text_range(d.name)))
	}
	ms := make([dynamic]^Node)
	append(&ms, static_block)
	append(&ms, ..list_nodes(d.members))
	members := ef.set_list_range(ef.list_of(ms), d.members)
	updated := update_class_members(node, members)
	ast.get_or_create_emit_node(updated).class_this = class_this
	return updated
}

// ---------------------------------------------------------------------------
// namedEvaluation.ts

is_class_named_evaluation_helper_block :: proc(node: ^Node) -> bool {
	statement := single_statement_of_static_block(node)
	if statement == nil || statement.kind != .Expression_Statement { return false }
	e := statement.data.(ast.Single).child
	if !is_call_to_helper(e, "__setFunctionName") { return false }
	args := list_nodes(e.data.(ast.Call).arguments)
	return len(args) >= 2 && node.emit_node != nil && args[1] == node.emit_node.assigned_name
}

class_has_explicitly_assigned_name :: proc(node: ^Node) -> bool {
	if node.emit_node == nil || node.emit_node.assigned_name == nil { return false }
	for m in class_members_of(node) { if is_class_named_evaluation_helper_block(m) { return true } }
	return false
}

class_has_declared_or_explicitly_assigned_name :: proc(node: ^Node) -> bool {
	return node.data.(ast.Class_Like).name != nil || class_has_explicitly_assigned_name(node)
}

@(private = "file")
create_class_named_evaluation_helper_block :: proc(ctx: ^Context, assigned_name: ^Node, this_expression: ^Node = nil) -> ^Node {
	te := this_expression != nil ? this_expression : ef.create_this()
	statement := ef.create_expression_statement(create_set_function_name_helper(ctx, te, assigned_name))
	block := ef.create_class_static_block_declaration(ef.create_block(ef.list1(statement), false))
	ast.get_or_create_emit_node(block).assigned_name = assigned_name
	return block
}

inject_class_named_evaluation_helper_block_if_missing :: proc(ctx: ^Context, node: ^Node, assigned_name: ^Node, this_expression: ^Node = nil) -> ^Node {
	if class_has_explicitly_assigned_name(node) { return node }
	block := create_class_named_evaluation_helper_block(ctx, assigned_name, this_expression)
	d := node.data.(ast.Class_Like)
	if d.name != nil {
		ast.set_source_map_range(single_statement_of_static_block(block), source_map_range(node_text_range(d.name)))
	}
	members := list_nodes(d.members)
	insertion_index := 0
	for m, i in members {
		if is_class_this_assignment_block(m) { insertion_index = i + 1; break }
	}
	ms := make([dynamic]^Node)
	append(&ms, ..members[:insertion_index])
	append(&ms, block)
	append(&ms, ..members[insertion_index:])
	updated := update_class_members(node, ef.set_list_range(ef.list_of(ms), d.members))
	ast.get_or_create_emit_node(updated).assigned_name = assigned_name
	return updated
}

is_proto_setter :: proc(name: ^Node) -> bool {
	#partial switch name.kind {
	case .Identifier, .String_Literal: return ast.identifier_text(name) == "__proto__"
	}
	return false
}

// is_named_evaluation_source: TS isNamedEvaluationSource.
is_named_evaluation_source :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Property_Assignment:
		return !is_proto_setter(node.data.(ast.Variable_Like).name)
	case .Shorthand_Property_Assignment:
		return node.data.(ast.Variable_Like).initializer != nil
	case .Variable_Declaration:
		d := node.data.(ast.Variable_Like)
		return d.name.kind == .Identifier && d.initializer != nil
	case .Parameter, .Binding_Element:
		d := node.data.(ast.Variable_Like)
		return d.name.kind == .Identifier && d.initializer != nil && d.dot_dot_dot_token == nil
	case .Property_Declaration:
		return node.data.(ast.Variable_Like).initializer != nil
	case .Binary_Expression:
		b := node.data.(ast.Binary)
		#partial switch b.operator_token.kind {
		case .Equals_Token, .Ampersand_Ampersand_Equals_Token, .Bar_Bar_Equals_Token, .Question_Question_Equals_Token:
			return b.left.kind == .Identifier
		}
		return false
	case .Export_Assignment:
		return true
	}
	return false
}

Anonymous_Function_Callback :: proc(user: rawptr, node: ^Node) -> bool

// is_anonymous_function_definition: TS isAnonymousFunctionDefinition.
is_anonymous_function_definition :: proc(node_in: ^Node, cb: Anonymous_Function_Callback = nil, user: rawptr = nil) -> bool {
	if node_in == nil { return false }
	node := ef.skip_outer_expressions(node_in)
	#partial switch node.kind {
	case .Class_Expression:
		if class_has_declared_or_explicitly_assigned_name(node) { return false }
	case .Function_Expression:
		if node.data.(ast.Function_Like).name != nil { return false }
	case .Arrow_Function:
	case:
		return false
	}
	return cb != nil ? cb(user, node) : true
}

// named_evaluation_value: the initializer/right side checked by isNamedEvaluation.
named_evaluation_value :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Property_Assignment, .Shorthand_Property_Assignment, .Variable_Declaration, .Parameter, .Binding_Element, .Property_Declaration:
		return node.data.(ast.Variable_Like).initializer
	case .Binary_Expression:
		return node.data.(ast.Binary).right
	case .Export_Assignment:
		return node.data.(ast.Statement_Like).child
	}
	return nil
}

is_named_evaluation :: proc(node: ^Node, cb: Anonymous_Function_Callback = nil, user: rawptr = nil) -> bool {
	if !is_named_evaluation_source(node) { return false }
	return is_anonymous_function_definition(named_evaluation_value(node), cb, user)
}

@(private = "file")
get_assigned_name_of_identifier :: proc(name: ^Node, expression: ^Node) -> ^Node {
	original := ast.get_original_node(ef.skip_outer_expressions(expression))
	if original.kind == .Class_Declaration || original.kind == .Function_Declaration {
		if ast.get_name_of_declaration(original) == nil && ast.has_syntactic_modifier(original, .Default) {
			return ef.create_string_literal("default")
		}
	}
	return ef.create_string_literal_from_node(name)
}

@(private = "file")
get_assigned_name_of_property_name :: proc(ctx: ^Context, name: ^Node, assigned_name_text: Maybe(string)) -> (assigned_name: ^Node, new_name: ^Node) {
	if text, ok := assigned_name_text.?; ok {
		return ef.create_string_literal(text), name
	}
	if is_property_name_literal_or_private(name) {
		return ef.create_string_literal_from_node(name), name
	}
	expr := name.data.(ast.Single).child
	if is_property_name_literal_or_private(expr) && expr.kind != .Identifier && expr.kind != .Private_Identifier {
		return ef.create_string_literal_from_node(expr), name
	}
	assigned := ef.get_generated_name_for_node(name)
	hoist_variable_declaration(ctx, assigned)
	key := create_prop_key_helper(ctx, expr)
	assignment := ef.create_assignment(assigned, key)
	return assigned, ef.update_node(name, ast.Single{child = assignment})
}

@(private = "file")
is_property_name_literal_or_private :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Identifier, .String_Literal, .No_Substitution_Template_Literal, .Numeric_Literal, .Private_Identifier:
		return true
	}
	return false
}

@(private = "file")
finish_transform_named_evaluation :: proc(ctx: ^Context, expression: ^Node, assigned_name: ^Node, ignore_empty_string_literal: bool) -> ^Node {
	if ignore_empty_string_literal && assigned_name.kind == .String_Literal && ast.identifier_text(assigned_name) == "" && assigned_name.data.(ast.Literal).text_source_node == nil {
		return expression
	}
	inner := ef.skip_outer_expressions(expression)
	updated: ^Node
	if inner.kind == .Class_Expression {
		updated = inject_class_named_evaluation_helper_block_if_missing(ctx, inner, assigned_name)
	} else {
		updated = create_set_function_name_helper(ctx, inner, assigned_name)
	}
	return ef.restore_outer_expressions(expression, updated)
}

// transform_named_evaluation: TS transformNamedEvaluation.
transform_named_evaluation :: proc(ctx: ^Context, node: ^Node, ignore_empty_string_literal := false, assigned_name_text: Maybe(string) = nil) -> ^Node {
	#partial switch node.kind {
	case .Property_Assignment, .Property_Declaration:
		d := node.data.(ast.Variable_Like)
		assigned, name := get_assigned_name_of_property_name(ctx, d.name, assigned_name_text)
		nd := d
		nd.name = name
		nd.initializer = finish_transform_named_evaluation(ctx, d.initializer, assigned, ignore_empty_string_literal)
		return ef.update_node(node, nd)
	case .Shorthand_Property_Assignment, .Variable_Declaration, .Parameter, .Binding_Element:
		d := node.data.(ast.Variable_Like)
		assigned: ^Node
		if text, ok := assigned_name_text.?; ok {
			assigned = ef.create_string_literal(text)
		} else {
			assigned = get_assigned_name_of_identifier(d.name, d.initializer)
		}
		nd := d
		nd.initializer = finish_transform_named_evaluation(ctx, d.initializer, assigned, ignore_empty_string_literal)
		return ef.update_node(node, nd)
	case .Binary_Expression:
		d := node.data.(ast.Binary)
		assigned: ^Node
		if text, ok := assigned_name_text.?; ok {
			assigned = ef.create_string_literal(text)
		} else {
			assigned = get_assigned_name_of_identifier(d.left, d.right)
		}
		nd := d
		nd.right = finish_transform_named_evaluation(ctx, d.right, assigned, ignore_empty_string_literal)
		return ef.update_node(node, nd)
	case .Export_Assignment:
		d := node.data.(ast.Statement_Like)
		assigned: ^Node
		if text, ok := assigned_name_text.?; ok {
			assigned = ef.create_string_literal(text)
		} else {
			assigned = ef.create_string_literal(d.is_export_equals ? "" : "default")
		}
		nd := d
		nd.child = finish_transform_named_evaluation(ctx, d.child, assigned, ignore_empty_string_literal)
		return ef.update_node(node, nd)
	}
	return node
}
