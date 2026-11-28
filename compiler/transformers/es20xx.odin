package transformers

// Small downlevel transforms: TS transformers/es2016.ts, es2019.ts,
// es2020.ts and es2021.ts.

import "../ast"
import ef "../emitter"

// ---------------------------------------------------------------------------
// ES2021: logical assignment (`a ||= b`, `a &&= b`, `a ??= b`)

transform_es2021_source_file :: proc(ctx: ^Context, node: ^Node) -> ^Node {
	if node.data.(ast.Source_File_Data).file.is_declaration_file { return node }
	return visit_each_child(node, Visitor{es2021_visitor, ctx}, ctx)
}

get_non_assignment_operator_for_compound_assignment :: proc(k: Kind) -> Kind {
	#partial switch k {
	case .Plus_Equals_Token: return .Plus_Token
	case .Minus_Equals_Token: return .Minus_Token
	case .Asterisk_Equals_Token: return .Asterisk_Token
	case .Asterisk_Asterisk_Equals_Token: return .Asterisk_Asterisk_Token
	case .Slash_Equals_Token: return .Slash_Token
	case .Percent_Equals_Token: return .Percent_Token
	case .Less_Than_Less_Than_Equals_Token: return .Less_Than_Less_Than_Token
	case .Greater_Than_Greater_Than_Equals_Token: return .Greater_Than_Greater_Than_Token
	case .Greater_Than_Greater_Than_Greater_Than_Equals_Token: return .Greater_Than_Greater_Than_Greater_Than_Token
	case .Ampersand_Equals_Token: return .Ampersand_Token
	case .Bar_Equals_Token: return .Bar_Token
	case .Caret_Equals_Token: return .Caret_Token
	case .Bar_Bar_Equals_Token: return .Bar_Bar_Token
	case .Ampersand_Ampersand_Equals_Token: return .Ampersand_Ampersand_Token
	case .Question_Question_Equals_Token: return .Question_Question_Token
	}
	return .Unknown
}

@(private = "file")
es2021_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	ctx := cast(^Context)user
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_ES2021 == 0 { return node }
	if ast.is_logical_or_coalescing_assignment_expression(node) { return transform_logical_assignment(ctx, node) }
	return visit_each_child(node, Visitor{es2021_visitor, ctx}, ctx)
}

@(private = "file")
transform_logical_assignment :: proc(ctx: ^Context, node: ^Node) -> ^Node {
	v := Visitor{es2021_visitor, ctx}
	d := node.data.(ast.Binary)
	op := get_non_assignment_operator_for_compound_assignment(d.operator_token.kind)
	left := ast.skip_parentheses(visit_node(d.left, v))
	assignment_target := left
	right := ast.skip_parentheses(visit_node(d.right, v))
	if left.kind == .Property_Access_Expression || left.kind == .Element_Access_Expression {
		ld := left.data.(ast.Access)
		simple := is_simple_copiable_expression(ld.expression)
		target := simple ? ld.expression : create_temp_variable(ctx)
		target_assignment := simple ? ld.expression : ef.create_assignment(target, ld.expression)
		if left.kind == .Property_Access_Expression {
			assignment_target = ef.create_property_access(target, ld.name)
			left = ef.create_property_access(target_assignment, ld.name)
		} else {
			arg_simple := is_simple_copiable_expression(ld.name)
			arg := arg_simple ? ld.name : create_temp_variable(ctx)
			assignment_target = ef.create_element_access(target, arg)
			left = ef.create_element_access(target_assignment, arg_simple ? ld.name : ef.create_assignment(arg, ld.name))
		}
	}
	return ef.create_binary(left, op, ef.create_parenthesized_expression(ef.create_assignment(assignment_target, right)))
}

// ---------------------------------------------------------------------------
// ES2020: optional chaining and nullish coalescing

transform_es2020_source_file :: proc(ctx: ^Context, node: ^Node) -> ^Node {
	if node.data.(ast.Source_File_Data).file.is_declaration_file { return node }
	return visit_each_child(node, Visitor{es2020_visitor, ctx}, ctx)
}

// Synthetic_Ref: TS SyntheticReferenceExpression, kept out of the tree.
@(private = "file")
Synthetic_Ref :: struct { expression, this_arg: ^Node }

@(private = "file")
es2020_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	ctx := cast(^Context)user
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_ES2020 == 0 { return node }
	#partial switch node.kind {
	case .Call_Expression:
		return visit_non_optional_call_expression(ctx, node, false).expression
	case .Property_Access_Expression, .Element_Access_Expression:
		if ast.is_optional_chain(node) { return visit_optional_expression(ctx, node, false, false).expression }
	case .Binary_Expression:
		if node.data.(ast.Binary).operator_token.kind == .Question_Question_Token { return transform_nullish_coalescing_expression(ctx, node) }
	case .Delete_Expression:
		return visit_delete_expression(ctx, node)
	}
	return visit_each_child(node, Visitor{es2020_visitor, ctx}, ctx)
}

@(private = "file")
flatten_chain :: proc(chain_in: ^Node) -> (expression: ^Node, links: [dynamic]^Node) {
	chain := chain_in
	append(&links, chain)
	for ast.question_dot_token(chain) == nil && chain.kind != .Tagged_Template_Expression {
		chain = ef.skip_outer_expressions(ast.expression_of(chain), ef.OUTER_PARTIALLY_EMITTED)
		inject_at(&links, 0, chain)
	}
	return ast.expression_of(chain), links
}

@(private = "file")
visit_non_optional_parenthesized_expression :: proc(ctx: ^Context, node: ^Node, capture_this_arg, is_delete: bool) -> Synthetic_Ref {
	r := visit_non_optional_expression(ctx, node.data.(ast.Single).child, capture_this_arg, is_delete)
	d := node.data.(ast.Single)
	d.child = r.expression
	return {ef.update_node(node, d), r.this_arg}
}

@(private = "file")
visit_non_optional_property_or_element_access_expression :: proc(ctx: ^Context, node: ^Node, capture_this_arg, is_delete: bool) -> Synthetic_Ref {
	if ast.is_optional_chain(node) { return visit_optional_expression(ctx, node, capture_this_arg, is_delete) }
	v := Visitor{es2020_visitor, ctx}
	d := node.data.(ast.Access)
	expression := visit_node(d.expression, v)
	this_arg: ^Node
	if capture_this_arg {
		if !is_simple_copiable_expression(expression) {
			this_arg = create_temp_variable(ctx)
			expression = ef.create_assignment(this_arg, expression)
		} else {
			this_arg = expression
		}
	}
	nd := d
	nd.expression = expression
	nd.name = visit_node(d.name, v)
	return {ef.update_node(node, nd), this_arg}
}

@(private = "file")
visit_non_optional_call_expression :: proc(ctx: ^Context, node: ^Node, capture_this_arg: bool) -> Synthetic_Ref {
	if ast.is_optional_chain(node) { return visit_optional_expression(ctx, node, capture_this_arg, false) }
	v := Visitor{es2020_visitor, ctx}
	d := node.data.(ast.Call)
	if d.expression.kind == .Parenthesized_Expression && ast.is_optional_chain(ast.skip_parentheses(d.expression)) {
		r := visit_non_optional_parenthesized_expression(ctx, d.expression, true, false)
		args := visit_nodes(d.arguments, v)
		if r.this_arg != nil {
			return {ef.set_text_range(ef.create_function_call_call(r.expression, r.this_arg, list_nodes(args)), node), nil}
		}
		nd := d
		nd.expression = r.expression
		nd.type_arguments = nil
		nd.arguments = args
		return {ef.update_node(node, nd), nil}
	}
	return {visit_each_child(node, v, ctx), nil}
}

@(private = "file")
visit_non_optional_expression :: proc(ctx: ^Context, node: ^Node, capture_this_arg, is_delete: bool) -> Synthetic_Ref {
	#partial switch node.kind {
	case .Parenthesized_Expression: return visit_non_optional_parenthesized_expression(ctx, node, capture_this_arg, is_delete)
	case .Property_Access_Expression, .Element_Access_Expression: return visit_non_optional_property_or_element_access_expression(ctx, node, capture_this_arg, is_delete)
	case .Call_Expression: return visit_non_optional_call_expression(ctx, node, capture_this_arg)
	}
	return {visit_node(node, Visitor{es2020_visitor, ctx}), nil}
}

@(private = "file")
visit_optional_expression :: proc(ctx: ^Context, node: ^Node, capture_this_arg, is_delete: bool) -> Synthetic_Ref {
	v := Visitor{es2020_visitor, ctx}
	expression, chain := flatten_chain(node)
	lr := visit_non_optional_expression(ctx, ef.skip_outer_expressions(expression, ef.OUTER_PARTIALLY_EMITTED), chain[0].kind == .Call_Expression, false)
	left_this_arg := lr.this_arg
	captured_left := lr.expression
	left_expression := ef.restore_outer_expressions(expression, captured_left, ef.OUTER_PARTIALLY_EMITTED)
	if !is_simple_copiable_expression(captured_left) {
		captured_left = create_temp_variable(ctx)
		left_expression = ef.create_assignment(captured_left, left_expression)
	}
	right_expression := captured_left
	this_arg: ^Node
	for segment, i in chain {
		#partial switch segment.kind {
		case .Property_Access_Expression, .Element_Access_Expression:
			if i == len(chain) - 1 && capture_this_arg {
				if !is_simple_copiable_expression(right_expression) {
					this_arg = create_temp_variable(ctx)
					right_expression = ef.create_assignment(this_arg, right_expression)
				} else {
					this_arg = right_expression
				}
			}
			sd := segment.data.(ast.Access)
			if segment.kind == .Property_Access_Expression {
				right_expression = ef.create_property_access(right_expression, visit_node(sd.name, v))
			} else {
				right_expression = ef.create_element_access(right_expression, visit_node(sd.name, v))
			}
		case .Call_Expression:
			args := visit_nodes(segment.data.(ast.Call).arguments, v)
			if i == 0 && left_this_arg != nil {
				if !ast.is_generated_identifier(left_this_arg) {
					left_this_arg = ef.clone_node(left_this_arg)
					ast.add_emit_flags(left_this_arg, ast.EF_NO_COMMENTS)
				}
				right_expression = ef.create_function_call_call(right_expression, left_this_arg.kind == .Super_Keyword ? ef.create_this() : left_this_arg, list_nodes(args))
			} else {
				right_expression = ef.create_call(right_expression, nil, args)
			}
		}
		ast.set_original_node(right_expression, segment)
	}
	target: ^Node
	if is_delete {
		target = ef.create_conditional(create_not_null_condition(left_expression, captured_left, true), ef.create_true(), ef.create_delete(right_expression))
	} else {
		target = ef.create_conditional(create_not_null_condition(left_expression, captured_left, true), ef.create_void_zero(), right_expression)
	}
	ef.set_text_range(target, node)
	return {target, this_arg}
}

@(private = "file")
create_not_null_condition :: proc(left, right: ^Node, invert := false) -> ^Node {
	return ef.create_binary(
		ef.create_binary(left, invert ? .Equals_Equals_Equals_Token : .Exclamation_Equals_Equals_Token, ef.create_null()),
		invert ? .Bar_Bar_Token : .Ampersand_Ampersand_Token,
		ef.create_binary(right, invert ? .Equals_Equals_Equals_Token : .Exclamation_Equals_Equals_Token, ef.create_void_zero()))
}

@(private = "file")
transform_nullish_coalescing_expression :: proc(ctx: ^Context, node: ^Node) -> ^Node {
	v := Visitor{es2020_visitor, ctx}
	d := node.data.(ast.Binary)
	left := visit_node(d.left, v)
	right := left
	if !is_simple_copiable_expression(left) {
		right = create_temp_variable(ctx)
		left = ef.create_assignment(right, left)
	}
	return ef.set_text_range(ef.create_conditional(create_not_null_condition(left, right), right, visit_node(d.right, v)), node)
}

@(private = "file")
visit_delete_expression :: proc(ctx: ^Context, node: ^Node) -> ^Node {
	d := node.data.(ast.Single)
	if ast.is_optional_chain(ast.skip_parentheses(d.child)) {
		return ast.set_original_node(visit_non_optional_expression(ctx, d.child, false, true).expression, node)
	}
	nd := d
	nd.child = visit_node(d.child, Visitor{es2020_visitor, ctx})
	return ef.update_node(node, nd)
}

// ---------------------------------------------------------------------------
// ES2019: optional catch binding

transform_es2019_source_file :: proc(ctx: ^Context, node: ^Node) -> ^Node {
	if node.data.(ast.Source_File_Data).file.is_declaration_file { return node }
	return visit_each_child(node, Visitor{es2019_visitor, ctx}, ctx)
}

@(private = "file")
es2019_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	ctx := cast(^Context)user
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_ES2019 == 0 { return node }
	if node.kind == .Catch_Clause {
		d := node.data.(ast.Pair)
		if d.first == nil {
			nd := d
			nd.first = ef.create_variable_declaration(ef.create_temp_variable())
			nd.second = visit_node(d.second, Visitor{es2019_visitor, ctx})
			return ef.update_node(node, nd)
		}
	}
	return visit_each_child(node, Visitor{es2019_visitor, ctx}, ctx)
}

// ---------------------------------------------------------------------------
// ES2016: exponentiation

transform_es2016_source_file :: proc(ctx: ^Context, node: ^Node) -> ^Node {
	if node.data.(ast.Source_File_Data).file.is_declaration_file { return node }
	return visit_each_child(node, Visitor{es2016_visitor, ctx}, ctx)
}

@(private = "file")
es2016_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	ctx := cast(^Context)user
	v := Visitor{es2016_visitor, ctx}
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_ES2016 == 0 { return node }
	if node.kind == .Binary_Expression {
		d := node.data.(ast.Binary)
		#partial switch d.operator_token.kind {
		case .Asterisk_Asterisk_Equals_Token:
			left := visit_node(d.left, v)
			right := visit_node(d.right, v)
			target, value: ^Node
			if left.kind == .Element_Access_Expression {
				ld := left.data.(ast.Access)
				expression_temp := create_temp_variable(ctx)
				argument_temp := create_temp_variable(ctx)
				target = ef.set_text_range(ef.create_element_access(
					ef.set_text_range(ef.create_assignment(expression_temp, ld.expression), ld.expression),
					ef.set_text_range(ef.create_assignment(argument_temp, ld.name), ld.name)), left)
				value = ef.set_text_range(ef.create_element_access(expression_temp, argument_temp), left)
			} else if left.kind == .Property_Access_Expression {
				ld := left.data.(ast.Access)
				expression_temp := create_temp_variable(ctx)
				target = ef.set_text_range(ef.create_property_access(ef.set_text_range(ef.create_assignment(expression_temp, ld.expression), ld.expression), ld.name), left)
				value = ef.set_text_range(ef.create_property_access(expression_temp, ld.name), left)
			} else {
				target = left
				value = left
			}
			return ef.set_text_range(ef.create_assignment(target, ef.set_text_range(ef.create_global_method_call("Math", "pow", {value, right}), node)), node)
		case .Asterisk_Asterisk_Token:
			left := visit_node(d.left, v)
			right := visit_node(d.right, v)
			return ef.set_text_range(ef.create_global_method_call("Math", "pow", {left, right}), node)
		}
	}
	return visit_each_child(node, v, ctx)
}
