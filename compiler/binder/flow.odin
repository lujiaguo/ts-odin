package binder

import "../ast"
import "../core"
import diag "../diagnostics"

create_flow_node :: proc(b: ^Binder, flags: ast.Flow_Flags, node: ^Node, antecedent: ^Flow_Node) -> ^Flow_Node {
	f := new(Flow_Node, b.allocator)
	f.flags = flags
	f.node = node
	f.antecedent = antecedent
	return f
}

@(private)
create_branch_label :: proc(b: ^Binder) -> ^Flow_Node {
	return create_flow_node(b, {.Branch_Label}, nil, nil)
}

@(private)
create_loop_label :: proc(b: ^Binder) -> ^Flow_Node {
	return create_flow_node(b, {.Loop_Label}, nil, nil)
}

@(private)
create_reduce_label :: proc(b: ^Binder, target: ^Flow_Node, antecedents: []^Flow_Node, antecedent: ^Flow_Node) -> ^Flow_Node {
	f := create_flow_node(b, {.Reduce_Label}, nil, antecedent)
	f.reduce_target = target
	f.antecedents = make([dynamic]^Flow_Node, len(antecedents), b.allocator)
	copy(f.antecedents[:], antecedents)
	return f
}

@(private)
set_flow_node_referenced :: proc(flow: ^Flow_Node) {
	// On first reference we set the Referenced flag, thereafter we set the Shared flag
	flow.flags += .Referenced in flow.flags ? {.Shared} : {.Referenced}
}

@(private)
add_antecedent :: proc(b: ^Binder, label: ^Flow_Node, antecedent: ^Flow_Node) {
	if .Unreachable in antecedent.flags { return }
	for a in label.antecedents { if a == antecedent { return } }
	if label.antecedents == nil { label.antecedents = make([dynamic]^Flow_Node, b.allocator) }
	append(&label.antecedents, antecedent)
	set_flow_node_referenced(antecedent)
}

@(private)
create_flow_condition :: proc(b: ^Binder, flags: ast.Flow_Flags, antecedent: ^Flow_Node, expression: ^Node) -> ^Flow_Node {
	if .Unreachable in antecedent.flags { return antecedent }
	if expression == nil {
		return .True_Condition in flags ? antecedent : b.unreachable_flow
	}
	if (expression.kind == .True_Keyword && .False_Condition in flags ||
	    expression.kind == .False_Keyword && .True_Condition in flags) &&
	   !ast.is_expression_of_optional_chain_root(expression) && !ast.is_nullish_coalesce(expression.parent) {
		return b.unreachable_flow
	}
	if !is_narrowing_expression(expression) { return antecedent }
	set_flow_node_referenced(antecedent)
	return create_flow_node(b, flags, expression, antecedent)
}

@(private)
create_flow_switch_clause :: proc(b: ^Binder, antecedent: ^Flow_Node, switch_statement: ^Node, clause_start, clause_end: int) -> ^Flow_Node {
	set_flow_node_referenced(antecedent)
	f := create_flow_node(b, {.Switch_Clause}, nil, antecedent)
	f.switch_statement = switch_statement
	f.clause_start = clause_start
	f.clause_end = clause_end
	return f
}

@(private)
create_flow_mutation :: proc(b: ^Binder, flags: ast.Flow_Flags, antecedent: ^Flow_Node, node: ^Node) -> ^Flow_Node {
	set_flow_node_referenced(antecedent)
	b.has_flow_effects = true
	result := create_flow_node(b, flags, node, antecedent)
	if b.current_exception_target != nil { add_antecedent(b, b.current_exception_target, result) }
	return result
}

@(private)
create_flow_call :: proc(b: ^Binder, antecedent: ^Flow_Node, node: ^Node) -> ^Flow_Node {
	set_flow_node_referenced(antecedent)
	b.has_flow_effects = true
	return create_flow_node(b, {.Call}, node, antecedent)
}

@(private)
finish_flow_label :: proc(b: ^Binder, flow: ^Flow_Node) -> ^Flow_Node {
	if len(flow.antecedents) == 0 { return b.unreachable_flow }
	if len(flow.antecedents) == 1 { return flow.antecedents[0] }
	return flow
}

// ---------------------------------------------------------------------------
// Narrowing predicates

is_narrowing_expression :: proc(expr: ^Node) -> bool {
	#partial switch expr.kind {
	case .Identifier, .This_Keyword:
		return true
	case .Property_Access_Expression, .Element_Access_Expression:
		return contains_narrowable_reference(expr)
	case .Call_Expression:
		return has_narrowable_argument(expr)
	case .Parenthesized_Expression, .Non_Null_Expression:
		// JSDoc type assertions are not parsed yet
		return is_narrowing_expression(expr.data.(ast.Single).child)
	case .Binary_Expression:
		return is_narrowing_binary_expression(expr)
	case .Prefix_Unary_Expression:
		d := expr.data.(ast.Single)
		return d.op == .Exclamation_Token && is_narrowing_expression(d.child)
	case .Type_Of_Expression:
		return is_narrowing_expression(expr.data.(ast.Single).child)
	}
	return false
}

is_narrowable_reference :: proc(expr: ^Node) -> bool {
	#partial switch expr.kind {
	case .Identifier, .This_Keyword, .Super_Keyword, .Meta_Property:
		return true
	case .Property_Access_Expression:
		return is_narrowable_reference(expr.data.(ast.Access).expression)
	case .Parenthesized_Expression, .Non_Null_Expression:
		return is_narrowable_reference(expr.data.(ast.Single).child)
	case .Element_Access_Expression:
		d := expr.data.(ast.Access)
		return (ast.is_string_or_numeric_literal_like(d.name) || ast.is_entity_name_expression(d.name)) &&
			is_narrowable_reference(d.expression)
	case .Binary_Expression:
		d := expr.data.(ast.Binary)
		return d.operator_token.kind == .Comma_Token && is_narrowable_reference(d.right) ||
			ast.is_assignment_operator(d.operator_token.kind) && ast.is_left_hand_side_expression(d.left)
	}
	return false
}

contains_narrowable_reference :: proc(expr: ^Node) -> bool {
	return is_narrowable_reference(expr) || ast.is_optional_chain(expr) && contains_narrowable_reference(ast.expression_of(expr))
}

@(private)
has_narrowable_argument :: proc(expr: ^Node) -> bool {
	d := expr.data.(ast.Call)
	if d.arguments != nil {
		for argument in d.arguments.nodes {
			if contains_narrowable_reference(argument) { return true }
		}
	}
	if d.expression.kind == .Property_Access_Expression &&
	   contains_narrowable_reference(d.expression.data.(ast.Access).expression) {
		return true
	}
	return false
}

@(private)
is_narrowing_typeof_operands :: proc(expr1, expr2: ^Node) -> bool {
	return expr1.kind == .Type_Of_Expression && is_narrowable_operand(expr1.data.(ast.Single).child) &&
		ast.is_string_literal_like(expr2)
}

@(private)
is_boolean_literal :: proc(n: ^Node) -> bool {
	return n.kind == .True_Keyword || n.kind == .False_Keyword
}

@(private)
is_narrowing_binary_expression :: proc(expr: ^Node) -> bool {
	d := expr.data.(ast.Binary)
	#partial switch d.operator_token.kind {
	case .Equals_Token, .Bar_Bar_Equals_Token, .Ampersand_Ampersand_Equals_Token, .Question_Question_Equals_Token:
		return contains_narrowable_reference(d.left)
	case .Equals_Equals_Token, .Exclamation_Equals_Token, .Equals_Equals_Equals_Token, .Exclamation_Equals_Equals_Token:
		left := ast.skip_parentheses(d.left)
		right := ast.skip_parentheses(d.right)
		return is_narrowable_operand(left) || is_narrowable_operand(right) ||
			is_narrowing_typeof_operands(right, left) || is_narrowing_typeof_operands(left, right) ||
			(is_boolean_literal(right) && is_narrowing_expression(left) || is_boolean_literal(left) && is_narrowing_expression(right))
	case .Instance_Of_Keyword:
		return is_narrowable_operand(d.left)
	case .In_Keyword:
		return is_narrowing_expression(d.right)
	case .Comma_Token:
		return is_narrowing_expression(d.right)
	}
	return false
}

is_narrowable_operand :: proc(expr: ^Node) -> bool {
	#partial switch expr.kind {
	case .Parenthesized_Expression:
		return is_narrowable_operand(expr.data.(ast.Single).child)
	case .Binary_Expression:
		d := expr.data.(ast.Binary)
		#partial switch d.operator_token.kind {
		case .Equals_Token: return is_narrowable_operand(d.left)
		case .Comma_Token:  return is_narrowable_operand(d.right)
		}
	}
	return contains_narrowable_reference(expr)
}

@(private)
is_statement_condition :: proc(node: ^Node) -> bool {
	parent := node.parent
	#partial switch parent.kind {
	case .If_Statement, .While_Statement, .Do_Statement:
		return ast.expression_of(parent) == node
	case .For_Statement:
		return parent.data.(ast.For_Like).condition == node
	case .Conditional_Expression:
		return parent.data.(ast.Conditional_Expression).condition == node
	}
	return false
}

@(private)
is_logical_expression :: proc(node: ^Node) -> bool {
	node := node
	for {
		if node.kind == .Parenthesized_Expression {
			node = node.data.(ast.Single).child
		} else if node.kind == .Prefix_Unary_Expression && node.data.(ast.Single).op == .Exclamation_Token {
			node = node.data.(ast.Single).child
		} else {
			return ast.is_logical_or_coalescing_binary_expression(node)
		}
	}
}

@(private)
is_logical_assignment_expression :: proc(node: ^Node) -> bool {
	return ast.is_logical_or_coalescing_assignment_expression(ast.skip_parentheses(node))
}

@(private)
is_top_level_logical_expression :: proc(node: ^Node) -> bool {
	node := node
	for node.parent.kind == .Parenthesized_Expression ||
	    node.parent.kind == .Prefix_Unary_Expression && node.parent.data.(ast.Single).op == .Exclamation_Token {
		node = node.parent
	}
	return !is_statement_condition(node) && !is_logical_expression(node.parent) &&
		!(ast.is_optional_chain(node.parent) && ast.expression_of(node.parent) == node)
}

// ---------------------------------------------------------------------------
// bind_children

@(private)
bind_children :: proc(b: ^Binder, node: ^Node) {
	save_in_assignment_pattern := b.in_assignment_pattern
	// Most nodes aren't valid in an assignment pattern, so we clear the value here
	// and set it before we descend into nodes that could actually be part of an assignment pattern.
	b.in_assignment_pattern = false
	if check_unreachable(b, node) {
		node.flow_node = nil
		bind_each_child(b, node)
		bind_jsdoc(b, node)
		b.in_assignment_pattern = save_in_assignment_pattern
		return
	}
	if node.kind >= .Variable_Statement && node.kind <= .Debugger_Statement &&
	   (!(b.options.allow_unreachable_code.? or_else false) || node.kind == .Return_Statement) {
		node.flow_node = b.current_flow
	}
	#partial switch node.kind {
	case .While_Statement:
		bind_while_statement(b, node)
	case .Do_Statement:
		bind_do_statement(b, node)
	case .For_Statement:
		bind_for_statement(b, node)
	case .For_In_Statement, .For_Of_Statement:
		bind_for_in_or_for_of_statement(b, node)
	case .If_Statement:
		bind_if_statement(b, node)
	case .Return_Statement, .Throw_Statement:
		bind_return_or_throw(b, node)
	case .Break_Statement, .Continue_Statement:
		bind_break_or_continue_statement(b, node)
	case .Try_Statement:
		bind_try_statement(b, node)
	case .Switch_Statement:
		bind_switch_statement(b, node)
	case .Case_Block:
		bind_case_block(b, node)
	case .Case_Clause:
		bind_case_clause(b, node)
	case .Expression_Statement:
		bind_expression_statement(b, node)
	case .Labeled_Statement:
		bind_labeled_statement(b, node)
	case .Prefix_Unary_Expression:
		bind_prefix_unary_expression_flow(b, node)
	case .Postfix_Unary_Expression:
		bind_postfix_unary_expression_flow(b, node)
	case .Binary_Expression:
		if ast.is_destructuring_assignment(node) {
			// Carry over whether we are in an assignment pattern to
			// binary expressions that could actually be an initializer
			b.in_assignment_pattern = save_in_assignment_pattern
			bind_destructuring_assignment_flow(b, node)
			return
		}
		bind_binary_expression_flow(b, node)
	case .Delete_Expression:
		bind_delete_expression_flow(b, node)
	case .Conditional_Expression:
		bind_conditional_expression_flow(b, node)
	case .Variable_Declaration:
		bind_variable_declaration_flow(b, node)
	case .Property_Access_Expression, .Element_Access_Expression:
		bind_access_expression_flow(b, node)
	case .Call_Expression:
		bind_call_expression_flow(b, node)
	case .Non_Null_Expression:
		bind_non_null_expression_flow(b, node)
	case .Source_File:
		d := node.data.(ast.Source_File_Data)
		bind_each_functions_first(b, d.statements)
		bind(b, d.end_of_file_token)
	case .Block, .Module_Block:
		bind_each_functions_first(b, ast.list_of(node))
	case .Binding_Element:
		bind_binding_element_flow(b, node)
	case .Parameter:
		bind_parameter_flow(b, node)
	case .Object_Literal_Expression, .Array_Literal_Expression, .Property_Assignment, .Spread_Element:
		// Carry over whether we are in an assignment pattern of Object and Array literals
		// as well as their children that are valid assignment targets.
		b.in_assignment_pattern = save_in_assignment_pattern
		bind_each_child(b, node)
	case .JSDoc_Typedef_Tag, .JSDoc_Callback_Tag, .JSDoc_Enum_Tag:
		bind_jsdoc_type_alias(b, node)
	case .JSDoc_Import_Tag:
		bind_jsdoc_import_tag(b, node)
	case:
		bind_each_child(b, node)
	}
	bind_jsdoc(b, node)
	b.in_assignment_pattern = save_in_assignment_pattern
}

@(private)
do_with_conditional_branches :: proc(b: ^Binder, action: proc(b: ^Binder, n: ^Node), value: ^Node, true_target, false_target: ^Flow_Node) {
	saved_true_target := b.current_true_target
	saved_false_target := b.current_false_target
	b.current_true_target = true_target
	b.current_false_target = false_target
	action(b, value)
	b.current_true_target = saved_true_target
	b.current_false_target = saved_false_target
}

@(private)
bind_condition :: proc(b: ^Binder, node: ^Node, true_target, false_target: ^Flow_Node) {
	do_with_conditional_branches(b, bind, node, true_target, false_target)
	if node == nil || !is_logical_assignment_expression(node) && !is_logical_expression(node) &&
	   !(ast.is_optional_chain(node) && ast.is_outermost_optional_chain(node)) {
		add_antecedent(b, true_target, create_flow_condition(b, {.True_Condition}, b.current_flow, node))
		add_antecedent(b, false_target, create_flow_condition(b, {.False_Condition}, b.current_flow, node))
	}
}

@(private)
bind_iterative_statement :: proc(b: ^Binder, node: ^Node, break_target, continue_target: ^Flow_Node) {
	save_break_target := b.current_break_target
	save_continue_target := b.current_continue_target
	b.current_break_target = break_target
	b.current_continue_target = continue_target
	bind(b, node)
	b.current_break_target = save_break_target
	b.current_continue_target = save_continue_target
}

@(private)
set_continue_target :: proc(b: ^Binder, node: ^Node, target: ^Flow_Node) -> ^Flow_Node {
	node := node
	label := b.active_label_list
	for label != nil && node.parent.kind == .Labeled_Statement {
		label.continue_target = target
		label = label.next
		node = node.parent
	}
	return target
}

@(private)
bind_while_statement :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Pair)
	pre_while_label := set_continue_target(b, node, create_loop_label(b))
	pre_body_label := create_branch_label(b)
	post_while_label := create_branch_label(b)
	add_antecedent(b, pre_while_label, b.current_flow)
	b.current_flow = pre_while_label
	bind_condition(b, d.first, pre_body_label, post_while_label)
	b.current_flow = finish_flow_label(b, pre_body_label)
	bind_iterative_statement(b, d.second, post_while_label, pre_while_label)
	add_antecedent(b, pre_while_label, b.current_flow)
	b.current_flow = finish_flow_label(b, post_while_label)
}

@(private)
bind_do_statement :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Pair)
	pre_do_label := create_loop_label(b)
	pre_condition_label := set_continue_target(b, node, create_branch_label(b))
	post_do_label := create_branch_label(b)
	add_antecedent(b, pre_do_label, b.current_flow)
	b.current_flow = pre_do_label
	bind_iterative_statement(b, d.first, post_do_label, pre_condition_label)
	add_antecedent(b, pre_condition_label, b.current_flow)
	b.current_flow = finish_flow_label(b, pre_condition_label)
	bind_condition(b, d.second, pre_do_label, post_do_label)
	b.current_flow = finish_flow_label(b, post_do_label)
}

@(private)
bind_for_statement :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.For_Like)
	pre_loop_label := set_continue_target(b, node, create_loop_label(b))
	pre_body_label := create_branch_label(b)
	pre_incrementor_label := create_branch_label(b)
	post_loop_label := create_branch_label(b)
	bind(b, d.initializer)
	add_antecedent(b, pre_loop_label, b.current_flow)
	b.current_flow = pre_loop_label
	bind_condition(b, d.condition, pre_body_label, post_loop_label)
	b.current_flow = finish_flow_label(b, pre_body_label)
	bind_iterative_statement(b, d.statement, post_loop_label, pre_incrementor_label)
	add_antecedent(b, pre_incrementor_label, b.current_flow)
	b.current_flow = finish_flow_label(b, pre_incrementor_label)
	bind(b, d.incrementor)
	add_antecedent(b, pre_loop_label, b.current_flow)
	b.current_flow = finish_flow_label(b, post_loop_label)
}

@(private)
bind_for_in_or_for_of_statement :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.For_Like)
	pre_loop_label := set_continue_target(b, node, create_loop_label(b))
	post_loop_label := create_branch_label(b)
	bind(b, d.condition)
	add_antecedent(b, pre_loop_label, b.current_flow)
	b.current_flow = pre_loop_label
	if node.kind == .For_Of_Statement { bind(b, d.await_modifier) }
	add_antecedent(b, post_loop_label, b.current_flow)
	bind(b, d.initializer)
	if d.initializer.kind != .Variable_Declaration_List { bind_assignment_target_flow(b, d.initializer) }
	bind_iterative_statement(b, d.statement, post_loop_label, pre_loop_label)
	add_antecedent(b, pre_loop_label, b.current_flow)
	b.current_flow = finish_flow_label(b, post_loop_label)
}

@(private)
bind_if_statement :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Triple)
	then_label := create_branch_label(b)
	else_label := create_branch_label(b)
	post_if_label := create_branch_label(b)
	bind_condition(b, d.first, then_label, else_label)
	b.current_flow = finish_flow_label(b, then_label)
	bind(b, d.second)
	add_antecedent(b, post_if_label, b.current_flow)
	b.current_flow = finish_flow_label(b, else_label)
	bind(b, d.third)
	add_antecedent(b, post_if_label, b.current_flow)
	b.current_flow = finish_flow_label(b, post_if_label)
}

@(private)
bind_return_or_throw :: proc(b: ^Binder, node: ^Node) {
	saved_in_return_position := b.in_return_position
	b.in_return_position = true
	bind(b, node.data.(ast.Single).child)
	b.in_return_position = saved_in_return_position
	if node.kind == .Return_Statement {
		b.has_explicit_return = true
		if b.current_return_target != nil { add_antecedent(b, b.current_return_target, b.current_flow) }
	}
	b.current_flow = b.unreachable_flow
	b.has_flow_effects = true
}

@(private)
find_active_label :: proc(b: ^Binder, name: string) -> ^Active_Label {
	for label := b.active_label_list; label != nil; label = label.next {
		if label.name == name { return label }
	}
	return nil
}

@(private)
bind_break_or_continue_flow :: proc(b: ^Binder, node: ^Node, break_target, continue_target: ^Flow_Node) {
	flow_label := node.kind == .Break_Statement ? break_target : continue_target
	if flow_label != nil {
		add_antecedent(b, flow_label, b.current_flow)
		b.current_flow = b.unreachable_flow
		b.has_flow_effects = true
	}
}

@(private)
bind_break_or_continue_statement :: proc(b: ^Binder, node: ^Node) {
	label := node.data.(ast.Single).child
	bind(b, label)
	if label != nil {
		if active_label := find_active_label(b, ast.identifier_text(label)); active_label != nil {
			active_label.referenced = true
			bind_break_or_continue_flow(b, node, active_label.break_target, active_label.continue_target)
		}
	} else {
		bind_break_or_continue_flow(b, node, b.current_break_target, b.current_continue_target)
	}
}

@(private)
concat_antecedents :: proc(b: ^Binder, lists: ..[]^Flow_Node) -> [dynamic]^Flow_Node {
	total := 0
	for l in lists { total += len(l) }
	if total == 0 { return nil }
	result := make([dynamic]^Flow_Node, 0, total, b.allocator)
	for l in lists { append(&result, ..l) }
	return result
}

@(private)
bind_try_statement :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Triple)
	try_block, catch_clause, finally_block := d.first, d.second, d.third
	// We conservatively assume that *any* code in the try block can cause an exception, but we only need
	// to track code that causes mutations (because only mutations widen the possible control flow type of
	// a variable). The exceptionLabel is the target label for control flows that result from exceptions.
	save_return_target := b.current_return_target
	save_exception_target := b.current_exception_target
	normal_exit_label := create_branch_label(b)
	return_label := create_branch_label(b)
	exception_label := create_branch_label(b)
	if finally_block != nil { b.current_return_target = return_label }
	add_antecedent(b, exception_label, b.current_flow)
	b.current_exception_target = exception_label
	bind(b, try_block)
	add_antecedent(b, normal_exit_label, b.current_flow)
	if catch_clause != nil {
		// Start of catch clause is the target of exceptions from try block.
		b.current_flow = finish_flow_label(b, exception_label)
		// The currentExceptionTarget now represents control flows from exceptions in the catch clause.
		exception_label = create_branch_label(b)
		add_antecedent(b, exception_label, b.current_flow)
		b.current_exception_target = exception_label
		bind(b, catch_clause)
		add_antecedent(b, normal_exit_label, b.current_flow)
	}
	b.current_return_target = save_return_target
	b.current_exception_target = save_exception_target
	if finally_block != nil {
		// A ReduceLabel lets control flow analysis that starts past the finally block consider only
		// the normal completions of the try and catch blocks (see binder.ts for details).
		finally_label := create_branch_label(b)
		finally_label.antecedents = concat_antecedents(b, normal_exit_label.antecedents[:], exception_label.antecedents[:], return_label.antecedents[:])
		b.current_flow = finally_label
		bind(b, finally_block)
		if .Unreachable in b.current_flow.flags {
			// If the end of the finally block is unreachable, the end of the entire try statement is unreachable.
			b.current_flow = b.unreachable_flow
		} else {
			// If we have an IIFE return target and return statements in the try or catch blocks, add a control
			// flow that goes back through the finally block and back through only the return statements.
			if b.current_return_target != nil && len(return_label.antecedents) > 0 {
				add_antecedent(b, b.current_return_target, create_reduce_label(b, finally_label, return_label.antecedents[:], b.current_flow))
			}
			// If we have an outer exception target (i.e. a containing try-finally or try-catch-finally), add a
			// control flow that goes back through the finally block and back through each possible exception source.
			if b.current_exception_target != nil && len(exception_label.antecedents) > 0 {
				add_antecedent(b, b.current_exception_target, create_reduce_label(b, finally_label, exception_label.antecedents[:], b.current_flow))
			}
			// If the end of the finally block is reachable, but the end of the try and catch blocks are not,
			// convert the current flow to unreachable.
			b.current_flow = len(normal_exit_label.antecedents) > 0 ? create_reduce_label(b, finally_label, normal_exit_label.antecedents[:], b.current_flow) : b.unreachable_flow
		}
	} else {
		b.current_flow = finish_flow_label(b, normal_exit_label)
	}
}

@(private)
bind_switch_statement :: proc(b: ^Binder, node: ^Node) {
	d := &node.data.(ast.Pair)
	post_switch_label := create_branch_label(b)
	bind(b, d.first)
	save_break_target := b.current_break_target
	save_pre_switch_case_flow := b.pre_switch_case_flow
	b.current_break_target = post_switch_label
	b.pre_switch_case_flow = b.current_flow
	bind(b, d.second)
	add_antecedent(b, post_switch_label, b.current_flow)
	has_default := false
	for c in ast.list_of(d.second).nodes { if c.kind == .Default_Clause { has_default = true; break } }
	// We mark a switch statement as possibly exhaustive if it has no default clause and if all
	// case clauses have unreachable end points (e.g. they all return).
	d.possibly_exhaustive = !has_default && len(post_switch_label.antecedents) == 0
	if !has_default {
		add_antecedent(b, post_switch_label, create_flow_switch_clause(b, b.pre_switch_case_flow, node, 0, 0))
	}
	b.current_break_target = save_break_target
	b.pre_switch_case_flow = save_pre_switch_case_flow
	b.current_flow = finish_flow_label(b, post_switch_label)
}

@(private)
bind_case_block :: proc(b: ^Binder, node: ^Node) {
	clauses := ast.list_of(node).nodes
	switch_expression := ast.expression_of(node.parent)
	is_narrowing_switch := switch_expression.kind == .True_Keyword || is_narrowing_expression(switch_expression)
	fallthrough_flow := b.unreachable_flow
	for i := 0; i < len(clauses); i += 1 {
		clause_start := i
		for ast.list_len(clauses[i].data.(ast.Case_Clause).statements) == 0 && i + 1 < len(clauses) {
			if fallthrough_flow == b.unreachable_flow { b.current_flow = b.pre_switch_case_flow }
			bind(b, clauses[i])
			i += 1
		}
		pre_case_label := create_branch_label(b)
		add_antecedent(b, pre_case_label, is_narrowing_switch ? create_flow_switch_clause(b, b.pre_switch_case_flow, node.parent, clause_start, i + 1) : b.pre_switch_case_flow)
		add_antecedent(b, pre_case_label, fallthrough_flow)
		b.current_flow = finish_flow_label(b, pre_case_label)
		clause := clauses[i]
		bind(b, clause)
		fallthrough_flow = b.current_flow
		if !(.Unreachable in b.current_flow.flags) && i != len(clauses) - 1 && (b.options.no_fallthrough_cases_in_switch.? or_else false) {
			(&clause.data.(ast.Case_Clause)).fallthrough_flow_node = b.current_flow
		}
	}
}

@(private)
bind_case_clause :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Case_Clause)
	save_current_flow := b.current_flow
	b.current_flow = b.pre_switch_case_flow
	bind(b, d.expression)
	b.current_flow = save_current_flow
	bind_each(b, d.statements)
}

@(private)
bind_expression_statement :: proc(b: ^Binder, node: ^Node) {
	e := node.data.(ast.Single).child
	bind(b, e)
	maybe_bind_expression_flow_if_call(b, e)
}

@(private)
maybe_bind_expression_flow_if_call :: proc(b: ^Binder, node: ^Node) {
	// A top level or comma expression call expression with a dotted function name and at least one argument
	// is potentially an assertion and is therefore included in the control flow.
	if node.kind == .Call_Expression {
		e := node.data.(ast.Call).expression
		if e.kind != .Super_Keyword && ast.is_dotted_name(e) {
			b.current_flow = create_flow_call(b, b.current_flow, node)
		}
	}
}

@(private)
bind_labeled_statement :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Pair)
	post_statement_label := create_branch_label(b)
	label := new(Active_Label, b.allocator)
	label^ = {next = b.active_label_list, name = ast.identifier_text(d.first), break_target = post_statement_label}
	b.active_label_list = label
	bind(b, d.first)
	bind(b, d.second)
	if !b.active_label_list.referenced && !(b.options.allow_unused_labels.? or_else false) {
		error_or_suggestion_on_range(b, core.unused_label_is_error(b.options), d.first, d.first, diag.Unused_label)
	}
	b.active_label_list = b.active_label_list.next
	add_antecedent(b, post_statement_label, b.current_flow)
	b.current_flow = finish_flow_label(b, post_statement_label)
}

@(private)
bind_destructuring_target_flow :: proc(b: ^Binder, node: ^Node) {
	if node.kind == .Binary_Expression && node.data.(ast.Binary).operator_token.kind == .Equals_Token {
		bind_assignment_target_flow(b, node.data.(ast.Binary).left)
	} else {
		bind_assignment_target_flow(b, node)
	}
}

@(private)
bind_assignment_target_flow :: proc(b: ^Binder, node: ^Node) {
	if is_narrowable_reference(node) {
		b.current_flow = create_flow_mutation(b, {.Assignment}, b.current_flow, node)
	} else if node.kind == .Array_Literal_Expression {
		for e in ast.list_of(node).nodes {
			if e.kind == .Spread_Element {
				bind_assignment_target_flow(b, e.data.(ast.Single).child)
			} else {
				bind_destructuring_target_flow(b, e)
			}
		}
	} else if node.kind == .Object_Literal_Expression {
		for p in ast.list_of(node).nodes {
			#partial switch p.kind {
			case .Property_Assignment:
				bind_destructuring_target_flow(b, p.data.(ast.Variable_Like).initializer)
			case .Shorthand_Property_Assignment:
				bind_assignment_target_flow(b, p.data.(ast.Variable_Like).name)
			case .Spread_Assignment:
				bind_assignment_target_flow(b, p.data.(ast.Single).child)
			}
		}
	}
}

@(private)
bind_logical_like_expression :: proc(b: ^Binder, node: ^Node, true_target, false_target: ^Flow_Node) {
	d := node.data.(ast.Binary)
	pre_right_label := create_branch_label(b)
	op := d.operator_token.kind
	if op == .Ampersand_Ampersand_Token || op == .Ampersand_Ampersand_Equals_Token {
		bind_condition(b, d.left, pre_right_label, false_target)
	} else {
		bind_condition(b, d.left, true_target, pre_right_label)
	}
	b.current_flow = finish_flow_label(b, pre_right_label)
	bind(b, d.operator_token)

	if ast.is_logical_or_coalescing_assignment_operator(op) {
		do_with_conditional_branches(b, bind, d.right, true_target, false_target)
		bind_assignment_target_flow(b, d.left)
		add_antecedent(b, true_target, create_flow_condition(b, {.True_Condition}, b.current_flow, node))
		add_antecedent(b, false_target, create_flow_condition(b, {.False_Condition}, b.current_flow, node))
	} else {
		bind_condition(b, d.right, true_target, false_target)
	}
}

@(private)
bind_prefix_unary_expression_flow :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Single)
	if d.op == .Exclamation_Token {
		save_true_target := b.current_true_target
		b.current_true_target = b.current_false_target
		b.current_false_target = save_true_target
		bind_each_child(b, node)
		b.current_false_target = b.current_true_target
		b.current_true_target = save_true_target
	} else {
		bind_each_child(b, node)
		if d.op == .Plus_Plus_Token || d.op == .Minus_Minus_Token { bind_assignment_target_flow(b, d.child) }
	}
}

@(private)
bind_postfix_unary_expression_flow :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Single)
	bind_each_child(b, node)
	if d.op == .Plus_Plus_Token || d.op == .Minus_Minus_Token { bind_assignment_target_flow(b, d.child) }
}

@(private)
bind_destructuring_assignment_flow :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Binary)
	if b.in_assignment_pattern {
		b.in_assignment_pattern = false
		bind(b, d.operator_token)
		bind(b, d.right)
		b.in_assignment_pattern = true
		bind(b, d.left)
	} else {
		b.in_assignment_pattern = true
		bind(b, d.left)
		b.in_assignment_pattern = false
		bind(b, d.operator_token)
		bind(b, d.right)
	}
	bind_assignment_target_flow(b, d.left)
}

// bind_binary_expression_flow walks nested binary expressions with an
// explicit stack, like TypeScript's createBinaryExpressionTrampoline, so
// long chains such as `a + b + c + ...` do not exhaust the call stack.
@(private)
bind_binary_expression_flow :: proc(b: ^Binder, root: ^Node) {
	Phase :: enum u8 { Enter, Left, Operator, Right, Exit }
	Frame :: struct {
		node:                ^Node,
		phase:               Phase,
		saved_in_strict:     Maybe(bool),
		saved_parent:        ^Node,
		has_saved_parent:    bool,
	}
	stack := make([dynamic]Frame, 0, 8, context.allocator)
	defer delete(stack)
	skip := false
	append(&stack, Frame{node = root, phase = .Enter})

	maybe_bind :: proc(b: ^Binder, n: ^Node) -> ^Node {
		if n != nil && n.kind == .Binary_Expression && !ast.is_destructuring_assignment(n) { return n }
		bind(b, n)
		return nil
	}

	for len(stack) > 0 {
		top := &stack[len(stack) - 1]
		node := top.node
		d := node.data.(ast.Binary)
		switch top.phase {
		case .Enter:
			if len(stack) > 1 {
				// Emulate the work that `bind` does before reaching `bind_children`.
				node.parent = b.parent
				top.saved_in_strict = b.in_strict_mode
				bind_worker(b, node)
				top.saved_parent = b.parent
				top.has_saved_parent = true
				b.parent = node
			}
			skip = false
			op := d.operator_token.kind
			if ast.is_logical_or_coalescing_binary_operator(op) || ast.is_logical_or_coalescing_assignment_operator(op) {
				if is_top_level_logical_expression(node) {
					post_expression_label := create_branch_label(b)
					save_current_flow := b.current_flow
					save_has_flow_effects := b.has_flow_effects
					b.has_flow_effects = false
					bind_logical_like_expression(b, node, post_expression_label, post_expression_label)
					b.current_flow = b.has_flow_effects ? finish_flow_label(b, post_expression_label) : save_current_flow
					b.has_flow_effects ||= save_has_flow_effects
				} else {
					bind_logical_like_expression(b, node, b.current_true_target, b.current_false_target)
				}
				skip = true
			}
			top.phase = .Left
		case .Left:
			top.phase = .Operator
			if !skip {
				next := maybe_bind(b, d.left)
				if d.operator_token.kind == .Comma_Token { maybe_bind_expression_flow_if_call(b, d.left) }
				if next != nil { append(&stack, Frame{node = next, phase = .Enter}) }
			}
		case .Operator:
			top.phase = .Right
			if !skip { bind(b, d.operator_token) }
		case .Right:
			top.phase = .Exit
			if !skip {
				next := maybe_bind(b, d.right)
				if d.operator_token.kind == .Comma_Token { maybe_bind_expression_flow_if_call(b, d.right) }
				if next != nil { append(&stack, Frame{node = next, phase = .Enter}) }
			}
		case .Exit:
			if !skip {
				op := d.operator_token.kind
				if ast.is_assignment_operator(op) && !ast.is_assignment_target(node) {
					bind_assignment_target_flow(b, d.left)
					if op == .Equals_Token && d.left.kind == .Element_Access_Expression {
						if is_narrowable_operand(d.left.data.(ast.Access).expression) {
							b.current_flow = create_flow_mutation(b, {.Array_Mutation}, b.current_flow, node)
						}
					}
				}
			}
			if v, ok := top.saved_in_strict.?; ok { b.in_strict_mode = v }
			if top.has_saved_parent { b.parent = top.saved_parent }
			skip = false
			pop(&stack)
		}
	}
}

@(private)
bind_delete_expression_flow :: proc(b: ^Binder, node: ^Node) {
	bind_each_child(b, node)
	e := node.data.(ast.Single).child
	if e.kind == .Property_Access_Expression { bind_assignment_target_flow(b, e) }
}

@(private)
bind_conditional_expression_flow :: proc(b: ^Binder, node: ^Node) {
	d := &node.data.(ast.Conditional_Expression)
	true_label := create_branch_label(b)
	false_label := create_branch_label(b)
	post_expression_label := create_branch_label(b)
	save_current_flow := b.current_flow
	save_has_flow_effects := b.has_flow_effects
	b.has_flow_effects = false
	bind_condition(b, d.condition, true_label, false_label)
	b.current_flow = finish_flow_label(b, true_label)
	if b.in_return_position { d.flow_node_when_true = b.current_flow }
	bind(b, d.question_token)
	bind(b, d.when_true)
	add_antecedent(b, post_expression_label, b.current_flow)
	b.current_flow = finish_flow_label(b, false_label)
	if b.in_return_position { d.flow_node_when_false = b.current_flow }
	bind(b, d.colon_token)
	bind(b, d.when_false)
	add_antecedent(b, post_expression_label, b.current_flow)
	b.current_flow = b.has_flow_effects ? finish_flow_label(b, post_expression_label) : save_current_flow
	b.has_flow_effects ||= save_has_flow_effects
}

@(private)
bind_initialized_variable_flow :: proc(b: ^Binder, node: ^Node) {
	name: ^Node
	if node.kind != .Omitted_Expression { name = node.data.(ast.Variable_Like).name }
	if ast.is_binding_pattern(name) {
		for child in ast.list_of(name).nodes { bind_initialized_variable_flow(b, child) }
	} else {
		b.current_flow = create_flow_mutation(b, {.Assignment}, b.current_flow, node)
	}
}

@(private)
bind_variable_declaration_flow :: proc(b: ^Binder, node: ^Node) {
	bind_each_child(b, node)
	gp := node.parent.parent
	if node.data.(ast.Variable_Like).initializer != nil ||
	   gp != nil && (gp.kind == .For_In_Statement || gp.kind == .For_Of_Statement) {
		bind_initialized_variable_flow(b, node)
	}
}

@(private)
bind_binding_element_flow :: proc(b: ^Binder, node: ^Node) {
	// When evaluating a binding pattern, the initializer is evaluated before the binding pattern.
	d := node.data.(ast.Variable_Like)
	bind(b, d.dot_dot_dot_token)
	bind(b, d.property_name)
	bind_initializer(b, d.initializer)
	bind(b, d.name)
}

@(private)
bind_parameter_flow :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Variable_Like)
	bind_each(b, d.modifiers)
	bind(b, d.dot_dot_dot_token)
	bind(b, d.question_token)
	bind(b, d.type)
	bind_initializer(b, d.initializer)
	bind(b, d.name)
}

// a BindingElement/Parameter does not have side effects if initializers are not evaluated and used. (see GH#49759)
@(private)
bind_initializer :: proc(b: ^Binder, node: ^Node) {
	if node == nil { return }
	entry_flow := b.current_flow
	bind(b, node)
	if entry_flow == b.unreachable_flow || entry_flow == b.current_flow { return }
	exit_flow := create_branch_label(b)
	add_antecedent(b, exit_flow, entry_flow)
	add_antecedent(b, exit_flow, b.current_flow)
	b.current_flow = finish_flow_label(b, exit_flow)
}

@(private)
bind_optional_expression :: proc(b: ^Binder, node: ^Node, true_target, false_target: ^Flow_Node) {
	do_with_conditional_branches(b, bind, node, true_target, false_target)
	if !ast.is_optional_chain(node) || ast.is_outermost_optional_chain(node) {
		add_antecedent(b, true_target, create_flow_condition(b, {.True_Condition}, b.current_flow, node))
		add_antecedent(b, false_target, create_flow_condition(b, {.False_Condition}, b.current_flow, node))
	}
}

@(private)
bind_optional_chain_rest :: proc(b: ^Binder, node: ^Node) {
	#partial switch node.kind {
	case .Property_Access_Expression, .Element_Access_Expression:
		d := node.data.(ast.Access)
		bind(b, d.question_dot_token)
		bind(b, d.name)
	case .Call_Expression:
		d := node.data.(ast.Call)
		bind(b, d.question_dot_token)
		bind_each(b, d.type_arguments)
		bind_each(b, d.arguments)
	}
}

@(private)
bind_optional_chain :: proc(b: ^Binder, node: ^Node, true_target, false_target: ^Flow_Node) {
	// For an optional chain, we emulate the behavior of a logical expression:
	//
	// a?.b         -> a && a.b
	// a?.b.c       -> a && a.b.c
	// a?.b?.c      -> a && a.b && a.b.c
	// a?.[x = 1]   -> a && a[x = 1]
	pre_chain_label: ^Flow_Node
	if ast.is_optional_chain_root(node) { pre_chain_label = create_branch_label(b) }
	bind_optional_expression(b, ast.expression_of(node), pre_chain_label != nil ? pre_chain_label : true_target, false_target)
	if pre_chain_label != nil { b.current_flow = finish_flow_label(b, pre_chain_label) }
	do_with_conditional_branches(b, bind_optional_chain_rest, node, true_target, false_target)
	if ast.is_outermost_optional_chain(node) {
		add_antecedent(b, true_target, create_flow_condition(b, {.True_Condition}, b.current_flow, node))
		add_antecedent(b, false_target, create_flow_condition(b, {.False_Condition}, b.current_flow, node))
	}
}

@(private)
bind_optional_chain_flow :: proc(b: ^Binder, node: ^Node) {
	if is_top_level_logical_expression(node) {
		post_expression_label := create_branch_label(b)
		save_current_flow := b.current_flow
		save_has_flow_effects := b.has_flow_effects
		bind_optional_chain(b, node, post_expression_label, post_expression_label)
		b.current_flow = b.has_flow_effects ? finish_flow_label(b, post_expression_label) : save_current_flow
		b.has_flow_effects ||= save_has_flow_effects
	} else {
		bind_optional_chain(b, node, b.current_true_target, b.current_false_target)
	}
}

@(private)
bind_non_null_expression_flow :: proc(b: ^Binder, node: ^Node) {
	if ast.is_optional_chain(node) { bind_optional_chain_flow(b, node) } else { bind_each_child(b, node) }
}

@(private)
bind_access_expression_flow :: proc(b: ^Binder, node: ^Node) {
	if ast.is_optional_chain(node) { bind_optional_chain_flow(b, node) } else { bind_each_child(b, node) }
}

@(private)
bind_call_expression_flow :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Call)
	if ast.is_optional_chain(node) {
		bind_optional_chain_flow(b, node)
	} else {
		// If the target of the call expression is a function expression or arrow function we have
		// an immediately invoked function expression (IIFE). Initialize the flowNode property to
		// the current control flow (which includes evaluation of the IIFE arguments).
		expr := ast.skip_parentheses(d.expression)
		if expr.kind == .Function_Expression || expr.kind == .Arrow_Function {
			bind_each(b, d.type_arguments)
			bind_each(b, d.arguments)
			bind(b, d.expression)
		} else {
			bind_each_child(b, node)
			if d.expression.kind == .Super_Keyword {
				b.current_flow = create_flow_call(b, b.current_flow, node)
			}
		}
	}
	if d.expression.kind == .Property_Access_Expression {
		pa := d.expression.data.(ast.Access)
		if pa.name.kind == .Identifier && is_narrowable_operand(pa.expression) && ast.is_push_or_unshift_identifier(pa.name) {
			b.current_flow = create_flow_mutation(b, {.Array_Mutation}, b.current_flow, node)
		}
	}
}

// ---------------------------------------------------------------------------
// Reachability

@(private)
should_report_error_on_module_declaration :: proc(b: ^Binder, node: ^Node) -> bool {
	state := get_module_instance_state(node)
	return state == .Instantiated || (state == .Const_Enum_Only && core.should_preserve_const_enums(b.options))
}

@(private)
is_enum_declaration_with_preserved_emit :: proc(b: ^Binder, node: ^Node) -> bool {
	return node.kind == .Enum_Declaration && (!ast.is_enum_const(node) || core.should_preserve_const_enums(b.options))
}

@(private)
check_unreachable :: proc(b: ^Binder, node: ^Node) -> bool {
	if !(.Unreachable in b.current_flow.flags) { return false }
	if b.current_flow == b.unreachable_flow {
		report_error := (ast.is_statement_but_not_declaration(node) && node.kind != .Empty_Statement) ||
			node.kind == .Class_Declaration ||
			is_enum_declaration_with_preserved_emit(b, node) ||
			(node.kind == .Module_Declaration && should_report_error_on_module_declaration(b, node))
		if report_error {
			b.current_flow = b.reported_unreachable_flow
			if !(b.options.allow_unreachable_code.? or_else false) {
				// unreachable code is reported if
				// - user has explicitly asked about it AND
				// - statement is in not ambient context (statements in ambient context is already an error
				//   so we should not report extras) AND
				//   - node is not variable statement OR
				//   - node is block scoped variable statement OR
				//   - node is not block scoped variable statement and at least one variable declaration has initializer
				is_error := core.unreachable_code_is_error(b.options) && !(.Ambient in node.flags) &&
					(node.kind != .Variable_Statement || variable_statement_is_reportable(node))
				each_unreachable_range(b, node, is_error)
			}
		}
	}
	return true
}

@(private)
variable_statement_is_reportable :: proc(node: ^Node) -> bool {
	list := node.data.(ast.Statement_Like).child
	if ast.get_combined_node_flags(list) & ast.BLOCK_SCOPED_FLAGS != {} { return true }
	for d in ast.list_of(list).nodes {
		if d.data.(ast.Variable_Like).initializer != nil { return true }
	}
	return false
}

@(private)
each_unreachable_range :: proc(b: ^Binder, node: ^Node, is_error: bool) {
	if ast.is_statement(node) && is_executable_statement(b, node) && node.parent.kind == .Block {
		statements := ast.list_of(node.parent).nodes
		start := -1
		for s, i in statements { if s == node { start = i; break } }
		slice := statements[start:] if start >= 0 else statements[:0]
		// getRangesWhere(slice, isExecutableStatement, ...)
		i := 0
		for i < len(slice) {
			if !is_executable_statement(b, slice[i]) { i += 1; continue }
			j := i
			for j < len(slice) && is_executable_statement(b, slice[j]) { j += 1 }
			error_or_suggestion_on_range(b, is_error, slice[i], slice[j - 1], diag.Unreachable_code_detected)
			i = j
		}
	} else {
		error_or_suggestion_on_range(b, is_error, node, node, diag.Unreachable_code_detected)
	}
}

// As opposed to a pure declaration like an `interface`
@(private)
is_executable_statement :: proc(b: ^Binder, s: ^Node) -> bool {
	// Don't remove statements that can validly be used before they appear.
	if s.kind == .Function_Declaration || is_purely_type_declaration(b, s) { return false }
	// `var x;` may declare a variable used above
	if s.kind == .Variable_Statement && ast.get_combined_node_flags(s) & ast.BLOCK_SCOPED_FLAGS == {} {
		for d in ast.list_of(s.data.(ast.Statement_Like).child).nodes {
			if d.data.(ast.Variable_Like).initializer == nil { return false }
		}
	}
	return true
}

@(private)
is_purely_type_declaration :: proc(b: ^Binder, s: ^Node) -> bool {
	#partial switch s.kind {
	case .Interface_Declaration, .Type_Alias_Declaration:
		return true
	case .Module_Declaration:
		return get_module_instance_state(s) != .Instantiated
	case .Enum_Declaration:
		return !is_enum_declaration_with_preserved_emit(b, s)
	}
	return false
}
