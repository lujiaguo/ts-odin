package transformers

// Generator downlevel (TS transformers/generators.ts transformGenerators):
// rewrites generator function bodies into a state machine driven by the
// __generator helper.

import "core:strconv"
import "../ast"
import "../checker"
import ef "../emitter"

@(private = "file")
Op_Code :: enum u8 { Nop, Statement, Assign, Break, Break_When_True, Break_When_False, Yield, Yield_Star, Return, Throw, Endfinally }

@(private = "file")
Code_Block_Kind :: enum u8 { Exception, With, Switch, Loop, Labeled }

@(private = "file")
Exception_State :: enum u8 { Try, Catch, Finally, Done }

@(private = "file")
Code_Block :: struct {
	kind:           Code_Block_Kind,
	// exception
	state:          Exception_State,
	start_label:    int,
	catch_variable: ^Node,
	catch_label:    int,
	finally_label:  int,
	end_label:      int,
	// labeled / switch / loop
	label_text:     string,
	is_script:      bool,
	break_label:    int,
	continue_label: int,
	// with
	expression:     ^Node,
}

@(private = "file")
Operation :: struct {
	code:     Op_Code,
	label:    int,
	a, b:     ^Node, // expressions or statement
	has_args: bool,
	location: ^Node,
}

@(private = "file")
INSTR_NEXT :: 0
@(private = "file")
INSTR_THROW :: 1
@(private = "file")
INSTR_RETURN :: 2
@(private = "file")
INSTR_BREAK :: 3
@(private = "file")
INSTR_YIELD :: 4
@(private = "file")
INSTR_YIELD_STAR :: 5
@(private = "file")
INSTR_CATCH :: 6
@(private = "file")
INSTR_ENDFINALLY :: 7

@(private = "file")
Generator_Body_State :: struct {
	blocks:            [dynamic]^Code_Block,
	block_offsets:     [dynamic]int,
	block_actions:     [dynamic]bool, // true = open
	block_stack:       [dynamic]^Code_Block,
	has_blocks:        bool,
	label_offsets:     [dynamic]int,
	has_label_offsets: bool,
	label_expressions: map[int][dynamic]^Node,
	next_label_id:     int,
	operations:        [dynamic]Operation,
	has_operations:    bool,
	state:             ^Node,
}

Generators_Transformer :: struct {
	ctx:                       ^Context,
	resolver:                  ^checker.Checker,
	renamed_catch_variables:   map[string]bool,
	renamed_catch_variable_declarations: map[^Node]^Node,
	has_renamed:               bool,
	in_generator_function_body: bool,
	in_statement_containing_yield: bool,
	g:                         Generator_Body_State,
	// build state
	block_index:               int,
	label_number:              int,
	label_numbers:             map[int][dynamic]int,
	last_operation_was_abrupt: bool,
	last_operation_was_completion: bool,
	clauses:                   [dynamic]^Node,
	has_clauses:               bool,
	statements:                [dynamic]^Node,
	has_statements:            bool,
	exception_block_stack:     [dynamic]^Code_Block,
	current_exception_block:   ^Code_Block,
	with_block_stack:          [dynamic]^Code_Block,
	has_with_block_stack:      bool,
}

@(private = "file")
TG :: Generators_Transformer

transform_generators_create :: proc(ctx: ^Context) -> ^Generators_Transformer {
	t := new(Generators_Transformer)
	t.ctx = ctx
	t.resolver = ctx.resolver
	add_substitute_hook(ctx, generators_on_substitute_node, t)
	return t
}

transform_generators_source_file :: proc(t: ^TG, node: ^Node) -> ^Node {
	sf := node.data.(ast.Source_File_Data).file
	if sf.is_declaration_file || ast.get_transform_flags(node) & ast.TF_CONTAINS_GENERATOR == 0 { return node }
	visited := visit_each_child(node, vg(t), t.ctx)
	ast.add_emit_helpers(visited, read_emit_helpers(t.ctx)[:])
	return visited
}

@(private = "file") vg :: proc(t: ^TG) -> Visitor { return Visitor{gen_visitor, t} }

@(private = "file")
contains_yield :: proc(node: ^Node) -> bool {
	return node != nil && ast.get_transform_flags(node) & ast.TF_CONTAINS_YIELD != 0
}

@(private = "file")
is_function_like_declaration_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Function_Declaration, .Method_Declaration, .Constructor, .Get_Accessor, .Set_Accessor, .Function_Expression, .Arrow_Function:
		return true
	}
	return false
}

@(private = "file")
gen_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^TG)user
	if t.in_statement_containing_yield { return visit_java_script_in_statement_containing_yield(t, node) }
	if t.in_generator_function_body { return visit_java_script_in_generator_function_body(t, node) }
	if is_function_like_declaration_kind(node.kind) && node.data.(ast.Function_Like).asterisk_token != nil {
		#partial switch node.kind {
		case .Function_Declaration: return visit_function_declaration_g(t, node)
		case .Function_Expression: return visit_function_expression_g(t, node)
		}
		return node
	}
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_GENERATOR != 0 { return visit_each_child(node, vg(t), t.ctx) }
	return node
}

@(private = "file")
visit_java_script_in_statement_containing_yield :: proc(t: ^TG, node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Do_Statement, .While_Statement:
		if t.in_statement_containing_yield {
			begin_script_loop_block(t)
			r := visit_each_child(node, vg(t), t.ctx)
			end_loop_block(t)
			return r
		}
		return visit_each_child(node, vg(t), t.ctx)
	case .Switch_Statement:
		if t.in_statement_containing_yield { begin_script_switch_block(t) }
		r := visit_each_child(node, vg(t), t.ctx)
		if t.in_statement_containing_yield { end_switch_block(t) }
		return r
	case .Labeled_Statement:
		if t.in_statement_containing_yield { begin_script_labeled_block(t, ast.identifier_text(node.data.(ast.Pair).first)) }
		r := visit_each_child(node, vg(t), t.ctx)
		if t.in_statement_containing_yield { end_labeled_block(t) }
		return r
	}
	return visit_java_script_in_generator_function_body(t, node)
}

@(private = "file")
visit_java_script_in_generator_function_body :: proc(t: ^TG, node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Function_Declaration: return visit_function_declaration_g(t, node)
	case .Function_Expression: return visit_function_expression_g(t, node)
	case .Get_Accessor, .Set_Accessor:
		saved_body, saved_yield := t.in_generator_function_body, t.in_statement_containing_yield
		t.in_generator_function_body, t.in_statement_containing_yield = false, false
		r := visit_each_child(node, vg(t), t.ctx)
		t.in_generator_function_body, t.in_statement_containing_yield = saved_body, saved_yield
		return r
	case .Variable_Statement: return visit_variable_statement_g(t, node)
	case .For_Statement: return visit_for_statement_g(t, node)
	case .For_In_Statement: return visit_for_in_statement_g(t, node)
	case .Break_Statement:
		if t.in_statement_containing_yield {
			l := node.data.(ast.Single).child
			label := find_break_target(t, l != nil ? ast.identifier_text(l) : "")
			if label > 0 { return create_inline_break(t, label, node) }
		}
		return visit_each_child(node, vg(t), t.ctx)
	case .Continue_Statement:
		if t.in_statement_containing_yield {
			l := node.data.(ast.Single).child
			label := find_continue_target(t, l != nil ? ast.identifier_text(l) : "")
			if label > 0 { return create_inline_break(t, label, node) }
		}
		return visit_each_child(node, vg(t), t.ctx)
	case .Return_Statement:
		return create_inline_return(t, visit_node(node.data.(ast.Single).child, vg(t)), node)
	}
	tf := ast.get_transform_flags(node)
	if tf & ast.TF_CONTAINS_YIELD != 0 { return visit_java_script_containing_yield(t, node) }
	if tf & (ast.TF_CONTAINS_GENERATOR | ast.TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION) != 0 { return visit_each_child(node, vg(t), t.ctx) }
	return node
}

@(private = "file")
visit_java_script_containing_yield :: proc(t: ^TG, node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Binary_Expression: return visit_binary_expression_g(t, node)
	case .Comma_List_Expression: return visit_comma_list_expression_g(t, node)
	case .Conditional_Expression: return visit_conditional_expression_g(t, node)
	case .Yield_Expression: return visit_yield_expression_g(t, node)
	case .Array_Literal_Expression:
		d := node.data.(ast.List_Node)
		return visit_elements(t, list_nodes(d.list), nil, nil, d.multiline)
	case .Object_Literal_Expression: return visit_object_literal_expression_g(t, node)
	case .Element_Access_Expression:
		d := node.data.(ast.Access)
		if contains_yield(d.name) {
			nd := d
			nd.expression = cache_expression(t, visit_node(d.expression, vg(t)))
			nd.name = visit_node(d.name, vg(t))
			return ef.update_node(node, nd)
		}
		return visit_each_child(node, vg(t), t.ctx)
	case .Call_Expression:
		d := node.data.(ast.Call)
		if !ast.is_import_call(node) && any_contains_yield(list_nodes(d.arguments)) {
			this_arg, target := create_call_binding(t.ctx, d.expression, t.ctx.target, true)
			r := ef.create_function_apply_call(cache_expression(t, visit_node(target, vg(t))), this_arg, visit_elements(t, list_nodes(d.arguments), nil, nil, false))
			return ast.set_original_node(ef.set_text_range(r, node), node)
		}
		return visit_each_child(node, vg(t), t.ctx)
	case .New_Expression:
		d := node.data.(ast.Call)
		if any_contains_yield(list_nodes(d.arguments)) {
			this_arg, target := create_call_binding(t.ctx, ef.create_property_access_name(d.expression, "bind"), .ESNext)
			r := ef.create_new(ef.create_function_apply_call(cache_expression(t, visit_node(target, vg(t))), this_arg, visit_elements(t, list_nodes(d.arguments), ef.create_void_zero(), nil, false)), nil, ef.create_node_array(nil))
			return ast.set_original_node(ef.set_text_range(r, node), node)
		}
		return visit_each_child(node, vg(t), t.ctx)
	}
	return visit_each_child(node, vg(t), t.ctx)
}

@(private = "file")
any_contains_yield :: proc(nodes: []^Node) -> bool {
	for n in nodes { if contains_yield(n) { return true } }
	return false
}

@(private = "file")
visit_function_declaration_g :: proc(t: ^TG, node_in: ^Node) -> ^Node {
	node := node_in
	d := node.data.(ast.Function_Like)
	if d.asterisk_token != nil {
		n := ef.create_function_declaration(d.modifiers, nil, d.name, nil, visit_parameter_list(d.parameters, vg(t), t.ctx), nil, transform_generator_function_body(t, d.body))
		node = ast.set_original_node(ef.set_text_range(n, node), node)
	} else {
		saved_body, saved_yield := t.in_generator_function_body, t.in_statement_containing_yield
		t.in_generator_function_body, t.in_statement_containing_yield = false, false
		node = visit_each_child(node, vg(t), t.ctx)
		t.in_generator_function_body, t.in_statement_containing_yield = saved_body, saved_yield
	}
	if t.in_generator_function_body {
		hoist_function_declaration(t.ctx, node)
		return nil
	}
	return node
}

@(private = "file")
visit_function_expression_g :: proc(t: ^TG, node: ^Node) -> ^Node {
	d := node.data.(ast.Function_Like)
	if d.asterisk_token != nil {
		n := ef.create_function_expression(nil, nil, d.name, nil, visit_parameter_list(d.parameters, vg(t), t.ctx), nil, transform_generator_function_body(t, d.body))
		return ast.set_original_node(ef.set_text_range(n, node), node)
	}
	saved_body, saved_yield := t.in_generator_function_body, t.in_statement_containing_yield
	t.in_generator_function_body, t.in_statement_containing_yield = false, false
	r := visit_each_child(node, vg(t), t.ctx)
	t.in_generator_function_body, t.in_statement_containing_yield = saved_body, saved_yield
	return r
}

@(private = "file")
transform_generator_function_body :: proc(t: ^TG, body: ^Node) -> ^Node {
	statements := make([dynamic]^Node)
	saved_body, saved_yield := t.in_generator_function_body, t.in_statement_containing_yield
	saved := t.g
	t.in_generator_function_body = true
	t.in_statement_containing_yield = false
	t.g = Generator_Body_State{}
	t.g.next_label_id = 1
	t.g.state = ef.create_temp_variable()
	resume_lexical_environment(t.ctx)
	bl := body.data.(ast.List_Node)
	src := list_nodes(bl.list)
	offset := copy_prologue(src, &statements, false, vg(t))
	transform_and_emit_statements(t, src, offset)
	build_result := build(t)
	insert_statements_after_standard_prologue(&statements, end_lexical_environment(t.ctx)[:])
	append(&statements, ef.create_return(build_result))
	t.in_generator_function_body, t.in_statement_containing_yield = saved_body, saved_yield
	t.g = saved
	return ef.set_text_range(ef.create_block(ef.list_of(statements), bl.multiline), body)
}

@(private = "file")
initialized_variables :: proc(list: ^Node) -> [dynamic]^Node {
	r := make([dynamic]^Node)
	for d in list_nodes(list.data.(ast.List_Node).list) {
		if d.data.(ast.Variable_Like).initializer != nil { append(&r, d) }
	}
	return r
}

@(private = "file")
transform_initialized_variable :: proc(t: ^TG, node: ^Node) -> ^Node {
	d := node.data.(ast.Variable_Like)
	name := ef.clone_node(d.name)
	ast.set_source_map_range(name, ast.Source_Map_Range{pos = d.name.pos, end = d.name.end})
	a := ef.create_assignment(name, visit_node(d.initializer, vg(t)))
	ast.set_source_map_range(a, ast.Source_Map_Range{pos = node.pos, end = node.end})
	return a
}

@(private = "file")
transform_initialized_variables :: proc(t: ^TG, vars: []^Node) -> [dynamic]^Node {
	r := make([dynamic]^Node)
	for v in vars { append(&r, transform_initialized_variable(t, v)) }
	return r
}

@(private = "file")
visit_variable_statement_g :: proc(t: ^TG, node: ^Node) -> ^Node {
	list := node.data.(ast.Statement_Like).child
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_YIELD != 0 {
		transform_and_emit_variable_declaration_list(t, list)
		return nil
	}
	if .Custom_Prologue in ast.get_emit_flags(node) { return node }
	for v in list_nodes(list.data.(ast.List_Node).list) { hoist_variable_declaration(t.ctx, v.data.(ast.Variable_Like).name) }
	variables := initialized_variables(list)
	if len(variables) == 0 { return nil }
	s := ef.create_expression_statement(ef.inline_expressions(transform_initialized_variables(t, variables[:])[:]))
	ast.set_source_map_range(s, ast.Source_Map_Range{pos = node.pos, end = node.end})
	return s
}

@(private = "file")
is_right_associative_binary :: proc(op: Kind) -> bool {
	return op == .Asterisk_Asterisk_Token || ast.is_assignment_operator(op)
}

@(private = "file")
visit_binary_expression_g :: proc(t: ^TG, node: ^Node) -> ^Node {
	d := node.data.(ast.Binary)
	op := d.operator_token.kind
	if is_right_associative_binary(op) {
		if contains_yield(d.right) {
			target: ^Node
			#partial switch d.left.kind {
			case .Property_Access_Expression:
				ld := d.left.data.(ast.Access)
				nld := ld
				nld.expression = cache_expression(t, visit_node(ld.expression, vg(t)))
				target = ef.update_node(d.left, nld)
			case .Element_Access_Expression:
				ld := d.left.data.(ast.Access)
				nld := ld
				nld.expression = cache_expression(t, visit_node(ld.expression, vg(t)))
				nld.name = cache_expression(t, visit_node(ld.name, vg(t)))
				target = ef.update_node(d.left, nld)
			case:
				target = visit_node(d.left, vg(t))
			}
			if op >= ast.FIRST_COMPOUND_ASSIGNMENT && op <= ast.LAST_COMPOUND_ASSIGNMENT {
				inner := ef.set_text_range(ef.create_binary(cache_expression(t, target), get_non_assignment_operator_for_compound_assignment(op), visit_node(d.right, vg(t))), node)
				return ef.set_text_range(ef.create_assignment(target, inner), node)
			}
			nd := d
			nd.left = target
			nd.right = visit_node(d.right, vg(t))
			return ef.update_node(node, nd)
		}
		return visit_each_child(node, vg(t), t.ctx)
	}
	if contains_yield(d.right) {
		if op == .Bar_Bar_Token || op == .Ampersand_Ampersand_Token { return visit_logical_binary_expression(t, node) }
		if op == .Comma_Token { return visit_comma_expression(t, node) }
		nd := d
		nd.left = cache_expression(t, visit_node(d.left, vg(t)))
		nd.right = visit_node(d.right, vg(t))
		return ef.update_node(node, nd)
	}
	return visit_each_child(node, vg(t), t.ctx)
}

@(private = "file")
visit_comma_expression :: proc(t: ^TG, node: ^Node) -> ^Node {
	pending := make([dynamic]^Node)
	walk :: proc(t: ^TG, n: ^Node, pending: ^[dynamic]^Node) {
		if binary_op_g(n) == .Comma_Token {
			d := n.data.(ast.Binary)
			walk(t, d.left, pending)
			walk(t, d.right, pending)
		} else {
			if contains_yield(n) && len(pending) > 0 {
				emit_worker(t, .Statement, Operation{a = ef.create_expression_statement(ef.inline_expressions(pending[:])), has_args = true})
				pending^ = make([dynamic]^Node)
			}
			append(pending, visit_node(n, vg(t)))
		}
	}
	d := node.data.(ast.Binary)
	walk(t, d.left, &pending)
	walk(t, d.right, &pending)
	return ef.inline_expressions(pending[:])
}

@(private = "file")
binary_op_g :: proc(n: ^Node) -> Kind {
	if n.kind != .Binary_Expression { return .Unknown }
	return n.data.(ast.Binary).operator_token.kind
}

@(private = "file")
visit_comma_list_expression_g :: proc(t: ^TG, node: ^Node) -> ^Node {
	pending := make([dynamic]^Node)
	for elem in list_nodes(node.data.(ast.List_Node).list) {
		if binary_op_g(elem) == .Comma_Token {
			append(&pending, visit_comma_expression(t, elem))
		} else {
			if contains_yield(elem) && len(pending) > 0 {
				emit_worker(t, .Statement, Operation{a = ef.create_expression_statement(ef.inline_expressions(pending[:])), has_args = true})
				pending = make([dynamic]^Node)
			}
			append(&pending, visit_node(elem, vg(t)))
		}
	}
	return ef.inline_expressions(pending[:])
}

@(private = "file")
visit_logical_binary_expression :: proc(t: ^TG, node: ^Node) -> ^Node {
	d := node.data.(ast.Binary)
	result_label := define_label(t)
	result_local := declare_local(t)
	emit_assignment(t, result_local, visit_node(d.left, vg(t)), d.left)
	if d.operator_token.kind == .Ampersand_Ampersand_Token {
		emit_break_when_false(t, result_label, result_local, d.left)
	} else {
		emit_break_when_true(t, result_label, result_local, d.left)
	}
	emit_assignment(t, result_local, visit_node(d.right, vg(t)), d.right)
	mark_label(t, result_label)
	return result_local
}

@(private = "file")
visit_conditional_expression_g :: proc(t: ^TG, node: ^Node) -> ^Node {
	d := node.data.(ast.Conditional_Expression)
	if contains_yield(d.when_true) || contains_yield(d.when_false) {
		when_false_label := define_label(t)
		result_label := define_label(t)
		result_local := declare_local(t)
		emit_break_when_false(t, when_false_label, visit_node(d.condition, vg(t)), d.condition)
		emit_assignment(t, result_local, visit_node(d.when_true, vg(t)), d.when_true)
		emit_break(t, result_label)
		mark_label(t, when_false_label)
		emit_assignment(t, result_local, visit_node(d.when_false, vg(t)), d.when_false)
		mark_label(t, result_label)
		return result_local
	}
	return visit_each_child(node, vg(t), t.ctx)
}

@(private = "file")
visit_yield_expression_g :: proc(t: ^TG, node: ^Node) -> ^Node {
	resume_label := define_label(t)
	d := node.data.(ast.Pair)
	expression := visit_node(d.second, vg(t))
	if d.first != nil {
		iterator := expression
		if .Iterator not_in ast.get_emit_flags(d.second) {
			iterator = ef.set_text_range(create_values_helper(t.ctx, expression), node)
		}
		emit_worker(t, .Yield_Star, Operation{a = iterator, has_args = true, location = node})
	} else {
		emit_worker(t, .Yield, Operation{a = expression, has_args = true, location = node})
	}
	mark_label(t, resume_label)
	return create_generator_resume(t, node)
}

@(private = "file")
count_initial_nodes_without_yield :: proc(nodes: []^Node) -> int {
	for n, i in nodes { if contains_yield(n) { return i } }
	return -1
}

@(private = "file")
create_array_concat_call :: proc(array: ^Node, values: ^Node) -> ^Node {
	return ef.create_call(ef.create_property_access_name(array, "concat"), nil, ef.list1(values))
}

@(private = "file")
with_leading :: proc(leading: ^Node, rest: []^Node) -> ^List {
	d := make([dynamic]^Node)
	if leading != nil { append(&d, leading) }
	append(&d, ..rest)
	return ef.list_of(d)
}

@(private = "file")
visit_elements :: proc(t: ^TG, elements: []^Node, leading_in: ^Node, location: ^Node, multi_line: bool) -> ^Node {
	leading := leading_in
	num_initial := count_initial_nodes_without_yield(elements)
	temp: ^Node
	if num_initial > 0 {
		temp = declare_local(t)
		initial := make([dynamic]^Node)
		for e in elements[:num_initial] {
			v := visit_node(e, vg(t))
			if v != nil { append(&initial, v) }
		}
		emit_assignment(t, temp, ef.create_array_literal(with_leading(leading, initial[:])))
		leading = nil
	}
	expressions := make([dynamic]^Node)
	start := max(num_initial, 0)
	for element in elements[start:] {
		if contains_yield(element) && len(expressions) > 0 {
			has_assigned_temp := temp != nil
			if temp == nil { temp = declare_local(t) }
			value := has_assigned_temp ? create_array_concat_call(temp, ef.create_array_literal(ef.list_of(expressions), multi_line)) : ef.create_array_literal(with_leading(leading, expressions[:]), multi_line)
			emit_assignment(t, temp, value)
			leading = nil
			expressions = make([dynamic]^Node)
		}
		append(&expressions, visit_node(element, vg(t)))
	}
	if temp != nil { return create_array_concat_call(temp, ef.create_array_literal(ef.list_of(expressions), multi_line)) }
	return ef.set_text_range(ef.create_array_literal(with_leading(leading, expressions[:]), multi_line), location)
}

@(private = "file")
create_function_expression_from :: proc(fn: ^Node) -> ^Node {
	d := fn.data.(ast.Function_Like)
	r := ef.create_function_expression(modifiers_of(fn), d.asterisk_token, nil, nil, d.parameters, nil, d.body)
	return ef.set_text_range(ast.set_original_node(r, fn), fn)
}

@(private = "file")
create_expression_for_object_literal_element_like :: proc(node, property, receiver: ^Node) -> ^Node {
	ld := node.data.(ast.List_Node)
	#partial switch property.kind {
	case .Get_Accessor, .Set_Accessor:
		props := list_nodes(ld.list)
		key, ok := prop_key_g(ast.get_name_of_declaration(property))
		first, get, set: ^Node
		for m in props {
			if m.kind != .Get_Accessor && m.kind != .Set_Accessor { continue }
			k, ok2 := prop_key_g(ast.get_name_of_declaration(m))
			if m == property || (ok && ok2 && k == key) {
				if first == nil { first = m }
				if m.kind == .Get_Accessor && get == nil { get = m }
				if m.kind == .Set_Accessor && set == nil { set = m }
			}
		}
		if property != first { return nil }
		ps := make([dynamic]^Node)
		append(&ps, ef.create_property_assignment(ef.create_identifier("enumerable"), ef.create_false()))
		append(&ps, ef.create_property_assignment(ef.create_identifier("configurable"), ef.create_true()))
		if get != nil { append(&ps, ef.create_property_assignment(ef.create_identifier("get"), create_function_expression_from(get))) }
		if set != nil { append(&ps, ef.create_property_assignment(ef.create_identifier("set"), create_function_expression_from(set))) }
		name := ast.get_name_of_declaration(property)
		pname: ^Node
		if name.kind == .Identifier {
			pname = ast.set_original_node(ef.set_text_range(ef.create_string_literal(ast.identifier_text(name)), name), name)
		} else if name.kind == .Computed_Property_Name {
			pname = name.data.(ast.Single).child
		} else {
			pname = ast.set_original_node(ef.set_text_range(ef.clone_node(name), name), name)
		}
		return ef.set_text_range(ef.create_object_define_property_call(receiver, pname, ef.create_object_literal(ef.list_of(ps), ld.multiline)), first)
	case .Property_Assignment:
		d := property.data.(ast.Variable_Like)
		return ast.set_original_node(ef.set_text_range(ef.create_assignment(create_member_access_for_property_name(receiver, d.name, d.name), d.initializer), property), property)
	case .Shorthand_Property_Assignment:
		d := property.data.(ast.Variable_Like)
		return ast.set_original_node(ef.set_text_range(ef.create_assignment(create_member_access_for_property_name(receiver, d.name, d.name), ef.clone_node(d.name)), property), property)
	case .Method_Declaration:
		d := property.data.(ast.Function_Like)
		return ast.set_original_node(ef.set_text_range(ef.create_assignment(create_member_access_for_property_name(receiver, d.name, d.name), create_function_expression_from(property)), property), property)
	}
	return nil
}

@(private = "file")
prop_key_g :: proc(name: ^Node) -> (string, bool) {
	if name == nil { return "", false }
	#partial switch name.kind {
	case .Identifier, .Private_Identifier: return ast.identifier_text(name), true
	case .String_Literal, .Numeric_Literal, .No_Substitution_Template_Literal: return name.data.(ast.Literal).text, true
	}
	return "", false
}

@(private = "file")
visit_object_literal_expression_g :: proc(t: ^TG, node: ^Node) -> ^Node {
	d := node.data.(ast.List_Node)
	properties := list_nodes(d.list)
	multi_line := d.multiline
	num_initial := count_initial_nodes_without_yield(properties)
	temp := declare_local(t)
	initial := num_initial < 0 ? ef.create_node_array(nil) : visit_nodes(d.list, vg(t), 0, num_initial)
	emit_assignment(t, temp, ef.create_object_literal(initial, multi_line))
	expressions := make([dynamic]^Node)
	start := max(num_initial, 0)
	for property in properties[start:] {
		if contains_yield(property) && len(expressions) > 0 {
			emit_statement(t, ef.create_expression_statement(ef.inline_expressions(expressions[:])))
			expressions = make([dynamic]^Node)
		}
		expression := create_expression_for_object_literal_element_like(node, property, temp)
		visited := expression != nil ? visit_node(expression, vg(t)) : nil
		if visited != nil {
			if multi_line { start_on_new_line(visited) }
			append(&expressions, visited)
		}
	}
	if multi_line {
		c := ef.set_text_range(ef.clone_node(temp), temp)
		c.parent = temp.parent
		append(&expressions, start_on_new_line(c))
	} else {
		append(&expressions, temp)
	}
	return ef.inline_expressions(expressions[:])
}

// ---------------------------------------------------------------------------
// Statements

@(private = "file")
transform_and_emit_statements :: proc(t: ^TG, statements: []^Node, start := 0) {
	for i in start ..< len(statements) { transform_and_emit_statement(t, statements[i]) }
}

@(private = "file")
transform_and_emit_embedded_statement :: proc(t: ^TG, node: ^Node) {
	if node.kind == .Block {
		transform_and_emit_statements(t, list_nodes(node.data.(ast.List_Node).list))
	} else {
		transform_and_emit_statement(t, node)
	}
}

@(private = "file")
transform_and_emit_statement :: proc(t: ^TG, node: ^Node) {
	saved := t.in_statement_containing_yield
	if !t.in_statement_containing_yield { t.in_statement_containing_yield = contains_yield(node) }
	transform_and_emit_statement_worker(t, node)
	t.in_statement_containing_yield = saved
}

@(private = "file")
transform_and_emit_statement_worker :: proc(t: ^TG, node: ^Node) {
	#partial switch node.kind {
	case .Block:
		if contains_yield(node) {
			transform_and_emit_statements(t, list_nodes(node.data.(ast.List_Node).list))
		} else {
			emit_statement(t, visit_node(node, vg(t)))
		}
	case .Expression_Statement: emit_statement(t, visit_node(node, vg(t)))
	case .If_Statement: transform_and_emit_if_statement(t, node)
	case .Do_Statement: transform_and_emit_do_statement(t, node)
	case .While_Statement: transform_and_emit_while_statement(t, node)
	case .For_Statement: transform_and_emit_for_statement(t, node)
	case .For_In_Statement: transform_and_emit_for_in_statement(t, node)
	case .Continue_Statement:
		l := node.data.(ast.Single).child
		label := find_continue_target(t, l != nil ? ast.identifier_text(l) : "")
		if label > 0 { emit_break(t, label, node) } else { emit_statement(t, node) }
	case .Break_Statement:
		l := node.data.(ast.Single).child
		label := find_break_target(t, l != nil ? ast.identifier_text(l) : "")
		if label > 0 { emit_break(t, label, node) } else { emit_statement(t, node) }
	case .Return_Statement:
		emit_worker(t, .Return, Operation{a = visit_node(node.data.(ast.Single).child, vg(t)), has_args = true, location = node})
	case .With_Statement:
		d := node.data.(ast.Pair)
		if contains_yield(node) {
			begin_with_block(t, cache_expression(t, visit_node(d.first, vg(t))))
			transform_and_emit_embedded_statement(t, d.second)
			end_with_block(t)
		} else {
			emit_statement(t, visit_node(node, vg(t)))
		}
	case .Switch_Statement: transform_and_emit_switch_statement(t, node)
	case .Labeled_Statement:
		d := node.data.(ast.Pair)
		if contains_yield(node) {
			begin_labeled_block(t, ast.identifier_text(d.first))
			transform_and_emit_embedded_statement(t, d.second)
			end_labeled_block(t)
		} else {
			emit_statement(t, visit_node(node, vg(t)))
		}
	case .Throw_Statement:
		e := node.data.(ast.Single).child
		if e == nil { e = ef.create_void_zero() }
		emit_worker(t, .Throw, Operation{a = visit_node(e, vg(t)), has_args = true, location = node})
	case .Try_Statement: transform_and_emit_try_statement(t, node)
	case:
		emit_statement(t, visit_node(node, vg(t)))
	}
}

@(private = "file")
transform_and_emit_variable_declaration_list :: proc(t: ^TG, node: ^Node) {
	for variable in list_nodes(node.data.(ast.List_Node).list) {
		vn := variable.data.(ast.Variable_Like).name
		name := ef.clone_node(vn)
		ast.set_comment_range(name, ast.Text_Range{vn.pos, vn.end})
		hoist_variable_declaration(t.ctx, name)
	}
	variables := initialized_variables(node)
	num := len(variables)
	written := 0
	pending := make([dynamic]^Node)
	for written < num {
		for i in written ..< num {
			variable := variables[i]
			if contains_yield(variable.data.(ast.Variable_Like).initializer) && len(pending) > 0 { break }
			append(&pending, transform_initialized_variable(t, variable))
		}
		if len(pending) > 0 {
			emit_statement(t, ef.create_expression_statement(ef.inline_expressions(pending[:])))
			written += len(pending)
			pending = make([dynamic]^Node)
		}
	}
}

@(private = "file")
transform_and_emit_if_statement :: proc(t: ^TG, node: ^Node) {
	d := node.data.(ast.Triple)
	if contains_yield(node) && (contains_yield(d.second) || contains_yield(d.third)) {
		end_label := define_label(t)
		else_label := d.third != nil ? define_label(t) : 0
		emit_break_when_false(t, d.third != nil ? else_label : end_label, visit_node(d.first, vg(t)), d.first)
		transform_and_emit_embedded_statement(t, d.second)
		if d.third != nil {
			emit_break(t, end_label)
			mark_label(t, else_label)
			transform_and_emit_embedded_statement(t, d.third)
		}
		mark_label(t, end_label)
	} else {
		emit_statement(t, visit_node(node, vg(t)))
	}
}

@(private = "file")
transform_and_emit_do_statement :: proc(t: ^TG, node: ^Node) {
	d := node.data.(ast.Pair)
	if contains_yield(node) {
		condition_label := define_label(t)
		loop_label := define_label(t)
		begin_loop_block(t, condition_label)
		mark_label(t, loop_label)
		transform_and_emit_embedded_statement(t, d.first)
		mark_label(t, condition_label)
		emit_break_when_true(t, loop_label, visit_node(d.second, vg(t)))
		end_loop_block(t)
	} else {
		emit_statement(t, visit_node(node, vg(t)))
	}
}

@(private = "file")
transform_and_emit_while_statement :: proc(t: ^TG, node: ^Node) {
	d := node.data.(ast.Pair)
	if contains_yield(node) {
		loop_label := define_label(t)
		end_label := begin_loop_block(t, loop_label)
		mark_label(t, loop_label)
		emit_break_when_false(t, end_label, visit_node(d.first, vg(t)))
		transform_and_emit_embedded_statement(t, d.second)
		emit_break(t, loop_label)
		end_loop_block(t)
	} else {
		emit_statement(t, visit_node(node, vg(t)))
	}
}

@(private = "file")
transform_and_emit_for_statement :: proc(t: ^TG, node: ^Node) {
	d := node.data.(ast.For_Like)
	if contains_yield(node) {
		condition_label := define_label(t)
		increment_label := define_label(t)
		end_label := begin_loop_block(t, increment_label)
		if d.initializer != nil {
			if d.initializer.kind == .Variable_Declaration_List {
				transform_and_emit_variable_declaration_list(t, d.initializer)
			} else {
				emit_statement(t, ef.set_text_range(ef.create_expression_statement(visit_node(d.initializer, vg(t))), d.initializer))
			}
		}
		mark_label(t, condition_label)
		if d.condition != nil { emit_break_when_false(t, end_label, visit_node(d.condition, vg(t))) }
		transform_and_emit_embedded_statement(t, d.statement)
		mark_label(t, increment_label)
		if d.incrementor != nil {
			emit_statement(t, ef.set_text_range(ef.create_expression_statement(visit_node(d.incrementor, vg(t))), d.incrementor))
		}
		emit_break(t, condition_label)
		end_loop_block(t)
	} else {
		emit_statement(t, visit_node(node, vg(t)))
	}
}

@(private = "file")
visit_for_statement_g :: proc(t: ^TG, node_in: ^Node) -> ^Node {
	node := node_in
	if t.in_statement_containing_yield { begin_script_loop_block(t) }
	d := node.data.(ast.For_Like)
	if d.initializer != nil && d.initializer.kind == .Variable_Declaration_List {
		for v in list_nodes(d.initializer.data.(ast.List_Node).list) { hoist_variable_declaration(t.ctx, v.data.(ast.Variable_Like).name) }
		variables := initialized_variables(d.initializer)
		nd := d
		nd.initializer = len(variables) > 0 ? ef.inline_expressions(transform_initialized_variables(t, variables[:])[:]) : nil
		nd.condition = visit_node(d.condition, vg(t))
		nd.incrementor = visit_node(d.incrementor, vg(t))
		nd.statement = visit_iteration_body(d.statement, vg(t), t.ctx)
		node = ef.update_node(node, nd)
	} else {
		node = visit_each_child(node, vg(t), t.ctx)
	}
	if t.in_statement_containing_yield { end_loop_block(t) }
	return node
}

@(private = "file")
transform_and_emit_for_in_statement :: proc(t: ^TG, node: ^Node) {
	d := node.data.(ast.For_Like)
	if contains_yield(node) {
		obj := declare_local(t)
		keys_array := declare_local(t)
		key := declare_local(t)
		keys_index := ef.create_loop_variable()
		initializer := d.initializer
		hoist_variable_declaration(t.ctx, keys_index)
		emit_assignment(t, obj, visit_node(d.condition, vg(t)))
		emit_assignment(t, keys_array, ef.create_array_literal(ef.create_node_array(nil)))
		emit_statement(t, ef.create_node(.For_In_Statement, ast.For_Like{initializer = key, condition = obj,
			statement = ef.create_expression_statement(ef.create_call(ef.create_property_access_name(keys_array, "push"), nil, ef.list1(key)))}))
		emit_assignment(t, keys_index, ef.create_numeric_literal("0"))
		condition_label := define_label(t)
		increment_label := define_label(t)
		end_loop_label := begin_loop_block(t, increment_label)
		mark_label(t, condition_label)
		emit_break_when_false(t, end_loop_label, ef.create_less_than(keys_index, ef.create_property_access_name(keys_array, "length")))
		emit_assignment(t, key, ef.create_element_access(keys_array, keys_index))
		emit_break_when_false(t, increment_label, ef.create_binary(key, .In_Keyword, obj))
		variable: ^Node
		if initializer.kind == .Variable_Declaration_List {
			decls := list_nodes(initializer.data.(ast.List_Node).list)
			for v in decls { hoist_variable_declaration(t.ctx, v.data.(ast.Variable_Like).name) }
			variable = ef.clone_node(decls[0].data.(ast.Variable_Like).name)
		} else {
			variable = visit_node(initializer, vg(t))
		}
		emit_assignment(t, variable, key)
		transform_and_emit_embedded_statement(t, d.statement)
		mark_label(t, increment_label)
		emit_statement(t, ef.create_expression_statement(ef.create_postfix_unary(keys_index, .Plus_Plus_Token)))
		emit_break(t, condition_label)
		end_loop_block(t)
	} else {
		emit_statement(t, visit_node(node, vg(t)))
	}
}

@(private = "file")
visit_for_in_statement_g :: proc(t: ^TG, node_in: ^Node) -> ^Node {
	node := node_in
	if t.in_statement_containing_yield { begin_script_loop_block(t) }
	d := node.data.(ast.For_Like)
	if d.initializer.kind == .Variable_Declaration_List {
		decls := list_nodes(d.initializer.data.(ast.List_Node).list)
		for v in decls { hoist_variable_declaration(t.ctx, v.data.(ast.Variable_Like).name) }
		nd := d
		nd.initializer = decls[0].data.(ast.Variable_Like).name
		nd.condition = visit_node(d.condition, vg(t))
		nd.statement = visit_node(d.statement, vg(t), .Block)
		node = ef.update_node(node, nd)
	} else {
		node = visit_each_child(node, vg(t), t.ctx)
	}
	if t.in_statement_containing_yield { end_loop_block(t) }
	return node
}

@(private = "file")
transform_and_emit_switch_statement :: proc(t: ^TG, node: ^Node) {
	d := node.data.(ast.Pair)
	case_block := d.second
	if contains_yield(case_block) {
		clauses := list_nodes(case_block.data.(ast.List_Node).list)
		num_clauses := len(clauses)
		end_label := begin_switch_block(t)
		expression := cache_expression(t, visit_node(d.first, vg(t)))
		clause_labels := make([dynamic]int)
		default_clause_index := -1
		for clause, i in clauses {
			append(&clause_labels, define_label(t))
			if clause.kind == .Default_Clause && default_clause_index == -1 { default_clause_index = i }
		}
		clauses_written := 0
		pending := make([dynamic]^Node)
		for clauses_written < num_clauses {
			default_clauses_skipped := 0
			for i in clauses_written ..< num_clauses {
				clause := clauses[i]
				if clause.kind == .Case_Clause {
					ce := clause.data.(ast.Case_Clause).expression
					if contains_yield(ce) && len(pending) > 0 { break }
					append(&pending, ef.create_node(.Case_Clause, ast.Case_Clause{expression = visit_node(ce, vg(t)), statements = ef.list1(create_inline_break(t, clause_labels[i], ce))}))
				} else {
					default_clauses_skipped += 1
				}
			}
			if len(pending) > 0 {
				emit_statement(t, ef.create_node(.Switch_Statement, ast.Pair{first = expression, second = ef.create_node(.Case_Block, ast.List_Node{list = ef.list_of(pending)})}))
				clauses_written += len(pending)
				pending = make([dynamic]^Node)
			}
			if default_clauses_skipped > 0 {
				clauses_written += default_clauses_skipped
			}
		}
		if default_clause_index >= 0 {
			emit_break(t, clause_labels[default_clause_index])
		} else {
			emit_break(t, end_label)
		}
		for clause, i in clauses {
			mark_label(t, clause_labels[i])
			transform_and_emit_statements(t, list_nodes(clause.data.(ast.Case_Clause).statements))
		}
		end_switch_block(t)
	} else {
		emit_statement(t, visit_node(node, vg(t)))
	}
}

@(private = "file")
transform_and_emit_try_statement :: proc(t: ^TG, node: ^Node) {
	d := node.data.(ast.Triple)
	if contains_yield(node) {
		begin_exception_block(t)
		transform_and_emit_embedded_statement(t, d.first)
		if d.second != nil {
			cd := d.second.data.(ast.Pair)
			begin_catch_block(t, cd.first)
			transform_and_emit_embedded_statement(t, cd.second)
		}
		if d.third != nil {
			begin_finally_block(t)
			transform_and_emit_embedded_statement(t, d.third)
		}
		end_exception_block(t)
	} else {
		emit_statement(t, visit_each_child(node, vg(t), t.ctx))
	}
}

// ---------------------------------------------------------------------------
// Substitution

@(private = "file")
generators_on_substitute_node :: proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node_in: ^Node) -> ^Node {
	t := cast(^TG)user
	node := ctx_substitute_prev(ctx, prev, hint, node_in)
	if hint == .Expression && node.kind == .Identifier {
		if !ast.is_generated_identifier(node) && t.has_renamed && t.renamed_catch_variables[ast.identifier_text(node)] {
			original := ast.get_original_node(node)
			if original.kind == .Identifier && original.parent != nil {
				declaration := checker.resolver_get_referenced_value_declaration(t.resolver, original)
				if declaration != nil {
					if name, ok := t.renamed_catch_variable_declarations[ast.get_original_node(declaration)]; ok {
						clone := ef.set_text_range(ef.clone_node(name), name)
						clone.parent = name.parent
						ast.set_source_map_range(clone, ast.Source_Map_Range{pos = node.pos, end = node.end})
						ast.set_comment_range(clone, ast.Text_Range{node.pos, node.end})
						return clone
					}
				}
			}
		}
	}
	return node
}

// ---------------------------------------------------------------------------
// Code generation state

@(private = "file")
cache_expression :: proc(t: ^TG, node: ^Node) -> ^Node {
	if ast.is_generated_identifier(node) || .Helper_Name in ast.get_emit_flags(node) { return node }
	temp := create_temp_variable(t.ctx)
	emit_assignment(t, temp, node, node)
	return temp
}

@(private = "file")
declare_local :: proc(t: ^TG, name := "") -> ^Node {
	temp := name != "" ? ef.create_unique_name(name) : ef.create_temp_variable()
	hoist_variable_declaration(t.ctx, temp)
	return temp
}

@(private = "file")
define_label :: proc(t: ^TG) -> int {
	t.g.has_label_offsets = true
	label := t.g.next_label_id
	t.g.next_label_id += 1
	for len(t.g.label_offsets) <= label { append(&t.g.label_offsets, -2) }
	t.g.label_offsets[label] = -1
	return label
}

@(private = "file")
mark_label :: proc(t: ^TG, label: int) {
	for len(t.g.label_offsets) <= label { append(&t.g.label_offsets, -2) }
	t.g.label_offsets[label] = len(t.g.operations)
}

@(private = "file")
begin_block :: proc(t: ^TG, block: ^Code_Block) -> int {
	t.g.has_blocks = true
	index := len(t.g.block_actions)
	append(&t.g.block_actions, true)
	append(&t.g.block_offsets, len(t.g.operations))
	append(&t.g.blocks, block)
	append(&t.g.block_stack, block)
	return index
}

@(private = "file")
end_block :: proc(t: ^TG) -> ^Code_Block {
	block := peek_block(t)
	append(&t.g.block_actions, false)
	append(&t.g.block_offsets, len(t.g.operations))
	append(&t.g.blocks, block)
	pop(&t.g.block_stack)
	return block
}

@(private = "file")
peek_block :: proc(t: ^TG) -> ^Code_Block {
	return len(t.g.block_stack) > 0 ? t.g.block_stack[len(t.g.block_stack) - 1] : nil
}

@(private = "file")
new_block :: proc(b: Code_Block) -> ^Code_Block {
	p := new(Code_Block)
	p^ = b
	return p
}

@(private = "file")
begin_with_block :: proc(t: ^TG, expression: ^Node) {
	start_label := define_label(t)
	end_label := define_label(t)
	mark_label(t, start_label)
	begin_block(t, new_block({kind = .With, expression = expression, start_label = start_label, end_label = end_label}))
}

@(private = "file")
end_with_block :: proc(t: ^TG) {
	block := end_block(t)
	mark_label(t, block.end_label)
}

@(private = "file")
begin_exception_block :: proc(t: ^TG) -> int {
	start_label := define_label(t)
	end_label := define_label(t)
	mark_label(t, start_label)
	begin_block(t, new_block({kind = .Exception, state = .Try, start_label = start_label, end_label = end_label}))
	emit_worker(t, .Nop, {})
	return end_label
}

@(private = "file")
begin_catch_block :: proc(t: ^TG, variable: ^Node) {
	name: ^Node
	vn := variable.data.(ast.Variable_Like).name
	if ast.is_generated_identifier(vn) {
		name = vn
		hoist_variable_declaration(t.ctx, vn)
	} else {
		text := ast.identifier_text(vn)
		name = declare_local(t, text)
		if !t.has_renamed {
			t.has_renamed = true
			t.renamed_catch_variables = make(map[string]bool)
			t.renamed_catch_variable_declarations = make(map[^Node]^Node)
			enable_substitution(t.ctx, .Identifier)
		}
		t.renamed_catch_variables[text] = true
		t.renamed_catch_variable_declarations[ast.get_original_node(variable)] = name
	}
	exception := peek_block(t)
	end_label := exception.end_label
	emit_break(t, end_label)
	catch_label := define_label(t)
	mark_label(t, catch_label)
	exception.state = .Catch
	exception.catch_variable = name
	exception.catch_label = catch_label
	emit_assignment(t, name, ef.create_call(ef.create_property_access_name(t.g.state, "sent"), nil, ef.create_node_array(nil)))
	emit_worker(t, .Nop, {})
}

@(private = "file")
begin_finally_block :: proc(t: ^TG) {
	exception := peek_block(t)
	emit_break(t, exception.end_label)
	finally_label := define_label(t)
	mark_label(t, finally_label)
	exception.state = .Finally
	exception.finally_label = finally_label
}

@(private = "file")
end_exception_block :: proc(t: ^TG) {
	exception := end_block(t)
	if exception.state < .Finally {
		emit_break(t, exception.end_label)
	} else {
		emit_worker(t, .Endfinally, {})
	}
	mark_label(t, exception.end_label)
	emit_worker(t, .Nop, {})
	exception.state = .Done
}

@(private = "file")
begin_script_loop_block :: proc(t: ^TG) {
	begin_block(t, new_block({kind = .Loop, is_script = true, break_label = -1, continue_label = -1}))
}

@(private = "file")
begin_loop_block :: proc(t: ^TG, continue_label: int) -> int {
	break_label := define_label(t)
	begin_block(t, new_block({kind = .Loop, is_script = false, break_label = break_label, continue_label = continue_label}))
	return break_label
}

@(private = "file")
end_loop_block :: proc(t: ^TG) {
	block := end_block(t)
	if !block.is_script { mark_label(t, block.break_label) }
}

@(private = "file")
begin_script_switch_block :: proc(t: ^TG) {
	begin_block(t, new_block({kind = .Switch, is_script = true, break_label = -1}))
}

@(private = "file")
begin_switch_block :: proc(t: ^TG) -> int {
	break_label := define_label(t)
	begin_block(t, new_block({kind = .Switch, is_script = false, break_label = break_label}))
	return break_label
}

@(private = "file")
end_switch_block :: proc(t: ^TG) {
	block := end_block(t)
	if !block.is_script { mark_label(t, block.break_label) }
}

@(private = "file")
begin_script_labeled_block :: proc(t: ^TG, label_text: string) {
	begin_block(t, new_block({kind = .Labeled, is_script = true, label_text = label_text, break_label = -1}))
}

@(private = "file")
begin_labeled_block :: proc(t: ^TG, label_text: string) {
	break_label := define_label(t)
	begin_block(t, new_block({kind = .Labeled, is_script = false, label_text = label_text, break_label = break_label}))
}

@(private = "file")
end_labeled_block :: proc(t: ^TG) {
	block := end_block(t)
	if !block.is_script { mark_label(t, block.break_label) }
}

@(private = "file")
has_immediate_containing_labeled_block :: proc(t: ^TG, label_text: string, start: int) -> bool {
	for j := start; j >= 0; j -= 1 {
		b := t.g.block_stack[j]
		if b.kind == .Labeled {
			if b.label_text == label_text { return true }
		} else {
			break
		}
	}
	return false
}

@(private = "file")
find_break_target :: proc(t: ^TG, label_text: string) -> int {
	stack := t.g.block_stack[:]
	if label_text != "" {
		for i := len(stack) - 1; i >= 0; i -= 1 {
			b := stack[i]
			if b.kind == .Labeled && b.label_text == label_text { return b.break_label }
			if (b.kind == .Switch || b.kind == .Loop) && has_immediate_containing_labeled_block(t, label_text, i - 1) { return b.break_label }
		}
	} else {
		for i := len(stack) - 1; i >= 0; i -= 1 {
			b := stack[i]
			if b.kind == .Switch || b.kind == .Loop { return b.break_label }
		}
	}
	return 0
}

@(private = "file")
find_continue_target :: proc(t: ^TG, label_text: string) -> int {
	stack := t.g.block_stack[:]
	if label_text != "" {
		for i := len(stack) - 1; i >= 0; i -= 1 {
			b := stack[i]
			if b.kind == .Loop && has_immediate_containing_labeled_block(t, label_text, i - 1) { return b.continue_label }
		}
	} else {
		for i := len(stack) - 1; i >= 0; i -= 1 {
			b := stack[i]
			if b.kind == .Loop { return b.continue_label }
		}
	}
	return 0
}

@(private = "file")
create_label :: proc(t: ^TG, label: int) -> ^Node {
	if label > 0 {
		expression := ef.create_numeric_literal("9007199254740991")
		list := t.g.label_expressions[label]
		append(&list, expression)
		t.g.label_expressions[label] = list
		return expression
	}
	return ef.create_omitted_expression()
}

@(private = "file")
create_instruction :: proc(instruction: int) -> ^Node {
	literal := ef.create_numeric_literal_f64(f64(instruction))
	name := ""
	switch instruction {
	case INSTR_RETURN: name = "return"
	case INSTR_BREAK: name = "break"
	case INSTR_YIELD: name = "yield"
	case INSTR_YIELD_STAR: name = "yield*"
	case INSTR_ENDFINALLY: name = "endfinally"
	}
	ast.add_synthetic_trailing_comment(literal, .Multi_Line_Comment_Trivia, name)
	return literal
}

@(private = "file")
create_inline_break :: proc(t: ^TG, label: int, location: ^Node) -> ^Node {
	return ef.set_text_range(ef.create_return(ef.create_array_literal(ef.lists(create_instruction(INSTR_BREAK), create_label(t, label)))), location)
}

@(private = "file")
create_inline_return :: proc(t: ^TG, expression: ^Node, location: ^Node) -> ^Node {
	arr := expression != nil ? ef.lists(create_instruction(INSTR_RETURN), expression) : ef.list1(create_instruction(INSTR_RETURN))
	return ef.set_text_range(ef.create_return(ef.create_array_literal(arr)), location)
}

@(private = "file")
create_generator_resume :: proc(t: ^TG, location: ^Node) -> ^Node {
	return ef.set_text_range(ef.create_call(ef.create_property_access_name(t.g.state, "sent"), nil, ef.create_node_array(nil)), location)
}

@(private = "file")
emit_statement :: proc(t: ^TG, node: ^Node) {
	if node != nil {
		emit_worker(t, .Statement, Operation{a = node, has_args = true})
	} else {
		emit_worker(t, .Nop, {})
	}
}

@(private = "file")
emit_assignment :: proc(t: ^TG, left, right: ^Node, location: ^Node = nil) {
	emit_worker(t, .Assign, Operation{a = left, b = right, has_args = true, location = location})
}

@(private = "file")
emit_break :: proc(t: ^TG, label: int, location: ^Node = nil) {
	emit_worker(t, .Break, Operation{label = label, has_args = true, location = location})
}

@(private = "file")
emit_break_when_true :: proc(t: ^TG, label: int, condition: ^Node, location: ^Node = nil) {
	emit_worker(t, .Break_When_True, Operation{label = label, a = condition, has_args = true, location = location})
}

@(private = "file")
emit_break_when_false :: proc(t: ^TG, label: int, condition: ^Node, location: ^Node = nil) {
	emit_worker(t, .Break_When_False, Operation{label = label, a = condition, has_args = true, location = location})
}

@(private = "file")
emit_worker :: proc(t: ^TG, code: Op_Code, op: Operation) {
	t.g.has_operations = true
	if !t.g.has_label_offsets { mark_label(t, define_label(t)) }
	o := op
	o.code = code
	append(&t.g.operations, o)
}

// ---------------------------------------------------------------------------
// Build

@(private = "file")
build :: proc(t: ^TG) -> ^Node {
	t.block_index = 0
	t.label_number = 0
	t.label_numbers = make(map[int][dynamic]int)
	t.last_operation_was_abrupt = false
	t.last_operation_was_completion = false
	t.clauses = nil
	t.has_clauses = false
	t.statements = nil
	t.has_statements = false
	t.exception_block_stack = nil
	t.current_exception_block = nil
	t.with_block_stack = nil
	t.has_with_block_stack = false
	build_result := build_statements(t)
	fn := ef.create_function_expression(nil, nil, nil, nil, ef.list1(ef.create_parameter(nil, nil, t.g.state)), nil, ef.create_block(ef.list_of(build_result), len(build_result) > 0))
	ast.set_emit_flags(fn, {.Reuse_Temp_Variable_Scope})
	request_emit_helper(t.ctx, &GENERATOR_HELPER)
	return ef.create_call(get_unscoped_helper_name("__generator"), nil, ef.lists(ef.create_this(), fn))
}

@(private = "file")
build_statements :: proc(t: ^TG) -> [dynamic]^Node {
	if t.g.has_operations {
		for i in 0 ..< len(t.g.operations) { write_operation(t, i) }
		flush_final_label(t, len(t.g.operations))
	} else {
		flush_final_label(t, 0)
	}
	if t.has_clauses {
		label_expression := ef.create_property_access_name(t.g.state, "label")
		switch_statement := ef.create_node(.Switch_Statement, ast.Pair{first = label_expression, second = ef.create_node(.Case_Block, ast.List_Node{list = ef.list_of(t.clauses)})})
		r := make([dynamic]^Node)
		append(&r, start_on_new_line(switch_statement))
		return r
	}
	if t.has_statements { return t.statements }
	return make([dynamic]^Node)
}

@(private = "file")
flush_label :: proc(t: ^TG) {
	if !t.has_statements { return }
	append_label(t, !t.last_operation_was_abrupt)
	t.last_operation_was_abrupt = false
	t.last_operation_was_completion = false
	t.label_number += 1
}

@(private = "file")
flush_final_label :: proc(t: ^TG, operation_index: int) {
	if is_final_label_reachable(t, operation_index) {
		try_enter_label(t, operation_index)
		t.with_block_stack = nil
		t.has_with_block_stack = false
		write_return(t, nil, nil)
	}
	if t.has_statements && t.has_clauses { append_label(t, false) }
	update_label_expressions(t)
}

@(private = "file")
is_final_label_reachable :: proc(t: ^TG, operation_index: int) -> bool {
	if !t.last_operation_was_completion { return true }
	if !t.g.has_label_offsets || len(t.g.label_expressions) == 0 { return false }
	for label in 0 ..< len(t.g.label_offsets) {
		if t.g.label_offsets[label] == operation_index && label in t.g.label_expressions { return true }
	}
	return false
}

@(private = "file")
append_label :: proc(t: ^TG, mark_label_end: bool) {
	if !t.has_clauses {
		t.has_clauses = true
		t.clauses = make([dynamic]^Node)
	}
	if t.has_statements {
		if t.has_with_block_stack {
			for i := len(t.with_block_stack) - 1; i >= 0; i -= 1 {
				with_block := t.with_block_stack[i]
				ns := make([dynamic]^Node)
				append(&ns, ef.create_node(.With_Statement, ast.Pair{first = with_block.expression, second = ef.create_block(ef.list_of(t.statements))}))
				t.statements = ns
			}
		}
		if b := t.current_exception_block; b != nil {
			arr := ef.create_array_literal(ef.lists(create_label(t, b.start_label), create_label(t, b.catch_label), create_label(t, b.finally_label), create_label(t, b.end_label)))
			push := ef.create_expression_statement(ef.create_call(ef.create_property_access_name(ef.create_property_access_name(t.g.state, "trys"), "push"), nil, ef.list1(arr)))
			inject_at(&t.statements, 0, push)
			t.current_exception_block = nil
		}
		if mark_label_end {
			append(&t.statements, ef.create_expression_statement(ef.create_assignment(ef.create_property_access_name(t.g.state, "label"), ef.create_numeric_literal_f64(f64(t.label_number + 1)))))
		}
	}
	stmts := t.has_statements ? t.statements : make([dynamic]^Node)
	append(&t.clauses, ef.create_node(.Case_Clause, ast.Case_Clause{expression = ef.create_numeric_literal_f64(f64(t.label_number)), statements = ef.list_of(stmts)}))
	t.statements = nil
	t.has_statements = false
}

@(private = "file")
try_enter_label :: proc(t: ^TG, operation_index: int) {
	if !t.g.has_label_offsets { return }
	for label in 0 ..< len(t.g.label_offsets) {
		if t.g.label_offsets[label] == operation_index {
			flush_label(t)
			list := t.label_numbers[t.label_number]
			append(&list, label)
			t.label_numbers[t.label_number] = list
		}
	}
}

@(private = "file")
update_label_expressions :: proc(t: ^TG) {
	if len(t.g.label_expressions) == 0 || len(t.label_numbers) == 0 { return }
	buf: [32]byte
	for label_number, labels in t.label_numbers {
		for label in labels {
			if expressions, ok := t.g.label_expressions[label]; ok {
				text := strings_clone(strconv.write_int(buf[:], i64(label_number), 10))
				for expression in expressions {
					d := expression.data.(ast.Literal)
					d.text = text
					expression.data = d
				}
			}
		}
	}
}

@(private = "file")
strings_clone :: proc(s: string) -> string {
	b := make([]byte, len(s))
	copy(b, s)
	return string(b)
}

@(private = "file")
try_enter_or_leave_block :: proc(t: ^TG, operation_index: int) {
	if !t.g.has_blocks { return }
	for ; t.block_index < len(t.g.block_actions) && t.g.block_offsets[t.block_index] <= operation_index; t.block_index += 1 {
		block := t.g.blocks[t.block_index]
		open := t.g.block_actions[t.block_index]
		#partial switch block.kind {
		case .Exception:
			if open {
				if !t.has_statements {
					t.has_statements = true
					t.statements = make([dynamic]^Node)
				}
				append(&t.exception_block_stack, t.current_exception_block)
				t.current_exception_block = block
			} else {
				t.current_exception_block = pop(&t.exception_block_stack)
			}
		case .With:
			if open {
				t.has_with_block_stack = true
				append(&t.with_block_stack, block)
			} else {
				pop(&t.with_block_stack)
			}
		}
	}
}

@(private = "file")
write_operation :: proc(t: ^TG, operation_index: int) {
	try_enter_label(t, operation_index)
	try_enter_or_leave_block(t, operation_index)
	if t.last_operation_was_abrupt { return }
	t.last_operation_was_abrupt = false
	t.last_operation_was_completion = false
	op := t.g.operations[operation_index]
	#partial switch op.code {
	case .Nop: return
	case .Endfinally:
		t.last_operation_was_abrupt = true
		write_statement(t, ef.create_return(ef.create_array_literal(ef.list1(create_instruction(INSTR_ENDFINALLY)))))
		return
	case .Statement:
		write_statement(t, op.a)
		return
	}
	location := op.location
	#partial switch op.code {
	case .Assign:
		write_statement(t, ef.set_text_range(ef.create_expression_statement(ef.create_assignment(op.a, op.b)), location))
	case .Break:
		t.last_operation_was_abrupt = true
		write_statement(t, ast.set_emit_flags(ef.set_text_range(ef.create_return(ef.create_array_literal(ef.lists(create_instruction(INSTR_BREAK), create_label(t, op.label)))), location), ast.EF_NO_TOKEN_SOURCE_MAPS))
	case .Break_When_True:
		ret := ast.set_emit_flags(ef.set_text_range(ef.create_return(ef.create_array_literal(ef.lists(create_instruction(INSTR_BREAK), create_label(t, op.label)))), location), ast.EF_NO_TOKEN_SOURCE_MAPS)
		write_statement(t, ast.set_emit_flags(ef.create_if(op.a, ret), {.Single_Line}))
	case .Break_When_False:
		ret := ast.set_emit_flags(ef.set_text_range(ef.create_return(ef.create_array_literal(ef.lists(create_instruction(INSTR_BREAK), create_label(t, op.label)))), location), ast.EF_NO_TOKEN_SOURCE_MAPS)
		write_statement(t, ast.set_emit_flags(ef.create_if(ef.create_logical_not(op.a), ret), {.Single_Line}))
	case .Yield:
		t.last_operation_was_abrupt = true
		arr := op.a != nil ? ef.lists(create_instruction(INSTR_YIELD), op.a) : ef.list1(create_instruction(INSTR_YIELD))
		write_statement(t, ast.set_emit_flags(ef.set_text_range(ef.create_return(ef.create_array_literal(arr)), location), ast.EF_NO_TOKEN_SOURCE_MAPS))
	case .Yield_Star:
		t.last_operation_was_abrupt = true
		write_statement(t, ast.set_emit_flags(ef.set_text_range(ef.create_return(ef.create_array_literal(ef.lists(create_instruction(INSTR_YIELD_STAR), op.a))), location), ast.EF_NO_TOKEN_SOURCE_MAPS))
	case .Return:
		write_return(t, op.a, location)
	case .Throw:
		t.last_operation_was_abrupt = true
		t.last_operation_was_completion = true
		write_statement(t, ef.set_text_range(ef.create_throw(op.a), location))
	}
}

@(private = "file")
write_statement :: proc(t: ^TG, statement: ^Node) {
	if statement == nil { return }
	if !t.has_statements {
		t.has_statements = true
		t.statements = make([dynamic]^Node)
	}
	append(&t.statements, statement)
}

@(private = "file")
write_return :: proc(t: ^TG, expression: ^Node, location: ^Node) {
	t.last_operation_was_abrupt = true
	t.last_operation_was_completion = true
	arr := expression != nil ? ef.lists(create_instruction(INSTR_RETURN), expression) : ef.list1(create_instruction(INSTR_RETURN))
	write_statement(t, ast.set_emit_flags(ef.set_text_range(ef.create_return(ef.create_array_literal(arr)), location), ast.EF_NO_TOKEN_SOURCE_MAPS))
}
