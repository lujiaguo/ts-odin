package emitter

// Node factory for synthesized nodes (TS factory/nodeFactory.ts). Creating a
// node applies the same parenthesizer rules as TS; update_* functions return
// the original node when nothing changed.

import "base:runtime"
import "core:fmt"
import "core:strings"

import "../ast"
import "../binder"

List :: ast.Node_List

// SYNTAX_FLAGS: node flags that are part of a node's syntax and survive an
// update (block scoping, namespace shape, optional chains).
SYNTAX_FLAGS :: ast.Node_Flags{.Let, .Const, .Using, .Nested_Namespace, .Namespace, .Optional_Chain, .Global_Augmentation}

next_auto_generate_id := 1

create_node :: proc(kind: Kind, data: ast.Node_Data = nil, flags: ast.Node_Flags = {}) -> ^Node {
	n := new(Node)
	n.kind = kind
	n.flags = flags | {.Synthesized}
	n.pos, n.end = -1, -1
	n.data = data
	return n
}

create_node_array :: proc(nodes: []^Node, has_trailing_comma := false) -> ^List {
	l := new(List)
	l.pos, l.end = -1, -1
	l.nodes = nodes
	l.has_trailing_comma = has_trailing_comma
	return l
}

// list_of builds a node list from a dynamic array (taking ownership).
list_of :: proc(nodes: [dynamic]^Node, has_trailing_comma := false) -> ^List {
	return create_node_array(nodes[:], has_trailing_comma)
}

list1 :: proc(n: ^Node) -> ^List {
	s := make([]^Node, 1)
	s[0] = n
	return create_node_array(s)
}

lists :: proc(ns: ..^Node) -> ^List {
	s := make([]^Node, len(ns))
	copy(s, ns)
	return create_node_array(s)
}

set_text_range :: proc(n: ^Node, r: ^Node) -> ^Node {
	if r != nil { n.pos, n.end = r.pos, r.end }
	return n
}

set_text_range_pos_end :: proc(n: ^Node, pos, end: int) -> ^Node {
	n.pos, n.end = pos, end
	return n
}

set_list_range :: proc(l: ^List, r: ^List) -> ^List {
	if r != nil { l.pos, l.end = r.pos, r.end }
	return l
}

// finish_update: TS update(updated, original) — the new node takes the
// original's range and is linked to it.
finish_update :: proc(updated, original: ^Node) -> ^Node {
	if updated != original {
		set_text_range(updated, original)
		ast.set_original_node(updated, original)
	}
	return updated
}

data_equal :: proc(a, b: ^ast.Node_Data) -> bool {
	return runtime.memory_equal(a, b, size_of(ast.Node_Data))
}

// update_node: generic update — when `data` differs from node.data, a new
// node of the same kind is created (with parenthesization) and linked.
update_node :: proc(node: ^Node, data: ast.Node_Data) -> ^Node {
	data := data
	if data_equal(&node.data, &data) { return node }
	n := create_node(node.kind, data, node.flags & SYNTAX_FLAGS)
	parenthesize_node_children(n)
	return finish_update(n, node)
}

// parenthesize_node_children applies the parenthesizer rules TS's
// create* functions apply, to a freshly created node.
parenthesize_node_children :: proc(n: ^Node) {
	map_list :: proc(l: ^ast.Node_List, f: proc(n: ^Node, _: Kind) -> ^Node, first_only := false) -> ^ast.Node_List {
		if l == nil || len(l.nodes) == 0 { return l }
		changed := false
		out := make([]^Node, len(l.nodes))
		for c, i in l.nodes {
			out[i] = (first_only && i > 0) ? c : f(c, .Unknown)
			if out[i] != c { changed = true }
		}
		if !changed { return l }
		nl := new(ast.Node_List)
		nl^ = l^
		nl.nodes = out
		return nl
	}
	#partial switch n.kind {
	case .Union_Type:
		d := n.data.(ast.List_Node)
		d.list = map_list(d.list, parenthesize_constituent_type_of_union_type)
		n.data = d
	case .Intersection_Type:
		d := n.data.(ast.List_Node)
		d.list = map_list(d.list, parenthesize_constituent_type_of_intersection_type)
		n.data = d
	case .Array_Type:
		d := n.data.(ast.Single)
		d.child = parenthesize_non_array_type_of_postfix_type(d.child, .Unknown)
		n.data = d
	case .Optional_Type:
		d := n.data.(ast.Single)
		d.child = parenthesize_type_of_optional_type(d.child, .Unknown)
		n.data = d
	case .Type_Operator:
		d := n.data.(ast.Single)
		d.child = d.op == .Readonly_Keyword ? parenthesize_operand_of_readonly_type_operator(d.child, .Unknown) : parenthesize_operand_of_type_operator(d.child, .Unknown)
		n.data = d
	case .Indexed_Access_Type:
		d := n.data.(ast.Pair)
		d.first = parenthesize_non_array_type_of_postfix_type(d.first, .Unknown)
		n.data = d
	case .Conditional_Type:
		d := n.data.(ast.Conditional_Type)
		d.check_type = parenthesize_check_type_of_conditional_type(d.check_type, .Unknown)
		d.extends_type = parenthesize_extends_type_of_conditional_type(d.extends_type, .Unknown)
		n.data = d
	case .Type_Reference, .Type_Query:
		d := n.data.(ast.Type_Reference)
		d.type_arguments = map_list(d.type_arguments, parenthesize_leading_type_argument, true)
		n.data = d
	case .Import_Type:
		d := n.data.(ast.Import_Type)
		d.type_arguments = map_list(d.type_arguments, parenthesize_leading_type_argument, true)
		n.data = d
	case .Computed_Property_Name:
		d := n.data.(ast.Single)
		d.child = parenthesize_expression_of_computed_property_name(d.child, .Unknown)
		n.data = d
	case .Decorator:
		d := n.data.(ast.Single)
		d.child = parenthesize_left_side_of_access(d.child, .Unknown)
		n.data = d
	case .Array_Literal_Expression:
		d := n.data.(ast.List_Node)
		d.list = parenthesize_expressions_of_comma_delimited_list(d.list)
		n.data = d
	case .Property_Access_Expression, .Element_Access_Expression:
		d := n.data.(ast.Access)
		d.expression = parenthesize_left_side_of_access(d.expression, .Optional_Chain in n.flags ? .Question_Dot_Token : .Unknown)
		n.data = d
	case .Call_Expression:
		d := n.data.(ast.Call)
		d.expression = parenthesize_left_side_of_access(d.expression, .Optional_Chain in n.flags ? .Question_Dot_Token : .Unknown)
		d.arguments = parenthesize_expressions_of_comma_delimited_list(d.arguments)
		n.data = d
	case .New_Expression:
		d := n.data.(ast.Call)
		d.expression = parenthesize_expression_of_new(d.expression, .Unknown)
		if d.arguments != nil { d.arguments = parenthesize_expressions_of_comma_delimited_list(d.arguments) }
		n.data = d
	case .Tagged_Template_Expression:
		d := n.data.(ast.Tagged_Template)
		d.tag = parenthesize_left_side_of_access(d.tag, .Unknown)
		n.data = d
	case .Type_Assertion_Expression:
		d := n.data.(ast.Pair)
		d.second = parenthesize_operand_of_prefix_unary(d.second, .Unknown)
		n.data = d
	case .Arrow_Function:
		d := n.data.(ast.Function_Like)
		if d.body != nil { d.body = parenthesize_concise_body_of_arrow_function(d.body, .Unknown) }
		n.data = d
	case .Delete_Expression, .Type_Of_Expression, .Void_Expression, .Await_Expression, .Prefix_Unary_Expression:
		d := n.data.(ast.Single)
		d.child = parenthesize_operand_of_prefix_unary(d.child, .Unknown)
		n.data = d
	case .Postfix_Unary_Expression:
		d := n.data.(ast.Single)
		d.child = parenthesize_operand_of_postfix_unary(d.child, .Unknown)
		n.data = d
	case .Binary_Expression:
		d := n.data.(ast.Binary)
		op := d.operator_token.kind
		d.left = parenthesize_left_side_of_binary(d.left, op)
		d.right = parenthesize_right_side_of_binary_with_left(op, d.left, d.right)
		n.data = d
	case .Conditional_Expression:
		d := n.data.(ast.Conditional_Expression)
		d.condition = parenthesize_condition_of_conditional_expression(d.condition, .Unknown)
		d.when_true = parenthesize_branch_of_conditional_expression(d.when_true, .Unknown)
		d.when_false = parenthesize_branch_of_conditional_expression(d.when_false, .Unknown)
		n.data = d
	case .Yield_Expression:
		d := n.data.(ast.Pair)
		if d.second != nil { d.second = parenthesize_expression_for_disallowed_comma(d.second, .Unknown) }
		n.data = d
	case .Spread_Element, .Spread_Assignment:
		d := n.data.(ast.Single)
		d.child = parenthesize_expression_for_disallowed_comma(d.child, .Unknown)
		n.data = d
	case .Expression_With_Type_Arguments:
		d := n.data.(ast.Type_Reference)
		d.name = parenthesize_left_side_of_access(d.name, .Unknown)
		d.type_arguments = map_list(d.type_arguments, parenthesize_leading_type_argument, true)
		n.data = d
	case .Non_Null_Expression:
		d := n.data.(ast.Single)
		d.child = parenthesize_left_side_of_access(d.child, .Optional_Chain in n.flags ? .Question_Dot_Token : .Unknown)
		n.data = d
	case .Expression_Statement:
		d := n.data.(ast.Single)
		d.child = parenthesize_expression_of_expression_statement(d.child, .Unknown)
		n.data = d
	case .For_Of_Statement:
		d := n.data.(ast.For_Like)
		d.condition = parenthesize_expression_for_disallowed_comma(d.condition, .Unknown)
		n.data = d
	case .Switch_Statement:
		d := n.data.(ast.Pair)
		d.first = parenthesize_expression_for_disallowed_comma(d.first, .Unknown)
		n.data = d
	case .Export_Assignment:
		d := n.data.(ast.Statement_Like)
		d.child = d.is_export_equals ? parenthesize_right_side_of_binary_with_left(.Equals_Token, nil, d.child) : parenthesize_expression_of_export_default(d.child, .Unknown)
		n.data = d
	case .Case_Clause:
		d := n.data.(ast.Case_Clause)
		d.expression = parenthesize_expression_for_disallowed_comma(d.expression, .Unknown)
		n.data = d
	case .Property_Assignment, .Enum_Member, .Shorthand_Property_Assignment, .Variable_Declaration, .Parameter,
	     .Binding_Element, .Property_Declaration:
		d := n.data.(ast.Variable_Like)
		if d.initializer != nil { d.initializer = parenthesize_expression_for_disallowed_comma(d.initializer, .Unknown) }
		n.data = d
	}
}

parenthesize_expressions_of_comma_delimited_list :: proc(l: ^List) -> ^List {
	if l == nil { return nil }
	result: []^Node
	for e, i in l.nodes {
		p := parenthesize_expression_for_disallowed_comma(e, .Unknown)
		if p != e && result == nil {
			result = make([]^Node, len(l.nodes))
			copy(result, l.nodes[:i])
		}
		if result != nil { result[i] = p }
	}
	if result == nil { return l }
	return set_list_range(create_node_array(result, l.has_trailing_comma), l)
}

// ---------------------------------------------------------------------------
// Names and tokens

create_identifier :: proc(text: string) -> ^Node {
	return create_node(.Identifier, ast.Identifier{text = text})
}

create_private_identifier :: proc(text: string) -> ^Node {
	return create_node(.Private_Identifier, ast.Literal{text = text})
}

create_token :: proc(kind: Kind) -> ^Node {
	return create_node(kind)
}

create_modifier :: create_token

create_base_generated_identifier :: proc(text: string, kind: ast.Generated_Identifier_Kind, flags: ast.Generated_Identifier_Flags, prefix := "", suffix := "") -> ^Node {
	n := create_identifier(text)
	ag := new(ast.Auto_Generate_Info)
	ag^ = {kind = kind, flags = flags, id = next_auto_generate_id, prefix = prefix, suffix = suffix}
	next_auto_generate_id += 1
	ast.get_or_create_emit_node(n).auto_generate = ag
	return n
}

create_temp_variable :: proc(record: proc(user: rawptr, name: ^Node) = nil, user: rawptr = nil, reserved_in_nested_scopes := false, prefix := "", suffix := "") -> ^Node {
	flags: ast.Generated_Identifier_Flags
	if reserved_in_nested_scopes { flags += {.Reserved_In_Nested_Scopes} }
	name := create_base_generated_identifier("", .Auto, flags, prefix, suffix)
	if record != nil { record(user, name) }
	return name
}

create_loop_variable :: proc(reserved_in_nested_scopes := false) -> ^Node {
	flags: ast.Generated_Identifier_Flags
	if reserved_in_nested_scopes { flags += {.Reserved_In_Nested_Scopes} }
	return create_base_generated_identifier("", .Loop, flags)
}

create_unique_name :: proc(text: string, flags: ast.Generated_Identifier_Flags = {}, prefix := "", suffix := "") -> ^Node {
	return create_base_generated_identifier(text, .Unique, flags, prefix, suffix)
}

is_member_name :: proc(n: ^Node) -> bool {
	return n.kind == .Identifier || n.kind == .Private_Identifier
}

get_generated_name_for_node :: proc(node: ^Node, flags: ast.Generated_Identifier_Flags = {}, prefix := "", suffix := "") -> ^Node {
	text := ""
	if node != nil {
		if is_member_name(node) {
			text = strings.concatenate({prefix, ast.identifier_text(node), suffix})
		} else {
			text = fmt.aprintf("generated@%d", binder.get_node_id(node))
		}
	}
	f := flags
	if prefix != "" || suffix != "" { f += {.Optimistic} }
	name := create_base_generated_identifier(text, .Node, f, prefix, suffix)
	name.original = node
	return name
}

create_unique_private_name :: proc(text: string, prefix := "", suffix := "") -> ^Node {
	n := create_private_identifier(text)
	ag := new(ast.Auto_Generate_Info)
	ag^ = {kind = .Unique, id = next_auto_generate_id, prefix = prefix, suffix = suffix}
	next_auto_generate_id += 1
	ast.get_or_create_emit_node(n).auto_generate = ag
	return n
}

get_generated_private_name_for_node :: proc(node: ^Node, prefix := "", suffix := "") -> ^Node {
	text := is_member_name(node) ? strings.concatenate({"#", prefix, ast.identifier_text(node)[1:] if node.kind == .Private_Identifier else ast.identifier_text(node), suffix}) : fmt.aprintf("#generated@%d", binder.get_node_id(node))
	n := create_private_identifier(text)
	ag := new(ast.Auto_Generate_Info)
	flags: ast.Generated_Identifier_Flags
	if prefix != "" || suffix != "" { flags += {.Optimistic} }
	ag^ = {kind = .Node, flags = flags, id = next_auto_generate_id, prefix = prefix, suffix = suffix}
	next_auto_generate_id += 1
	ast.get_or_create_emit_node(n).auto_generate = ag
	n.original = node
	return n
}

// clone_node: TS cloneNode — a shallow synthesized copy with no range.
clone_node :: proc(node: ^Node) -> ^Node {
	if node == nil { return nil }
	n := new(Node)
	n^ = node^
	n.flags = node.flags | {.Synthesized}
	n.pos, n.end = -1, -1
	n.parent = nil
	n.emit_node = nil
	n.symbol = nil
	n.local_symbol = nil
	n.locals = nil
	n.flow_node = nil
	n.links = nil
	n.id = 0
	if node.emit_node != nil && node.emit_node.auto_generate != nil {
		// generated identifiers keep their identity
		ast.get_or_create_emit_node(n).auto_generate = node.emit_node.auto_generate
	}
	ast.set_original_node(n, node)
	return n
}

// get_name: TS factory getName (getLocalName/getExportName/...).
get_name :: proc(node: ^Node, allow_comments := false, allow_source_maps := false, emit_flags: ast.Emit_Flags = {}, ignore_assigned_name := false) -> ^Node {
	node_name := node == nil ? nil : (ignore_assigned_name ? ast.get_non_assigned_name_of_declaration(node) : ast.get_name_of_declaration(node))
	if node_name != nil && node_name.kind == .Identifier && !ast.is_generated_identifier(node_name) {
		name := set_text_range(clone_node(node_name), node_name)
		name.parent = node_name.parent
		flags := emit_flags + ast.get_emit_flags(node_name)
		if !allow_source_maps { flags += {.No_Leading_Source_Map, .No_Trailing_Source_Map} }
		if !allow_comments { flags += {.No_Leading_Comments, .No_Trailing_Comments} }
		if flags != {} { ast.set_emit_flags(name, flags) }
		return name
	}
	return get_generated_name_for_node(node)
}

get_local_name :: proc(node: ^Node, allow_comments := false, allow_source_maps := false, ignore_assigned_name := false) -> ^Node {
	return get_name(node, allow_comments, allow_source_maps, {.Local_Name}, ignore_assigned_name)
}

get_export_name :: proc(node: ^Node, allow_comments := false, allow_source_maps := false) -> ^Node {
	return get_name(node, allow_comments, allow_source_maps, {.Export_Name})
}

get_declaration_name :: proc(node: ^Node, allow_comments := false, allow_source_maps := false) -> ^Node {
	return get_name(node, allow_comments, allow_source_maps)
}

get_internal_name :: proc(node: ^Node, allow_comments := false, allow_source_maps := false) -> ^Node {
	return get_name(node, allow_comments, allow_source_maps, {.Local_Name, .Internal_Name})
}

get_namespace_member_name :: proc(ns, name: ^Node, allow_comments := false, allow_source_maps := false) -> ^Node {
	qualified := create_property_access(ns, .Synthesized in name.flags ? name : clone_node(name))
	set_text_range(qualified, name)
	flags: ast.Emit_Flags
	if !allow_source_maps { flags += {.No_Leading_Source_Map, .No_Trailing_Source_Map} }
	if !allow_comments { flags += {.No_Leading_Comments, .No_Trailing_Comments} }
	if flags != {} { ast.set_emit_flags(qualified, flags) }
	return qualified
}

get_external_module_or_namespace_export_name :: proc(ns: ^Node, node: ^Node, allow_comments := false, allow_source_maps := false) -> ^Node {
	if ns != nil && ast.has_syntactic_modifier(node, .Export) {
		return get_namespace_member_name(ns, get_name(node), allow_comments, allow_source_maps)
	}
	return get_export_name(node, allow_comments, allow_source_maps)
}

// ---------------------------------------------------------------------------
// Literals

create_string_literal :: proc(text: string, single_quote := false) -> ^Node {
	return create_node(.String_Literal, ast.Literal{text = text, single_quote = single_quote})
}

create_string_literal_from_node :: proc(source: ^Node) -> ^Node {
	n := create_string_literal(ast.identifier_text(source))
	d := n.data.(ast.Literal)
	d.text_source_node = source
	n.data = d
	return n
}

create_numeric_literal :: proc(text: string) -> ^Node {
	return create_node(.Numeric_Literal, ast.Literal{text = text})
}

create_numeric_literal_f64 :: proc(v: f64) -> ^Node {
	if v < 0 {
		return create_prefix_unary(.Minus_Token, create_numeric_literal(number_to_string(-v)))
	}
	return create_numeric_literal(number_to_string(v))
}

number_to_string :: proc(v: f64) -> string {
	if v == f64(i64(v)) && abs(v) < 1e21 { return fmt.aprintf("%d", i64(v)) }
	return fmt.aprintf("%v", v)
}

create_true :: proc() -> ^Node { return create_token(.True_Keyword) }
create_false :: proc() -> ^Node { return create_token(.False_Keyword) }
create_null :: proc() -> ^Node { return create_token(.Null_Keyword) }
create_this :: proc() -> ^Node { return create_token(.This_Keyword) }
create_super :: proc() -> ^Node { return create_token(.Super_Keyword) }

create_template_head :: proc(text: string, raw := "") -> ^Node {
	return create_node(.Template_Head, ast.Literal{text = text, raw = raw})
}
create_template_middle :: proc(text: string, raw := "") -> ^Node {
	return create_node(.Template_Middle, ast.Literal{text = text, raw = raw})
}
create_template_tail :: proc(text: string, raw := "") -> ^Node {
	return create_node(.Template_Tail, ast.Literal{text = text, raw = raw})
}

// ---------------------------------------------------------------------------
// Expressions

create_parenthesized_expression :: proc(e: ^Node) -> ^Node {
	return create_node(.Parenthesized_Expression, ast.Single{child = e})
}

create_parenthesized_type :: proc(t: ^Node) -> ^Node {
	return create_node(.Parenthesized_Type, ast.Single{child = t})
}

@(private)
created :: proc(n: ^Node) -> ^Node {
	parenthesize_node_children(n)
	return n
}

create_property_access :: proc(expression: ^Node, name: ^Node) -> ^Node {
	return created(create_node(.Property_Access_Expression, ast.Access{expression = expression, name = name}))
}

create_property_access_name :: proc(expression: ^Node, name: string) -> ^Node {
	return create_property_access(expression, create_identifier(name))
}

create_property_access_chain :: proc(expression, question_dot, name: ^Node) -> ^Node {
	return created(create_node(.Property_Access_Expression, ast.Access{expression = expression, question_dot_token = question_dot, name = name}, {.Optional_Chain}))
}

create_element_access :: proc(expression: ^Node, index: ^Node) -> ^Node {
	return created(create_node(.Element_Access_Expression, ast.Access{expression = expression, name = index}))
}

create_call :: proc(expression: ^Node, type_arguments: ^List, arguments: ^List) -> ^Node {
	args := arguments != nil ? arguments : create_node_array(nil)
	return created(create_node(.Call_Expression, ast.Call{expression = expression, type_arguments = type_arguments, arguments = args}))
}

create_call_chain :: proc(expression, question_dot: ^Node, type_arguments: ^List, arguments: ^List) -> ^Node {
	args := arguments != nil ? arguments : create_node_array(nil)
	return created(create_node(.Call_Expression, ast.Call{expression = expression, question_dot_token = question_dot, type_arguments = type_arguments, arguments = args}, {.Optional_Chain}))
}

create_new :: proc(expression: ^Node, type_arguments: ^List, arguments: ^List) -> ^Node {
	return created(create_node(.New_Expression, ast.Call{expression = expression, type_arguments = type_arguments, arguments = arguments}))
}

create_binary :: proc(left: ^Node, op: Kind, right: ^Node) -> ^Node {
	return created(create_node(.Binary_Expression, ast.Binary{left = left, operator_token = create_token(op), right = right}))
}

create_binary_with_token :: proc(left: ^Node, op: ^Node, right: ^Node) -> ^Node {
	return created(create_node(.Binary_Expression, ast.Binary{left = left, operator_token = op, right = right}))
}

create_assignment :: proc(left, right: ^Node) -> ^Node { return create_binary(left, .Equals_Token, right) }
create_comma :: proc(left, right: ^Node) -> ^Node { return create_binary(left, .Comma_Token, right) }
create_logical_or :: proc(left, right: ^Node) -> ^Node { return create_binary(left, .Bar_Bar_Token, right) }
create_logical_and :: proc(left, right: ^Node) -> ^Node { return create_binary(left, .Ampersand_Ampersand_Token, right) }
create_strict_equality :: proc(left, right: ^Node) -> ^Node { return create_binary(left, .Equals_Equals_Equals_Token, right) }
create_strict_inequality :: proc(left, right: ^Node) -> ^Node { return create_binary(left, .Exclamation_Equals_Equals_Token, right) }
create_less_than :: proc(left, right: ^Node) -> ^Node { return create_binary(left, .Less_Than_Token, right) }

create_conditional :: proc(condition: ^Node, when_true: ^Node, when_false: ^Node) -> ^Node {
	return created(create_node(.Conditional_Expression, ast.Conditional_Expression{
		condition = condition, question_token = create_token(.Question_Token), when_true = when_true,
		colon_token = create_token(.Colon_Token), when_false = when_false,
	}))
}

create_prefix_unary :: proc(op: Kind, operand: ^Node) -> ^Node {
	return created(create_node(.Prefix_Unary_Expression, ast.Single{child = operand, op = op}))
}

create_postfix_unary :: proc(operand: ^Node, op: Kind) -> ^Node {
	return created(create_node(.Postfix_Unary_Expression, ast.Single{child = operand, op = op}))
}

create_logical_not :: proc(operand: ^Node) -> ^Node { return create_prefix_unary(.Exclamation_Token, operand) }

create_type_of :: proc(e: ^Node) -> ^Node { return created(create_node(.Type_Of_Expression, ast.Single{child = e})) }
create_void :: proc(e: ^Node) -> ^Node { return created(create_node(.Void_Expression, ast.Single{child = e})) }
create_delete :: proc(e: ^Node) -> ^Node { return created(create_node(.Delete_Expression, ast.Single{child = e})) }
create_await :: proc(e: ^Node) -> ^Node { return created(create_node(.Await_Expression, ast.Single{child = e})) }
create_void_zero :: proc() -> ^Node { return create_void(create_numeric_literal("0")) }

create_type_check :: proc(value: ^Node, tag: string) -> ^Node {
	return tag == "null" ? create_strict_equality(value, create_null()) :
		tag == "undefined" ? create_strict_equality(value, create_void_zero()) :
		create_strict_equality(create_type_of(value), create_string_literal(tag))
}

create_spread_element :: proc(e: ^Node) -> ^Node {
	return created(create_node(.Spread_Element, ast.Single{child = e}))
}

create_yield :: proc(asterisk: ^Node, e: ^Node) -> ^Node {
	return created(create_node(.Yield_Expression, ast.Pair{first = asterisk, second = e}))
}

create_omitted_expression :: proc() -> ^Node { return create_node(.Omitted_Expression) }

create_array_literal :: proc(elements: ^List, multiline := false) -> ^Node {
	el := elements != nil ? elements : create_node_array(nil)
	return created(create_node(.Array_Literal_Expression, ast.List_Node{list = el, multiline = multiline}))
}

create_object_literal :: proc(properties: ^List, multiline := false) -> ^Node {
	pl := properties != nil ? properties : create_node_array(nil)
	return create_node(.Object_Literal_Expression, ast.List_Node{list = pl, multiline = multiline})
}

create_property_assignment :: proc(name: ^Node, initializer: ^Node) -> ^Node {
	return created(create_node(.Property_Assignment, ast.Variable_Like{name = name, initializer = initializer}))
}

create_shorthand_property_assignment :: proc(name: ^Node, object_assignment_initializer: ^Node = nil) -> ^Node {
	return created(create_node(.Shorthand_Property_Assignment, ast.Variable_Like{name = name, initializer = object_assignment_initializer}))
}

create_spread_assignment :: proc(e: ^Node) -> ^Node {
	return created(create_node(.Spread_Assignment, ast.Single{child = e}))
}

create_function_expression :: proc(modifiers: ^List, asterisk: ^Node, name: ^Node, type_parameters: ^List, parameters: ^List, type: ^Node, body: ^Node) -> ^Node {
	return create_node(.Function_Expression, ast.Function_Like{
		modifiers = modifiers, asterisk_token = asterisk, name = name, type_parameters = type_parameters,
		parameters = parameters != nil ? parameters : create_node_array(nil), type = type, body = body,
	})
}

create_arrow_function :: proc(modifiers: ^List, type_parameters: ^List, parameters: ^List, type: ^Node, body: ^Node) -> ^Node {
	return created(create_node(.Arrow_Function, ast.Function_Like{
		modifiers = modifiers, type_parameters = type_parameters, parameters = parameters != nil ? parameters : create_node_array(nil),
		type = type, equals_greater_than_token = create_token(.Equals_Greater_Than_Token), body = body,
	}))
}

create_parameter :: proc(modifiers: ^List, dot_dot_dot: ^Node, name: ^Node, question: ^Node = nil, type: ^Node = nil, initializer: ^Node = nil) -> ^Node {
	n := name
	if n == nil { n = nil }
	return create_node(.Parameter, ast.Variable_Like{modifiers = modifiers, dot_dot_dot_token = dot_dot_dot, name = name, question_token = question, type = type, initializer = initializer})
}

create_parameter_name :: proc(name: string) -> ^Node {
	return create_parameter(nil, nil, create_identifier(name))
}

create_partially_emitted_expression :: proc(e: ^Node, original: ^Node = nil) -> ^Node {
	n := create_node(.Partially_Emitted_Expression, ast.Single{child = e})
	n.original = original
	set_text_range(n, original)
	return n
}

create_comma_list :: proc(elements: [dynamic]^Node) -> ^Node {
	// flatten nested comma lists, as TS createCommaListExpression does
	flat := make([dynamic]^Node)
	for e in elements {
		if e.kind == .Comma_List_Expression && .Synthesized in e.flags && e.pos < 0 && e.emit_node == nil {
			append(&flat, ..e.data.(ast.List_Node).list.nodes)
		} else {
			append(&flat, e)
		}
	}
	return create_node(.Comma_List_Expression, ast.List_Node{list = list_of(flat)})
}

// inline_expressions: TS factory.inlineExpressions.
inline_expressions :: proc(expressions: []^Node) -> ^Node {
	if len(expressions) > 10 {
		d := make([dynamic]^Node)
		append(&d, ..expressions)
		return create_comma_list(d)
	}
	result := expressions[0]
	for e in expressions[1:] { result = create_comma(result, e) }
	return result
}

create_meta_property :: proc(keyword: Kind, name: ^Node) -> ^Node {
	return create_node(.Meta_Property, ast.Single{child = name, op = keyword})
}

create_template_expression :: proc(head: ^Node, spans: ^List) -> ^Node {
	return create_node(.Template_Expression, ast.Template{head = head, spans = spans})
}

create_template_span :: proc(expression, literal: ^Node) -> ^Node {
	return create_node(.Template_Span, ast.Pair{first = expression, second = literal})
}

create_function_call_call :: proc(target, this_arg: ^Node, args: []^Node) -> ^Node {
	all := make([dynamic]^Node)
	append(&all, this_arg)
	append(&all, ..args)
	return create_call(create_property_access_name(target, "call"), nil, list_of(all))
}

create_function_apply_call :: proc(target, this_arg, args_expression: ^Node) -> ^Node {
	return create_call(create_property_access_name(target, "apply"), nil, lists(this_arg, args_expression))
}

create_global_method_call :: proc(global_object, method_name: string, args: []^Node) -> ^Node {
	d := make([dynamic]^Node)
	append(&d, ..args)
	return create_call(create_property_access_name(create_identifier(global_object), method_name), nil, list_of(d))
}

create_object_define_property_call :: proc(target, property_name, attributes: ^Node) -> ^Node {
	return create_global_method_call("Object", "defineProperty", {target, as_expression(property_name), attributes})
}

create_reflect_get_call :: proc(target, property_key, receiver: ^Node) -> ^Node {
	if receiver != nil { return create_global_method_call("Reflect", "get", {target, property_key, receiver}) }
	return create_global_method_call("Reflect", "get", {target, property_key})
}

create_reflect_set_call :: proc(target, property_key, value, receiver: ^Node) -> ^Node {
	if receiver != nil { return create_global_method_call("Reflect", "set", {target, property_key, value, receiver}) }
	return create_global_method_call("Reflect", "set", {target, property_key, value})
}

as_expression :: proc(n: ^Node) -> ^Node {
	return n
}

create_immediately_invoked_arrow_function :: proc(statements: [dynamic]^Node) -> ^Node {
	return create_call(create_parenthesized_expression(create_arrow_function(nil, nil, nil, nil, create_block(list_of(statements), true))), nil, nil)
}

create_immediately_invoked_function_expression :: proc(statements: [dynamic]^Node) -> ^Node {
	return create_call(create_function_expression(nil, nil, nil, nil, nil, nil, create_block(list_of(statements), true)), nil, nil)
}

// ---------------------------------------------------------------------------
// Statements and declarations

create_block :: proc(statements: ^List, multiline := false) -> ^Node {
	sl := statements != nil ? statements : create_node_array(nil)
	return create_node(.Block, ast.List_Node{list = sl, multiline = multiline})
}

create_expression_statement :: proc(e: ^Node) -> ^Node {
	return created(create_node(.Expression_Statement, ast.Single{child = e}))
}

create_return :: proc(e: ^Node) -> ^Node {
	return create_node(.Return_Statement, ast.Single{child = e})
}

create_throw :: proc(e: ^Node) -> ^Node {
	return create_node(.Throw_Statement, ast.Single{child = e})
}

create_if :: proc(expression, then_statement: ^Node, else_statement: ^Node = nil) -> ^Node {
	return create_node(.If_Statement, ast.Triple{first = expression, second = then_statement, third = else_statement})
}

create_empty_statement :: proc() -> ^Node { return create_node(.Empty_Statement) }

create_not_emitted_statement :: proc(original: ^Node) -> ^Node {
	n := create_node(.Not_Emitted_Statement)
	n.original = original
	set_text_range(n, original)
	return n
}

create_variable_statement :: proc(modifiers: ^List, declaration_list: ^Node) -> ^Node {
	return create_node(.Variable_Statement, ast.Statement_Like{modifiers = modifiers, child = declaration_list})
}

create_variable_declaration_list :: proc(declarations: ^List, flags: ast.Node_Flags = {}) -> ^Node {
	return create_node(.Variable_Declaration_List, ast.List_Node{list = declarations}, flags & ast.BLOCK_SCOPED_FLAGS)
}

create_variable_declaration :: proc(name: ^Node, exclamation: ^Node = nil, type: ^Node = nil, initializer: ^Node = nil) -> ^Node {
	return create_node(.Variable_Declaration, ast.Variable_Like{name = name, exclamation_token = exclamation, type = type, initializer = initializer})
}

// create_simple_variable_statement: `var name = init;` (or let/const by flags).
create_simple_variable_statement :: proc(modifiers: ^List, name: ^Node, initializer: ^Node, flags: ast.Node_Flags = {}) -> ^Node {
	return create_variable_statement(modifiers, create_variable_declaration_list(list1(create_variable_declaration(name, nil, nil, initializer)), flags))
}

create_function_declaration :: proc(modifiers: ^List, asterisk: ^Node, name: ^Node, type_parameters: ^List, parameters: ^List, type: ^Node, body: ^Node) -> ^Node {
	return create_node(.Function_Declaration, ast.Function_Like{
		modifiers = modifiers, asterisk_token = asterisk, name = name, type_parameters = type_parameters,
		parameters = parameters != nil ? parameters : create_node_array(nil), type = type, body = body,
	})
}

create_class_declaration :: proc(modifiers: ^List, name: ^Node, type_parameters: ^List, heritage_clauses: ^List, members: ^List) -> ^Node {
	return create_node(.Class_Declaration, ast.Class_Like{modifiers = modifiers, name = name, type_parameters = type_parameters, heritage_clauses = heritage_clauses, members = members != nil ? members : create_node_array(nil)})
}

create_class_expression :: proc(modifiers: ^List, name: ^Node, type_parameters: ^List, heritage_clauses: ^List, members: ^List) -> ^Node {
	return create_node(.Class_Expression, ast.Class_Like{modifiers = modifiers, name = name, type_parameters = type_parameters, heritage_clauses = heritage_clauses, members = members != nil ? members : create_node_array(nil)})
}

create_property_declaration :: proc(modifiers: ^List, name: ^Node, question_or_exclamation: ^Node, type: ^Node, initializer: ^Node) -> ^Node {
	d := ast.Variable_Like{modifiers = modifiers, name = name, type = type, initializer = initializer}
	if question_or_exclamation != nil {
		if question_or_exclamation.kind == .Question_Token { d.question_token = question_or_exclamation } else { d.exclamation_token = question_or_exclamation }
	}
	return create_node(.Property_Declaration, d)
}

create_constructor_declaration :: proc(modifiers: ^List, parameters: ^List, body: ^Node) -> ^Node {
	return create_node(.Constructor, ast.Function_Like{modifiers = modifiers, parameters = parameters != nil ? parameters : create_node_array(nil), body = body})
}

create_class_static_block_declaration :: proc(body: ^Node) -> ^Node {
	return create_node(.Class_Static_Block_Declaration, ast.Function_Like{body = body})
}

create_decorator :: proc(e: ^Node) -> ^Node {
	return created(create_node(.Decorator, ast.Single{child = e}))
}

create_computed_property_name :: proc(e: ^Node) -> ^Node {
	return created(create_node(.Computed_Property_Name, ast.Single{child = e}))
}

create_import_declaration :: proc(modifiers: ^List, import_clause: ^Node, module_specifier: ^Node, attributes: ^Node = nil) -> ^Node {
	return create_node(.Import_Declaration, ast.Module_Import_Export{modifiers = modifiers, clause = import_clause, module_specifier = module_specifier, attributes = attributes})
}

create_import_equals_declaration :: proc(modifiers: ^List, is_type_only: bool, name: ^Node, module_reference: ^Node) -> ^Node {
	return create_node(.Import_Equals_Declaration, ast.Declaration{modifiers = modifiers, name = name, body = module_reference, is_type_only = is_type_only})
}

create_external_module_reference :: proc(expression: ^Node) -> ^Node {
	return create_node(.External_Module_Reference, ast.Single{child = expression})
}

create_import_clause :: proc(is_type_only: bool, name: ^Node, named_bindings: ^Node) -> ^Node {
	return create_node(.Import_Clause, ast.Pair{first = name, second = named_bindings, is_type_only = is_type_only})
}

create_namespace_import :: proc(name: ^Node) -> ^Node {
	return create_node(.Namespace_Import, ast.Single{child = name})
}

create_named_imports :: proc(elements: ^List) -> ^Node {
	return create_node(.Named_Imports, ast.List_Node{list = elements})
}

create_import_specifier :: proc(is_type_only: bool, property_name: ^Node, name: ^Node) -> ^Node {
	return create_node(.Import_Specifier, ast.Pair{first = property_name, second = name, is_type_only = is_type_only})
}

create_export_declaration :: proc(modifiers: ^List, is_type_only: bool, export_clause: ^Node, module_specifier: ^Node = nil, attributes: ^Node = nil) -> ^Node {
	return create_node(.Export_Declaration, ast.Module_Import_Export{modifiers = modifiers, clause = export_clause, module_specifier = module_specifier, attributes = attributes, is_type_only = is_type_only})
}

create_named_exports :: proc(elements: ^List) -> ^Node {
	return create_node(.Named_Exports, ast.List_Node{list = elements})
}

create_export_specifier :: proc(is_type_only: bool, property_name: ^Node, name: ^Node) -> ^Node {
	return create_node(.Export_Specifier, ast.Pair{first = property_name, second = name, is_type_only = is_type_only})
}

create_export_assignment :: proc(modifiers: ^List, is_export_equals: bool, expression: ^Node) -> ^Node {
	return created(create_node(.Export_Assignment, ast.Statement_Like{modifiers = modifiers, child = expression, is_export_equals = is_export_equals}))
}

create_export_default :: proc(e: ^Node) -> ^Node { return create_export_assignment(nil, false, e) }

create_external_module_export :: proc(export_name: ^Node) -> ^Node {
	return create_export_declaration(nil, false, create_named_exports(list1(create_export_specifier(false, nil, export_name))))
}

create_use_strict_prologue :: proc() -> ^Node {
	return ast.set_starts_on_new_line(create_expression_statement(create_string_literal("use strict")), true)
}

// ---------------------------------------------------------------------------
// Statement list utilities

is_use_strict_prologue :: proc(n: ^Node) -> bool {
	e := n.data.(ast.Single).child
	return e.kind == .String_Literal && e.data.(ast.Literal).text == "use strict"
}

find_use_strict_prologue :: proc(statements: []^Node) -> ^Node {
	for s in statements {
		if !ast.is_prologue_directive(s) { break }
		if is_use_strict_prologue(s) { return s }
	}
	return nil
}

ensure_use_strict :: proc(statements: ^List) -> ^List {
	if find_use_strict_prologue(statements.nodes) != nil { return statements }
	d := make([dynamic]^Node, 0, len(statements.nodes) + 1)
	append(&d, create_use_strict_prologue())
	append(&d, ..statements.nodes)
	return set_list_range(list_of(d), statements)
}

is_hoisted_function :: proc(n: ^Node) -> bool {
	return n.kind == .Function_Declaration && .Custom_Prologue in ast.get_emit_flags(n)
}

is_hoisted_variable_statement :: proc(n: ^Node) -> bool {
	if n.kind != .Variable_Statement || .Custom_Prologue not_in ast.get_emit_flags(n) { return false }
	for d in n.data.(ast.Statement_Like).child.data.(ast.List_Node).list.nodes {
		vd := d.data.(ast.Variable_Like)
		if !(vd.name.kind == .Identifier && vd.initializer == nil) { return false }
	}
	return true
}

is_custom_prologue :: proc(n: ^Node) -> bool {
	return .Custom_Prologue in ast.get_emit_flags(n)
}

@(private)
find_span_end :: proc(a: []^Node, pred: proc(n: ^Node) -> bool, start: int) -> int {
	i := start
	for i < len(a) && pred(a[i]) { i += 1 }
	return i
}

// merge_lexical_environment: TS factory.mergeLexicalEnvironment.
merge_lexical_environment :: proc(statements: []^Node, declarations: []^Node) -> [dynamic]^Node {
	left := make([dynamic]^Node, 0, len(statements) + len(declarations))
	append(&left, ..statements)
	if len(declarations) == 0 { return left }
	left_std := find_span_end(statements, ast.is_prologue_directive, 0)
	left_fn := find_span_end(statements, is_hoisted_function, left_std)
	left_var := find_span_end(statements, is_hoisted_variable_statement, left_fn)
	right_std := find_span_end(declarations, ast.is_prologue_directive, 0)
	right_fn := find_span_end(declarations, is_hoisted_function, right_std)
	right_var := find_span_end(declarations, is_hoisted_variable_statement, right_fn)
	right_custom := find_span_end(declarations, is_custom_prologue, right_var)
	if right_custom > right_var { inject_at_elems(&left, left_var, ..declarations[right_var:right_custom]) }
	if right_var > right_fn { inject_at_elems(&left, left_fn, ..declarations[right_fn:right_var]) }
	if right_fn > right_std { inject_at_elems(&left, left_std, ..declarations[right_std:right_fn]) }
	if right_std > 0 {
		if left_std == 0 {
			inject_at_elems(&left, 0, ..declarations[:right_std])
		} else {
			seen := make(map[string]bool, context.temp_allocator)
			for i in 0 ..< left_std { seen[statements[i].data.(ast.Single).child.data.(ast.Literal).text] = true }
			for i := right_std - 1; i >= 0; i -= 1 {
				if !(declarations[i].data.(ast.Single).child.data.(ast.Literal).text in seen) {
					inject_at(&left, 0, declarations[i])
				}
			}
		}
	}
	return left
}

merge_lexical_environment_list :: proc(statements: ^List, declarations: []^Node) -> ^List {
	if len(declarations) == 0 { return statements }
	merged := merge_lexical_environment(statements.nodes, declarations)
	return set_list_range(list_of(merged, statements.has_trailing_comma), statements)
}

lift_to_block :: proc(nodes: []^Node) -> ^Node {
	if len(nodes) == 1 { return nodes[0] }
	d := make([dynamic]^Node)
	append(&d, ..nodes)
	return create_block(list_of(d))
}

// convert_to_function_block: TS converters.convertToFunctionBlock.
convert_to_function_block :: proc(node: ^Node, multiline := false) -> ^Node {
	if node.kind == .Block { return node }
	ret := set_text_range(create_return(node), node)
	body := set_text_range(create_block(list1(ret), multiline), node)
	return body
}

copy_standard_prologue :: proc(source: []^Node, target: ^[dynamic]^Node, statement_offset := 0, ensure_use_strict := false) -> int {
	offset := statement_offset
	found := false
	for offset < len(source) {
		s := source[offset]
		if !ast.is_prologue_directive(s) { break }
		if is_use_strict_prologue(s) { found = true }
		append(target, s)
		offset += 1
	}
	if ensure_use_strict && !found { append(target, create_use_strict_prologue()) }
	return offset
}

// ---------------------------------------------------------------------------
// Outer expressions

OUTER_PARENTHESES :: 1
OUTER_TYPE_ASSERTIONS :: 2
OUTER_NON_NULL_ASSERTIONS :: 4
OUTER_PARTIALLY_EMITTED :: 8
OUTER_EXPRESSIONS_WITH_TYPE_ARGUMENTS :: 16
OUTER_SATISFIES :: 32
OUTER_ASSERTIONS :: OUTER_TYPE_ASSERTIONS | OUTER_NON_NULL_ASSERTIONS | OUTER_SATISFIES
OUTER_ALL :: OUTER_PARENTHESES | OUTER_ASSERTIONS | OUTER_PARTIALLY_EMITTED | OUTER_EXPRESSIONS_WITH_TYPE_ARGUMENTS

is_outer_expression :: proc(n: ^Node, kinds := OUTER_ALL) -> bool {
	#partial switch n.kind {
	case .Parenthesized_Expression: return kinds & OUTER_PARENTHESES != 0
	case .Type_Assertion_Expression, .As_Expression: return kinds & OUTER_TYPE_ASSERTIONS != 0
	case .Satisfies_Expression: return kinds & (OUTER_TYPE_ASSERTIONS | OUTER_SATISFIES) != 0
	case .Expression_With_Type_Arguments: return kinds & OUTER_EXPRESSIONS_WITH_TYPE_ARGUMENTS != 0
	case .Non_Null_Expression: return kinds & OUTER_NON_NULL_ASSERTIONS != 0
	case .Partially_Emitted_Expression: return kinds & OUTER_PARTIALLY_EMITTED != 0
	}
	return false
}

outer_expression_child :: proc(n: ^Node) -> ^Node {
	#partial switch d in n.data {
	case ast.Single: return d.child
	case ast.Pair:
		return n.kind == .Type_Assertion_Expression ? d.second : d.first
	case ast.Type_Reference: return d.name
	}
	return nil
}

skip_outer_expressions :: proc(node: ^Node, kinds := OUTER_ALL) -> ^Node {
	n := node
	for n != nil && is_outer_expression(n, kinds) { n = outer_expression_child(n) }
	return n
}

update_outer_expression :: proc(outer, expression: ^Node) -> ^Node {
	#partial switch d in outer.data {
	case ast.Single:
		nd := d
		nd.child = expression
		return update_node(outer, nd)
	case ast.Pair:
		nd := d
		if outer.kind == .Type_Assertion_Expression { nd.second = expression } else { nd.first = expression }
		return update_node(outer, nd)
	case ast.Type_Reference:
		nd := d
		nd.name = expression
		return update_node(outer, nd)
	}
	return outer
}

@(private)
is_ignorable_paren :: proc(n: ^Node) -> bool {
	if n.kind != .Parenthesized_Expression || .Synthesized not_in n.flags { return false }
	if n.emit_node == nil { return true }
	smr := ast.get_source_map_range(n)
	cr := ast.get_comment_range(n)
	return smr.pos < 0 && cr.pos < 0 && len(ast.get_synthetic_leading_comments(n)) == 0 && len(ast.get_synthetic_trailing_comments(n)) == 0
}

restore_outer_expressions :: proc(outer: ^Node, inner: ^Node, kinds := OUTER_ALL) -> ^Node {
	if outer != nil && is_outer_expression(outer, kinds) && !is_ignorable_paren(outer) {
		return update_outer_expression(outer, restore_outer_expressions(outer_expression_child(outer), inner, kinds))
	}
	return inner
}

// ---------------------------------------------------------------------------
// Common update helpers

update_source_file_statements :: proc(node: ^Node, statements: ^List) -> ^Node {
	d := node.data.(ast.Source_File_Data)
	if d.statements == statements { return node }
	nd := d
	nd.statements = statements
	n := create_node(.Source_File, nd)
	n.pos, n.end = node.pos, node.end
	n.flags = node.flags | {.Synthesized}
	n.symbol = node.symbol
	n.locals = node.locals
	ast.set_original_node(n, node)
	return n
}

update_block :: proc(node: ^Node, statements: ^List) -> ^Node {
	d := node.data.(ast.List_Node)
	if d.list == statements { return node }
	nd := d
	nd.list = statements
	return update_node(node, nd)
}
