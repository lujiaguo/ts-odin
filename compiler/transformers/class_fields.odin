package transformers

// Class fields downlevel (TS transformers/classFields.ts transformClassFields):
// field initializers, private names, static blocks, auto-accessors and
// `this`/`super` in static initializers.

import "../ast"
import "../checker"
import "../core"
import ef "../emitter"

CF_Fact :: enum u8 {
	Class_Was_Decorated,
	Needs_Class_Constructor_Reference,
	Needs_Class_Super_Reference,
	Needs_Substitution_For_This_In_Class_Static_Field,
	Will_Hoist_Initializers_To_Constructor,
}
CF_Facts :: bit_set[CF_Fact; u8]

PI_Kind :: enum u8 { Field, Method, Accessor, Untransformed }

// Private_Identifier_Info: TS PrivateIdentifierInfo.
Private_Identifier_Info :: struct {
	kind:                   PI_Kind,
	brand_check_identifier: ^Node,
	is_static:              bool,
	is_valid:               bool,
	getter_name:            ^Node,
	setter_name:            ^Node,
	method_name:            ^Node,
	variable_name:          ^Node,
}

CF_Private_Env :: struct {
	class_name:            ^Node,
	weak_set_name:         ^Node,
	identifiers:           map[string]^Private_Identifier_Info,
	generated_identifiers: map[^Node]^Private_Identifier_Info,
}

CF_Class_Lex :: struct {
	facts:                 CF_Facts,
	class_constructor:     ^Node,
	class_this:            ^Node,
	super_class_reference: ^Node,
}

CF_Lex_Env :: struct {
	previous:    ^CF_Lex_Env,
	data:        ^CF_Class_Lex,
	private_env: ^CF_Private_Env,
}

Ternary :: enum u8 { False, Maybe, True }

Class_Fields_Transformer :: struct {
	ctx:                     ^Context,
	resolver:                ^checker.Checker,
	language_version:        core.Script_Target,
	use_define_for_class_fields: bool,
	legacy_decorators:       bool,
	transform_initializers_using_set:    bool,
	transform_initializers_using_define: bool,
	transform_initializers:  bool,
	transform_private_elements_or_class_static_blocks: bool,
	transform_auto_accessors: Ternary,
	transform_this_in_static_initializers:  bool,
	transform_super_in_static_initializers: bool,
	transform_anything:      bool,

	transform_private_static_elements_in_file: bool,
	class_aliases_enabled:   bool,
	static_this_enabled:     bool,
	class_aliases:           map[^Node]^Node,
	pending_expressions:     [dynamic]^Node,
	pending_statements:      ^[dynamic]^Node,
	lex:                     ^CF_Lex_Env,
	lex_map:                 map[^Node]^CF_Lex_Env,
	no_substitution:         map[^Node]bool,
	current_class_container: ^Node,
	current_class_element:   ^Node,
	substitute_this_with_class_this:          bool,
	previous_substitute_this_with_class_this: bool,
}

CF :: Class_Fields_Transformer

transform_class_fields_create :: proc(ctx: ^Context) -> ^Class_Fields_Transformer {
	t := new(Class_Fields_Transformer)
	t.ctx = ctx
	t.resolver = ctx.resolver
	o := ctx.options
	t.language_version = ctx.target
	t.use_define_for_class_fields = core.get_use_define_for_class_fields(o)
	t.legacy_decorators = o.experimental_decorators.? or_else false
	t.transform_initializers_using_set = !t.use_define_for_class_fields
	t.transform_initializers_using_define = t.use_define_for_class_fields && t.language_version < .ES2022
	t.transform_initializers = t.transform_initializers_using_set || t.transform_initializers_using_define
	t.transform_private_elements_or_class_static_blocks = t.language_version < .ES2022
	t.transform_auto_accessors = t.language_version < .ESNext ? .True : !t.use_define_for_class_fields ? .Maybe : .False
	t.transform_this_in_static_initializers = t.language_version < .ES2022
	t.transform_super_in_static_initializers = t.transform_this_in_static_initializers && t.language_version >= .ES2015
	t.transform_anything = t.transform_initializers || t.transform_private_elements_or_class_static_blocks || t.transform_auto_accessors == .True
	add_substitute_hook(ctx, cf_on_substitute_node, t)
	add_emit_hook(ctx, cf_on_emit_node, t)
	return t
}

transform_class_fields_source_file :: proc(t: ^CF, node: ^Node) -> ^Node {
	if node.data.(ast.Source_File_Data).file.is_declaration_file { return node }
	t.lex = nil
	t.transform_private_static_elements_in_file = .Transform_Private_Static_Elements in ast.get_internal_emit_flags(node)
	if !t.transform_anything && !t.transform_private_static_elements_in_file { return node }
	visited := visit_each_child(node, cfv(t), t.ctx)
	ast.add_emit_helpers(visited, read_emit_helpers(t.ctx)[:])
	return visited
}

// ---------------------------------------------------------------------------
// Small utilities

has_static_modifier :: proc(n: ^Node) -> bool { return ast.has_syntactic_modifier(n, .Static) }

// is_static_element: TS isStatic (static class element or class static block).
is_static_element :: proc(n: ^Node) -> bool {
	return n.kind == .Class_Static_Block_Declaration || ast.is_class_element(n) && has_static_modifier(n)
}

is_private_identifier_property_access :: proc(n: ^Node) -> bool {
	return n != nil && n.kind == .Property_Access_Expression && n.data.(ast.Access).name.kind == .Private_Identifier
}

is_super_property_node :: proc(n: ^Node) -> bool {
	return n != nil && (n.kind == .Property_Access_Expression || n.kind == .Element_Access_Expression) && n.data.(ast.Access).expression.kind == .Super_Keyword
}

is_this_property_node :: proc(n: ^Node) -> bool {
	return n != nil && (n.kind == .Property_Access_Expression || n.kind == .Element_Access_Expression) && n.data.(ast.Access).expression.kind == .This_Keyword
}

is_static_property_declaration_or_class_static_block :: proc(n: ^Node) -> bool {
	return n.kind == .Class_Static_Block_Declaration || n.kind == .Property_Declaration && has_static_modifier(n)
}

is_accessor_node :: proc(n: ^Node) -> bool { return n.kind == .Get_Accessor || n.kind == .Set_Accessor }

is_method_or_accessor :: proc(n: ^Node) -> bool { return n.kind == .Method_Declaration || is_accessor_node(n) }

is_non_static_method_or_accessor_with_private_name :: proc(m: ^Node) -> bool {
	if is_static_element(m) { return false }
	if !is_method_or_accessor(m) && !ast.is_auto_accessor_property_declaration(m) { return false }
	name := ast.get_name_of_declaration(m)
	return name != nil && name.kind == .Private_Identifier
}

get_static_properties_and_class_static_block :: proc(node: ^Node) -> [dynamic]^Node {
	r := make([dynamic]^Node)
	for m in class_members_of(node) {
		if is_static_property_declaration_or_class_static_block(m) { append(&r, m) }
	}
	return r
}

get_properties :: proc(node: ^Node, require_initializer, static_: bool) -> [dynamic]^Node {
	r := make([dynamic]^Node)
	for m in class_members_of(node) {
		if m.kind != .Property_Declaration { continue }
		if (m.data.(ast.Variable_Like).initializer != nil || !require_initializer) && has_static_modifier(m) == static_ { append(&r, m) }
	}
	return r
}

is_initialized_property :: proc(m: ^Node) -> bool {
	return m.kind == .Property_Declaration && m.data.(ast.Variable_Like).initializer != nil
}

is_private_identifier_in_expression :: proc(n: ^Node) -> bool {
	b := n.data.(ast.Binary)
	return b.left.kind == .Private_Identifier && b.operator_token.kind == .In_Keyword
}

is_reserved_private_name :: proc(n: ^Node) -> bool {
	return !ast.is_generated_private_identifier(n) && ast.identifier_text(n) == "#constructor"
}

// create_member_access_for_property_name: TS createMemberAccessForPropertyName.
create_member_access_for_property_name :: proc(target, member_name: ^Node, location: ^Node = nil) -> ^Node {
	if member_name.kind == .Computed_Property_Name {
		return ef.set_text_range(ef.create_element_access(target, member_name.data.(ast.Single).child), location)
	}
	e := ef.is_member_name(member_name) ? ef.create_property_access(target, member_name) : ef.create_element_access(target, member_name)
	ef.set_text_range(e, member_name)
	ast.add_emit_flags(e, {.No_Nested_Source_Maps})
	return e
}

// expand_pre_or_postfix_increment_or_decrement_expression: TS utility of the same name.
expand_pre_or_postfix_increment_or_decrement_expression :: proc(ctx: ^Context, node: ^Node, expression_in: ^Node, result_variable: ^Node) -> ^Node {
	d := node.data.(ast.Single)
	temp := create_temp_variable(ctx)
	expression := ef.set_text_range(ef.create_assignment(temp, expression_in), d.child)
	operation := node.kind == .Prefix_Unary_Expression ? ef.create_prefix_unary(d.op, temp) : ef.create_postfix_unary(temp, d.op)
	ef.set_text_range(operation, node)
	if result_variable != nil {
		operation = ef.set_text_range(ef.create_assignment(result_variable, operation), node)
	}
	expression = ef.set_text_range(ef.create_comma(expression, operation), node)
	if node.kind == .Postfix_Unary_Expression {
		expression = ef.set_text_range(ef.create_comma(expression, temp), node)
	}
	return expression
}

// flatten_comma_list: TS flattenCommaList.
flatten_comma_list :: proc(node: ^Node, out: ^[dynamic]^Node) {
	if node.kind == .Parenthesized_Expression && .Synthesized in node.flags && node.emit_node == nil {
		flatten_comma_list(node.data.(ast.Single).child, out)
	} else if node.kind == .Binary_Expression && node.data.(ast.Binary).operator_token.kind == .Comma_Token {
		b := node.data.(ast.Binary)
		flatten_comma_list(b.left, out)
		flatten_comma_list(b.right, out)
	} else if node.kind == .Comma_List_Expression {
		for c in list_nodes(node.data.(ast.List_Node).list) { flatten_comma_list(c, out) }
	} else {
		append(out, node)
	}
}

// find_computed_property_name_cache_assignment: TS findComputedPropertyNameCacheAssignment.
find_computed_property_name_cache_assignment :: proc(name: ^Node) -> ^Node {
	node := name.data.(ast.Single).child
	for {
		node = ef.skip_outer_expressions(node)
		if node.kind == .Comma_List_Expression {
			l := list_nodes(node.data.(ast.List_Node).list)
			node = l[len(l) - 1]
			continue
		}
		if node.kind == .Binary_Expression && node.data.(ast.Binary).operator_token.kind == .Comma_Token {
			node = node.data.(ast.Binary).right
			continue
		}
		if is_assignment_expression_eq(node) && ast.is_generated_identifier(node.data.(ast.Binary).left) { return node }
		break
	}
	return nil
}

// should_be_captured_in_temp_variable / create_call_binding: TS factory createCallBinding.
@(private = "file")
should_be_captured_in_temp_variable :: proc(node: ^Node, cache_identifiers: bool) -> bool {
	target := ast.skip_parentheses(node)
	#partial switch target.kind {
	case .Identifier: return cache_identifiers
	case .This_Keyword, .Numeric_Literal, .Big_Int_Literal, .String_Literal: return false
	case .Array_Literal_Expression: return ast.list_len(target.data.(ast.List_Node).list) != 0
	case .Object_Literal_Expression: return ast.list_len(target.data.(ast.List_Node).list) > 0
	}
	return true
}

create_call_binding :: proc(ctx: ^Context, expression: ^Node, language_version: core.Script_Target, cache_identifiers := false) -> (this_arg: ^Node, target: ^Node) {
	callee := ef.skip_outer_expressions(expression, ef.OUTER_ALL)
	if is_super_property_node(callee) {
		return ef.create_this(), callee
	}
	if callee.kind == .Super_Keyword {
		if language_version < .ES2015 { return ef.create_this(), ef.set_text_range(ef.create_identifier("_super"), callee) }
		return ef.create_this(), callee
	}
	if .Helper_Name in ast.get_emit_flags(callee) {
		return ef.create_void_zero(), ef.parenthesize_left_side_of_access(callee, .Unknown)
	}
	if callee.kind == .Property_Access_Expression || callee.kind == .Element_Access_Expression {
		d := callee.data.(ast.Access)
		if should_be_captured_in_temp_variable(d.expression, cache_identifiers) {
			this_arg = create_temp_variable(ctx)
			assign := ef.set_text_range(ef.create_assignment(this_arg, d.expression), d.expression)
			target = callee.kind == .Property_Access_Expression ? ef.create_property_access(assign, d.name) : ef.create_element_access(assign, d.name)
			ef.set_text_range(target, callee)
			return
		}
		return d.expression, callee
	}
	return ef.create_void_zero(), ef.parenthesize_left_side_of_access(expression, .Unknown)
}

create_property_descriptor_value :: proc(value: ^Node) -> ^Node {
	ps := make([dynamic]^Node)
	append(&ps, ef.create_property_assignment(ef.create_identifier("enumerable"), ef.create_true()))
	append(&ps, ef.create_property_assignment(ef.create_identifier("configurable"), ef.create_true()))
	append(&ps, ef.create_property_assignment(ef.create_identifier("writable"), ef.create_true()))
	append(&ps, ef.create_property_assignment(ef.create_identifier("value"), value))
	return ef.create_object_literal(ef.list_of(ps), true)
}

create_get_accessor_declaration :: proc(modifiers: ^List, name: ^Node, parameters: ^List, body: ^Node) -> ^Node {
	return ef.create_node(.Get_Accessor, ast.Function_Like{modifiers = modifiers, name = name, parameters = parameters != nil ? parameters : ef.create_node_array(nil), body = body})
}

create_set_accessor_declaration :: proc(modifiers: ^List, name: ^Node, parameters: ^List, body: ^Node) -> ^Node {
	return ef.create_node(.Set_Accessor, ast.Function_Like{modifiers = modifiers, name = name, parameters = parameters, body = body})
}

// create_assignment_target_wrapper: TS factory createAssignmentTargetWrapper.
create_assignment_target_wrapper :: proc(param_name: ^Node, expression: ^Node) -> ^Node {
	setter := create_set_accessor_declaration(nil, ef.create_identifier("value"), ef.list1(ef.create_parameter(nil, nil, param_name)), ef.create_block(ef.list1(ef.create_expression_statement(expression))))
	obj := ef.create_object_literal(ef.list1(setter))
	return ef.create_property_access_name(ef.create_parenthesized_expression(obj), "value")
}

// create_modifiers_from_modifier_flags: TS factory createModifiersFromModifierFlags.
create_modifiers_from_modifiers :: proc(modifiers: ^List) -> ^List {
	if modifiers == nil { return nil }
	ORDER :: [?]Kind{.Export_Keyword, .Declare_Keyword, .Default_Keyword, .Const_Keyword, .Public_Keyword, .Private_Keyword, .Protected_Keyword, .Abstract_Keyword, .Static_Keyword, .Override_Keyword, .Readonly_Keyword, .Accessor_Keyword, .Async_Keyword, .In_Keyword, .Out_Keyword}
	r := make([dynamic]^Node)
	for k in ORDER {
		for m in modifiers.nodes {
			if m.kind == k { append(&r, ef.create_modifier(k)); break }
		}
	}
	if len(r) == 0 { return nil }
	return ef.list_of(r)
}

// Helper factories (TS emitHelpers createClassPrivateField*Helper).
pi_kind_text :: proc(k: PI_Kind) -> string {
	switch k {
	case .Field: return "f"
	case .Method: return "m"
	case .Accessor: return "a"
	case .Untransformed:
	}
	return ""
}

create_class_private_field_get_helper :: proc(ctx: ^Context, receiver, state: ^Node, kind: PI_Kind, f: ^Node) -> ^Node {
	request_emit_helper(ctx, &CLASS_PRIVATE_FIELD_GET_HELPER)
	args := f == nil ? ef.lists(receiver, state, ef.create_string_literal(pi_kind_text(kind))) : ef.lists(receiver, state, ef.create_string_literal(pi_kind_text(kind)), f)
	return ef.create_call(get_unscoped_helper_name("__classPrivateFieldGet"), nil, args)
}

create_class_private_field_set_helper :: proc(ctx: ^Context, receiver, state, value: ^Node, kind: PI_Kind, f: ^Node) -> ^Node {
	request_emit_helper(ctx, &CLASS_PRIVATE_FIELD_SET_HELPER)
	args := f == nil ? ef.lists(receiver, state, value, ef.create_string_literal(pi_kind_text(kind))) : ef.lists(receiver, state, value, ef.create_string_literal(pi_kind_text(kind)), f)
	return ef.create_call(get_unscoped_helper_name("__classPrivateFieldSet"), nil, args)
}

create_class_private_field_in_helper :: proc(ctx: ^Context, state, receiver: ^Node) -> ^Node {
	request_emit_helper(ctx, &CLASS_PRIVATE_FIELD_IN_HELPER)
	return ef.create_call(get_unscoped_helper_name("__classPrivateFieldIn"), nil, ef.lists(state, receiver))
}

// ---------------------------------------------------------------------------
// Visitors

cfv :: proc(t: ^CF) -> Visitor { return Visitor{cf_visitor, t} }
@(private = "file")
cf_discarded :: proc(t: ^CF) -> Visitor { return Visitor{cf_discarded_value_visitor, t} }
cf_class_element_v :: proc(t: ^CF) -> Visitor { return Visitor{cf_class_element_visitor, t} }
cf_modifier_v :: proc(t: ^CF) -> Visitor { return Visitor{cf_modifier_visitor, t} }
cf_property_name_v :: proc(t: ^CF) -> Visitor { return Visitor{cf_property_name_visitor, t} }
cf_heritage_v :: proc(t: ^CF) -> Visitor { return Visitor{cf_heritage_clause_visitor, t} }

cf_modifier_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^CF)user
	if node.kind == .Accessor_Keyword { return should_transform_auto_accessors_in_current_class(t) ? nil : node }
	return is_modifier(node) ? node : nil
}

cf_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^CF)user
	if ast.get_transform_flags(node) & (ast.TF_CONTAINS_CLASS_FIELDS | ast.TF_CONTAINS_LEXICAL_THIS_OR_SUPER) == 0 { return node }
	#partial switch node.kind {
	case .Class_Declaration: return visit_class_declaration_cf(t, node)
	case .Class_Expression: return visit_class_expression_cf(t, node)
	case .Property_Assignment, .Variable_Declaration, .Parameter, .Binding_Element:
		n := node
		if is_named_evaluation(n, is_anonymous_class_needing_assigned_name, t) { n = transform_named_evaluation(t.ctx, n) }
		return visit_each_child(n, cfv(t), t.ctx)
	case .Variable_Statement:
		saved := t.pending_statements
		pending := make([dynamic]^Node)
		t.pending_statements = &pending
		visited := visit_each_child(node, cfv(t), t.ctx)
		t.pending_statements = saved
		if len(pending) > 0 {
			r := make([dynamic]^Node)
			append(&r, visited)
			append(&r, ..pending[:])
			return many(r)
		}
		return visited
	case .Export_Assignment:
		n := node
		if is_named_evaluation(n, is_anonymous_class_needing_assigned_name, t) {
			n = transform_named_evaluation(t.ctx, n, true, n.data.(ast.Statement_Like).is_export_equals ? "" : "default")
		}
		return visit_each_child(n, cfv(t), t.ctx)
	case .Private_Identifier:
		if !t.transform_private_elements_or_class_static_blocks { return node }
		if node.parent != nil && ast.is_statement(node.parent) { return node }
		return ast.set_original_node(ef.create_identifier(""), node)
	case .Property_Access_Expression: return visit_property_access_expression_cf(t, node)
	case .Element_Access_Expression: return visit_element_access_expression_cf(t, node)
	case .Prefix_Unary_Expression, .Postfix_Unary_Expression: return visit_pre_or_postfix_unary_cf(t, node, false)
	case .Binary_Expression: return visit_binary_expression_cf(t, node, false)
	case .Parenthesized_Expression: return visit_parenthesized_expression_cf(t, node, false)
	case .Call_Expression: return visit_call_expression_cf(t, node)
	case .Expression_Statement:
		return ef.update_node(node, ast.Single{child = visit_node(node.data.(ast.Single).child, cf_discarded(t))})
	case .Tagged_Template_Expression: return visit_tagged_template_cf(t, node)
	case .For_Statement:
		d := node.data.(ast.For_Like)
		nd := d
		nd.initializer = visit_node(d.initializer, cf_discarded(t))
		nd.condition = visit_node(d.condition, cfv(t))
		nd.incrementor = visit_node(d.incrementor, cf_discarded(t))
		nd.statement = visit_iteration_body(d.statement, cfv(t), t.ctx)
		return ef.update_node(node, nd)
	case .This_Keyword: return visit_this_expression_cf(t, node)
	case .Function_Declaration, .Function_Expression:
		saved := t.current_class_element
		t.current_class_element = nil
		r := visit_each_child(node, cfv(t), t.ctx)
		t.current_class_element = saved
		return r
	case .Constructor, .Method_Declaration, .Get_Accessor, .Set_Accessor:
		saved := t.current_class_element
		t.current_class_element = node
		r := visit_each_child(node, cfv(t), t.ctx)
		t.current_class_element = saved
		return r
	}
	return visit_each_child(node, cfv(t), t.ctx)
}

cf_discarded_value_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^CF)user
	#partial switch node.kind {
	case .Prefix_Unary_Expression, .Postfix_Unary_Expression: return visit_pre_or_postfix_unary_cf(t, node, true)
	case .Binary_Expression: return visit_binary_expression_cf(t, node, true)
	case .Comma_List_Expression: return visit_comma_list_expression_cf(t, node, true)
	case .Parenthesized_Expression: return visit_parenthesized_expression_cf(t, node, true)
	}
	return cf_visitor(user, node)
}

cf_heritage_clause_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^CF)user
	#partial switch node.kind {
	case .Heritage_Clause: return visit_each_child(node, cf_heritage_v(t), t.ctx)
	case .Expression_With_Type_Arguments: return visit_expression_with_type_arguments_in_heritage_clause_cf(t, node)
	}
	return cf_visitor(user, node)
}

cf_assignment_target_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^CF)user
	if node.kind == .Object_Literal_Expression || node.kind == .Array_Literal_Expression { return visit_assignment_pattern_cf(t, node) }
	return cf_visitor(user, node)
}

cf_class_element_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^CF)user
	#partial switch node.kind {
	case .Constructor, .Get_Accessor, .Set_Accessor, .Method_Declaration, .Property_Declaration, .Class_Static_Block_Declaration:
		saved := t.current_class_element
		t.current_class_element = node
		r: ^Node
		#partial switch node.kind {
		case .Constructor:
			r = t.current_class_container != nil ? transform_constructor_cf(t, node, t.current_class_container) : visit_each_child(node, cfv(t), t.ctx)
		case .Property_Declaration:
			r = visit_property_declaration_cf(t, node)
		case .Class_Static_Block_Declaration:
			r = t.transform_private_elements_or_class_static_blocks ? nil : visit_each_child(node, cfv(t), t.ctx)
		case:
			r = visit_method_or_accessor_declaration_cf(t, node)
		}
		t.current_class_element = saved
		return r
	case .Computed_Property_Name:
		return visit_computed_property_name_cf(t, node)
	case .Semicolon_Class_Element:
		return node
	}
	if is_modifier_like(node) { return cf_modifier_visitor(user, node) }
	return cf_visitor(user, node)
}

is_modifier_like :: proc(n: ^Node) -> bool { return is_modifier(n) || n.kind == .Decorator }

cf_property_name_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^CF)user
	if node.kind == .Computed_Property_Name { return visit_computed_property_name_cf(t, node) }
	return cf_visitor(user, node)
}

cf_accessor_field_result_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^CF)user
	#partial switch node.kind {
	case .Property_Declaration: return transform_field_initializer_cf(t, node)
	case .Get_Accessor, .Set_Accessor: return cf_class_element_visitor(user, node)
	}
	return node
}

// ---------------------------------------------------------------------------

@(private = "file")
transform_private_identifier_in_in_expression :: proc(t: ^CF, node: ^Node) -> ^Node {
	b := node.data.(ast.Binary)
	if info := access_private_identifier_cf(t, b.left); info != nil {
		receiver := visit_node(b.right, cfv(t))
		return ast.set_original_node(create_class_private_field_in_helper(t.ctx, info.brand_check_identifier, receiver), node)
	}
	return visit_each_child(node, cfv(t), t.ctx)
}

get_pending_expressions :: proc(t: ^CF) -> ^[dynamic]^Node {
	if t.pending_expressions == nil { t.pending_expressions = make([dynamic]^Node) }
	return &t.pending_expressions
}

@(private = "file")
inject_pending_expressions :: proc(t: ^CF, expression_in: ^Node) -> ^Node {
	expression := expression_in
	if len(t.pending_expressions) > 0 {
		if expression.kind == .Parenthesized_Expression {
			append(&t.pending_expressions, expression.data.(ast.Single).child)
			expression = ef.update_node(expression, ast.Single{child = ef.inline_expressions(t.pending_expressions[:])})
		} else {
			append(&t.pending_expressions, expression)
			expression = ef.inline_expressions(t.pending_expressions[:])
		}
		t.pending_expressions = nil
	}
	return expression
}

visit_computed_property_name_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	expression := visit_node(node.data.(ast.Single).child, cfv(t))
	return ef.update_node(node, ast.Single{child = inject_pending_expressions(t, expression)})
}

should_transform_class_element_to_weak_map :: proc(t: ^CF, node: ^Node) -> bool {
	if t.transform_private_elements_or_class_static_blocks { return true }
	return has_static_modifier(node) && .Transform_Private_Static_Elements in ast.get_internal_emit_flags(node)
}

@(private = "file")
visit_method_or_accessor_declaration_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	if !ast.is_private_identifier_class_element_declaration(node) || !should_transform_class_element_to_weak_map(t, node) {
		return visit_each_child(node, cf_class_element_v(t), t.ctx)
	}
	d := node.data.(ast.Function_Like)
	info := access_private_identifier_cf(t, d.name)
	assert(info != nil, "Undeclared private name for property declaration.")
	if !info.is_valid { return node }
	function_name := get_hoisted_function_name(t, node)
	if function_name != nil {
		ms := make([dynamic]^Node)
		for m in list_nodes(d.modifiers) {
			if is_modifier(m) && m.kind != .Static_Keyword && m.kind != .Accessor_Keyword { append(&ms, m) }
		}
		fe := ef.create_function_expression(len(ms) > 0 ? ef.list_of(ms) : nil, d.asterisk_token, function_name, nil, visit_parameter_list(d.parameters, cfv(t), t.ctx), nil, visit_function_body(d.body, cfv(t), t.ctx))
		append(get_pending_expressions(t), ef.create_assignment(function_name, fe))
	}
	return nil
}

@(private = "file")
get_hoisted_function_name :: proc(t: ^CF, node: ^Node) -> ^Node {
	info := access_private_identifier_cf(t, node.data.(ast.Function_Like).name)
	#partial switch info.kind {
	case .Method: return info.method_name
	case .Accessor:
		if node.kind == .Get_Accessor { return info.getter_name }
		if node.kind == .Set_Accessor { return info.setter_name }
	}
	return nil
}

@(private = "file")
try_get_class_this :: proc(t: ^CF) -> ^Node {
	lex := get_class_lexical_environment(t)
	if lex.class_this != nil { return lex.class_this }
	if lex.class_constructor != nil { return lex.class_constructor }
	if t.current_class_container != nil { return t.current_class_container.data.(ast.Class_Like).name }
	return nil
}

@(private = "file")
transform_auto_accessor :: proc(t: ^CF, node: ^Node) -> ^Node {
	comment_range := ast.get_comment_range(node)
	smr := ast.get_source_map_range(node)
	d := node.data.(ast.Variable_Like)
	name := d.name
	getter_name, setter_name := name, name
	if name.kind == .Computed_Property_Name && !is_simple_inlineable_expression(name.data.(ast.Single).child) {
		expr := name.data.(ast.Single).child
		if cache := find_computed_property_name_cache_assignment(name); cache != nil {
			getter_name = ef.update_node(name, ast.Single{child = visit_node(expr, cfv(t))})
			setter_name = ef.update_node(name, ast.Single{child = cache.data.(ast.Binary).left})
		} else {
			temp := create_temp_variable(t.ctx)
			ast.set_source_map_range(temp, source_map_range(node_text_range(expr)))
			expression := visit_node(expr, cfv(t))
			assignment := ef.create_assignment(temp, expression)
			ast.set_source_map_range(assignment, source_map_range(node_text_range(expr)))
			getter_name = ef.update_node(name, ast.Single{child = assignment})
			setter_name = ef.update_node(name, ast.Single{child = temp})
		}
	}
	modifiers := visit_nodes(d.modifiers, cf_modifier_v(t))
	// createAccessorPropertyBackingField
	bd := d
	bd.modifiers = modifiers
	bd.name = ef.get_generated_private_name_for_node(d.name, "", "_accessor_storage")
	bd.question_token = nil
	bd.exclamation_token = nil
	bd.type = nil
	backing_field := ef.update_node(node, bd)
	ast.set_original_node(backing_field, node)
	ast.set_emit_flags(backing_field, ast.EF_NO_COMMENTS)
	ast.set_source_map_range(backing_field, smr)
	receiver: ^Node
	if is_static_element(node) {
		receiver = try_get_class_this(t)
		if receiver == nil { receiver = ef.create_this() }
	} else {
		receiver = ef.create_this()
	}
	getter := create_get_accessor_declaration(modifiers, getter_name, nil, ef.create_block(ef.list1(ef.create_return(ef.create_property_access(receiver, ef.get_generated_private_name_for_node(d.name, "", "_accessor_storage"))))))
	ast.set_original_node(getter, node)
	ast.set_comment_range(getter, comment_range)
	ast.set_source_map_range(getter, smr)
	setter_modifiers := create_modifiers_from_modifiers(modifiers)
	setter := create_set_accessor_declaration(setter_modifiers, setter_name, ef.list1(ef.create_parameter(nil, nil, ef.create_identifier("value"))),
		ef.create_block(ef.list1(ef.create_expression_statement(ef.create_assignment(ef.create_property_access(receiver, ef.get_generated_private_name_for_node(d.name, "", "_accessor_storage")), ef.create_identifier("value"))))))
	ast.set_original_node(setter, node)
	ast.set_emit_flags(setter, ast.EF_NO_COMMENTS)
	ast.set_source_map_range(setter, smr)
	r := make([dynamic]^Node)
	for m in ([]^Node{backing_field, getter, setter}) {
		if v := cf_accessor_field_result_visitor(t, m); v != nil {
			if v.kind == .Syntax_List { append(&r, ..list_nodes(v.data.(ast.List_Node).list)) } else { append(&r, v) }
		}
	}
	return many(r)
}

@(private = "file")
transform_private_field_initializer :: proc(t: ^CF, node_in: ^Node) -> ^Node {
	node := node_in
	d := node.data.(ast.Variable_Like)
	if should_transform_class_element_to_weak_map(t, node) {
		info := access_private_identifier_cf(t, d.name)
		assert(info != nil, "Undeclared private name for property declaration.")
		if !info.is_valid { return node }
		if info.is_static && !t.transform_private_elements_or_class_static_blocks {
			if statement := transform_property_or_class_static_block(t, node, ef.create_this()); statement != nil {
				return ef.create_class_static_block_declaration(ef.create_block(ef.list1(statement), true))
			}
		}
		return nil
	}
	if t.transform_initializers_using_set && !is_static_element(node) && t.lex != nil && t.lex.data != nil && .Will_Hoist_Initializers_To_Constructor in t.lex.data.facts {
		nd := d
		nd.modifiers = visit_nodes(d.modifiers, cfv(t))
		nd.question_token = nil
		nd.exclamation_token = nil
		nd.type = nil
		nd.initializer = nil
		return ef.update_node(node, nd)
	}
	if is_named_evaluation(node, is_anonymous_class_needing_assigned_name, t) {
		node = transform_named_evaluation(t.ctx, node)
		d = node.data.(ast.Variable_Like)
	}
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, cf_modifier_v(t))
	nd.name = visit_node(d.name, cf_property_name_v(t))
	nd.question_token = nil
	nd.exclamation_token = nil
	nd.type = nil
	nd.initializer = visit_node(d.initializer, cfv(t))
	return ef.update_node(node, nd)
}

@(private = "file")
transform_public_field_initializer :: proc(t: ^CF, node: ^Node) -> ^Node {
	d := node.data.(ast.Variable_Like)
	if t.transform_initializers && !ast.is_auto_accessor_property_declaration(node) {
		if expr := get_property_name_expression_if_needed(t, d.name, d.initializer != nil || t.use_define_for_class_fields); expr != nil {
			flatten_comma_list(expr, get_pending_expressions(t))
		}
		if is_static_element(node) && !t.transform_private_elements_or_class_static_blocks {
			if initializer_statement := transform_property_or_class_static_block(t, node, ef.create_this()); initializer_statement != nil {
				static_block := ef.create_class_static_block_declaration(ef.create_block(ef.list1(initializer_statement)))
				ast.set_original_node(static_block, node)
				ast.set_comment_range(static_block, node_text_range(node))
				ast.set_comment_range(initializer_statement, {-1, -1})
				clear_synthetic_comments(initializer_statement)
				return static_block
			}
		}
		return nil
	}
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, cf_modifier_v(t))
	nd.name = visit_node(d.name, cf_property_name_v(t))
	nd.question_token = nil
	nd.exclamation_token = nil
	nd.type = nil
	nd.initializer = visit_node(d.initializer, cfv(t))
	return ef.update_node(node, nd)
}

transform_field_initializer_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	if ast.is_private_identifier_class_element_declaration(node) { return transform_private_field_initializer(t, node) }
	return transform_public_field_initializer(t, node)
}

should_transform_auto_accessors_in_current_class :: proc(t: ^CF) -> bool {
	return t.transform_auto_accessors == .True ||
		t.transform_auto_accessors == .Maybe && t.lex != nil && t.lex.data != nil && .Will_Hoist_Initializers_To_Constructor in t.lex.data.facts
}

@(private = "file")
visit_property_declaration_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	if ast.is_auto_accessor_property_declaration(node) && (should_transform_auto_accessors_in_current_class(t) ||
		   has_static_modifier(node) && .Transform_Private_Static_Elements in ast.get_internal_emit_flags(node)) {
		return transform_auto_accessor(t, node)
	}
	return transform_field_initializer_cf(t, node)
}

@(private = "file")
should_force_dynamic_this :: proc(t: ^CF) -> bool {
	e := t.current_class_element
	return e != nil && has_static_modifier(e) && is_accessor_node(e) && ast.is_auto_accessor_property_declaration(ast.get_original_node(e))
}

@(private = "file")
ensure_dynamic_this_if_needed :: proc(t: ^CF, node: ^Node) {
	if should_force_dynamic_this(t) {
		inner := ef.skip_outer_expressions(node)
		if inner.kind == .This_Keyword { t.no_substitution[inner] = true }
	}
}

@(private = "file")
create_private_identifier_access :: proc(t: ^CF, info: ^Private_Identifier_Info, receiver_in: ^Node) -> ^Node {
	receiver := visit_node(receiver_in, cfv(t))
	ensure_dynamic_this_if_needed(t, receiver)
	return create_private_identifier_access_helper(t, info, receiver)
}

@(private = "file")
create_private_identifier_access_helper :: proc(t: ^CF, info: ^Private_Identifier_Info, receiver: ^Node) -> ^Node {
	ast.set_comment_range(receiver, {-1, receiver.end})
	switch info.kind {
	case .Accessor: return create_class_private_field_get_helper(t.ctx, receiver, info.brand_check_identifier, info.kind, info.getter_name)
	case .Method: return create_class_private_field_get_helper(t.ctx, receiver, info.brand_check_identifier, info.kind, info.method_name)
	case .Field: return create_class_private_field_get_helper(t.ctx, receiver, info.brand_check_identifier, info.kind, info.is_static ? info.variable_name : nil)
	case .Untransformed: panic("Access helpers should not be created for untransformed private elements")
	}
	return nil
}

@(private = "file")
super_info :: proc(t: ^CF) -> (data: ^CF_Class_Lex, ok: bool) {
	if !t.transform_super_in_static_initializers || t.current_class_element == nil { return nil, false }
	if !is_static_property_declaration_or_class_static_block(t.current_class_element) { return nil, false }
	if t.lex == nil || t.lex.data == nil { return nil, false }
	return t.lex.data, true
}

@(private = "file")
visit_property_access_expression_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	d := node.data.(ast.Access)
	if d.name.kind == .Private_Identifier {
		if info := access_private_identifier_cf(t, d.name); info != nil {
			return ef.set_text_range(ast.set_original_node(create_private_identifier_access(t, info, d.expression), node), node)
		}
	}
	if is_super_property_node(node) && d.name.kind == .Identifier {
		if data, ok := super_info(t); ok {
			if .Class_Was_Decorated in data.facts { return visit_invalid_super_property(t, node) }
			if data.class_constructor != nil && data.super_class_reference != nil {
				sp := ef.create_reflect_get_call(data.super_class_reference, ef.create_string_literal_from_node(d.name), data.class_constructor)
				ast.set_original_node(sp, d.expression)
				ef.set_text_range(sp, d.expression)
				return sp
			}
		}
	}
	return visit_each_child(node, cfv(t), t.ctx)
}

@(private = "file")
visit_element_access_expression_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	d := node.data.(ast.Access)
	if is_super_property_node(node) {
		if data, ok := super_info(t); ok {
			if .Class_Was_Decorated in data.facts { return visit_invalid_super_property(t, node) }
			if data.class_constructor != nil && data.super_class_reference != nil {
				sp := ef.create_reflect_get_call(data.super_class_reference, visit_node(d.name, cfv(t)), data.class_constructor)
				ast.set_original_node(sp, d.expression)
				ef.set_text_range(sp, d.expression)
				return sp
			}
		}
	}
	return visit_each_child(node, cfv(t), t.ctx)
}

@(private = "file")
visit_pre_or_postfix_unary_cf :: proc(t: ^CF, node: ^Node, discarded: bool) -> ^Node {
	d := node.data.(ast.Single)
	if d.op == .Plus_Plus_Token || d.op == .Minus_Minus_Token {
		operand := ast.skip_parentheses(d.child)
		if is_private_identifier_property_access(operand) {
			od := operand.data.(ast.Access)
			if info := access_private_identifier_cf(t, od.name); info != nil {
				receiver := visit_node(od.expression, cfv(t))
				ensure_dynamic_this_if_needed(t, receiver)
				read_expression, initialize_expression := create_copiable_receiver_expr(t, receiver)
				expression := create_private_identifier_access(t, info, read_expression)
				temp: ^Node
				if node.kind != .Prefix_Unary_Expression && !discarded { temp = create_temp_variable(t.ctx) }
				expression = expand_pre_or_postfix_increment_or_decrement_expression(t.ctx, node, expression, temp)
				expression = create_private_identifier_assignment(t, info, initialize_expression != nil ? initialize_expression : read_expression, expression, .Equals_Token)
				ast.set_original_node(expression, node)
				ef.set_text_range(expression, node)
				if temp != nil {
					expression = ef.set_text_range(ef.create_comma(expression, temp), node)
				}
				return expression
			}
		} else if is_super_property_node(operand) {
			if data, ok := super_info(t); ok {
				od := operand.data.(ast.Access)
				if .Class_Was_Decorated in data.facts {
					expression := visit_invalid_super_property(t, operand)
					return ef.update_node(node, ast.Single{child = expression, op = d.op})
				}
				if data.class_constructor != nil && data.super_class_reference != nil {
					setter_name, getter_name: ^Node
					if operand.kind == .Property_Access_Expression {
						if od.name.kind == .Identifier {
							getter_name = ef.create_string_literal_from_node(od.name)
							setter_name = getter_name
						}
					} else if is_simple_inlineable_expression(od.name) {
						getter_name = od.name
						setter_name = od.name
					} else {
						getter_name = create_temp_variable(t.ctx)
						setter_name = ef.create_assignment(getter_name, visit_node(od.name, cfv(t)))
					}
					if setter_name != nil && getter_name != nil {
						expression := ef.set_text_range(ef.create_reflect_get_call(data.super_class_reference, getter_name, data.class_constructor), operand)
						temp: ^Node
						if !discarded { temp = create_temp_variable(t.ctx) }
						expression = expand_pre_or_postfix_increment_or_decrement_expression(t.ctx, node, expression, temp)
						expression = ef.create_reflect_set_call(data.super_class_reference, setter_name, expression, data.class_constructor)
						ast.set_original_node(expression, node)
						ef.set_text_range(expression, node)
						if temp != nil {
							expression = ef.set_text_range(ef.create_comma(expression, temp), node)
						}
						return expression
					}
				}
			}
		}
	}
	return visit_each_child(node, cfv(t), t.ctx)
}

@(private = "file")
create_copiable_receiver_expr :: proc(t: ^CF, receiver: ^Node) -> (read_expression: ^Node, initialize_expression: ^Node) {
	clone := .Synthesized in receiver.flags ? receiver : ef.clone_node(receiver)
	if receiver.kind == .This_Keyword && t.no_substitution[receiver] { t.no_substitution[clone] = true }
	if is_simple_inlineable_expression(receiver) { return clone, nil }
	read_expression = create_temp_variable(t.ctx)
	initialize_expression = ef.create_assignment(read_expression, clone)
	return
}

@(private = "file")
visit_call_expression_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	d := node.data.(ast.Call)
	if is_private_identifier_property_access(d.expression) && access_private_identifier_cf(t, d.expression.data.(ast.Access).name) != nil {
		this_arg, target := create_call_binding(t.ctx, d.expression, t.language_version)
		args := make([dynamic]^Node)
		append(&args, visit_node(this_arg, cfv(t)))
		append(&args, ..list_nodes(visit_nodes(d.arguments, cfv(t))))
		nd := d
		if .Optional_Chain in node.flags {
			nd.expression = ef.create_property_access_chain(visit_node(target, cfv(t)), d.question_dot_token, ef.create_identifier("call"))
			nd.question_dot_token = nil
		} else {
			nd.expression = ef.create_property_access_name(visit_node(target, cfv(t)), "call")
		}
		nd.type_arguments = nil
		nd.arguments = ef.list_of(args)
		return ef.update_node(node, nd)
	}
	if is_super_property_node(d.expression) {
		if data, ok := super_info(t); ok && data.class_constructor != nil {
			invocation := ef.create_function_call_call(visit_node(d.expression, cfv(t)), data.class_constructor, list_nodes(visit_nodes(d.arguments, cfv(t))))
			ast.set_original_node(invocation, node)
			ef.set_text_range(invocation, node)
			return invocation
		}
	}
	return visit_each_child(node, cfv(t), t.ctx)
}

@(private = "file")
visit_tagged_template_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	d := node.data.(ast.Tagged_Template)
	if is_private_identifier_property_access(d.tag) && access_private_identifier_cf(t, d.tag.data.(ast.Access).name) != nil {
		this_arg, target := create_call_binding(t.ctx, d.tag, t.language_version)
		nd := d
		nd.tag = ef.create_call(ef.create_property_access_name(visit_node(target, cfv(t)), "bind"), nil, ef.list1(visit_node(this_arg, cfv(t))))
		nd.type_arguments = nil
		nd.template = visit_node(d.template, cfv(t))
		return ef.update_node(node, nd)
	}
	if is_super_property_node(d.tag) {
		if data, ok := super_info(t); ok && data.class_constructor != nil {
			invocation := ef.create_call(ef.create_property_access_name(visit_node(d.tag, cfv(t)), "bind"), nil, ef.list1(data.class_constructor))
			ast.set_original_node(invocation, node)
			ef.set_text_range(invocation, node)
			nd := d
			nd.tag = invocation
			nd.type_arguments = nil
			nd.template = visit_node(d.template, cfv(t))
			return ef.update_node(node, nd)
		}
	}
	return visit_each_child(node, cfv(t), t.ctx)
}

transform_class_static_block_declaration_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	if t.lex != nil { t.lex_map[ast.get_original_node(node)] = t.lex }
	if t.transform_private_elements_or_class_static_blocks {
		if is_class_this_assignment_block(node) {
			result := visit_node(single_statement_of_static_block(node).data.(ast.Single).child, cfv(t))
			if is_assignment_expression_eq(result) && result.data.(ast.Binary).left == result.data.(ast.Binary).right { return nil }
			return result
		}
		if is_class_named_evaluation_helper_block(node) {
			return visit_node(single_statement_of_static_block(node).data.(ast.Single).child, cfv(t))
		}
		start_lexical_environment(t.ctx)
		saved := t.current_class_element
		t.current_class_element = node
		statements := visit_nodes(statements_of(node.data.(ast.Function_Like).body), cfv(t))
		t.current_class_element = saved
		merged := ef.merge_lexical_environment(list_nodes(statements), end_lexical_environment(t.ctx)[:])
		body_list := ef.set_list_range(ef.list_of(merged), statements)
		iife := ef.create_call(ef.create_parenthesized_expression(ef.create_arrow_function(nil, nil, nil, nil, ef.create_block(body_list, true))), nil, nil)
		callee := ast.skip_parentheses(iife.data.(ast.Call).expression)
		ast.set_original_node(callee, node)
		ast.add_emit_flags(callee, {.Advise_On_Emit_Node})
		ast.set_original_node(iife, node)
		ef.set_text_range(iife, node)
		return iife
	}
	return nil
}

is_anonymous_class_needing_assigned_name :: proc(user: rawptr, node: ^Node) -> bool {
	t := cast(^CF)user
	if node.kind == .Class_Expression && node.data.(ast.Class_Like).name == nil {
		statics := get_static_properties_and_class_static_block(node)
		for s in statics { if is_class_named_evaluation_helper_block(s) { return false } }
		// NOTE: TS tests `getInternalEmitFlags(node) && TransformPrivateStaticElements` (always truthy when any flag is set).
		if !(t.transform_private_elements_or_class_static_blocks || ast.get_internal_emit_flags(node) != {}) { return false }
		for s in statics {
			if s.kind == .Class_Static_Block_Declaration || ast.is_private_identifier_class_element_declaration(s) || t.transform_initializers && is_initialized_property(s) { return true }
		}
	}
	return false
}

@(private = "file")
visit_binary_expression_cf :: proc(t: ^CF, node_in: ^Node, discarded: bool) -> ^Node {
	node := node_in
	if ast.is_destructuring_assignment(node) {
		saved := t.pending_expressions
		t.pending_expressions = nil
		b := node.data.(ast.Binary)
		nb := b
		nb.left = visit_node(b.left, Visitor{cf_assignment_target_visitor, t})
		nb.right = visit_node(b.right, cfv(t))
		node = ef.update_node(node, nb)
		expr := node
		if len(t.pending_expressions) > 0 {
			append(&t.pending_expressions, node)
			expr = ef.inline_expressions(t.pending_expressions[:])
		}
		t.pending_expressions = saved
		return expr
	}
	if is_assignment_expression_any(node) {
		if is_named_evaluation(node, is_anonymous_class_needing_assigned_name, t) {
			node = transform_named_evaluation(t.ctx, node)
		}
		b := node.data.(ast.Binary)
		left := ef.skip_outer_expressions(b.left, ef.OUTER_PARTIALLY_EMITTED | ef.OUTER_PARENTHESES)
		if is_private_identifier_property_access(left) {
			if info := access_private_identifier_cf(t, left.data.(ast.Access).name); info != nil {
				return ef.set_text_range(ast.set_original_node(create_private_identifier_assignment(t, info, left.data.(ast.Access).expression, b.right, b.operator_token.kind), node), node)
			}
		} else if is_super_property_node(b.left) {
			if data, ok := super_info(t); ok {
				ld := b.left.data.(ast.Access)
				if .Class_Was_Decorated in data.facts {
					nb := b
					nb.left = visit_invalid_super_property(t, b.left)
					nb.right = visit_node(b.right, cfv(t))
					return ef.update_node(node, nb)
				}
				if data.class_constructor != nil && data.super_class_reference != nil {
					setter_name: ^Node
					if b.left.kind == .Element_Access_Expression {
						setter_name = visit_node(ld.name, cfv(t))
					} else if ld.name.kind == .Identifier {
						setter_name = ef.create_string_literal_from_node(ld.name)
					}
					if setter_name != nil {
						expression := visit_node(b.right, cfv(t))
						op := b.operator_token.kind
						if checker.is_compound_assignment(op) {
							getter_name := setter_name
							if !is_simple_inlineable_expression(setter_name) {
								getter_name = create_temp_variable(t.ctx)
								setter_name = ef.create_assignment(getter_name, setter_name)
							}
							spg := ef.create_reflect_get_call(data.super_class_reference, getter_name, data.class_constructor)
							ast.set_original_node(spg, b.left)
							ef.set_text_range(spg, b.left)
							expression = ef.set_text_range(ef.create_binary(spg, get_non_assignment_operator_for_compound_assignment(op), expression), node)
						}
						temp: ^Node
						if !discarded { temp = create_temp_variable(t.ctx) }
						if temp != nil {
							expression = ef.create_assignment(temp, expression)
							ef.set_text_range(temp, node)
						}
						expression = ef.create_reflect_set_call(data.super_class_reference, setter_name, expression, data.class_constructor)
						ast.set_original_node(expression, node)
						ef.set_text_range(expression, node)
						if temp != nil {
							expression = ef.set_text_range(ef.create_comma(expression, temp), node)
						}
						return expression
					}
				}
			}
		}
	}
	if is_private_identifier_in_expression(node) { return transform_private_identifier_in_in_expression(t, node) }
	return visit_each_child(node, cfv(t), t.ctx)
}

@(private = "file")
visit_comma_list_expression_cf :: proc(t: ^CF, node: ^Node, discarded: bool) -> ^Node {
	d := node.data.(ast.List_Node)
	elements := list_nodes(d.list)
	out := make([dynamic]^Node)
	changed := false
	for e, i in elements {
		v := (discarded || i < len(elements) - 1) ? cf_discarded(t) : cfv(t)
		r := visit_node(e, v)
		if r != e { changed = true }
		if r != nil { append(&out, r) }
	}
	if !changed { return node }
	nd := d
	nd.list = ef.set_list_range(ef.list_of(out), d.list)
	return ef.update_node(node, nd)
}

@(private = "file")
visit_parenthesized_expression_cf :: proc(t: ^CF, node: ^Node, discarded: bool) -> ^Node {
	d := node.data.(ast.Single)
	nd := d
	nd.child = visit_node(d.child, discarded ? cf_discarded(t) : cfv(t))
	return ef.update_node(node, nd)
}

create_private_identifier_assignment :: proc(t: ^CF, info: ^Private_Identifier_Info, receiver_in, right_in: ^Node, operator: Kind) -> ^Node {
	receiver := visit_node(receiver_in, cfv(t))
	right := visit_node(right_in, cfv(t))
	ensure_dynamic_this_if_needed(t, receiver)
	if checker.is_compound_assignment(operator) {
		read_expression, initialize_expression := create_copiable_receiver_expr(t, receiver)
		receiver = initialize_expression != nil ? initialize_expression : read_expression
		right = ef.create_binary(create_private_identifier_access_helper(t, info, read_expression), get_non_assignment_operator_for_compound_assignment(operator), right)
	}
	ast.set_comment_range(receiver, {-1, receiver.end})
	switch info.kind {
	case .Accessor: return create_class_private_field_set_helper(t.ctx, receiver, info.brand_check_identifier, right, info.kind, info.setter_name)
	case .Method: return create_class_private_field_set_helper(t.ctx, receiver, info.brand_check_identifier, right, info.kind, nil)
	case .Field: return create_class_private_field_set_helper(t.ctx, receiver, info.brand_check_identifier, right, info.kind, info.is_static ? info.variable_name : nil)
	case .Untransformed: panic("Access helpers should not be created for untransformed private elements")
	}
	return nil
}

visit_invalid_super_property :: proc(t: ^CF, node: ^Node) -> ^Node {
	d := node.data.(ast.Access)
	nd := d
	nd.expression = ef.create_void_zero()
	if node.kind == .Element_Access_Expression { nd.name = visit_node(d.name, cfv(t)) }
	return ef.update_node(node, nd)
}

visit_this_expression_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	if t.transform_this_in_static_initializers && t.current_class_element != nil && t.current_class_element.kind == .Class_Static_Block_Declaration && t.lex != nil && t.lex.data != nil {
		if t.lex.data.class_this != nil { return t.lex.data.class_this }
		if t.lex.data.class_constructor != nil { return t.lex.data.class_constructor }
	}
	return node
}
