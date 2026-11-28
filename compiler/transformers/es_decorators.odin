package transformers

// ECMAScript (stage 3) decorators (TS transformers/esDecorators.ts
// transformESDecorators).

import "../ast"
import "../checker"
import "../core"
import ef "../emitter"
import "../scanner"

@(private = "file")
Member_Info :: struct {
	decorators_name:         ^Node,
	initializers_name:       ^Node,
	extra_initializers_name: ^Node,
	descriptor_name:         ^Node,
}

@(private = "file")
ES_Class_Info :: struct {
	class:                                   ^Node,
	class_decorators_name:                   ^Node,
	class_descriptor_name:                   ^Node,
	class_extra_initializers_name:           ^Node,
	class_this:                              ^Node,
	class_super:                             ^Node,
	metadata_reference:                      ^Node,
	member_infos:                            map[^Node]^Member_Info,
	member_order:                            [dynamic]^Node,
	instance_method_extra_initializers_name: ^Node,
	static_method_extra_initializers_name:   ^Node,
	static_non_field_decoration_statements:     [dynamic]^Node,
	non_static_non_field_decoration_statements: [dynamic]^Node,
	static_field_decoration_statements:         [dynamic]^Node,
	non_static_field_decoration_statements:     [dynamic]^Node,
	has_static_initializers:                 bool,
	has_non_ambient_instance_fields:         bool,
	has_static_private_class_elements:       bool,
	pending_static_initializers:             [dynamic]^Node,
	pending_instance_initializers:           [dynamic]^Node,
}

@(private = "file")
Env_Kind :: enum u8 { Class, Class_Element, Name, Other }

@(private = "file")
Env_Entry :: struct {
	kind:                     Env_Kind,
	next:                     ^Env_Entry,
	class_info:               ^ES_Class_Info,
	saved_pending_expressions: [dynamic]^Node,
	class_this:               ^Node,
	class_super:              ^Node,
	depth:                    int,
}

ES_Decorators_Transformer :: struct {
	ctx:                  ^Context,
	language_version:     core.Script_Target,
	top:                  ^Env_Entry,
	class_info:           ^ES_Class_Info,
	class_this:           ^Node,
	class_super:          ^Node,
	pending_expressions:  [dynamic]^Node,
	should_transform_private_static_elements_in_file: bool,
}

@(private = "file")
TD :: ES_Decorators_Transformer

transform_es_decorators_create :: proc(ctx: ^Context) -> ^ES_Decorators_Transformer {
	t := new(ES_Decorators_Transformer)
	t.ctx = ctx
	t.language_version = ctx.target
	return t
}

transform_es_decorators_source_file :: proc(t: ^TD, node: ^Node) -> ^Node {
	t.top = nil
	t.should_transform_private_static_elements_in_file = false
	visited := visit_each_child(node, vd(t), t.ctx)
	ast.add_emit_helpers(visited, read_emit_helpers(t.ctx)[:])
	if t.should_transform_private_static_elements_in_file {
		ast.add_internal_emit_flags(visited, {.Transform_Private_Static_Elements})
		t.should_transform_private_static_elements_in_file = false
	}
	return visited
}

@(private = "file") vd :: proc(t: ^TD) -> Visitor { return Visitor{esd_visitor, t} }
@(private = "file") vdf :: proc(t: ^TD) -> Visitor { return Visitor{esd_fallback_visitor, t} }
@(private = "file") vdd :: proc(t: ^TD) -> Visitor { return Visitor{esd_discarded_value_visitor, t} }
@(private = "file") vdm :: proc(t: ^TD) -> Visitor { return Visitor{esd_modifier_visitor, t} }
@(private = "file") vce :: proc(t: ^TD) -> Visitor { return Visitor{esd_class_element_visitor, t} }

// ---------------------------------------------------------------------------
// Lexical environment stack

@(private = "file")
update_state :: proc(t: ^TD) {
	t.class_info = nil
	t.class_this = nil
	t.class_super = nil
	if t.top == nil { return }
	switch t.top.kind {
	case .Class:
		t.class_info = t.top.class_info
	case .Class_Element:
		t.class_info = t.top.next.class_info
		t.class_this = t.top.class_this
		t.class_super = t.top.class_super
	case .Name:
		grandparent := t.top.next.next.next
		if grandparent != nil && grandparent.kind == .Class_Element {
			t.class_info = grandparent.next.class_info
			t.class_this = grandparent.class_this
			t.class_super = grandparent.class_super
		}
	case .Other:
	}
}

@(private = "file")
enter_class :: proc(t: ^TD, class_info: ^ES_Class_Info) {
	e := new(Env_Entry)
	e^ = Env_Entry{kind = .Class, next = t.top, class_info = class_info, saved_pending_expressions = t.pending_expressions}
	t.top = e
	t.pending_expressions = nil
	update_state(t)
}

@(private = "file")
exit_class :: proc(t: ^TD) {
	assert(t.top != nil && t.top.kind == .Class)
	t.pending_expressions = t.top.saved_pending_expressions
	t.top = t.top.next
	update_state(t)
}

@(private = "file")
enter_class_element :: proc(t: ^TD, node: ^Node) {
	assert(t.top != nil && t.top.kind == .Class)
	e := new(Env_Entry)
	e^ = Env_Entry{kind = .Class_Element, next = t.top}
	if node.kind == .Class_Static_Block_Declaration || node.kind == .Property_Declaration && ast.has_syntactic_modifier(node, .Static) {
		if e.next.class_info != nil {
			e.class_this = e.next.class_info.class_this
			e.class_super = e.next.class_info.class_super
		}
	}
	t.top = e
	update_state(t)
}

@(private = "file")
exit_class_element :: proc(t: ^TD) {
	assert(t.top != nil && t.top.kind == .Class_Element)
	t.top = t.top.next
	update_state(t)
}

@(private = "file")
enter_name :: proc(t: ^TD) {
	assert(t.top != nil && t.top.kind == .Class_Element)
	e := new(Env_Entry)
	e^ = Env_Entry{kind = .Name, next = t.top}
	t.top = e
	update_state(t)
}

@(private = "file")
exit_name :: proc(t: ^TD) {
	assert(t.top != nil && t.top.kind == .Name)
	t.top = t.top.next
	update_state(t)
}

@(private = "file")
enter_other :: proc(t: ^TD) {
	if t.top != nil && t.top.kind == .Other {
		t.top.depth += 1
	} else {
		e := new(Env_Entry)
		e^ = Env_Entry{kind = .Other, next = t.top, saved_pending_expressions = t.pending_expressions}
		t.top = e
		t.pending_expressions = nil
		update_state(t)
	}
}

@(private = "file")
exit_other :: proc(t: ^TD) {
	assert(t.top != nil && t.top.kind == .Other)
	if t.top.depth > 0 {
		t.top.depth -= 1
	} else {
		t.pending_expressions = t.top.saved_pending_expressions
		t.top = t.top.next
		update_state(t)
	}
}

// ---------------------------------------------------------------------------
// Visitors

@(private = "file")
should_visit_node :: proc(t: ^TD, node: ^Node) -> bool {
	f := ast.get_transform_flags(node)
	return f & ast.TF_CONTAINS_DECORATORS != 0 ||
		t.class_this != nil && f & ast.TF_CONTAINS_LEXICAL_THIS != 0 ||
		t.class_this != nil && t.class_super != nil && f & ast.TF_CONTAINS_LEXICAL_SUPER != 0
}

@(private = "file")
esd_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^TD)user
	if !should_visit_node(t, node) { return node }
	#partial switch node.kind {
	case .Class_Declaration:          return visit_class_declaration_d(t, node)
	case .Class_Expression:           return visit_class_expression_d(t, node)
	case .Parameter:                  return visit_parameter_declaration_d(t, node)
	case .Binary_Expression:          return visit_binary_expression_d(t, node, false)
	case .Property_Assignment, .Variable_Declaration, .Binding_Element:
		n := node
		init := n.data.(ast.Variable_Like).initializer
		if is_named_evaluation(n, is_anonymous_class_needing_assigned_name, t) {
			n = transform_named_evaluation(t.ctx, n, can_ignore_empty_string_literal_in_assigned_name(init))
		}
		return visit_each_child(n, vd(t), t.ctx)
	case .Export_Assignment:
		n := node
		if is_named_evaluation(n, is_anonymous_class_needing_assigned_name, t) {
			n = transform_named_evaluation(t.ctx, n, can_ignore_empty_string_literal_in_assigned_name(n.data.(ast.Statement_Like).child))
		}
		return visit_each_child(n, vd(t), t.ctx)
	case .This_Keyword:
		return t.class_this != nil ? t.class_this : node
	case .For_Statement:
		d := node.data.(ast.For_Like)
		nd := d
		nd.initializer = visit_node(d.initializer, vdd(t))
		nd.condition = visit_node(d.condition, vd(t))
		nd.incrementor = visit_node(d.incrementor, vdd(t))
		nd.statement = visit_iteration_body(d.statement, vd(t), t.ctx)
		return ef.update_node(node, nd)
	case .Expression_Statement:
		return visit_each_child(node, vdd(t), t.ctx)
	case .Comma_List_Expression:
		return visit_comma_list_expression_d(t, node, false)
	case .Parenthesized_Expression, .Partially_Emitted_Expression:
		d := node.data.(ast.Single)
		nd := d
		nd.child = visit_node(d.child, vd(t))
		return ef.update_node(node, nd)
	case .Call_Expression:
		d := node.data.(ast.Call)
		if is_super_property_node(d.expression) && t.class_this != nil {
			expression := visit_node(d.expression, vd(t))
			arguments_list := visit_nodes(d.arguments, vd(t))
			invocation := ef.create_function_call_call(expression, t.class_this, list_nodes(arguments_list))
			ast.set_original_node(invocation, node)
			ef.set_text_range(invocation, node)
			return invocation
		}
	case .Tagged_Template_Expression:
		d := node.data.(ast.Tagged_Template)
		if is_super_property_node(d.tag) && t.class_this != nil {
			tag := visit_node(d.tag, vd(t))
			bound_tag := create_function_bind_call(tag, t.class_this, nil)
			ast.set_original_node(bound_tag, node)
			ef.set_text_range(bound_tag, node)
			nd := d
			nd.tag = bound_tag
			nd.type_arguments = nil
			nd.template = visit_node(d.template, vd(t))
			return ef.update_node(node, nd)
		}
	case .Prefix_Unary_Expression, .Postfix_Unary_Expression:
		return visit_pre_or_postfix_unary_expression_d(t, node, false)
	case .Property_Access_Expression:
		d := node.data.(ast.Access)
		if is_super_property_node(node) && d.name.kind == .Identifier && t.class_this != nil && t.class_super != nil {
			property_name := ef.create_string_literal_from_node(d.name)
			super_property := ef.create_reflect_get_call(t.class_super, property_name, t.class_this)
			ast.set_original_node(super_property, d.expression)
			ef.set_text_range(super_property, d.expression)
			return super_property
		}
	case .Element_Access_Expression:
		d := node.data.(ast.Access)
		if is_super_property_node(node) && t.class_this != nil && t.class_super != nil {
			property_name := visit_node(d.name, vd(t))
			super_property := ef.create_reflect_get_call(t.class_super, property_name, t.class_this)
			ast.set_original_node(super_property, d.expression)
			ef.set_text_range(super_property, d.expression)
			return super_property
		}
	case .Computed_Property_Name:
		return visit_computed_property_name_d(t, node)
	case .Method_Declaration, .Set_Accessor, .Get_Accessor, .Function_Expression, .Function_Declaration:
		enter_other(t)
		result := visit_each_child(node, vdf(t), t.ctx)
		exit_other(t)
		return result
	case .Shorthand_Property_Assignment:
		// not a destructuring target here; handled via visit_each_child
	}
	return visit_each_child(node, vdf(t), t.ctx)
}

@(private = "file")
esd_fallback_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	if node.kind == .Decorator { return nil }
	return esd_visitor(user, node)
}

@(private = "file")
esd_modifier_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	if node.kind == .Decorator { return nil }
	return node
}

@(private = "file")
esd_class_element_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^TD)user
	#partial switch node.kind {
	case .Constructor:        return visit_constructor_declaration_d(t, node)
	case .Method_Declaration: return visit_method_declaration_d(t, node)
	case .Get_Accessor:       return visit_get_accessor_declaration_d(t, node)
	case .Set_Accessor:       return visit_set_accessor_declaration_d(t, node)
	case .Property_Declaration: return visit_property_declaration_d(t, node)
	case .Class_Static_Block_Declaration: return visit_class_static_block_declaration_d(t, node)
	}
	return esd_visitor(user, node)
}

@(private = "file")
esd_non_constructor_class_element_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	if node.kind == .Constructor { return node }
	return esd_class_element_visitor(user, node)
}

@(private = "file")
esd_constructor_only_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	if node.kind == .Constructor { return esd_class_element_visitor(user, node) }
	return node
}

@(private = "file")
esd_discarded_value_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^TD)user
	#partial switch node.kind {
	case .Prefix_Unary_Expression, .Postfix_Unary_Expression: return visit_pre_or_postfix_unary_expression_d(t, node, true)
	case .Binary_Expression:     return visit_binary_expression_d(t, node, true)
	case .Comma_List_Expression: return visit_comma_list_expression_d(t, node, true)
	case .Parenthesized_Expression:
		d := node.data.(ast.Single)
		nd := d
		nd.child = visit_node(d.child, vdd(t))
		return ef.update_node(node, nd)
	}
	return esd_visitor(user, node)
}

// ---------------------------------------------------------------------------
// Helpers

@(private = "file")
es_is_static :: proc(n: ^Node) -> bool {
	return n.kind == .Class_Static_Block_Declaration || ast.has_syntactic_modifier(n, .Static)
}

@(private = "file")
get_helper_variable_name :: proc(node: ^Node) -> string {
	name := ast.node_name(node)
	declaration_name: string
	if name != nil && name.kind == .Identifier && !ast.is_generated_identifier(name) {
		declaration_name = ast.identifier_text(name)
	} else if name != nil && name.kind == .Private_Identifier && !ast.is_generated_private_identifier(name) {
		declaration_name = ast.identifier_text(name)[1:]
	} else if name != nil && name.kind == .String_Literal && scanner.is_identifier_text(name.data.(ast.Literal).text) {
		declaration_name = name.data.(ast.Literal).text
	} else {
		declaration_name = ast.is_class_like(node) ? "class" : "member"
	}
	if node.kind == .Get_Accessor { declaration_name = concat("get_", declaration_name) }
	if node.kind == .Set_Accessor { declaration_name = concat("set_", declaration_name) }
	if name != nil && name.kind == .Private_Identifier { declaration_name = concat("private_", declaration_name) }
	if es_is_static(node) { declaration_name = concat("static_", declaration_name) }
	return concat("_", declaration_name)
}

@(private = "file")
concat :: proc(a, b: string) -> string {
	buf := make([]u8, len(a) + len(b))
	copy(buf, a)
	copy(buf[len(a):], b)
	return string(buf)
}

@(private = "file")
create_helper_variable :: proc(node: ^Node, suffix: string) -> ^Node {
	return ef.create_unique_name(concat(concat(get_helper_variable_name(node), "_"), suffix), {.Optimistic, .Reserved_In_Nested_Scopes})
}

@(private = "file")
create_let :: proc(name: ^Node, initializer: ^Node = nil) -> ^Node {
	return ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(ef.create_variable_declaration(name, nil, nil, initializer)), {.Let}))
}

@(private = "file")
is_ambient_property_declaration :: proc(n: ^Node) -> bool {
	return .Ambient in n.flags || ast.has_syntactic_modifier(n, .Ambient)
}

@(private = "file")
static_private_or_accessor :: proc(member: ^Node) -> bool {
	return (checker.is_private_identifier_class_element_declaration(member) || ast.is_auto_accessor_property_declaration(member)) && ast.has_syntactic_modifier(member, .Static)
}

create_run_initializers_helper :: proc(ctx: ^Context, this_arg, initializers: ^Node, value: ^Node = nil) -> ^Node {
	request_emit_helper(ctx, &RUN_INITIALIZERS_HELPER)
	args := value != nil ? ef.lists(this_arg, initializers, value) : ef.lists(this_arg, initializers)
	return ef.create_call(get_unscoped_helper_name("__runInitializers"), nil, args)
}

create_function_bind_call :: proc(target, this_arg: ^Node, args: []^Node) -> ^Node {
	a := make([dynamic]^Node)
	append(&a, this_arg)
	append(&a, ..args)
	return ef.create_call(ef.create_property_access_name(target, "bind"), nil, ef.list_of(a))
}

@(private = "file")
ES_Decorate_Context :: struct {
	is_class:      bool,
	kind:          string,
	name:          ^Node, // class: name expression
	computed:      bool,
	static_:       bool,
	private_:      bool,
	access_get:    bool,
	access_set:    bool,
	metadata:      ^Node,
}

@(private = "file")
prop :: proc(name: string, value: ^Node) -> ^Node {
	return ef.create_property_assignment(ef.create_identifier(name), value)
}

@(private = "file")
create_es_decorate_context_object :: proc(c: ES_Decorate_Context) -> ^Node {
	if c.is_class {
		return ef.create_object_literal(ef.lists(prop("kind", ef.create_string_literal("class")), prop("name", c.name), prop("metadata", c.metadata)))
	}
	access_name :: proc(c: ES_Decorate_Context) -> ^Node {
		obj := ef.create_identifier("obj")
		return c.computed ? ef.create_element_access(obj, c.name) : ef.create_property_access(obj, c.name)
	}
	access := make([dynamic]^Node)
	has_name := c.computed ? c.name : c.name.kind == .Identifier ? ef.create_string_literal_from_node(c.name) : c.name
	append(&access, prop("has", ef.create_arrow_function(nil, nil, ef.list1(ef.create_parameter(nil, nil, ef.create_identifier("obj"))), nil,
		ef.create_binary(has_name, .In_Keyword, ef.create_identifier("obj")))))
	if c.access_get {
		append(&access, prop("get", ef.create_arrow_function(nil, nil, ef.list1(ef.create_parameter(nil, nil, ef.create_identifier("obj"))), nil, access_name(c))))
	}
	if c.access_set {
		append(&access, prop("set", ef.create_arrow_function(nil, nil, ef.lists(ef.create_parameter(nil, nil, ef.create_identifier("obj")), ef.create_parameter(nil, nil, ef.create_identifier("value"))), nil,
			ef.create_block(ef.list1(ef.create_expression_statement(ef.create_assignment(access_name(c), ef.create_identifier("value"))))))))
	}
	return ef.create_object_literal(ef.lists(
		prop("kind", ef.create_string_literal(c.kind)),
		prop("name", c.computed ? c.name : ef.create_string_literal_from_node(c.name)),
		prop("static", c.static_ ? ef.create_true() : ef.create_false()),
		prop("private", c.private_ ? ef.create_true() : ef.create_false()),
		prop("access", ef.create_object_literal(ef.list_of(access))),
		prop("metadata", c.metadata)))
}

@(private = "file")
create_es_decorate_helper :: proc(ctx: ^Context, ctor, descriptor_in, decorators: ^Node, context_in: ES_Decorate_Context, initializers, extra_initializers: ^Node) -> ^Node {
	request_emit_helper(ctx, &ES_DECORATE_HELPER)
	return ef.create_call(get_unscoped_helper_name("__esDecorate"), nil, ef.lists(
		ctor != nil ? ctor : ef.create_null(),
		descriptor_in != nil ? descriptor_in : ef.create_null(),
		decorators, create_es_decorate_context_object(context_in), initializers, extra_initializers))
}

// ---------------------------------------------------------------------------
// Classes

@(private = "file")
create_class_info :: proc(t: ^TD, node: ^Node) -> ^ES_Class_Info {
	info := new(ES_Class_Info)
	info.class = node
	info.metadata_reference = ef.create_unique_name("_metadata", {.Optimistic, .File_Level})
	info.member_infos = make(map[^Node]^Member_Info)
	members := list_nodes(node.data.(ast.Class_Like).members)
	if checker.node_is_decorated(false, node) {
		needs_unique_class_this := false
		for m in members { if static_private_or_accessor(m) { needs_unique_class_this = true; break } }
		info.class_this = ef.create_unique_name("_classThis", needs_unique_class_this ? {.Optimistic, .Reserved_In_Nested_Scopes} : {.Optimistic, .File_Level})
	}
	name := node.data.(ast.Class_Like).name
	smr := name != nil ? source_map_range(node_text_range(name)) : source_map_range(move_range_past_decorators(node))
	for member in members {
		if is_method_or_accessor(member) && checker.node_or_child_is_decorated(false, member, node) {
			if ast.has_syntactic_modifier(member, .Static) {
				if info.static_method_extra_initializers_name == nil {
					info.static_method_extra_initializers_name = ef.create_unique_name("_staticExtraInitializers", {.Optimistic, .File_Level})
					initializer := create_run_initializers_helper(t.ctx, info.class_this != nil ? info.class_this : ef.create_this(), info.static_method_extra_initializers_name)
					ast.set_source_map_range(initializer, smr)
					append(&info.pending_static_initializers, initializer)
				}
			} else {
				if info.instance_method_extra_initializers_name == nil {
					info.instance_method_extra_initializers_name = ef.create_unique_name("_instanceExtraInitializers", {.Optimistic, .File_Level})
					initializer := create_run_initializers_helper(t.ctx, ef.create_this(), info.instance_method_extra_initializers_name)
					ast.set_source_map_range(initializer, smr)
					append(&info.pending_instance_initializers, initializer)
				}
			}
		}
		if member.kind == .Class_Static_Block_Declaration {
			if !is_class_named_evaluation_helper_block(member) { info.has_static_initializers = true }
		} else if member.kind == .Property_Declaration {
			if ast.has_syntactic_modifier(member, .Static) {
				info.has_static_initializers ||= member.data.(ast.Variable_Like).initializer != nil || has_decorators(member)
			} else {
				info.has_non_ambient_instance_fields ||= !is_ambient_property_declaration(member)
			}
		}
		if static_private_or_accessor(member) { info.has_static_private_class_elements = true }
		if info.static_method_extra_initializers_name != nil && info.instance_method_extra_initializers_name != nil &&
		   info.has_static_initializers && info.has_non_ambient_instance_fields && info.has_static_private_class_elements {
			break
		}
	}
	return info
}

@(private = "file")
This_Visitor_State :: struct {
	outer_this:                  ^Node,
	class_definition_statements: ^[dynamic]^Node,
	ctx:                         ^Context,
}

@(private = "file")
this_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	s := cast(^This_Visitor_State)user
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_LEXICAL_THIS == 0 { return node }
	if node.kind == .This_Keyword {
		if s.outer_this == nil {
			s.outer_this = ef.create_unique_name("_outerThis", {.Optimistic})
			inject_at_elem(s.class_definition_statements, 0, create_let(s.outer_this, ef.create_this()))
		}
		return s.outer_this
	}
	return visit_each_child(node, Visitor{this_visitor, s}, s.ctx)
}

@(private = "file")
transform_class_like :: proc(t: ^TD, node_in: ^Node) -> ^Node {
	node := node_in
	start_lexical_environment(t.ctx)
	if !class_has_declared_or_explicitly_assigned_name(node) && checker.class_or_constructor_parameter_is_decorated(false, node) {
		node = inject_class_named_evaluation_helper_block_if_missing(t.ctx, node, ef.create_string_literal(""))
	}
	class_reference := ef.get_local_name(node, false, false, true)
	class_info := create_class_info(t, node)
	class_definition_statements := make([dynamic]^Node)
	leading_block_statements := make([dynamic]^Node)
	trailing_block_statements := make([dynamic]^Node)
	synthetic_constructor: ^Node
	heritage_clauses: ^List
	should_transform_private_static_elements_in_class := false
	class_decorators, has_class_decorators := transform_all_decorators_of_declaration(t, node, nil, true)
	if has_class_decorators {
		class_info.class_decorators_name = ef.create_unique_name("_classDecorators", {.Optimistic, .File_Level})
		class_info.class_descriptor_name = ef.create_unique_name("_classDescriptor", {.Optimistic, .File_Level})
		class_info.class_extra_initializers_name = ef.create_unique_name("_classExtraInitializers", {.Optimistic, .File_Level})
		append(&class_definition_statements,
			create_let(class_info.class_decorators_name, ef.create_array_literal(ef.list_of(class_decorators))),
			create_let(class_info.class_descriptor_name),
			create_let(class_info.class_extra_initializers_name, ef.create_array_literal(ef.create_node_array(nil))),
			create_let(class_info.class_this))
		if class_info.has_static_private_class_elements {
			should_transform_private_static_elements_in_class = true
			t.should_transform_private_static_elements_in_file = true
		}
	}
	extends_clause := checker.get_heritage_clause(node, .Extends_Keyword)
	extends_element: ^Node
	if extends_clause != nil {
		types := list_nodes(extends_clause.data.(ast.List_Node).list)
		if len(types) > 0 { extends_element = types[0] }
	}
	extends_expression: ^Node
	if extends_element != nil { extends_expression = visit_node(extends_element.data.(ast.Type_Reference).name, vd(t)) }
	if extends_expression != nil {
		class_info.class_super = ef.create_unique_name("_classSuper", {.Optimistic, .File_Level})
		unwrapped := ef.skip_outer_expressions(extends_expression)
		safe := extends_expression
		if unwrapped.kind == .Class_Expression && unwrapped.data.(ast.Class_Like).name == nil ||
		   unwrapped.kind == .Function_Expression && unwrapped.data.(ast.Function_Like).name == nil ||
		   unwrapped.kind == .Arrow_Function {
			safe = ef.create_parenthesized_expression(ef.create_comma(ef.create_numeric_literal("0"), extends_expression))
		}
		append(&class_definition_statements, create_let(class_info.class_super, safe))
		ed := extends_element.data.(ast.Type_Reference)
		ned := ed
		ned.name = class_info.class_super
		ned.type_arguments = nil
		updated_extends_element := ef.update_node(extends_element, ned)
		cd := extends_clause.data.(ast.List_Node)
		ncd := cd
		ncd.list = ef.list1(updated_extends_element)
		heritage_clauses = ef.list1(ef.update_node(extends_clause, ncd))
	}
	renamed_class_this := class_info.class_this != nil ? class_info.class_this : ef.create_this()
	enter_class(t, class_info)
	append(&leading_block_statements, create_metadata(class_info.metadata_reference, class_info.class_super))
	members := node.data.(ast.Class_Like).members
	members = visit_nodes(members, Visitor{esd_non_constructor_class_element_visitor, t})
	members = visit_nodes(members, Visitor{esd_constructor_only_visitor, t})
	if len(t.pending_expressions) > 0 {
		state := This_Visitor_State{class_definition_statements = &class_definition_statements, ctx = t.ctx}
		for expression_in in t.pending_expressions {
			expression := visit_node(expression_in, Visitor{this_visitor, &state})
			append(&leading_block_statements, ef.create_expression_statement(expression))
		}
		t.pending_expressions = nil
	}
	exit_class(t)
	if len(class_info.pending_instance_initializers) > 0 && checker.get_first_constructor_with_body(node) == nil {
		initializer_statements := prepare_constructor(class_info)
		if len(initializer_statements) > 0 {
			extends_clause_element := checker.get_effective_base_type_node(node)
			is_derived_class := extends_clause_element != nil && ef.skip_outer_expressions(extends_clause_element.data.(ast.Type_Reference).name).kind != .Null_Keyword
			constructor_statements := make([dynamic]^Node)
			if is_derived_class {
				spread_arguments := ef.create_spread_element(ef.create_identifier("arguments"))
				super_call := ef.create_call(ef.create_super(), nil, ef.list1(spread_arguments))
				append(&constructor_statements, ef.create_expression_statement(super_call))
			}
			append(&constructor_statements, ..initializer_statements[:])
			constructor_body := ef.create_block(ef.list_of(constructor_statements), true)
			synthetic_constructor = ef.create_constructor_declaration(nil, ef.create_node_array(nil), constructor_body)
		}
	}
	if class_info.static_method_extra_initializers_name != nil {
		append(&class_definition_statements, create_let(class_info.static_method_extra_initializers_name, ef.create_array_literal(ef.create_node_array(nil))))
	}
	if class_info.instance_method_extra_initializers_name != nil {
		append(&class_definition_statements, create_let(class_info.instance_method_extra_initializers_name, ef.create_array_literal(ef.create_node_array(nil))))
	}
	for pass in 0 ..< 2 {
		for member in class_info.member_order {
			if es_is_static(member) != (pass == 0) { continue }
			mi := class_info.member_infos[member]
			append(&class_definition_statements, create_let(mi.decorators_name))
			if mi.initializers_name != nil { append(&class_definition_statements, create_let(mi.initializers_name, ef.create_array_literal(ef.create_node_array(nil)))) }
			if mi.extra_initializers_name != nil { append(&class_definition_statements, create_let(mi.extra_initializers_name, ef.create_array_literal(ef.create_node_array(nil)))) }
			if mi.descriptor_name != nil { append(&class_definition_statements, create_let(mi.descriptor_name)) }
		}
	}
	append(&leading_block_statements, ..class_info.static_non_field_decoration_statements[:])
	append(&leading_block_statements, ..class_info.non_static_non_field_decoration_statements[:])
	append(&leading_block_statements, ..class_info.static_field_decoration_statements[:])
	append(&leading_block_statements, ..class_info.non_static_field_decoration_statements[:])
	if class_info.class_descriptor_name != nil && class_info.class_decorators_name != nil && class_info.class_extra_initializers_name != nil && class_info.class_this != nil {
		value_property := ef.create_property_assignment(ef.create_identifier("value"), renamed_class_this)
		class_descriptor := ef.create_object_literal(ef.list1(value_property))
		class_descriptor_assignment := ef.create_assignment(class_info.class_descriptor_name, class_descriptor)
		class_name_reference := ef.create_property_access_name(renamed_class_this, "name")
		es_decorate_helper := create_es_decorate_helper(t.ctx, ef.create_null(), class_descriptor_assignment, class_info.class_decorators_name,
			ES_Decorate_Context{is_class = true, name = class_name_reference, metadata = class_info.metadata_reference}, ef.create_null(), class_info.class_extra_initializers_name)
		es_decorate_statement := ef.create_expression_statement(es_decorate_helper)
		ast.set_source_map_range(es_decorate_statement, source_map_range(move_range_past_decorators(node)))
		append(&leading_block_statements, es_decorate_statement)
		class_descriptor_value_reference := ef.create_property_access_name(class_info.class_descriptor_name, "value")
		class_this_assignment := ef.create_assignment(class_info.class_this, class_descriptor_value_reference)
		class_reference_assignment := ef.create_assignment(class_reference, class_this_assignment)
		append(&leading_block_statements, ef.create_expression_statement(class_reference_assignment))
	}
	append(&leading_block_statements, create_symbol_metadata(renamed_class_this, class_info.metadata_reference))
	if len(class_info.pending_static_initializers) > 0 {
		for initializer in class_info.pending_static_initializers {
			s := ef.create_expression_statement(initializer)
			ast.set_source_map_range(s, ast.get_source_map_range(initializer))
			append(&trailing_block_statements, s)
		}
		class_info.pending_static_initializers = nil
	}
	if class_info.class_extra_initializers_name != nil {
		run := create_run_initializers_helper(t.ctx, renamed_class_this, class_info.class_extra_initializers_name)
		s := ef.create_expression_statement(run)
		cn := node.data.(ast.Class_Like).name
		ast.set_source_map_range(s, cn != nil ? source_map_range(node_text_range(cn)) : source_map_range(move_range_past_decorators(node)))
		append(&trailing_block_statements, s)
	}
	if len(leading_block_statements) > 0 && len(trailing_block_statements) > 0 && !class_info.has_static_initializers {
		append(&leading_block_statements, ..trailing_block_statements[:])
		clear(&trailing_block_statements)
	}
	leading_static_block: ^Node
	if len(leading_block_statements) > 0 {
		leading_static_block = ef.create_class_static_block_declaration(ef.create_block(ef.list_of(leading_block_statements), true))
		if should_transform_private_static_elements_in_class {
			ast.set_internal_emit_flags(leading_static_block, {.Transform_Private_Static_Elements})
		}
	}
	trailing_static_block: ^Node
	if len(trailing_block_statements) > 0 {
		trailing_static_block = ef.create_class_static_block_declaration(ef.create_block(ef.list_of(trailing_block_statements), true))
	}
	if leading_static_block != nil || synthetic_constructor != nil || trailing_static_block != nil {
		new_members := make([dynamic]^Node)
		ms := list_nodes(members)
		existing := -1
		for m, i in ms { if is_class_named_evaluation_helper_block(m) { existing = i; break } }
		if leading_static_block != nil {
			append(&new_members, ..ms[:existing + 1])
			append(&new_members, leading_static_block)
			append(&new_members, ..ms[existing + 1:])
		} else {
			append(&new_members, ..ms)
		}
		if synthetic_constructor != nil { append(&new_members, synthetic_constructor) }
		if trailing_static_block != nil { append(&new_members, trailing_static_block) }
		members = ef.set_list_range(ef.list_of(new_members), members)
	}
	lexical_environment := end_lexical_environment(t.ctx)
	class_expression: ^Node
	if has_class_decorators {
		class_expression = ef.create_class_expression(nil, nil, nil, heritage_clauses, members)
		if class_info.class_this != nil {
			class_expression = inject_class_this_assignment_if_missing(class_expression, class_info.class_this)
		}
		class_reference_declaration := ef.create_variable_declaration(class_reference, nil, nil, class_expression)
		class_reference_var_decl_list := ef.create_variable_declaration_list(ef.list1(class_reference_declaration))
		return_expr := class_info.class_this != nil ? ef.create_assignment(class_reference, class_info.class_this) : class_reference
		append(&class_definition_statements, ef.create_variable_statement(nil, class_reference_var_decl_list), ef.create_return(return_expr))
	} else {
		class_expression = ef.create_class_expression(nil, node.data.(ast.Class_Like).name, nil, heritage_clauses, members)
		append(&class_definition_statements, ef.create_return(class_expression))
	}
	if should_transform_private_static_elements_in_class {
		ast.add_internal_emit_flags(class_expression, {.Transform_Private_Static_Elements})
		for member in list_nodes(class_expression.data.(ast.Class_Like).members) {
			if static_private_or_accessor(member) { ast.add_internal_emit_flags(member, {.Transform_Private_Static_Elements}) }
		}
	}
	ast.set_original_node(class_expression, node)
	return ef.create_immediately_invoked_arrow_function(ef.merge_lexical_environment(class_definition_statements[:], lexical_environment[:]))
}

@(private = "file")
is_decorated_class_like :: proc(node: ^Node) -> bool {
	return checker.class_or_constructor_parameter_is_decorated(false, node) || checker.child_is_decorated(false, node)
}

@(private = "file")
modifier_visitor_no_export :: proc(user: rawptr, node: ^Node) -> ^Node {
	if node.kind == .Export_Keyword { return nil }
	return esd_modifier_visitor(user, node)
}

@(private = "file")
original_class_like :: proc(node: ^Node) -> ^Node {
	for n := node; n != nil; n = n.original {
		if ast.is_class_like(n) && n.original == nil { return n }
	}
	o := ast.get_original_node(node)
	return o != nil && ast.is_class_like(o) ? o : node
}

@(private = "file")
visit_class_declaration_d :: proc(t: ^TD, node_in: ^Node) -> ^Node {
	node := node_in
	if is_decorated_class_like(node) {
		statements := make([dynamic]^Node)
		original_class := original_class_like(node)
		oname := original_class.data.(ast.Class_Like).name
		class_name := oname != nil ? ef.create_string_literal_from_node(oname) : ef.create_string_literal("default")
		is_export := ast.has_syntactic_modifier(node, .Export)
		is_default := ast.has_syntactic_modifier(node, .Default)
		if node.data.(ast.Class_Like).name == nil {
			node = inject_class_named_evaluation_helper_block_if_missing(t.ctx, node, class_name)
		}
		if is_export && is_default {
			iife := transform_class_like(t, node)
			if node.data.(ast.Class_Like).name != nil {
				var_decl := ef.create_variable_declaration(ef.get_local_name(node), nil, nil, iife)
				ast.set_original_node(var_decl, node)
				var_statement := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(var_decl), {.Let}))
				append(&statements, var_statement)
				export_statement := ef.create_export_default(ef.get_declaration_name(node))
				ast.set_original_node(export_statement, node)
				ast.set_comment_range(export_statement, comment_range_of_node(node))
				ast.set_source_map_range(export_statement, source_map_range(move_range_past_decorators(node)))
				append(&statements, export_statement)
			} else {
				export_statement := ef.create_export_default(iife)
				ast.set_original_node(export_statement, node)
				ast.set_comment_range(export_statement, comment_range_of_node(node))
				ast.set_source_map_range(export_statement, source_map_range(move_range_past_decorators(node)))
				append(&statements, export_statement)
			}
		} else {
			iife := transform_class_like(t, node)
			modifiers := visit_nodes(node.data.(ast.Class_Like).modifiers, is_export ? Visitor{modifier_visitor_no_export, t} : vdm(t))
			decl_name := ef.get_local_name(node, false, true)
			var_decl := ef.create_variable_declaration(decl_name, nil, nil, iife)
			ast.set_original_node(var_decl, node)
			var_statement := ef.create_variable_statement(modifiers, ef.create_variable_declaration_list(ef.list1(var_decl), {.Let}))
			ast.set_original_node(var_statement, node)
			ast.set_comment_range(var_statement, comment_range_of_node(node))
			append(&statements, var_statement)
			if is_export {
				export_statement := ef.create_external_module_export(decl_name)
				ast.set_original_node(export_statement, node)
				append(&statements, export_statement)
			}
		}
		return many(statements)
	}
	d := node.data.(ast.Class_Like)
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, vdm(t))
	nd.heritage_clauses = visit_nodes(d.heritage_clauses, vd(t))
	enter_class(t, nil)
	nd.members = visit_nodes(d.members, vce(t))
	exit_class(t)
	nd.type_parameters = nil
	return ef.update_node(node, nd)
}

@(private = "file")
comment_range_of_node :: proc(n: ^Node) -> ast.Text_Range {
	if n.emit_node != nil {
		if r, ok := n.emit_node.comment_range.?; ok { return r }
	}
	return {n.pos, n.end}
}

@(private = "file")
visit_class_expression_d :: proc(t: ^TD, node: ^Node) -> ^Node {
	if is_decorated_class_like(node) {
		iife := transform_class_like(t, node)
		ast.set_original_node(iife, node)
		return iife
	}
	d := node.data.(ast.Class_Like)
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, vdm(t))
	nd.heritage_clauses = visit_nodes(d.heritage_clauses, vd(t))
	enter_class(t, nil)
	nd.members = visit_nodes(d.members, vce(t))
	exit_class(t)
	nd.type_parameters = nil
	return ef.update_node(node, nd)
}

@(private = "file")
prepare_constructor :: proc(class_info: ^ES_Class_Info) -> [dynamic]^Node {
	if len(class_info.pending_instance_initializers) > 0 {
		statements := make([dynamic]^Node)
		append(&statements, ef.create_expression_statement(ef.inline_expressions(class_info.pending_instance_initializers[:])))
		class_info.pending_instance_initializers = nil
		return statements
	}
	return nil
}

@(private = "file")
transform_constructor_body_worker_d :: proc(t: ^TD, statements_out: ^[dynamic]^Node, statements_in: ^List, statement_offset: int, super_path: []int, depth: int, initializer_statements: []^Node) {
	super_statement_index := super_path[depth]
	super_statement := statements_in.nodes[super_statement_index]
	append(statements_out, ..list_nodes(visit_nodes(statements_in, vd(t), statement_offset, super_statement_index - statement_offset)))
	if super_statement.kind == .Try_Statement {
		sd := super_statement.data.(ast.Triple)
		try_block_statements := make([dynamic]^Node)
		transform_constructor_body_worker_d(t, &try_block_statements, statements_of(sd.first), 0, super_path, depth + 1, initializer_statements)
		nsd := sd
		nsd.first = ef.update_block(sd.first, ef.set_list_range(ef.list_of(try_block_statements), statements_of(sd.first)))
		nsd.second = visit_node(sd.second, vd(t))
		nsd.third = visit_node(sd.third, vd(t))
		append(statements_out, ef.update_node(super_statement, nsd))
	} else {
		append(statements_out, ..list_nodes(visit_nodes(statements_in, vd(t), super_statement_index, 1)))
		append(statements_out, ..initializer_statements)
	}
	append(statements_out, ..list_nodes(visit_nodes(statements_in, vd(t), super_statement_index + 1)))
}

@(private = "file")
visit_constructor_declaration_d :: proc(t: ^TD, node: ^Node) -> ^Node {
	enter_class_element(t, node)
	d := node.data.(ast.Function_Like)
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, vdm(t))
	nd.parameters = visit_nodes(d.parameters, vd(t))
	body: ^Node
	if d.body != nil && t.class_info != nil {
		initializer_statements := prepare_constructor(t.class_info)
		if len(initializer_statements) > 0 {
			statements := make([dynamic]^Node)
			body_statements := statements_of(d.body)
			non_prologue_start := copy_prologue(list_nodes(body_statements), &statements, false, vd(t))
			super_statement_indices := find_super_statement_index_path(list_nodes(body_statements), non_prologue_start)
			if len(super_statement_indices) > 0 {
				transform_constructor_body_worker_d(t, &statements, body_statements, non_prologue_start, super_statement_indices[:], 0, initializer_statements[:])
			} else {
				append(&statements, ..initializer_statements[:])
				append(&statements, ..list_nodes(visit_nodes(body_statements, vd(t))))
			}
			body = ef.create_block(ef.list_of(statements), true)
			ast.set_original_node(body, d.body)
			ef.set_text_range(body, d.body)
		}
	}
	if body == nil { body = visit_node(d.body, vd(t)) }
	exit_class_element(t)
	nd.body = body
	nd.type_parameters = nil
	nd.type = nil
	return ef.update_node(node, nd)
}

@(private = "file")
finish_class_element_d :: proc(updated, original: ^Node) -> ^Node {
	if updated != original {
		ast.set_comment_range(updated, comment_range_of_node(original))
		ast.set_source_map_range(updated, source_map_range(move_range_past_decorators(original)))
	}
	return updated
}

@(private = "file")
Descriptor_Kind :: enum u8 { None, Method, Get, Set, Accessor_Property }

@(private = "file")
Partial_Result :: struct {
	modifiers:               ^List,
	referenced_name:         ^Node,
	name:                    ^Node,
	initializers_name:       ^Node,
	extra_initializers_name: ^Node,
	descriptor_name:         ^Node,
	this_arg:                ^Node,
}

@(private = "file")
async_only_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return node.kind == .Async_Keyword ? node : nil
}

@(private = "file")
partial_transform_class_element :: proc(t: ^TD, member: ^Node, class_info: ^ES_Class_Info, create_descriptor: Descriptor_Kind) -> Partial_Result {
	r: Partial_Result
	member_modifiers := modifiers_of(member)
	member_name := ast.node_name(member)
	if class_info == nil {
		r.modifiers = visit_nodes(member_modifiers, vdm(t))
		enter_name(t)
		r.name = visit_property_name_d(t, member_name)
		exit_name(t)
		return r
	}
	member_decorators, has_member_decorators := transform_all_decorators_of_declaration(t, member, class_info.class, false)
	r.modifiers = visit_nodes(member_modifiers, vdm(t))
	if has_member_decorators {
		member_decorators_name := create_helper_variable(member, "decorators")
		member_decorators_array := ef.create_array_literal(ef.list_of(member_decorators))
		member_decorators_assignment := ef.create_assignment(member_decorators_name, member_decorators_array)
		member_info := new(Member_Info)
		member_info.decorators_name = member_decorators_name
		if !(member in class_info.member_infos) { append(&class_info.member_order, member) }
		class_info.member_infos[member] = member_info
		append(&t.pending_expressions, member_decorators_assignment)
		is_auto_accessor := ast.is_auto_accessor_property_declaration(member)
		statements: ^[dynamic]^Node
		if is_method_or_accessor(member) || is_auto_accessor {
			statements = es_is_static(member) ? &class_info.static_non_field_decoration_statements : &class_info.non_static_non_field_decoration_statements
		} else {
			statements = es_is_static(member) ? &class_info.static_field_decoration_statements : &class_info.non_static_field_decoration_statements
		}
		kind: string
		#partial switch member.kind {
		case .Get_Accessor: kind = "getter"
		case .Set_Accessor: kind = "setter"
		case .Method_Declaration: kind = "method"
		case: kind = is_auto_accessor ? "accessor" : "field"
		}
		pctx := ES_Decorate_Context{kind = kind, metadata = class_info.metadata_reference}
		if member_name.kind == .Identifier || member_name.kind == .Private_Identifier {
			pctx.computed = false
			pctx.name = member_name
		} else if is_property_name_literal(member_name) {
			pctx.computed = true
			pctx.name = ef.create_string_literal_from_node(member_name)
		} else {
			expression := member_name.data.(ast.Single).child
			if is_property_name_literal(expression) && expression.kind != .Identifier {
				pctx.computed = true
				pctx.name = ef.create_string_literal_from_node(expression)
			} else {
				enter_name(t)
				r.referenced_name, r.name = visit_referenced_property_name(t, member_name)
				pctx.computed = true
				pctx.name = r.referenced_name
				exit_name(t)
			}
		}
		pctx.static_ = es_is_static(member)
		pctx.private_ = member_name.kind == .Private_Identifier
		pctx.access_get = member.kind == .Property_Declaration || member.kind == .Get_Accessor || member.kind == .Method_Declaration
		pctx.access_set = member.kind == .Property_Declaration || member.kind == .Set_Accessor
		if is_method_or_accessor(member) {
			method_extra_initializers_name := es_is_static(member) ? class_info.static_method_extra_initializers_name : class_info.instance_method_extra_initializers_name
			descriptor: ^Node
			if checker.is_private_identifier_class_element_declaration(member) && create_descriptor != .None {
				descriptor = create_descriptor_object(t, member, visit_nodes(r.modifiers, Visitor{async_only_visitor, t}), create_descriptor)
				r.descriptor_name = create_helper_variable(member, "descriptor")
				member_info.descriptor_name = r.descriptor_name
				descriptor = ef.create_assignment(r.descriptor_name, descriptor)
			}
			e := create_es_decorate_helper(t.ctx, ef.create_this(), descriptor != nil ? descriptor : ef.create_null(), member_decorators_name, pctx, ef.create_null(), method_extra_initializers_name)
			s := ef.create_expression_statement(e)
			ast.set_source_map_range(s, source_map_range(move_range_past_decorators(member)))
			append(statements, s)
		} else if member.kind == .Property_Declaration {
			member_info.initializers_name = create_helper_variable(member, "initializers")
			r.initializers_name = member_info.initializers_name
			member_info.extra_initializers_name = create_helper_variable(member, "extraInitializers")
			r.extra_initializers_name = member_info.extra_initializers_name
			if es_is_static(member) { r.this_arg = class_info.class_this }
			descriptor: ^Node
			if checker.is_private_identifier_class_element_declaration(member) && checker.has_accessor_modifier(member) && create_descriptor != .None {
				descriptor = create_descriptor_object(t, member, nil, create_descriptor)
				r.descriptor_name = create_helper_variable(member, "descriptor")
				member_info.descriptor_name = r.descriptor_name
				descriptor = ef.create_assignment(r.descriptor_name, descriptor)
			}
			e := create_es_decorate_helper(t.ctx, is_auto_accessor ? ef.create_this() : ef.create_null(), descriptor != nil ? descriptor : ef.create_null(),
				member_decorators_name, pctx, r.initializers_name, r.extra_initializers_name)
			s := ef.create_expression_statement(e)
			ast.set_source_map_range(s, source_map_range(move_range_past_decorators(member)))
			append(statements, s)
		}
	}
	if r.name == nil {
		enter_name(t)
		r.name = visit_property_name_d(t, member_name)
		exit_name(t)
	}
	if ast.list_len(r.modifiers) == 0 && (member.kind == .Method_Declaration || member.kind == .Property_Declaration) {
		ast.set_emit_flags(r.name, ast.get_emit_flags(r.name) + {.No_Leading_Comments})
	}
	return r
}

@(private = "file")
create_descriptor_object :: proc(t: ^TD, node: ^Node, modifiers: ^List, kind: Descriptor_Kind) -> ^Node {
	name := ast.node_name(node)
	#partial switch kind {
	case .Method:
		d := node.data.(ast.Function_Like)
		return ef.create_object_literal(ef.list1(create_descriptor_method(t, node, name, modifiers, d.asterisk_token, "value", visit_nodes(d.parameters, vd(t)), visit_node(d.body, vd(t)))))
	case .Get:
		d := node.data.(ast.Function_Like)
		return ef.create_object_literal(ef.list1(create_descriptor_method(t, node, name, modifiers, nil, "get", ef.create_node_array(nil), visit_node(d.body, vd(t)))))
	case .Set:
		d := node.data.(ast.Function_Like)
		return ef.create_object_literal(ef.list1(create_descriptor_method(t, node, name, modifiers, nil, "set", visit_nodes(d.parameters, vd(t)), visit_node(d.body, vd(t)))))
	case .Accessor_Property:
		return ef.create_object_literal(ef.lists(
			create_descriptor_method(t, node, name, modifiers, nil, "get", ef.create_node_array(nil), ef.create_block(ef.list1(
				ef.create_return(ef.create_property_access(ef.create_this(), ef.get_generated_private_name_for_node(name)))))),
			create_descriptor_method(t, node, name, modifiers, nil, "set", ef.list1(ef.create_parameter(nil, nil, ef.create_identifier("value"))), ef.create_block(ef.list1(
				ef.create_expression_statement(ef.create_assignment(ef.create_property_access(ef.create_this(), ef.get_generated_private_name_for_node(name)), ef.create_identifier("value"))))))))
	}
	return nil
}

@(private = "file")
create_descriptor_method :: proc(t: ^TD, original: ^Node, name: ^Node, modifiers: ^List, asterisk_token: ^Node, kind: string, parameters: ^List, body: ^Node) -> ^Node {
	fn := ef.create_function_expression(modifiers, asterisk_token, nil, nil, parameters, nil, body != nil ? body : ef.create_block(ef.create_node_array(nil)))
	ast.set_original_node(fn, original)
	ast.set_source_map_range(fn, source_map_range(move_range_past_decorators(original)))
	ast.set_emit_flags(fn, ast.EF_NO_COMMENTS)
	prefix := kind == "get" || kind == "set" ? kind : ""
	function_name := ef.create_string_literal_from_node(name)
	named_function := create_set_function_name_helper(t.ctx, fn, function_name, prefix)
	method := ef.create_property_assignment(ef.create_identifier(kind), named_function)
	ast.set_original_node(method, original)
	ast.set_source_map_range(method, source_map_range(move_range_past_decorators(original)))
	ast.set_emit_flags(method, ast.EF_NO_COMMENTS)
	return method
}

@(private = "file")
static_only_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return node.kind == .Static_Keyword ? node : nil
}

@(private = "file")
create_method_descriptor_forwarder :: proc(t: ^TD, modifiers_in: ^List, name: ^Node, descriptor_name: ^Node) -> ^Node {
	modifiers := visit_nodes(modifiers_in, Visitor{static_only_visitor, t})
	return create_get_accessor_declaration(modifiers, name, ef.create_node_array(nil), ef.create_block(ef.list1(
		ef.create_return(ef.create_property_access(descriptor_name, ef.create_identifier("value"))))))
}

@(private = "file")
create_get_accessor_descriptor_forwarder :: proc(t: ^TD, modifiers_in: ^List, name: ^Node, descriptor_name: ^Node) -> ^Node {
	modifiers := visit_nodes(modifiers_in, Visitor{static_only_visitor, t})
	return create_get_accessor_declaration(modifiers, name, ef.create_node_array(nil), ef.create_block(ef.list1(
		ef.create_return(ef.create_function_call_call(ef.create_property_access(descriptor_name, ef.create_identifier("get")), ef.create_this(), nil)))))
}

@(private = "file")
create_set_accessor_descriptor_forwarder :: proc(t: ^TD, modifiers_in: ^List, name: ^Node, descriptor_name: ^Node) -> ^Node {
	modifiers := visit_nodes(modifiers_in, Visitor{static_only_visitor, t})
	return create_set_accessor_declaration(modifiers, name, ef.list1(ef.create_parameter(nil, nil, ef.create_identifier("value"))), ef.create_block(ef.list1(
		ef.create_return(ef.create_function_call_call(ef.create_property_access(descriptor_name, ef.create_identifier("set")), ef.create_this(), []^Node{ef.create_identifier("value")})))))
}

@(private = "file")
visit_method_declaration_d :: proc(t: ^TD, node: ^Node) -> ^Node {
	enter_class_element(t, node)
	r := partial_transform_class_element(t, node, t.class_info, .Method)
	if r.descriptor_name != nil {
		exit_class_element(t)
		return finish_class_element_d(create_method_descriptor_forwarder(t, r.modifiers, r.name, r.descriptor_name), node)
	}
	d := node.data.(ast.Function_Like)
	nd := d
	nd.modifiers = r.modifiers
	nd.name = r.name
	nd.question_token = nil
	nd.type_parameters = nil
	nd.parameters = visit_nodes(d.parameters, vd(t))
	nd.type = nil
	nd.body = visit_node(d.body, vd(t))
	exit_class_element(t)
	return finish_class_element_d(ef.update_node(node, nd), node)
}

@(private = "file")
visit_get_accessor_declaration_d :: proc(t: ^TD, node: ^Node) -> ^Node {
	enter_class_element(t, node)
	r := partial_transform_class_element(t, node, t.class_info, .Get)
	if r.descriptor_name != nil {
		exit_class_element(t)
		return finish_class_element_d(create_get_accessor_descriptor_forwarder(t, r.modifiers, r.name, r.descriptor_name), node)
	}
	d := node.data.(ast.Function_Like)
	nd := d
	nd.modifiers = r.modifiers
	nd.name = r.name
	nd.parameters = visit_nodes(d.parameters, vd(t))
	nd.type = nil
	nd.body = visit_node(d.body, vd(t))
	exit_class_element(t)
	return finish_class_element_d(ef.update_node(node, nd), node)
}

@(private = "file")
visit_set_accessor_declaration_d :: proc(t: ^TD, node: ^Node) -> ^Node {
	enter_class_element(t, node)
	r := partial_transform_class_element(t, node, t.class_info, .Set)
	if r.descriptor_name != nil {
		exit_class_element(t)
		return finish_class_element_d(create_set_accessor_descriptor_forwarder(t, r.modifiers, r.name, r.descriptor_name), node)
	}
	d := node.data.(ast.Function_Like)
	nd := d
	nd.modifiers = r.modifiers
	nd.name = r.name
	nd.parameters = visit_nodes(d.parameters, vd(t))
	nd.body = visit_node(d.body, vd(t))
	exit_class_element(t)
	return finish_class_element_d(ef.update_node(node, nd), node)
}

@(private = "file")
visit_class_static_block_declaration_d :: proc(t: ^TD, node_in: ^Node) -> ^Node {
	node := node_in
	enter_class_element(t, node)
	result: ^Node
	if is_class_named_evaluation_helper_block(node) {
		result = visit_each_child(node, vd(t), t.ctx)
	} else if is_class_this_assignment_block(node) {
		saved := t.class_this
		t.class_this = nil
		result = visit_each_child(node, vd(t), t.ctx)
		t.class_this = saved
	} else {
		node = visit_each_child(node, vd(t), t.ctx)
		result = node
		if t.class_info != nil {
			t.class_info.has_static_initializers = true
			if len(t.class_info.pending_static_initializers) > 0 {
				statements := make([dynamic]^Node)
				for initializer in t.class_info.pending_static_initializers {
					s := ef.create_expression_statement(initializer)
					ast.set_source_map_range(s, ast.get_source_map_range(initializer))
					append(&statements, s)
				}
				static_block := ef.create_class_static_block_declaration(ef.create_block(ef.list_of(statements), true))
				result = many_of(static_block, result)
				t.class_info.pending_static_initializers = nil
			}
		}
	}
	exit_class_element(t)
	return result
}

@(private = "file")
visit_property_declaration_d :: proc(t: ^TD, node_in: ^Node) -> ^Node {
	node := node_in
	if is_named_evaluation(node, is_anonymous_class_needing_assigned_name, t) {
		node = transform_named_evaluation(t.ctx, node, can_ignore_empty_string_literal_in_assigned_name(node.data.(ast.Variable_Like).initializer))
	}
	enter_class_element(t, node)
	d := node.data.(ast.Variable_Like)
	r := partial_transform_class_element(t, node, t.class_info, checker.has_accessor_modifier(node) ? .Accessor_Property : .None)
	start_lexical_environment(t.ctx)
	initializer := visit_node(d.initializer, vd(t))
	if r.initializers_name != nil {
		initializer = create_run_initializers_helper(t.ctx, r.this_arg != nil ? r.this_arg : ef.create_this(), r.initializers_name, initializer != nil ? initializer : ef.create_void_zero())
	}
	if es_is_static(node) && t.class_info != nil && initializer != nil {
		t.class_info.has_static_initializers = true
	}
	declarations := end_lexical_environment(t.ctx)
	if len(declarations) > 0 {
		s := make([dynamic]^Node)
		append(&s, ..declarations[:])
		append(&s, ef.create_return(initializer))
		initializer = ef.create_immediately_invoked_arrow_function(s)
	}
	if t.class_info != nil {
		if es_is_static(node) {
			initializer = inject_pending_initializers(t.class_info, true, initializer)
			if r.extra_initializers_name != nil {
				append(&t.class_info.pending_static_initializers, create_run_initializers_helper(t.ctx, t.class_info.class_this != nil ? t.class_info.class_this : ef.create_this(), r.extra_initializers_name))
			}
		} else {
			initializer = inject_pending_initializers(t.class_info, false, initializer)
			if r.extra_initializers_name != nil {
				append(&t.class_info.pending_instance_initializers, create_run_initializers_helper(t.ctx, ef.create_this(), r.extra_initializers_name))
			}
		}
	}
	exit_class_element(t)
	if checker.has_accessor_modifier(node) && r.descriptor_name != nil {
		comment_range := comment_range_of_node(node)
		smr := ast.get_source_map_range(node)
		name := d.name
		getter_name, setter_name := name, name
		if name.kind == .Computed_Property_Name && !is_simple_inlineable_expression(name.data.(ast.Single).child) {
			if cache := find_computed_property_name_cache_assignment(name); cache != nil {
				getter_name = ef.update_node(name, ast.Single{child = visit_node(name.data.(ast.Single).child, vd(t))})
				setter_name = ef.update_node(name, ast.Single{child = cache.data.(ast.Binary).left})
			} else {
				temp := create_temp_variable(t.ctx)
				ast.set_source_map_range(temp, source_map_range(node_text_range(name.data.(ast.Single).child)))
				expression := visit_node(name.data.(ast.Single).child, vd(t))
				assignment := ef.create_assignment(temp, expression)
				ast.set_source_map_range(assignment, source_map_range(node_text_range(name.data.(ast.Single).child)))
				getter_name = ef.update_node(name, ast.Single{child = assignment})
				setter_name = ef.update_node(name, ast.Single{child = temp})
			}
		}
		modifiers_without_accessor := visit_nodes(r.modifiers, Visitor{not_accessor_visitor, t})
		bd := d
		bd.modifiers = modifiers_without_accessor
		bd.name = ef.get_generated_private_name_for_node(d.name, "", "_accessor_storage")
		bd.question_token = nil
		bd.exclamation_token = nil
		bd.type = nil
		bd.initializer = initializer
		backing_field := ef.update_node(node, bd)
		ast.set_original_node(backing_field, node)
		ast.set_emit_flags(backing_field, ast.EF_NO_COMMENTS)
		ast.set_source_map_range(backing_field, smr)
		ast.set_source_map_range(bd.name, source_map_range(node_text_range(d.name)))
		getter := create_get_accessor_descriptor_forwarder(t, modifiers_without_accessor, getter_name, r.descriptor_name)
		ast.set_original_node(getter, node)
		ast.set_comment_range(getter, comment_range)
		ast.set_source_map_range(getter, smr)
		setter := create_set_accessor_descriptor_forwarder(t, modifiers_without_accessor, setter_name, r.descriptor_name)
		ast.set_original_node(setter, node)
		ast.set_emit_flags(setter, ast.EF_NO_COMMENTS)
		ast.set_source_map_range(setter, smr)
		return many_of(backing_field, getter, setter)
	}
	nd := d
	nd.modifiers = r.modifiers
	nd.name = r.name
	nd.question_token = nil
	nd.exclamation_token = nil
	nd.type = nil
	nd.initializer = initializer
	return finish_class_element_d(ef.update_node(node, nd), node)
}

@(private = "file")
not_accessor_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return node.kind != .Accessor_Keyword ? node : nil
}

@(private = "file")
visit_parameter_declaration_d :: proc(t: ^TD, node_in: ^Node) -> ^Node {
	node := node_in
	if is_named_evaluation(node, is_anonymous_class_needing_assigned_name, t) {
		node = transform_named_evaluation(t.ctx, node, can_ignore_empty_string_literal_in_assigned_name(node.data.(ast.Variable_Like).initializer))
	}
	d := node.data.(ast.Variable_Like)
	nd := d
	nd.modifiers = nil
	nd.name = visit_node(d.name, vd(t))
	nd.question_token = nil
	nd.type = nil
	nd.initializer = visit_node(d.initializer, vd(t))
	updated := ef.update_node(node, nd)
	if updated != node {
		ast.set_comment_range(updated, comment_range_of_node(node))
		r := move_range_past_modifiers(node)
		updated.pos, updated.end = r.pos, r.end
		ast.set_source_map_range(updated, source_map_range(r))
		ast.set_emit_flags(nd.name, ast.get_emit_flags(nd.name) + {.No_Trailing_Source_Map})
	}
	return updated
}

@(private = "file")
is_anonymous_class_needing_assigned_name :: proc(user: rawptr, node: ^Node) -> bool {
	return node.kind == .Class_Expression && node.data.(ast.Class_Like).name == nil && is_decorated_class_like(node)
}

@(private = "file")
can_ignore_empty_string_literal_in_assigned_name :: proc(node: ^Node) -> bool {
	if node == nil { return false }
	inner := ef.skip_outer_expressions(node)
	return inner.kind == .Class_Expression && inner.data.(ast.Class_Like).name == nil && !checker.class_or_constructor_parameter_is_decorated(false, inner)
}

@(private = "file")
visit_binary_expression_d :: proc(t: ^TD, node_in: ^Node, discarded: bool) -> ^Node {
	node := node_in
	if is_destructuring_assignment(node) {
		d := node.data.(ast.Binary)
		nd := d
		nd.left = visit_assignment_pattern(t, d.left)
		nd.right = visit_node(d.right, vd(t))
		return ef.update_node(node, nd)
	}
	if is_assignment_expression_any(node) {
		if is_named_evaluation(node, is_anonymous_class_needing_assigned_name, t) {
			node = transform_named_evaluation(t.ctx, node, can_ignore_empty_string_literal_in_assigned_name(node.data.(ast.Binary).right))
			return visit_each_child(node, vd(t), t.ctx)
		}
		d := node.data.(ast.Binary)
		if is_super_property_node(d.left) && t.class_this != nil && t.class_super != nil {
			setter_name: ^Node
			if d.left.kind == .Element_Access_Expression {
				setter_name = visit_node(d.left.data.(ast.Access).name, vd(t))
			} else if d.left.data.(ast.Access).name.kind == .Identifier {
				setter_name = ef.create_string_literal_from_node(d.left.data.(ast.Access).name)
			}
			if setter_name != nil {
				expression := visit_node(d.right, vd(t))
				if checker.is_compound_assignment(d.operator_token.kind) {
					getter_name := setter_name
					if !is_simple_inlineable_expression(setter_name) {
						getter_name = create_temp_variable(t.ctx)
						setter_name = ef.create_assignment(getter_name, setter_name)
					}
					super_property_get := ef.create_reflect_get_call(t.class_super, getter_name, t.class_this)
					ast.set_original_node(super_property_get, d.left)
					ef.set_text_range(super_property_get, d.left)
					expression = ef.create_binary(super_property_get, get_non_assignment_operator_for_compound_assignment(d.operator_token.kind), expression)
					ef.set_text_range(expression, node)
				}
				temp: ^Node
				if !discarded { temp = create_temp_variable(t.ctx) }
				if temp != nil {
					expression = ef.create_assignment(temp, expression)
					ef.set_text_range(temp, node)
				}
				expression = ef.create_reflect_set_call(t.class_super, setter_name, expression, t.class_this)
				ast.set_original_node(expression, node)
				ef.set_text_range(expression, node)
				if temp != nil {
					expression = ef.create_comma(expression, temp)
					ef.set_text_range(expression, node)
				}
				return expression
			}
		}
	}
	d := node.data.(ast.Binary)
	if d.operator_token.kind == .Comma_Token {
		nd := d
		nd.left = visit_node(d.left, vdd(t))
		nd.right = visit_node(d.right, discarded ? vdd(t) : vd(t))
		return ef.update_node(node, nd)
	}
	return visit_each_child(node, vd(t), t.ctx)
}

@(private = "file")
visit_pre_or_postfix_unary_expression_d :: proc(t: ^TD, node: ^Node, discarded: bool) -> ^Node {
	d := node.data.(ast.Single)
	if d.op == .Plus_Plus_Token || d.op == .Minus_Minus_Token {
		operand := ast.skip_parentheses(d.child)
		if is_super_property_node(operand) && t.class_this != nil && t.class_super != nil {
			setter_name: ^Node
			if operand.kind == .Element_Access_Expression {
				setter_name = visit_node(operand.data.(ast.Access).name, vd(t))
			} else if operand.data.(ast.Access).name.kind == .Identifier {
				setter_name = ef.create_string_literal_from_node(operand.data.(ast.Access).name)
			}
			if setter_name != nil {
				getter_name := setter_name
				if !is_simple_inlineable_expression(setter_name) {
					getter_name = create_temp_variable(t.ctx)
					setter_name = ef.create_assignment(getter_name, setter_name)
				}
				expression := ef.create_reflect_get_call(t.class_super, getter_name, t.class_this)
				ast.set_original_node(expression, node)
				ef.set_text_range(expression, node)
				temp: ^Node
				if !discarded { temp = create_temp_variable(t.ctx) }
				expression = expand_pre_or_postfix_increment_or_decrement_expression(t.ctx, node, expression, temp)
				expression = ef.create_reflect_set_call(t.class_super, setter_name, expression, t.class_this)
				ast.set_original_node(expression, node)
				ef.set_text_range(expression, node)
				if temp != nil {
					expression = ef.create_comma(expression, temp)
					ef.set_text_range(expression, node)
				}
				return expression
			}
		}
	}
	return visit_each_child(node, vd(t), t.ctx)
}

@(private = "file")
visit_comma_list_expression_d :: proc(t: ^TD, node: ^Node, discarded: bool) -> ^Node {
	d := node.data.(ast.List_Node)
	elements := list_nodes(d.list)
	out := make([dynamic]^Node)
	changed := false
	for e, i in elements {
		v := (discarded || i < len(elements) - 1) ? vdd(t) : vd(t)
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
visit_referenced_property_name :: proc(t: ^TD, node: ^Node) -> (referenced_name: ^Node, name: ^Node) {
	if is_property_name_literal(node) || node.kind == .Private_Identifier {
		return ef.create_string_literal_from_node(node), visit_node(node, vd(t))
	}
	expr := node.data.(ast.Single).child
	if is_property_name_literal(expr) && expr.kind != .Identifier {
		return ef.create_string_literal_from_node(expr), visit_node(node, vd(t))
	}
	referenced_name = ef.get_generated_name_for_node(node)
	hoist_variable_declaration(t.ctx, referenced_name)
	key := create_prop_key_helper(t.ctx, visit_node(expr, vd(t)))
	assignment := ef.create_assignment(referenced_name, key)
	name = ef.update_node(node, ast.Single{child = inject_pending_expressions(t, assignment)})
	return
}

@(private = "file")
visit_property_name_d :: proc(t: ^TD, node: ^Node) -> ^Node {
	if node.kind == .Computed_Property_Name { return visit_computed_property_name_d(t, node) }
	return visit_node(node, vd(t))
}

@(private = "file")
visit_computed_property_name_d :: proc(t: ^TD, node: ^Node) -> ^Node {
	expression := visit_node(node.data.(ast.Single).child, vd(t))
	if !is_simple_inlineable_expression(expression) { expression = inject_pending_expressions(t, expression) }
	return ef.update_node(node, ast.Single{child = expression})
}

@(private = "file")
visit_destructuring_assignment_target :: proc(t: ^TD, node: ^Node) -> ^Node {
	if node.kind == .Object_Literal_Expression || node.kind == .Array_Literal_Expression { return visit_assignment_pattern(t, node) }
	if is_super_property_node(node) && t.class_this != nil && t.class_super != nil {
		property_name: ^Node
		if node.kind == .Element_Access_Expression {
			property_name = visit_node(node.data.(ast.Access).name, vd(t))
		} else if node.data.(ast.Access).name.kind == .Identifier {
			property_name = ef.create_string_literal_from_node(node.data.(ast.Access).name)
		}
		if property_name != nil {
			param_name := ef.create_temp_variable(nil, nil)
			expression := create_assignment_target_wrapper(param_name, ef.create_reflect_set_call(t.class_super, property_name, param_name, t.class_this))
			ast.set_original_node(expression, node)
			ef.set_text_range(expression, node)
			return expression
		}
	}
	return visit_each_child(node, vd(t), t.ctx)
}

@(private = "file")
visit_assignment_element :: proc(t: ^TD, node_in: ^Node) -> ^Node {
	node := node_in
	if is_assignment_expression_eq(node) {
		if is_named_evaluation(node, is_anonymous_class_needing_assigned_name, t) {
			node = transform_named_evaluation(t.ctx, node, can_ignore_empty_string_literal_in_assigned_name(node.data.(ast.Binary).right))
		}
		d := node.data.(ast.Binary)
		nd := d
		nd.left = visit_destructuring_assignment_target(t, d.left)
		nd.right = visit_node(d.right, vd(t))
		return ef.update_node(node, nd)
	}
	return visit_destructuring_assignment_target(t, node)
}

@(private = "file")
array_assignment_element_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^TD)user
	if node.kind == .Spread_Element {
		e := node.data.(ast.Single).child
		if ef.is_left_hand_side_expression(e) {
			return ef.update_node(node, ast.Single{child = visit_destructuring_assignment_target(t, e)})
		}
		return visit_each_child(node, vd(t), t.ctx)
	}
	if node.kind != .Omitted_Expression { return visit_assignment_element(t, node) }
	return visit_each_child(node, vd(t), t.ctx)
}

@(private = "file")
object_assignment_element_visitor :: proc(user: rawptr, node_in: ^Node) -> ^Node {
	t := cast(^TD)user
	node := node_in
	#partial switch node.kind {
	case .Spread_Assignment:
		e := node.data.(ast.Single).child
		if ef.is_left_hand_side_expression(e) {
			return ef.update_node(node, ast.Single{child = visit_destructuring_assignment_target(t, e)})
		}
	case .Shorthand_Property_Assignment:
		if is_named_evaluation(node, is_anonymous_class_needing_assigned_name, t) {
			node = transform_named_evaluation(t.ctx, node, can_ignore_empty_string_literal_in_assigned_name(node.data.(ast.Variable_Like).initializer))
		}
	case .Property_Assignment:
		d := node.data.(ast.Variable_Like)
		name := visit_node(d.name, vd(t))
		if is_assignment_expression_eq(d.initializer) {
			nd := d
			nd.name = name
			nd.initializer = visit_assignment_element(t, d.initializer)
			return ef.update_node(node, nd)
		}
		if ef.is_left_hand_side_expression(d.initializer) {
			nd := d
			nd.name = name
			nd.initializer = visit_destructuring_assignment_target(t, d.initializer)
			return ef.update_node(node, nd)
		}
	}
	return visit_each_child(node, vd(t), t.ctx)
}

@(private = "file")
visit_assignment_pattern :: proc(t: ^TD, node: ^Node) -> ^Node {
	d := node.data.(ast.List_Node)
	nd := d
	if node.kind == .Array_Literal_Expression {
		nd.list = visit_nodes(d.list, Visitor{array_assignment_element_visitor, t})
	} else {
		nd.list = visit_nodes(d.list, Visitor{object_assignment_element_visitor, t})
	}
	return ef.update_node(node, nd)
}

@(private = "file")
inject_pending_expressions_common :: proc(pending: ^[dynamic]^Node, expression: ^Node) -> ^Node {
	if len(pending) == 0 { return expression }
	if expression != nil {
		if expression.kind == .Parenthesized_Expression {
			append(pending, expression.data.(ast.Single).child)
			return ef.update_node(expression, ast.Single{child = ef.inline_expressions(pending[:])})
		}
		append(pending, expression)
		return ef.inline_expressions(pending[:])
	}
	return ef.inline_expressions(pending[:])
}

@(private = "file")
inject_pending_expressions :: proc(t: ^TD, expression: ^Node) -> ^Node {
	result := inject_pending_expressions_common(&t.pending_expressions, expression)
	if result != expression { t.pending_expressions = nil }
	return result
}

@(private = "file")
inject_pending_initializers :: proc(class_info: ^ES_Class_Info, is_static_: bool, expression: ^Node) -> ^Node {
	pending := is_static_ ? &class_info.pending_static_initializers : &class_info.pending_instance_initializers
	result := inject_pending_expressions_common(pending, expression)
	if result != expression {
		if is_static_ { class_info.pending_static_initializers = nil } else { class_info.pending_instance_initializers = nil }
	}
	return result
}

@(private = "file")
transform_all_decorators_of_declaration :: proc(t: ^TD, node: ^Node, parent: ^Node, is_class: bool) -> ([dynamic]^Node, bool) {
	all: All_Decorators
	ok: bool
	if is_class {
		all, ok = get_all_decorators_of_class(node, false)
	} else {
		all, ok = get_all_decorators_of_class_element(node, parent, false)
	}
	if !ok { return nil, false }
	exprs := make([dynamic]^Node)
	for d in all.decorators { append(&exprs, transform_decorator_d(t, d)) }
	return exprs, true
}

@(private = "file")
transform_decorator_d :: proc(t: ^TD, decorator: ^Node) -> ^Node {
	expression := visit_node(decorator.data.(ast.Single).child, vd(t))
	ast.set_emit_flags(expression, ast.get_emit_flags(expression) + ast.EF_NO_COMMENTS)
	inner := ef.skip_outer_expressions(expression)
	if ast.is_access_expression(inner) {
		this_arg, target := create_call_binding(t.ctx, expression, t.language_version, true)
		return ef.restore_outer_expressions(expression, create_function_bind_call(target, this_arg, nil))
	}
	return expression
}

@(private = "file")
create_metadata :: proc(name: ^Node, class_super: ^Node) -> ^Node {
	sym :: proc() -> ^Node { return ef.create_identifier("Symbol") }
	arg := class_super != nil ? create_symbol_metadata_reference(class_super) : ef.create_null()
	init := ef.create_conditional(
		ef.create_logical_and(ef.create_type_check(sym(), "function"), ef.create_property_access_name(sym(), "metadata")),
		ef.create_call(ef.create_property_access_name(ef.create_identifier("Object"), "create"), nil, ef.list1(arg)),
		ef.create_void_zero())
	return ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(ef.create_variable_declaration(name, nil, nil, init)), {.Const}))
}

@(private = "file")
create_symbol_metadata :: proc(target: ^Node, value: ^Node) -> ^Node {
	descriptor := ef.create_object_literal(ef.lists(
		prop("enumerable", ef.create_true()),
		prop("configurable", ef.create_true()),
		prop("writable", ef.create_true()),
		prop("value", value)))
	define_property := ef.create_object_define_property_call(target, ef.create_property_access_name(ef.create_identifier("Symbol"), "metadata"), descriptor)
	return ast.set_emit_flags(ef.create_if(value, ef.create_expression_statement(define_property)), {.Single_Line})
}

@(private = "file")
create_symbol_metadata_reference :: proc(class_super: ^Node) -> ^Node {
	return ef.create_binary(ef.create_element_access(class_super, ef.create_property_access_name(ef.create_identifier("Symbol"), "metadata")), .Question_Question_Token, ef.create_null())
}

@(private = "file")
is_property_name_literal :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Identifier, .String_Literal, .No_Substitution_Template_Literal, .Numeric_Literal: return true
	}
	return false
}
