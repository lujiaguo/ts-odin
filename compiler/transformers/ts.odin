package transformers

// TypeScript syntax erasure (TS transformers/ts.ts transformTypeScript).

import "core:strings"
import "../ast"
import "../binder"
import "../checker"
import "../core"
import ef "../emitter"
import "../scanner"

@(private = "file") SUB_NAMESPACE_EXPORTS :: u32(1 << 1)
@(private = "file") SUB_NON_QUALIFIED_ENUM_MEMBERS :: u32(1 << 3)

Class_Fact :: enum u8 {
	Has_Static_Initialized_Properties,
	Has_Class_Or_Constructor_Parameter_Decorators,
	Has_Member_Decorators,
	Is_Export_Of_Namespace,
	Is_Named_External_Export,
	Is_Default_External_Export,
	Is_Derived_Class,
}
Class_Facts :: bit_set[Class_Fact; u8]
CF_HAS_ANY_DECORATORS :: Class_Facts{.Has_Class_Or_Constructor_Parameter_Decorators, .Has_Member_Decorators}
CF_MAY_NEED_IIFE :: CF_HAS_ANY_DECORATORS + {.Has_Static_Initialized_Properties}

TS_Transformer :: struct {
	ctx:               ^Context,
	resolver:          ^checker.Checker,
	options:           ^core.Compiler_Options,
	language_version:  core.Script_Target,
	module_kind:       core.Module_Kind,
	legacy_decorators: bool,
	type_serializer:   ^Type_Serializer,

	current_source_file:              ^Node,
	current_namespace:                ^Node,
	current_namespace_container_name: ^Node,
	current_lexical_scope:            ^Node,
	current_scope_first_decls:        ^map[string]^Node,
	enabled_substitutions:            u32,
	applicable_substitutions:         u32,
}

@(private = "file")
T :: TS_Transformer

transform_type_script_create :: proc(ctx: ^Context) -> ^TS_Transformer {
	t := new(TS_Transformer)
	t.ctx = ctx
	t.resolver = ctx.resolver
	t.options = ctx.options
	t.language_version = ctx.target
	t.module_kind = ctx.module_kind
	t.legacy_decorators = core.is_true(ctx.options.experimental_decorators)
	if core.is_true(ctx.options.emit_decorator_metadata) { t.type_serializer = type_serializer_create(ctx) }
	add_emit_hook(ctx, ts_on_emit_node, t)
	add_substitute_hook(ctx, ts_on_substitute_node, t)
	enable_substitution(ctx, .Property_Access_Expression)
	enable_substitution(ctx, .Element_Access_Expression)
	return t
}

transform_type_script_source_file :: proc(t: ^TS_Transformer, node: ^Node) -> ^Node {
	sf := node.data.(ast.Source_File_Data).file
	if sf != nil && sf.is_declaration_file { return node }
	t.current_source_file = node
	visited := save_state_and_invoke(t, node, visit_source_file)
	ast.add_emit_helpers(visited, read_emit_helpers(t.ctx)[:])
	t.current_source_file = nil
	return visited
}

// ---------------------------------------------------------------------------
// Visitors

@(private = "file")
save_state_and_invoke :: proc(t: ^T, node: ^Node, f: proc(t: ^T, node: ^Node) -> ^Node) -> ^Node {
	saved_scope := t.current_lexical_scope
	saved_first := t.current_scope_first_decls
	on_before_visit_node(t, node)
	visited := f(t, node)
	if t.current_lexical_scope != saved_scope { t.current_scope_first_decls = saved_first }
	t.current_lexical_scope = saved_scope
	return visited
}

@(private = "file")
on_before_visit_node :: proc(t: ^T, node: ^Node) {
	#partial switch node.kind {
	case .Source_File, .Case_Block, .Module_Block, .Block:
		t.current_lexical_scope = node
		t.current_scope_first_decls = nil
	case .Class_Declaration, .Function_Declaration:
		if ast.has_syntactic_modifier(node, .Ambient) { break }
		if ast.node_name(node) != nil { record_emitted_declaration_in_scope(t, node) }
	}
}

@(private = "file")
vis :: proc(t: ^T) -> Visitor { return Visitor{ts_visitor, t} }

@(private = "file")
ts_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return save_state_and_invoke(cast(^T)user, node, visitor_worker)
}

@(private = "file")
visitor_worker :: proc(t: ^T, node: ^Node) -> ^Node {
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_TYPESCRIPT != 0 { return visit_type_script(t, node) }
	return node
}

@(private = "file")
source_element_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return save_state_and_invoke(cast(^T)user, node, proc(t: ^T, node: ^Node) -> ^Node {
		#partial switch node.kind {
		case .Import_Declaration, .Import_Equals_Declaration, .Export_Assignment, .Export_Declaration:
			return visit_elidable_statement(t, node)
		}
		return visitor_worker(t, node)
	})
}

@(private = "file")
is_elision_blocked :: proc(node: ^Node) -> bool {
	parsed := ast.get_parse_tree_node(node)
	if parsed == node || node.kind == .Export_Assignment { return false }
	if parsed == nil || parsed.kind != node.kind { return true }
	#partial switch node.kind {
	case .Import_Declaration, .Export_Declaration:
		a, b := node.data.(ast.Module_Import_Export), parsed.data.(ast.Module_Import_Export)
		if a.clause != b.clause || a.attributes != b.attributes { return true }
	case .Import_Equals_Declaration:
		a, b := node.data.(ast.Declaration), parsed.data.(ast.Declaration)
		if a.name != b.name || a.is_type_only != b.is_type_only { return true }
		if a.body != b.body && (checker.is_entity_name(a.body) || checker.is_entity_name(b.body)) { return true }
	}
	return false
}

@(private = "file")
visit_elidable_statement :: proc(t: ^T, node: ^Node) -> ^Node {
	if is_elision_blocked(node) {
		if ast.get_transform_flags(node) & ast.TF_CONTAINS_TYPESCRIPT != 0 { return visit_each_child(node, vis(t), t.ctx) }
		return node
	}
	#partial switch node.kind {
	case .Import_Declaration:        return visit_import_declaration(t, node)
	case .Import_Equals_Declaration: return visit_import_equals_declaration(t, node)
	case .Export_Assignment:         return visit_export_assignment(t, node)
	case .Export_Declaration:        return visit_export_declaration(t, node)
	}
	unreachable()
}

@(private = "file")
namespace_element_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return save_state_and_invoke(cast(^T)user, node, proc(t: ^T, node: ^Node) -> ^Node {
		if node.kind == .Export_Declaration || node.kind == .Import_Declaration || node.kind == .Import_Clause ||
		   (node.kind == .Import_Equals_Declaration && node.data.(ast.Declaration).body.kind == .External_Module_Reference) {
			return nil
		}
		if ast.get_transform_flags(node) & ast.TF_CONTAINS_TYPESCRIPT != 0 || ast.has_syntactic_modifier(node, .Export) {
			return visit_type_script(t, node)
		}
		return node
	})
}

@(private = "file")
Parent_Visitor :: struct {
	t:      ^T,
	parent: ^Node,
}

@(private = "file")
parent_visitor :: proc(t: ^T, parent: ^Node, fn: proc(user: rawptr, node: ^Node) -> ^Node) -> Visitor {
	pv := new(Parent_Visitor)
	pv^ = {t, parent}
	return Visitor{fn, pv}
}

@(private = "file")
class_element_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	pv := cast(^Parent_Visitor)user
	t := pv.t
	saved_scope := t.current_lexical_scope
	saved_first := t.current_scope_first_decls
	on_before_visit_node(t, node)
	r: ^Node
	#partial switch node.kind {
	case .Constructor:                   r = visit_constructor(t, node)
	case .Property_Declaration:          r = visit_property_declaration(t, node, pv.parent)
	case .Get_Accessor, .Set_Accessor:   r = visit_accessor(t, node, pv.parent)
	case .Method_Declaration:            r = visit_method_declaration(t, node, pv.parent)
	case .Class_Static_Block_Declaration: r = visit_each_child(node, vis(t), t.ctx)
	case .Semicolon_Class_Element:       r = node
	case .Index_Signature:               r = nil
	case:                                r = node
	}
	if t.current_lexical_scope != saved_scope { t.current_scope_first_decls = saved_first }
	t.current_lexical_scope = saved_scope
	return r
}

@(private = "file")
object_literal_element_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	pv := cast(^Parent_Visitor)user
	t := pv.t
	saved_scope := t.current_lexical_scope
	saved_first := t.current_scope_first_decls
	on_before_visit_node(t, node)
	r: ^Node
	#partial switch node.kind {
	case .Property_Assignment, .Shorthand_Property_Assignment, .Spread_Assignment:
		r = ts_visitor(t, node)
	case .Get_Accessor, .Set_Accessor: r = visit_accessor(t, node, pv.parent)
	case .Method_Declaration:          r = visit_method_declaration(t, node, pv.parent)
	case:                              r = node
	}
	if t.current_lexical_scope != saved_scope { t.current_scope_first_decls = saved_first }
	t.current_lexical_scope = saved_scope
	return r
}

@(private = "file")
decorator_eliding_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return node.kind == .Decorator ? nil : ts_visitor(user, node)
}

@(private = "file")
modifier_eliding_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return is_modifier(node) ? nil : ts_visitor(user, node)
}

@(private = "file")
modifier_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^T)user
	if node.kind == .Decorator { return nil }
	if ast.modifier_to_flag(node.kind) & TYPESCRIPT_MODIFIERS != {} { return nil }
	if t.current_namespace != nil && node.kind == .Export_Keyword { return nil }
	return node
}

@(private = "file")
decorator_only_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return node.kind == .Decorator ? ts_visitor(user, node) : nil
}

@(private = "file")
visit_type_script :: proc(t: ^T, node: ^Node) -> ^Node {
	if ast.is_statement(node) && ast.has_syntactic_modifier(node, .Ambient) {
		return ef.create_not_emitted_statement(node)
	}
	#partial switch node.kind {
	case .Export_Keyword, .Default_Keyword:
		return t.current_namespace != nil ? nil : node
	case .Public_Keyword, .Private_Keyword, .Protected_Keyword, .Abstract_Keyword, .Override_Keyword, .Const_Keyword,
	     .Declare_Keyword, .Readonly_Keyword, .In_Keyword, .Out_Keyword, .Array_Type, .Tuple_Type, .Optional_Type,
	     .Rest_Type, .Type_Literal, .Type_Predicate, .Type_Parameter, .Any_Keyword, .Unknown_Keyword, .Boolean_Keyword,
	     .String_Keyword, .Number_Keyword, .Never_Keyword, .Void_Keyword, .Symbol_Keyword, .Constructor_Type,
	     .Function_Type, .Type_Query, .Type_Reference, .Union_Type, .Intersection_Type, .Conditional_Type,
	     .Parenthesized_Type, .This_Type, .Type_Operator, .Indexed_Access_Type, .Mapped_Type, .Literal_Type,
	     .Index_Signature:
		return nil
	case .Type_Alias_Declaration, .Interface_Declaration:
		return ef.create_not_emitted_statement(node)
	case .Namespace_Export_Declaration:
		return nil
	case .Class_Declaration:              return visit_class_declaration(t, node)
	case .Class_Expression:               return visit_class_expression(t, node)
	case .Heritage_Clause:                return visit_heritage_clause(t, node)
	case .Expression_With_Type_Arguments: return visit_expression_with_type_arguments(t, node)
	case .Object_Literal_Expression:      return visit_object_literal_expression(t, node)
	case .Function_Declaration:           return visit_function_declaration(t, node)
	case .Function_Expression:            return visit_function_expression(t, node)
	case .Arrow_Function:                 return visit_arrow_function(t, node)
	case .Parameter:                      return visit_parameter(t, node)
	case .Parenthesized_Expression:       return visit_parenthesized_expression(t, node)
	case .Type_Assertion_Expression, .As_Expression, .Satisfies_Expression:
		e := node.data.(ast.Pair).first
		if node.kind == .Type_Assertion_Expression { e = node.data.(ast.Pair).second }
		return ef.create_partially_emitted_expression(visit_node(e, vis(t)), node)
	case .Non_Null_Expression:
		return ef.create_partially_emitted_expression(visit_node(node.data.(ast.Single).child, vis(t)), node)
	case .Call_Expression, .New_Expression:
		d := node.data.(ast.Call)
		nd := d
		nd.expression = visit_node(d.expression, vis(t))
		nd.type_arguments = nil
		nd.arguments = visit_nodes(d.arguments, vis(t))
		return ef.update_node(node, nd)
	case .Tagged_Template_Expression:
		d := node.data.(ast.Tagged_Template)
		nd := d
		nd.tag = visit_node(d.tag, vis(t))
		nd.type_arguments = nil
		nd.template = visit_node(d.template, vis(t))
		return ef.update_node(node, nd)
	case .Enum_Declaration:      return visit_enum_declaration(t, node)
	case .Variable_Statement:    return visit_variable_statement(t, node)
	case .Variable_Declaration:  return visit_variable_declaration(t, node)
	case .Module_Declaration:    return visit_module_declaration(t, node)
	case .Import_Equals_Declaration: return visit_import_equals_declaration(t, node)
	case .Jsx_Self_Closing_Element, .Jsx_Opening_Element:
		d := node.data.(ast.Jsx_Opening)
		nd := d
		nd.tag_name = visit_node(d.tag_name, vis(t))
		nd.type_arguments = nil
		nd.attributes = visit_node(d.attributes, vis(t))
		return ef.update_node(node, nd)
	}
	return visit_each_child(node, vis(t), t.ctx)
}

@(private = "file")
visit_source_file :: proc(t: ^T, node: ^Node) -> ^Node {
	sf := node.data.(ast.Source_File_Data).file
	always_strict := core.get_strict_option_value(t.options, t.options.always_strict) &&
		!(ast.is_external_module(sf) && t.module_kind >= .ES2015) && !sf.is_json
	statements := visit_lexical_environment(node.data.(ast.Source_File_Data).statements, Visitor{source_element_visitor, t}, t.ctx, 0, always_strict)
	return ef.update_source_file_statements(node, statements)
}

@(private = "file")
visit_object_literal_expression :: proc(t: ^T, node: ^Node) -> ^Node {
	d := node.data.(ast.List_Node)
	nd := d
	nd.list = visit_nodes(d.list, parent_visitor(t, node, object_literal_element_visitor))
	return ef.update_node(node, nd)
}

// ---------------------------------------------------------------------------
// Classes

node_or_parameters_decorated :: proc(legacy: bool, node: ^Node) -> bool {
	if has_decorators(node) { return true }
	if !legacy { return false }
	#partial switch d in node.data {
	case ast.Function_Like:
		for p in list_nodes(d.parameters) { if has_decorators(p) { return true } }
	}
	return false
}

class_or_constructor_parameter_is_decorated :: proc(legacy: bool, node: ^Node) -> bool {
	if has_decorators(node) { return true }
	if !legacy { return false }
	ctor := checker.get_first_constructor_with_body(node)
	return ctor != nil && node_or_parameters_decorated(legacy, ctor) && !has_decorators(ctor)
}

child_is_decorated :: proc(legacy: bool, node: ^Node) -> bool {
	for m in list_nodes(node.data.(ast.Class_Like).members) {
		if m.kind == .Constructor {
			continue
		}
		if node_or_parameters_decorated(legacy, m) { return true }
	}
	return false
}

@(private = "file")
is_export_of_namespace :: proc(t: ^T, node: ^Node) -> bool {
	return t.current_namespace != nil && ast.has_syntactic_modifier(node, .Export)
}

@(private = "file")
is_external_module_export :: proc(t: ^T, node: ^Node) -> bool {
	return t.current_namespace == nil && ast.has_syntactic_modifier(node, .Export)
}

@(private = "file")
is_named_external_module_export :: proc(t: ^T, node: ^Node) -> bool {
	return is_external_module_export(t, node) && !ast.has_syntactic_modifier(node, .Default)
}

@(private = "file")
is_default_external_module_export :: proc(t: ^T, node: ^Node) -> bool {
	return is_external_module_export(t, node) && ast.has_syntactic_modifier(node, .Default)
}

@(private = "file")
get_class_facts :: proc(t: ^T, node: ^Node) -> Class_Facts {
	facts: Class_Facts
	if has_initialized_property(node, true, true) { facts += {.Has_Static_Initialized_Properties} }
	ext := checker.get_effective_base_type_node(node)
	if ext != nil && ef.skip_outer_expressions(ext.data.(ast.Type_Reference).name).kind != .Null_Keyword { facts += {.Is_Derived_Class} }
	if class_or_constructor_parameter_is_decorated(t.legacy_decorators, node) { facts += {.Has_Class_Or_Constructor_Parameter_Decorators} }
	if child_is_decorated(t.legacy_decorators, node) { facts += {.Has_Member_Decorators} }
	if is_export_of_namespace(t, node) {
		facts += {.Is_Export_Of_Namespace}
	} else if is_default_external_module_export(t, node) {
		facts += {.Is_Default_External_Export}
	} else if is_named_external_module_export(t, node) {
		facts += {.Is_Named_External_Export}
	}
	return facts
}

@(private = "file")
has_type_script_class_syntax :: proc(n: ^Node) -> bool {
	return ast.get_transform_flags(n) & ast.TF_CONTAINS_TYPESCRIPT_CLASS_SYNTAX != 0
}

@(private = "file")
is_class_like_declaration_with_type_script_syntax :: proc(node: ^Node) -> bool {
	d := node.data.(ast.Class_Like)
	if has_decorators(node) { return true }
	if d.type_parameters != nil && len(d.type_parameters.nodes) > 0 { return true }
	for h in list_nodes(d.heritage_clauses) { if has_type_script_class_syntax(h) { return true } }
	for m in list_nodes(d.members) { if has_type_script_class_syntax(m) { return true } }
	return false
}

@(private = "file")
visit_class_declaration :: proc(t: ^T, node: ^Node) -> ^Node {
	facts := get_class_facts(t, node)
	d := node.data.(ast.Class_Like)
	promote_to_iife := t.language_version <= .ES5 && facts & CF_MAY_NEED_IIFE != {}
	if !is_class_like_declaration_with_type_script_syntax(node) && !class_or_constructor_parameter_is_decorated(t.legacy_decorators, node) &&
	   !is_export_of_namespace(t, node) {
		nd := d
		nd.modifiers = visit_nodes(d.modifiers, Visitor{modifier_visitor, t})
		nd.type_parameters = nil
		nd.heritage_clauses = visit_nodes(d.heritage_clauses, vis(t))
		nd.members = visit_nodes(d.members, parent_visitor(t, node, class_element_visitor))
		return ef.update_node(node, nd)
	}
	if promote_to_iife { start_lexical_environment(t.ctx) }
	move_modifiers := promote_to_iife || .Is_Export_Of_Namespace in facts
	modifiers := move_modifiers ? visit_nodes(d.modifiers, Visitor{modifier_eliding_visitor, t}) : visit_nodes(d.modifiers, vis(t))
	if .Has_Class_Or_Constructor_Parameter_Decorators in facts { modifiers = inject_class_type_metadata(t, modifiers, node) }
	needs_name := move_modifiers && d.name == nil || .Has_Member_Decorators in facts || .Has_Static_Initialized_Properties in facts
	name := d.name
	if needs_name && name == nil { name = ef.get_generated_name_for_node(node) }
	nd := d
	nd.modifiers = modifiers
	nd.name = name
	nd.type_parameters = nil
	nd.heritage_clauses = visit_nodes(d.heritage_clauses, vis(t))
	nd.members = transform_class_members(t, node)
	class_declaration := ef.update_node(node, nd)
	emit_flags := ast.get_emit_flags(node)
	if .Has_Static_Initialized_Properties in facts { emit_flags += {.No_Trailing_Source_Map} }
	ast.set_emit_flags(class_declaration, emit_flags)

	statement: ^Node
	if promote_to_iife {
		statements := make([dynamic]^Node)
		append(&statements, class_declaration)
		sf := t.current_source_file.data.(ast.Source_File_Data).file
		close_pos := scanner.skip_trivia(sf.text, d.members.end)
		local_name := ef.get_internal_name(node)
		outer := ef.create_partially_emitted_expression(local_name)
		outer.end = close_pos + 1
		ast.set_emit_flags(outer, ast.EF_NO_COMMENTS)
		ret := ef.create_return(outer)
		ret.pos = close_pos
		ast.set_emit_flags(ret, ast.EF_NO_COMMENTS + ast.EF_NO_TOKEN_SOURCE_MAPS)
		append(&statements, ret)
		decls := end_lexical_environment(t.ctx)
		insert_statements_after_standard_prologue(&statements, decls[:])
		iife := ef.create_immediately_invoked_arrow_function(statements)
		ast.add_internal_emit_flags(iife, {.TypeScript_Class_Wrapper})
		var_decl := ef.create_variable_declaration(ef.get_local_name(node, false, false), nil, nil, iife)
		ast.set_original_node(var_decl, node)
		var_statement := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(var_decl), {.Let}))
		ast.set_original_node(var_statement, node)
		ast.set_comment_range(var_statement, node_text_range(node))
		ast.set_source_map_range(var_statement, source_map_range(move_range_past_decorators(node)))
		start_on_new_line(var_statement)
		statement = var_statement
	} else {
		statement = class_declaration
	}
	if move_modifiers {
		if .Is_Export_Of_Namespace in facts {
			return many_of(statement, create_export_member_assignment_statement(t, node))
		}
		if .Is_Default_External_Export in facts {
			return many_of(statement, ef.create_export_default(ef.get_local_name(node, false, true)))
		}
		if .Is_Named_External_Export in facts {
			return many_of(statement, ef.create_external_module_export(ef.get_declaration_name(node, false, true)))
		}
	}
	return statement
}

@(private = "file")
visit_class_expression :: proc(t: ^T, node: ^Node) -> ^Node {
	d := node.data.(ast.Class_Like)
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, Visitor{modifier_eliding_visitor, t})
	if class_or_constructor_parameter_is_decorated(t.legacy_decorators, node) { nd.modifiers = inject_class_type_metadata(t, nd.modifiers, node) }
	nd.type_parameters = nil
	nd.heritage_clauses = visit_nodes(d.heritage_clauses, vis(t))
	nd.members = transform_class_members(t, node)
	return ef.update_node(node, nd)
}

@(private = "file")
parameters_with_property_assignments :: proc(ctor: ^Node) -> [dynamic]^Node {
	r := make([dynamic]^Node)
	if ctor == nil { return r }
	for p in list_nodes(ctor.data.(ast.Function_Like).parameters) {
		if ast.is_parameter_property_declaration(p, ctor) { append(&r, p) }
	}
	return r
}

@(private = "file")
transform_class_members :: proc(t: ^T, node: ^Node) -> ^List {
	d := node.data.(ast.Class_Like)
	members := visit_nodes(d.members, parent_visitor(t, node, class_element_visitor))
	ctor := checker.get_first_constructor_with_body(node)
	params := parameters_with_property_assignments(ctor)
	if len(params) > 0 {
		new_members := make([dynamic]^Node)
		for p in params {
			pp := ef.create_property_declaration(nil, p.data.(ast.Variable_Like).name, nil, nil, nil)
			ast.set_original_node(pp, p)
			append(&new_members, pp)
		}
		append(&new_members, ..list_nodes(members))
		return ef.set_list_range(ef.list_of(new_members), d.members)
	}
	return members
}

@(private = "file")
visit_property_name_of_class_element :: proc(t: ^T, member: ^Node) -> ^Node {
	name := ast.node_name(member)
	if t.legacy_decorators && name.kind == .Computed_Property_Name && has_decorators(member) {
		expression := visit_node(name.data.(ast.Single).child, vis(t))
		inner := ef.skip_outer_expressions(expression, ef.OUTER_PARTIALLY_EMITTED)
		if !is_simple_inlineable_expression(inner) {
			generated := ef.get_generated_name_for_node(name)
			hoist_variable_declaration(t.ctx, generated)
			return ef.update_node(name, ast.Single{child = ef.create_assignment(generated, expression)})
		}
	}
	return visit_node(name, vis(t))
}

@(private = "file")
visit_heritage_clause :: proc(t: ^T, node: ^Node) -> ^Node {
	if node.data.(ast.List_Node).op == .Implements_Keyword { return nil }
	return visit_each_child(node, vis(t), t.ctx)
}

@(private = "file")
visit_expression_with_type_arguments :: proc(t: ^T, node: ^Node) -> ^Node {
	d := node.data.(ast.Type_Reference)
	nd := d
	nd.name = visit_node(d.name, vis(t))
	nd.type_arguments = nil
	return ef.update_node(node, nd)
}

@(private = "file")
should_emit_function_like_declaration :: proc(node: ^Node) -> bool {
	return !ast.node_is_missing(node.data.(ast.Function_Like).body)
}

@(private = "file")
visit_property_declaration :: proc(t: ^T, node: ^Node, parent: ^Node) -> ^Node {
	is_ambient := .Ambient in node.flags || ast.has_syntactic_modifier(node, .Abstract)
	if is_ambient && !(t.legacy_decorators && has_decorators(node)) { return nil }
	d := node.data.(ast.Variable_Like)
	modifiers: ^List
	if ast.is_class_like(parent) {
		modifiers = !is_ambient ? visit_nodes(d.modifiers, vis(t)) : visit_nodes(d.modifiers, Visitor{modifier_eliding_visitor, t})
	} else {
		modifiers = visit_nodes(d.modifiers, Visitor{decorator_eliding_visitor, t})
	}
	modifiers = inject_class_element_type_metadata(t, modifiers, node, parent)
	nd := d
	nd.question_token = nil
	nd.exclamation_token = nil
	nd.type = nil
	if is_ambient {
		ms := make([dynamic]^Node)
		append(&ms, ..list_nodes(modifiers))
		append(&ms, ef.create_modifier(.Declare_Keyword))
		nd.modifiers = ef.list_of(ms)
		nd.name = visit_node(d.name, vis(t))
		nd.initializer = nil
		return ef.update_node(node, nd)
	}
	nd.modifiers = modifiers
	nd.name = visit_property_name_of_class_element(t, node)
	nd.initializer = visit_node(d.initializer, vis(t))
	return ef.update_node(node, nd)
}

@(private = "file")
visit_constructor :: proc(t: ^T, node: ^Node) -> ^Node {
	if !should_emit_function_like_declaration(node) { return nil }
	d := node.data.(ast.Function_Like)
	nd := d
	nd.modifiers = nil
	nd.parameters = visit_parameter_list(d.parameters, vis(t), t.ctx)
	nd.body = transform_constructor_body(t, d.body, node)
	nd.type = nil
	nd.type_parameters = nil
	return ef.update_node(node, nd)
}

@(private = "file")
transform_constructor_body_worker :: proc(t: ^T, out: ^[dynamic]^Node, statements_in: ^List, statement_offset: int, super_path: []int, depth: int, initializers: []^Node) {
	super_index := super_path[depth]
	super_statement := statements_in.nodes[super_index]
	append(out, ..list_nodes(visit_nodes(statements_in, vis(t), statement_offset, super_index - statement_offset)))
	if super_statement.kind == .Try_Statement {
		td := super_statement.data.(ast.Triple)
		try_statements := make([dynamic]^Node)
		transform_constructor_body_worker(t, &try_statements, statements_of(td.first), 0, super_path, depth + 1, initializers)
		arr := ef.set_list_range(ef.list_of(try_statements), statements_of(td.first))
		ntd := td
		ntd.first = ef.update_block(td.first, arr)
		ntd.second = visit_node(td.second, vis(t))
		ntd.third = visit_node(td.third, vis(t))
		append(out, ef.update_node(super_statement, ntd))
	} else {
		append(out, ..list_nodes(visit_nodes(statements_in, vis(t), super_index, 1)))
		append(out, ..initializers)
	}
	append(out, ..list_nodes(visit_nodes(statements_in, vis(t), super_index + 1)))
}

@(private = "file")
transform_constructor_body :: proc(t: ^T, body: ^Node, ctor: ^Node) -> ^Node {
	params := parameters_with_property_assignments(ctor)
	if len(params) == 0 { return visit_function_body(body, vis(t), t.ctx) }
	statements := make([dynamic]^Node)
	resume_lexical_environment(t.ctx)
	body_statements := statements_of(body)
	prologue_count := copy_prologue(body_statements.nodes, &statements, false, vis(t))
	super_path := find_super_statement_index_path(body_statements.nodes, prologue_count)
	assignments := make([dynamic]^Node)
	for p in params {
		if a := transform_parameter_with_property_assignment(p); a != nil { append(&assignments, a) }
	}
	if len(super_path) > 0 {
		transform_constructor_body_worker(t, &statements, body_statements, prologue_count, super_path[:], 0, assignments[:])
	} else {
		append(&statements, ..assignments[:])
		append(&statements, ..list_nodes(visit_nodes(body_statements, vis(t), prologue_count)))
	}
	decls := end_lexical_environment(t.ctx)
	merged := ef.merge_lexical_environment(statements[:], decls[:])
	block := ef.create_block(ef.set_list_range(ef.list_of(merged), body_statements), true)
	ef.set_text_range(block, body)
	ast.set_original_node(block, body)
	return block
}

@(private = "file")
transform_parameter_with_property_assignment :: proc(node: ^Node) -> ^Node {
	name := node.data.(ast.Variable_Like).name
	if name.kind != .Identifier { return nil }
	property_name := ef.set_text_range(ef.clone_node(name), name)
	property_name.parent = name.parent
	ast.set_emit_flags(property_name, ast.EF_NO_COMMENTS + ast.EF_NO_SOURCE_MAP)
	local_name := ef.set_text_range(ef.clone_node(name), name)
	local_name.parent = name.parent
	ast.set_emit_flags(local_name, ast.EF_NO_COMMENTS)
	access := ef.set_text_range(ef.create_property_access(ef.create_this(), property_name), name)
	stmt := ef.create_expression_statement(ef.create_assignment(access, local_name))
	ast.set_original_node(stmt, node)
	set_range(stmt, move_range_pos(node, -1))
	return start_on_new_line(remove_all_comments(stmt))
}

@(private = "file")
visit_method_declaration :: proc(t: ^T, node: ^Node, parent: ^Node) -> ^Node {
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_TYPESCRIPT == 0 { return node }
	if !should_emit_function_like_declaration(node) { return nil }
	d := node.data.(ast.Function_Like)
	nd := d
	nd.modifiers = ast.is_class_like(parent) ? visit_nodes(d.modifiers, vis(t)) : visit_nodes(d.modifiers, Visitor{decorator_eliding_visitor, t})
	nd.modifiers = inject_class_element_type_metadata(t, nd.modifiers, node, parent)
	nd.name = visit_property_name_of_class_element(t, node)
	nd.question_token = nil
	nd.exclamation_token = nil
	nd.type_parameters = nil
	nd.parameters = visit_parameter_list(d.parameters, vis(t), t.ctx)
	nd.type = nil
	nd.body = visit_function_body(d.body, vis(t), t.ctx)
	return ef.update_node(node, nd)
}

@(private = "file")
visit_accessor :: proc(t: ^T, node: ^Node, parent: ^Node) -> ^Node {
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_TYPESCRIPT == 0 { return node }
	d := node.data.(ast.Function_Like)
	if ast.node_is_missing(d.body) && ast.has_syntactic_modifier(node, .Abstract) { return nil }
	nd := d
	nd.modifiers = ast.is_class_like(parent) ? visit_nodes(d.modifiers, vis(t)) : visit_nodes(d.modifiers, Visitor{decorator_eliding_visitor, t})
	nd.modifiers = inject_class_element_type_metadata(t, nd.modifiers, node, parent)
	nd.name = visit_property_name_of_class_element(t, node)
	nd.type_parameters = nil
	nd.parameters = visit_parameter_list(d.parameters, vis(t), t.ctx)
	nd.type = nil
	nd.body = visit_function_body(d.body, vis(t), t.ctx)
	if nd.body == nil { nd.body = ef.create_block(ef.create_node_array(nil)) }
	return ef.update_node(node, nd)
}

@(private = "file")
visit_function_declaration :: proc(t: ^T, node: ^Node) -> ^Node {
	if !should_emit_function_like_declaration(node) { return ef.create_not_emitted_statement(node) }
	d := node.data.(ast.Function_Like)
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, Visitor{modifier_visitor, t})
	nd.type_parameters = nil
	nd.parameters = visit_parameter_list(d.parameters, vis(t), t.ctx)
	nd.type = nil
	nd.body = visit_function_body(d.body, vis(t), t.ctx)
	if nd.body == nil { nd.body = ef.create_block(ef.create_node_array(nil)) }
	updated := ef.update_node(node, nd)
	if is_export_of_namespace(t, node) {
		return many_of(updated, create_export_member_assignment_statement(t, node))
	}
	return updated
}

@(private = "file")
visit_function_expression :: proc(t: ^T, node: ^Node) -> ^Node {
	if !should_emit_function_like_declaration(node) { return ef.create_omitted_expression() }
	d := node.data.(ast.Function_Like)
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, Visitor{modifier_visitor, t})
	nd.type_parameters = nil
	nd.parameters = visit_parameter_list(d.parameters, vis(t), t.ctx)
	nd.type = nil
	nd.body = visit_function_body(d.body, vis(t), t.ctx)
	if nd.body == nil { nd.body = ef.create_block(ef.create_node_array(nil)) }
	return ef.update_node(node, nd)
}

@(private = "file")
visit_arrow_function :: proc(t: ^T, node: ^Node) -> ^Node {
	d := node.data.(ast.Function_Like)
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, Visitor{modifier_visitor, t})
	nd.type_parameters = nil
	nd.parameters = visit_parameter_list(d.parameters, vis(t), t.ctx)
	nd.type = nil
	nd.body = visit_function_body(d.body, vis(t), t.ctx)
	return ef.update_node(node, nd)
}

@(private = "file")
visit_parameter :: proc(t: ^T, node: ^Node) -> ^Node {
	if ast.parameter_is_this_keyword(node) { return nil }
	d := node.data.(ast.Variable_Like)
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, Visitor{decorator_only_visitor, t})
	nd.name = visit_node(d.name, vis(t))
	nd.question_token = nil
	nd.type = nil
	nd.initializer = visit_node(d.initializer, vis(t))
	updated := ef.update_node(node, nd)
	if updated != node {
		ast.set_comment_range(updated, node_text_range(node))
		r := move_range_past_modifiers(node)
		set_range(updated, r)
		ast.set_source_map_range(updated, source_map_range(r))
		ast.set_emit_flags(nd.name, {.No_Trailing_Source_Map})
	}
	return updated
}

// ---------------------------------------------------------------------------
// Variables and expressions

@(private = "file")
visit_variable_statement :: proc(t: ^T, node: ^Node) -> ^Node {
	if is_export_of_namespace(t, node) {
		list := node.data.(ast.Statement_Like).child
		exprs := make([dynamic]^Node)
		for decl in list_nodes(list.data.(ast.List_Node).list) {
			if decl.data.(ast.Variable_Like).initializer == nil { continue }
			append(&exprs, transform_initialized_variable(t, decl))
		}
		if len(exprs) == 0 { return nil }
		return ef.set_text_range(ef.create_expression_statement(ef.inline_expressions(exprs[:])), node)
	}
	return visit_each_child(node, vis(t), t.ctx)
}

@(private = "file")
transform_initialized_variable :: proc(t: ^T, node: ^Node) -> ^Node {
	d := node.data.(ast.Variable_Like)
	if ast.is_binding_pattern(d.name) {
		return flatten_destructuring_assignment(node, vis(t), t.ctx, .All, false, create_namespace_export_expression, t)
	}
	return ef.set_text_range(ef.create_assignment(get_namespace_member_name(t, d.name), visit_node(d.initializer, vis(t))), node)
}

@(private = "file")
create_namespace_export_expression :: proc(user: rawptr, name, value: ^Node, location: ^Node) -> ^Node {
	t := cast(^T)user
	r := ef.create_assignment(get_namespace_member_name(t, name), value)
	if location != nil { ef.set_text_range(r, location) }
	return r
}

@(private = "file")
get_namespace_member_name :: proc(t: ^T, name: ^Node) -> ^Node {
	return ef.get_namespace_member_name(t.current_namespace_container_name, name, false, true)
}

@(private = "file")
visit_variable_declaration :: proc(t: ^T, node: ^Node) -> ^Node {
	d := node.data.(ast.Variable_Like)
	nd := d
	nd.name = visit_node(d.name, vis(t))
	nd.exclamation_token = nil
	nd.type = nil
	nd.initializer = visit_node(d.initializer, vis(t))
	updated := ef.update_node(node, nd)
	if d.type != nil { ast.get_or_create_emit_node(nd.name).type_node = d.type }
	return updated
}

@(private = "file")
visit_parenthesized_expression :: proc(t: ^T, node: ^Node) -> ^Node {
	e := node.data.(ast.Single).child
	inner := ef.skip_outer_expressions(e, ef.OUTER_ALL &~ (ef.OUTER_ASSERTIONS | ef.OUTER_EXPRESSIONS_WITH_TYPE_ARGUMENTS))
	if checker.is_assertion_expression(inner) || inner.kind == .Satisfies_Expression {
		return ef.create_partially_emitted_expression(visit_node(e, vis(t)), node)
	}
	return visit_each_child(node, vis(t), t.ctx)
}

// ---------------------------------------------------------------------------
// Enums

@(private = "file")
visit_enum_declaration :: proc(t: ^T, node: ^Node) -> ^Node {
	if ast.is_enum_const(node) && !core.should_preserve_const_enums(t.options) {
		return ef.create_not_emitted_statement(node)
	}
	statements := make([dynamic]^Node)
	emit_flags := ast.Emit_Flags{.Advise_On_Emit_Node}
	var_added := add_var_for_enum_or_module_declaration(t, &statements, node)
	if var_added && (t.module_kind != .System || t.current_lexical_scope != t.current_source_file) {
		emit_flags += {.No_Leading_Comments}
	}
	parameter_name := get_namespace_parameter_name(node)
	container_name := ef.get_generated_name_for_node(node)
	module_arg := create_module_arg(t, node)
	enum_statement := ef.create_expression_statement(ef.create_call(
		ef.create_function_expression(nil, nil, nil, nil, ef.list1(ef.create_parameter(nil, nil, parameter_name)), nil, transform_enum_body(t, node, container_name)),
		nil, ef.list1(module_arg)))
	ast.set_original_node(enum_statement, node)
	if var_added { clear_synthetic_comments(enum_statement) }
	ef.set_text_range(enum_statement, node)
	ast.add_emit_flags(enum_statement, emit_flags)
	append(&statements, enum_statement)
	return many(statements)
}

@(private = "file")
create_module_arg :: proc(t: ^T, node: ^Node) -> ^Node {
	export_name := is_export_of_namespace(t, node) ? ef.get_external_module_or_namespace_export_name(t.current_namespace_container_name, node, false, true) : ef.get_declaration_name(node, false, true)
	module_arg := ef.create_logical_or(export_name, ef.create_assignment(export_name, ef.create_object_literal(ef.create_node_array(nil))))
	if is_export_of_namespace(t, node) {
		module_arg = ef.create_assignment(ef.get_local_name(node, false, true), module_arg)
	}
	return module_arg
}

@(private = "file")
transform_enum_body :: proc(t: ^T, node: ^Node, local_name: ^Node) -> ^Node {
	saved := t.current_namespace_container_name
	t.current_namespace_container_name = local_name
	statements := make([dynamic]^Node)
	start_lexical_environment(t.ctx)
	d := node.data.(ast.Declaration)
	members := make([dynamic]^Node)
	for m in list_nodes(d.members) { append(&members, transform_enum_member(t, m)) }
	decls := end_lexical_environment(t.ctx)
	insert_statements_after_standard_prologue(&statements, decls[:])
	append(&statements, ..members[:])
	t.current_namespace_container_name = saved
	return ef.create_block(ef.set_list_range(ef.list_of(statements), d.members), true)
}

@(private = "file")
get_expression_for_property_name :: proc(member: ^Node, generate_name_for_computed: bool) -> ^Node {
	name := ast.node_name(member)
	#partial switch name.kind {
	case .Private_Identifier:
		return ef.create_identifier("")
	case .Computed_Property_Name:
		e := name.data.(ast.Single).child
		return generate_name_for_computed && !is_simple_inlineable_expression(e) ? ef.get_generated_name_for_node(name) : e
	case .Identifier:
		return ef.create_string_literal(name.data.(ast.Identifier).text)
	}
	return ef.clone_node(name)
}

@(private = "file")
transform_enum_member :: proc(t: ^T, member: ^Node) -> ^Node {
	name := get_expression_for_property_name(member, false)
	evaluated := checker.resolver_get_enum_member_value(t.resolver, member)
	value_expression := transform_enum_member_declaration_value(t, member, evaluated.value)
	cn := t.current_namespace_container_name
	inner := ef.create_assignment(ef.create_element_access(cn, name), value_expression)
	_, is_string := evaluated.value.(string)
	outer := is_string || evaluated.is_syntactically_string ? inner : ef.create_assignment(ef.create_element_access(cn, inner), name)
	return ef.set_text_range(ef.create_expression_statement(ef.set_text_range(outer, member)), member)
}

@(private = "file")
transform_enum_member_declaration_value :: proc(t: ^T, member: ^Node, value: checker.Evaluated_Value) -> ^Node {
	switch v in value {
	case string: return ef.create_string_literal(v)
	case f64:    return ef.create_numeric_literal_f64(v)
	}
	enable_substitution_for_non_qualified_enum_members(t)
	init := member.data.(ast.Variable_Like).initializer
	if init != nil { return visit_node(init, vis(t)) }
	return ef.create_void_zero()
}

// ---------------------------------------------------------------------------
// Namespaces

@(private = "file")
should_emit_module_declaration :: proc(t: ^T, node_in: ^Node) -> bool {
	node := ast.get_parse_tree_node(node_in)
	if node == nil || node.kind != .Module_Declaration { return true }
	state := binder.get_module_instance_state(node)
	return state == .Instantiated || (core.should_preserve_const_enums(t.options) && state == .Const_Enum_Only)
}

@(private = "file")
declared_name_in_scope :: proc(node: ^Node) -> string {
	return ast.node_name(node).data.(ast.Identifier).text
}

@(private = "file")
record_emitted_declaration_in_scope :: proc(t: ^T, node: ^Node) {
	if t.current_scope_first_decls == nil {
		t.current_scope_first_decls = new(map[string]^Node)
	}
	name := declared_name_in_scope(node)
	if !(name in t.current_scope_first_decls^) { t.current_scope_first_decls[name] = node }
}

@(private = "file")
is_first_emitted_declaration_in_scope :: proc(t: ^T, node: ^Node) -> bool {
	if t.current_scope_first_decls != nil {
		return t.current_scope_first_decls[declared_name_in_scope(node)] == node
	}
	return true
}

@(private = "file")
add_var_for_enum_or_module_declaration :: proc(t: ^T, statements: ^[dynamic]^Node, node: ^Node) -> bool {
	var_decl := ef.create_variable_declaration(ef.get_local_name(node, false, true))
	var_flags := t.current_lexical_scope.kind == .Source_File ? ast.Node_Flags{} : ast.Node_Flags{.Let}
	statement := ef.create_variable_statement(visit_nodes(ast.node_modifiers(node), Visitor{modifier_visitor, t}),
		ef.create_variable_declaration_list(ef.list1(var_decl), var_flags))
	ast.set_original_node(var_decl, node)
	clear_synthetic_comments(var_decl)
	ast.set_original_node(statement, node)
	record_emitted_declaration_in_scope(t, node)
	if is_first_emitted_declaration_in_scope(t, node) {
		if node.kind == .Enum_Declaration {
			ast.set_source_map_range(statement.data.(ast.Statement_Like).child, source_map_range(node_text_range(node)))
		} else {
			ast.set_source_map_range(statement, source_map_range(node_text_range(node)))
		}
		ast.set_comment_range(statement, node_text_range(node))
		ast.add_emit_flags(statement, {.No_Trailing_Comments})
		append(statements, statement)
		return true
	}
	return false
}

@(private = "file")
get_namespace_parameter_name :: proc(node: ^Node) -> ^Node {
	name := ef.get_generated_name_for_node(node)
	n := ast.node_name(node)
	ast.set_source_map_range(name, source_map_range(node_text_range(n)))
	return name
}

@(private = "file")
visit_module_declaration :: proc(t: ^T, node: ^Node) -> ^Node {
	if !should_emit_module_declaration(t, node) { return ef.create_not_emitted_statement(node) }
	enable_substitution_for_namespace_exports(t)
	statements := make([dynamic]^Node)
	emit_flags := ast.Emit_Flags{.Advise_On_Emit_Node}
	var_added := add_var_for_enum_or_module_declaration(t, &statements, node)
	if var_added && (t.module_kind != .System || t.current_lexical_scope != t.current_source_file) {
		emit_flags += {.No_Leading_Comments}
	}
	parameter_name := get_namespace_parameter_name(node)
	container_name := ef.get_generated_name_for_node(node)
	module_arg := create_module_arg(t, node)
	module_statement := ef.create_expression_statement(ef.create_call(
		ef.create_function_expression(nil, nil, nil, nil, ef.list1(ef.create_parameter(nil, nil, parameter_name)), nil, transform_module_body(t, node, container_name)),
		nil, ef.list1(module_arg)))
	ast.set_original_node(module_statement, node)
	if var_added { clear_synthetic_comments(module_statement) }
	ef.set_text_range(module_statement, node)
	ast.add_emit_flags(module_statement, emit_flags)
	append(&statements, module_statement)
	return many(statements)
}

@(private = "file")
Module_Body_Visit :: struct {
	t:   ^T,
	out: ^[dynamic]^Node,
}

@(private = "file")
transform_module_body :: proc(t: ^T, node: ^Node, namespace_local_name: ^Node) -> ^Node {
	saved_container := t.current_namespace_container_name
	saved_namespace := t.current_namespace
	saved_first := t.current_scope_first_decls
	t.current_namespace_container_name = namespace_local_name
	t.current_namespace = node
	t.current_scope_first_decls = nil
	statements := make([dynamic]^Node)
	start_lexical_environment(t.ctx)
	statements_location: ^List
	statements_range: Maybe(ast.Text_Range)
	block_location: ^Node
	body := node.data.(ast.Declaration).body
	if body != nil {
		if body.kind == .Module_Block {
			// saveStateAndInvoke(node.body, ...)
			saved_scope := t.current_lexical_scope
			saved_first2 := t.current_scope_first_decls
			on_before_visit_node(t, body)
			append(&statements, ..list_nodes(visit_nodes(body.data.(ast.List_Node).list, Visitor{namespace_element_visitor, t})))
			if t.current_lexical_scope != saved_scope { t.current_scope_first_decls = saved_first2 }
			t.current_lexical_scope = saved_scope
			statements_location = body.data.(ast.List_Node).list
			block_location = body
		} else {
			result := visit_module_declaration(t, body)
			if result != nil {
				if result.kind == .Syntax_List {
					append(&statements, ..result.data.(ast.List_Node).list.nodes)
				} else {
					append(&statements, result)
				}
			}
			inner := get_inner_most_module_declaration_from_dotted_module(node)
			mb := inner.data.(ast.Declaration).body
			l := mb.data.(ast.List_Node).list
			statements_range = ast.Text_Range{-1, l.end}
		}
	}
	decls := end_lexical_environment(t.ctx)
	insert_statements_after_standard_prologue(&statements, decls[:])
	t.current_namespace_container_name = saved_container
	t.current_namespace = saved_namespace
	t.current_scope_first_decls = saved_first
	arr := ef.list_of(statements)
	if statements_location != nil {
		ef.set_list_range(arr, statements_location)
	} else if r, ok := statements_range.?; ok {
		arr.pos, arr.end = r.pos, r.end
	}
	block := ef.create_block(arr, true)
	if block_location != nil { ef.set_text_range(block, block_location) }
	if body == nil || body.kind != .Module_Block {
		ast.set_emit_flags(block, ast.get_emit_flags(block) + ast.EF_NO_COMMENTS)
	}
	return block
}

@(private = "file")
get_inner_most_module_declaration_from_dotted_module :: proc(m: ^Node) -> ^Node {
	body := m.data.(ast.Declaration).body
	if body != nil && body.kind == .Module_Declaration {
		r := get_inner_most_module_declaration_from_dotted_module(body)
		return r != nil ? r : body
	}
	return nil
}

// ---------------------------------------------------------------------------
// Imports and exports

@(private = "file")
should_emit_alias_declaration :: proc(t: ^T, node: ^Node) -> bool {
	return core.is_true(t.options.verbatim_module_syntax) || ast.is_in_js_file(node) ||
		checker.resolver_is_referenced_alias_declaration(t.resolver, node)
}

@(private = "file")
visit_import_declaration :: proc(t: ^T, node: ^Node) -> ^Node {
	d := node.data.(ast.Module_Import_Export)
	if d.clause == nil { return node }
	if d.clause.data.(ast.Pair).is_type_only { return nil }
	import_clause := visit_import_clause(t, d.clause)
	if import_clause == nil { return nil }
	nd := d
	nd.modifiers = nil
	nd.clause = import_clause
	return ef.update_node(node, nd)
}

@(private = "file")
visit_import_clause :: proc(t: ^T, node: ^Node) -> ^Node {
	d := node.data.(ast.Pair)
	name := should_emit_alias_declaration(t, node) ? d.first : nil
	named_bindings := d.second != nil ? visit_named_import_bindings(t, d.second) : nil
	if name == nil && named_bindings == nil { return nil }
	nd := d
	nd.first = name
	nd.second = named_bindings
	return ef.update_node(node, nd)
}

@(private = "file")
visit_named_import_bindings :: proc(t: ^T, node: ^Node) -> ^Node {
	if node.kind == .Namespace_Import {
		return should_emit_alias_declaration(t, node) ? node : nil
	}
	allow_empty := core.is_true(t.options.verbatim_module_syntax)
	d := node.data.(ast.List_Node)
	elements := visit_nodes(d.list, Visitor{proc(user: rawptr, n: ^Node) -> ^Node {
		t := cast(^T)user
		return !n.data.(ast.Pair).is_type_only && should_emit_alias_declaration(t, n) ? n : nil
	}, t})
	if !allow_empty && len(list_nodes(elements)) == 0 { return nil }
	nd := d
	nd.list = elements
	return ef.update_node(node, nd)
}

@(private = "file")
visit_export_assignment :: proc(t: ^T, node: ^Node) -> ^Node {
	if core.is_true(t.options.verbatim_module_syntax) || checker.resolver_is_value_alias_declaration(t.resolver, node) {
		return visit_each_child(node, vis(t), t.ctx)
	}
	return nil
}

@(private = "file")
visit_export_specifier :: proc(user: rawptr, n: ^Node) -> ^Node {
	t := cast(^T)user
	return !n.data.(ast.Pair).is_type_only && (core.is_true(t.options.verbatim_module_syntax) || checker.resolver_is_value_alias_declaration(t.resolver, n)) ? n : nil
}

@(private = "file")
visit_export_declaration :: proc(t: ^T, node: ^Node) -> ^Node {
	d := node.data.(ast.Module_Import_Export)
	if d.is_type_only { return nil }
	if d.clause == nil || d.clause.kind == .Namespace_Export {
		return node
	}
	allow_empty := core.is_true(t.options.verbatim_module_syntax)
	cd := d.clause.data.(ast.List_Node)
	elements := visit_nodes(cd.list, Visitor{visit_export_specifier, t})
	if !allow_empty && len(list_nodes(elements)) == 0 { return nil }
	ncd := cd
	ncd.list = elements
	export_clause := ef.update_node(d.clause, ncd)
	nd := d
	nd.modifiers = nil
	nd.clause = export_clause
	return ef.update_node(node, nd)
}

@(private = "file")
should_emit_import_equals_declaration :: proc(t: ^T, node: ^Node) -> bool {
	sf := t.current_source_file.data.(ast.Source_File_Data).file
	return should_emit_alias_declaration(t, node) ||
		(!ast.is_external_module(sf) && checker.resolver_is_top_level_value_import_equals_with_entity_name(t.resolver, node))
}

@(private = "file")
visit_import_equals_declaration :: proc(t: ^T, node: ^Node) -> ^Node {
	d := node.data.(ast.Declaration)
	if d.is_type_only { return nil }
	if checker.is_external_module_import_equals_declaration(node) {
		if !should_emit_alias_declaration(t, node) { return nil }
		return visit_each_child(node, vis(t), t.ctx)
	}
	if !should_emit_import_equals_declaration(t, node) { return nil }
	module_reference := create_expression_from_entity_name(d.body)
	ast.set_emit_flags(module_reference, ast.EF_NO_COMMENTS + {.No_Nested_Comments})
	if is_named_external_module_export(t, node) || !is_export_of_namespace(t, node) {
		decl := ast.set_original_node(ef.create_variable_declaration(d.name, nil, nil, module_reference), node)
		stmt := ef.create_variable_statement(visit_nodes(d.modifiers, Visitor{modifier_visitor, t}), ef.create_variable_declaration_list(ef.list1(decl)))
		return ast.set_original_node(ef.set_text_range(stmt, node), node)
	}
	return ast.set_original_node(create_namespace_export(t, d.name, module_reference, node), node)
}

@(private = "file")
create_export_member_assignment_statement :: proc(t: ^T, node: ^Node) -> ^Node {
	expression := ef.create_assignment(ef.get_external_module_or_namespace_export_name(t.current_namespace_container_name, node, false, true), ef.get_local_name(node))
	name := ast.node_name(node)
	ast.set_source_map_range(expression, ast.Source_Map_Range{pos = name != nil ? name.pos : node.pos, end = node.end})
	statement := ef.create_expression_statement(expression)
	ast.set_source_map_range(statement, ast.Source_Map_Range{pos = -1, end = node.end})
	return statement
}

@(private = "file")
create_namespace_export :: proc(t: ^T, export_name, export_value: ^Node, location: ^Node) -> ^Node {
	s := ef.create_expression_statement(ef.create_assignment(ef.get_namespace_member_name(t.current_namespace_container_name, export_name, false, true), export_value))
	if location != nil { ef.set_text_range(s, location) }
	return s
}

// ---------------------------------------------------------------------------
// Substitutions

@(private = "file")
enable_substitution_for_non_qualified_enum_members :: proc(t: ^T) {
	if t.enabled_substitutions & SUB_NON_QUALIFIED_ENUM_MEMBERS == 0 {
		t.enabled_substitutions |= SUB_NON_QUALIFIED_ENUM_MEMBERS
		enable_substitution(t.ctx, .Identifier)
	}
}

@(private = "file")
enable_substitution_for_namespace_exports :: proc(t: ^T) {
	if t.enabled_substitutions & SUB_NAMESPACE_EXPORTS == 0 {
		t.enabled_substitutions |= SUB_NAMESPACE_EXPORTS
		enable_substitution(t.ctx, .Identifier)
		enable_substitution(t.ctx, .Shorthand_Property_Assignment)
		enable_emit_notification(t.ctx, .Module_Declaration)
	}
}

@(private = "file")
ts_on_emit_node :: proc(user: rawptr, ctx: ^Context, prev: int, p: ^ef.Printer, hint: Emit_Hint, node: ^Node) {
	t := cast(^T)user
	saved_applicable := t.applicable_substitutions
	saved_sf := t.current_source_file
	if node.kind == .Source_File { t.current_source_file = node }
	original := ast.get_original_node(node)
	if t.enabled_substitutions & SUB_NAMESPACE_EXPORTS != 0 && original.kind == .Module_Declaration {
		t.applicable_substitutions |= SUB_NAMESPACE_EXPORTS
	}
	if t.enabled_substitutions & SUB_NON_QUALIFIED_ENUM_MEMBERS != 0 && original.kind == .Enum_Declaration {
		t.applicable_substitutions |= SUB_NON_QUALIFIED_ENUM_MEMBERS
	}
	ctx_emit_prev(ctx, prev, p, hint, node)
	t.applicable_substitutions = saved_applicable
	t.current_source_file = saved_sf
}

@(private = "file")
ts_on_substitute_node :: proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node_in: ^Node) -> ^Node {
	t := cast(^T)user
	node := ctx_substitute_prev(ctx, prev, hint, node_in)
	if hint == .Expression {
		#partial switch node.kind {
		case .Identifier:
			if r := try_substitute_namespace_exported_name(t, node); r != nil { return r }
			return node
		case .Property_Access_Expression, .Element_Access_Expression:
			return substitute_constant_value(t, node)
		}
		return node
	}
	if node.kind == .Shorthand_Property_Assignment {
		if t.enabled_substitutions & SUB_NAMESPACE_EXPORTS != 0 {
			d := node.data.(ast.Variable_Like)
			exported := try_substitute_namespace_exported_name(t, d.name)
			if exported != nil {
				if d.initializer != nil {
					return ef.set_text_range(ef.create_property_assignment(d.name, ef.create_assignment(exported, d.initializer)), node)
				}
				return ef.set_text_range(ef.create_property_assignment(d.name, exported), node)
			}
		}
	}
	return node
}

@(private = "file")
try_substitute_namespace_exported_name :: proc(t: ^T, node: ^Node) -> ^Node {
	if t.enabled_substitutions & t.applicable_substitutions != 0 && !ast.is_generated_identifier(node) && .Local_Name not_in ast.get_emit_flags(node) {
		container := checker.resolver_get_referenced_export_container(t.resolver, node, false)
		if container != nil && container.kind != .Source_File {
			substitute := (t.applicable_substitutions & SUB_NAMESPACE_EXPORTS != 0 && container.kind == .Module_Declaration) ||
				(t.applicable_substitutions & SUB_NON_QUALIFIED_ENUM_MEMBERS != 0 && container.kind == .Enum_Declaration)
			if substitute {
				return ef.set_text_range(ef.create_property_access(ef.get_generated_name_for_node(container), node), node)
			}
		}
	}
	return nil
}

@(private = "file")
substitute_constant_value :: proc(t: ^T, node: ^Node) -> ^Node {
	if core.get_isolated_modules(t.options) { return node }
	value := checker.resolver_get_constant_value(t.resolver, node)
	substitute: ^Node
	switch v in value {
	case string:
		ast.get_or_create_emit_node(node).constant_value = v
		substitute = ef.create_string_literal(v)
	case f64:
		ast.get_or_create_emit_node(node).constant_value = v
		substitute = ef.create_numeric_literal_f64(v)
	case:
		return node
	}
	if !core.is_true(t.options.remove_comments) {
		original := node
		for original.original != nil { original = original.original }
		text, _ := strings.replace_all(get_source_text_of_node(original), "*/", "*_/")
		ast.add_synthetic_trailing_comment(substitute, .Multi_Line_Comment_Trivia, strings.concatenate({" ", text, " "}))
	}
	return substitute
}

@(private = "file")
class_element_or_class_element_parameter_is_decorated :: proc(legacy: bool, node, parent: ^Node) -> bool {
	parameters: ^List
	if node.kind == .Get_Accessor || node.kind == .Set_Accessor {
		a := get_all_accessor_declarations_t(list_nodes(parent.data.(ast.Class_Like).members), node)
		first_with: ^Node
		if has_decorators(a.first) { first_with = a.first } else if a.second != nil && has_decorators(a.second) { first_with = a.second }
		if first_with == nil || node != first_with { return false }
		if a.set != nil { parameters = a.set.data.(ast.Function_Like).parameters }
	} else if node.kind == .Method_Declaration {
		parameters = node.data.(ast.Function_Like).parameters
	}
	if checker.node_is_decorated(legacy, node, parent) { return true }
	for p in list_nodes(parameters) {
		if ast.parameter_is_this_keyword(p) { continue }
		if checker.node_is_decorated(legacy, p, node, parent) { return true }
	}
	return false
}

@(private = "file")
is_export_or_default_modifier :: proc(n: ^Node) -> bool {
	return n.kind == .Export_Keyword || n.kind == .Default_Keyword
}

@(private = "file")
inject_class_type_metadata :: proc(t: ^T, modifiers: ^List, node: ^Node) -> ^List {
	metadata := get_type_metadata(t, node, node)
	if len(metadata) == 0 { return modifiers }
	ms := list_nodes(modifiers)
	arr := make([dynamic]^Node)
	i := 0
	for i < len(ms) && is_export_or_default_modifier(ms[i]) { append(&arr, ms[i]); i += 1 }
	for m in ms { if m.kind == .Decorator { append(&arr, m) } }
	append(&arr, ..metadata[:])
	for m in ms[i:] { if is_modifier(m) { append(&arr, m) } }
	return ef.set_list_range(ef.list_of(arr), modifiers)
}

@(private = "file")
inject_class_element_type_metadata :: proc(t: ^T, modifiers: ^List, node, container: ^Node) -> ^List {
	if ast.is_class_like(container) && class_element_or_class_element_parameter_is_decorated(t.legacy_decorators, node, container) {
		metadata := get_type_metadata(t, node, container)
		if len(metadata) > 0 {
			ms := list_nodes(modifiers)
			arr := make([dynamic]^Node)
			for m in ms { if m.kind == .Decorator { append(&arr, m) } }
			append(&arr, ..metadata[:])
			for m in ms { if is_modifier(m) { append(&arr, m) } }
			return ef.set_list_range(ef.list_of(arr), modifiers)
		}
	}
	return modifiers
}

@(private = "file")
get_type_metadata :: proc(t: ^T, node, container: ^Node) -> [dynamic]^Node {
	if !t.legacy_decorators || t.type_serializer == nil { return nil }
	s := t.type_serializer
	decorators: [dynamic]^Node
	k := node.kind
	if k == .Method_Declaration || k == .Get_Accessor || k == .Set_Accessor || k == .Property_Declaration {
		append(&decorators, ef.create_decorator(create_metadata_helper(t.ctx, "design:type", serialize_type_of_node_ctx(s, t.current_lexical_scope, container, node, container))))
	}
	add_param := false
	#partial switch k {
	case .Class_Declaration, .Class_Expression: add_param = checker.get_first_constructor_with_body(node) != nil
	case .Method_Declaration, .Get_Accessor, .Set_Accessor: add_param = true
	}
	if add_param {
		append(&decorators, ef.create_decorator(create_metadata_helper(t.ctx, "design:paramtypes", serialize_parameter_types_of_node_ctx(s, t.current_lexical_scope, container, node, container))))
	}
	if k == .Method_Declaration {
		append(&decorators, ef.create_decorator(create_metadata_helper(t.ctx, "design:returntype", serialize_return_type_of_node_ctx(s, t.current_lexical_scope, container, node))))
	}
	return decorators
}
