package transformers

// Legacy (experimentalDecorators) decorators (TS
// transformers/legacyDecorators.ts transformLegacyDecorators).

import "../ast"
import "../checker"
import "../core"
import ef "../emitter"

Legacy_Decorators_Transformer :: struct {
	ctx:              ^Context,
	resolver:         ^checker.Checker,
	language_version: core.Script_Target,
	class_aliases:    map[^Node]^Node,
	has_class_aliases: bool,
}

@(private = "file")
TL :: Legacy_Decorators_Transformer

transform_legacy_decorators_create :: proc(ctx: ^Context) -> ^Legacy_Decorators_Transformer {
	t := new(Legacy_Decorators_Transformer)
	t.ctx = ctx
	t.resolver = ctx.resolver
	t.language_version = ctx.target
	add_substitute_hook(ctx, legacy_on_substitute_node, t)
	return t
}

transform_legacy_decorators_source_file :: proc(t: ^TL, node: ^Node) -> ^Node {
	visited := visit_each_child(node, vl(t), t.ctx)
	ast.add_emit_helpers(visited, read_emit_helpers(t.ctx)[:])
	return visited
}

@(private = "file") vl :: proc(t: ^TL) -> Visitor { return Visitor{legacy_visitor, t} }

@(private = "file")
legacy_modifier_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return node.kind == .Decorator ? nil : node
}

@(private = "file")
legacy_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^TL)user
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_DECORATORS == 0 { return node }
	#partial switch node.kind {
	case .Decorator: return nil
	case .Class_Declaration: return visit_class_declaration_l(t, node)
	case .Class_Expression:
		d := node.data.(ast.Class_Like)
		nd := d
		nd.modifiers = visit_nodes(d.modifiers, Visitor{legacy_modifier_visitor, t})
		nd.type_parameters = nil
		nd.heritage_clauses = visit_nodes(d.heritage_clauses, vl(t))
		nd.members = visit_nodes(d.members, vl(t))
		return ef.update_node(node, nd)
	case .Constructor:
		d := node.data.(ast.Function_Like)
		nd := d
		nd.modifiers = visit_nodes(d.modifiers, Visitor{legacy_modifier_visitor, t})
		nd.parameters = visit_nodes(d.parameters, vl(t))
		nd.body = visit_node(d.body, vl(t))
		return ef.update_node(node, nd)
	case .Method_Declaration, .Get_Accessor, .Set_Accessor:
		d := node.data.(ast.Function_Like)
		nd := d
		nd.modifiers = visit_nodes(d.modifiers, Visitor{legacy_modifier_visitor, t})
		nd.name = visit_node(d.name, vl(t))
		nd.question_token = nil
		nd.type_parameters = nil
		nd.parameters = visit_nodes(d.parameters, vl(t))
		nd.type = nil
		nd.body = visit_node(d.body, vl(t))
		return finish_class_element(ef.update_node(node, nd), node)
	case .Property_Declaration:
		if .Ambient in node.flags || ast.has_syntactic_modifier(node, .Ambient) { return nil }
		d := node.data.(ast.Variable_Like)
		nd := d
		nd.modifiers = visit_nodes(d.modifiers, Visitor{legacy_modifier_visitor, t})
		nd.name = visit_node(d.name, vl(t))
		nd.question_token = nil
		nd.exclamation_token = nil
		nd.type = nil
		nd.initializer = visit_node(d.initializer, vl(t))
		return finish_class_element(ef.update_node(node, nd), node)
	case .Parameter:
		d := node.data.(ast.Variable_Like)
		nd := d
		nd.modifiers = nil
		nd.name = visit_node(d.name, vl(t))
		nd.question_token = nil
		nd.type = nil
		nd.initializer = visit_node(d.initializer, vl(t))
		updated := ef.update_node(node, nd)
		if updated != node {
			ast.set_comment_range(updated, ast.Text_Range{node.pos, node.end})
			r := move_range_past_modifiers(node)
			updated.pos, updated.end = r.pos, r.end
			ast.set_source_map_range(updated, source_map_range(r))
			ast.set_emit_flags(updated.data.(ast.Variable_Like).name, {.No_Trailing_Source_Map})
		}
		return updated
	}
	return visit_each_child(node, vl(t), t.ctx)
}

@(private = "file")
finish_class_element :: proc(updated, original: ^Node) -> ^Node {
	if updated != original {
		ast.set_comment_range(updated, ast.Text_Range{original.pos, original.end})
		ast.set_source_map_range(updated, source_map_range(move_range_past_modifiers(original)))
	}
	return updated
}

@(private = "file")
visit_class_declaration_l :: proc(t: ^TL, node: ^Node) -> ^Node {
	if !(checker.class_or_constructor_parameter_is_decorated(true, node) || checker.child_is_decorated(true, node)) {
		return visit_each_child(node, vl(t), t.ctx)
	}
	name := node.data.(ast.Class_Like).name
	statements := checker.class_or_constructor_parameter_is_decorated(true, node) ? transform_class_declaration_with_class_decorators(t, node, name) : transform_class_declaration_without_class_decorators(t, node, name)
	return many(statements)
}

@(private = "file")
decorator_contains_private_identifier_in_expression :: proc(decorator: ^Node) -> bool {
	return ast.get_transform_flags(decorator) & ast.TF_CONTAINS_PRIVATE_IDENTIFIER_IN_EXPRESSION != 0
}

// All_Decorators: TS AllDecorators.
All_Decorators :: struct {
	decorators: [dynamic]^Node,
	parameters: [dynamic][dynamic]^Node, // nil entries for undecorated parameters
	has_parameters: bool,
	get_decorators: [dynamic]^Node,
	set_decorators: [dynamic]^Node,
}

get_decorators_of :: proc(node: ^Node) -> [dynamic]^Node {
	r := make([dynamic]^Node)
	for m in list_nodes(modifiers_of(node)) { if m.kind == .Decorator { append(&r, m) } }
	return r
}

@(private = "file")
get_decorators_of_parameters :: proc(node: ^Node) -> ([dynamic][dynamic]^Node, bool) {
	if node == nil { return nil, false }
	parameters := list_nodes(node.data.(ast.Function_Like).parameters)
	first_is_this := len(parameters) > 0 && ast.parameter_is_this_keyword(parameters[0])
	offset := first_is_this ? 1 : 0
	num := first_is_this ? len(parameters) - 1 : len(parameters)
	result: [dynamic][dynamic]^Node
	have := false
	for i in 0 ..< num {
		parameter := parameters[i + offset]
		if have || has_decorators(parameter) {
			if !have {
				have = true
				result = make([dynamic][dynamic]^Node, num)
			}
			result[i] = get_decorators_of(parameter)
		}
	}
	return result, have
}

@(private = "file")
some_parameter_decorators :: proc(p: [dynamic][dynamic]^Node) -> bool {
	return len(p) > 0
}

get_all_decorators_of_class :: proc(node: ^Node, use_legacy: bool) -> (All_Decorators, bool) {
	r: All_Decorators
	r.decorators = get_decorators_of(node)
	if use_legacy {
		r.parameters, r.has_parameters = get_decorators_of_parameters(checker.get_first_constructor_with_body(node))
	}
	if len(r.decorators) == 0 && !r.has_parameters { return r, false }
	return r, true
}

get_all_decorators_of_class_element :: proc(member, parent: ^Node, use_legacy: bool) -> (All_Decorators, bool) {
	#partial switch member.kind {
	case .Get_Accessor, .Set_Accessor:
		if !use_legacy { return get_all_decorators_of_method(member, false) }
		return get_all_decorators_of_accessors(member, parent, true)
	case .Method_Declaration:
		return get_all_decorators_of_method(member, use_legacy)
	case .Property_Declaration:
		r: All_Decorators
		r.decorators = get_decorators_of(member)
		return r, len(r.decorators) > 0
	}
	return {}, false
}

@(private = "file")
accessor_key :: proc(n: ^Node) -> (string, bool) {
	name := ast.get_name_of_declaration(n)
	if name == nil { return "", false }
	#partial switch name.kind {
	case .Identifier, .Private_Identifier: return ast.identifier_text(name), true
	case .String_Literal, .Numeric_Literal, .No_Substitution_Template_Literal: return name.data.(ast.Literal).text, true
	case .Computed_Property_Name:
		e := name.data.(ast.Single).child
		if e.kind == .String_Literal || e.kind == .Numeric_Literal { return e.data.(ast.Literal).text, true }
	}
	return "", false
}

// Accessor_Declarations_T: TS getAllAccessorDeclarations.
Accessor_Declarations_T :: struct { first, second, get, set: ^Node }

get_all_accessor_declarations_t :: proc(members: []^Node, accessor: ^Node) -> Accessor_Declarations_T {
	r: Accessor_Declarations_T
	key, ok := accessor_key(accessor)
	if !ok {
		r.first = accessor
		if accessor.kind == .Get_Accessor { r.get = accessor } else { r.set = accessor }
		return r
	}
	st := is_static(accessor)
	for m in members {
		if (m.kind == .Get_Accessor || m.kind == .Set_Accessor) && is_static(m) == st {
			k, ok2 := accessor_key(m)
			if ok2 && k == key {
				if r.first == nil { r.first = m } else if r.second == nil { r.second = m }
				if m.kind == .Get_Accessor && r.get == nil { r.get = m }
				if m.kind == .Set_Accessor && r.set == nil { r.set = m }
			}
		}
	}
	return r
}

@(private = "file")
get_all_decorators_of_accessors :: proc(accessor, parent: ^Node, use_legacy: bool) -> (All_Decorators, bool) {
	if ast.body_of(accessor) == nil { return {}, false }
	a := get_all_accessor_declarations_t(list_nodes(parent.data.(ast.Class_Like).members), accessor)
	first_with: ^Node
	if has_decorators(a.first) { first_with = a.first } else if a.second != nil && has_decorators(a.second) { first_with = a.second }
	if first_with == nil || accessor != first_with { return {}, false }
	r: All_Decorators
	r.decorators = get_decorators_of(first_with)
	if use_legacy { r.parameters, r.has_parameters = get_decorators_of_parameters(a.set) }
	if len(r.decorators) == 0 && !r.has_parameters { return r, false }
	if a.get != nil { r.get_decorators = get_decorators_of(a.get) }
	if a.set != nil { r.set_decorators = get_decorators_of(a.set) }
	return r, true
}

@(private = "file")
get_all_decorators_of_method :: proc(method: ^Node, use_legacy: bool) -> (All_Decorators, bool) {
	if ast.body_of(method) == nil { return {}, false }
	r: All_Decorators
	r.decorators = get_decorators_of(method)
	if use_legacy { r.parameters, r.has_parameters = get_decorators_of_parameters(method) }
	if len(r.decorators) == 0 && !r.has_parameters { return r, false }
	return r, true
}

@(private = "file")
has_class_element_with_decorator_containing_private_identifier_in_expression :: proc(node: ^Node) -> bool {
	for member in list_nodes(node.data.(ast.Class_Like).members) {
		#partial switch member.kind {
		case .Property_Declaration, .Method_Declaration, .Get_Accessor, .Set_Accessor:
		case: continue
		}
		all, ok := get_all_decorators_of_class_element(member, node, true)
		if !ok { continue }
		for d in all.decorators { if decorator_contains_private_identifier_in_expression(d) { return true } }
		for ps in all.parameters { for d in ps { if decorator_contains_private_identifier_in_expression(d) { return true } } }
	}
	return false
}

@(private = "file")
transform_decorators_of_class_elements :: proc(t: ^TL, node: ^Node, members_in: ^List) -> (members: ^List, decoration_statements: [dynamic]^Node) {
	members = members_in
	decoration_statements = make([dynamic]^Node)
	add_class_element_decoration_statements(t, &decoration_statements, node, false)
	add_class_element_decoration_statements(t, &decoration_statements, node, true)
	if has_class_element_with_decorator_containing_private_identifier_in_expression(node) {
		ms := make([dynamic]^Node)
		append(&ms, ..list_nodes(members))
		append(&ms, ef.create_class_static_block_declaration(ef.create_block(ef.list_of(decoration_statements), true)))
		members = ef.set_list_range(ef.list_of(ms), members_in)
		decoration_statements = nil
	}
	return
}

@(private = "file")
transform_class_declaration_without_class_decorators :: proc(t: ^TL, node: ^Node, name: ^Node) -> [dynamic]^Node {
	d := node.data.(ast.Class_Like)
	modifiers := visit_nodes(d.modifiers, Visitor{legacy_modifier_visitor, t})
	heritage_clauses := visit_nodes(d.heritage_clauses, vl(t))
	members, decoration_statements := transform_decorators_of_class_elements(t, node, visit_nodes(d.members, vl(t)))
	nd := d
	nd.modifiers = modifiers
	nd.name = name
	nd.type_parameters = nil
	nd.heritage_clauses = heritage_clauses
	nd.members = members
	updated := ef.update_node(node, nd)
	r := make([dynamic]^Node)
	append(&r, updated)
	append(&r, ..decoration_statements[:])
	return r
}

@(private = "file")
export_or_default_or_decorator_eliding :: proc(user: rawptr, node: ^Node) -> ^Node {
	if node.kind == .Export_Keyword || node.kind == .Default_Keyword || node.kind == .Decorator { return nil }
	return node
}

@(private = "file")
transform_class_declaration_with_class_decorators :: proc(t: ^TL, node: ^Node, name: ^Node) -> [dynamic]^Node {
	d := node.data.(ast.Class_Like)
	is_export := ast.has_syntactic_modifier(node, .Export)
	is_default := ast.has_syntactic_modifier(node, .Default)
	modifiers := visit_nodes(d.modifiers, Visitor{export_or_default_or_decorator_eliding, t})
	location := move_range_past_modifiers(node)
	class_alias := get_class_alias_if_needed(t, node)
	decl_name := t.language_version < .ES2015 ? ef.get_internal_name(node, false, true) : ef.get_local_name(node, false, true)
	heritage_clauses := visit_nodes(d.heritage_clauses, vl(t))
	members, decoration_statements := transform_decorators_of_class_elements(t, node, visit_nodes(d.members, vl(t)))
	assign_class_alias_in_static_block := false
	if t.language_version >= .ES2022 && class_alias != nil {
		for m in list_nodes(members) {
			if (m.kind == .Property_Declaration && ast.has_syntactic_modifier(m, .Static)) || m.kind == .Class_Static_Block_Declaration {
				assign_class_alias_in_static_block = true
				break
			}
		}
	}
	if assign_class_alias_in_static_block {
		ms := make([dynamic]^Node)
		append(&ms, ef.create_class_static_block_declaration(ef.create_block(ef.list1(ef.create_expression_statement(ef.create_assignment(class_alias, ef.create_this()))))))
		append(&ms, ..list_nodes(members))
		members = ef.set_list_range(ef.list_of(ms), members)
	}
	class_expression := ef.create_class_expression(modifiers, name != nil && ast.is_generated_identifier(name) ? nil : name, nil, heritage_clauses, members)
	ast.set_original_node(class_expression, node)
	set_range(class_expression, location)
	var_initializer := class_alias != nil && !assign_class_alias_in_static_block ? ef.create_assignment(class_alias, class_expression) : class_expression
	var_decl := ef.create_variable_declaration(decl_name, nil, nil, var_initializer)
	ast.set_original_node(var_decl, node)
	var_decl_list := ef.create_variable_declaration_list(ef.list1(var_decl), {.Let})
	var_statement := ef.create_variable_statement(nil, var_decl_list)
	ast.set_original_node(var_statement, node)
	set_range(var_statement, location)
	ast.set_comment_range(var_statement, ast.Text_Range{node.pos, node.end})
	statements := make([dynamic]^Node)
	append(&statements, var_statement)
	append(&statements, ..decoration_statements[:])
	add_constructor_decoration_statement(t, &statements, node)
	if is_export {
		if is_default {
			append(&statements, ef.create_export_default(decl_name))
		} else {
			append(&statements, ef.create_external_module_export(ef.get_declaration_name(node)))
		}
	}
	return statements
}

@(private = "file")
is_synthetic_metadata_decorator :: proc(node: ^Node) -> bool {
	return is_call_to_helper(node.data.(ast.Single).child, "__metadata")
}

@(private = "file")
transform_all_decorators_of_declaration :: proc(t: ^TL, all: All_Decorators) -> [dynamic]^Node {
	exprs := make([dynamic]^Node)
	for d in all.decorators { if !is_synthetic_metadata_decorator(d) { append(&exprs, transform_decorator(t, d)) } }
	for ps, i in all.parameters {
		for d in ps {
			helper := create_param_helper(t.ctx, transform_decorator(t, d), i)
			ef.set_text_range(helper, d.data.(ast.Single).child)
			ast.set_emit_flags(helper, ast.EF_NO_COMMENTS)
			append(&exprs, helper)
		}
	}
	for d in all.decorators { if is_synthetic_metadata_decorator(d) { append(&exprs, transform_decorator(t, d)) } }
	return exprs
}

@(private = "file")
transform_decorator :: proc(t: ^TL, decorator: ^Node) -> ^Node {
	return visit_node(decorator.data.(ast.Single).child, vl(t))
}

@(private = "file")
add_class_element_decoration_statements :: proc(t: ^TL, statements: ^[dynamic]^Node, node: ^Node, static_: bool) {
	for member in list_nodes(node.data.(ast.Class_Like).members) {
		if !(checker.node_or_child_is_decorated(true, member, node) && static_ == is_static(member)) { continue }
		e := generate_class_element_decoration_expression(t, node, member)
		if e != nil { append(statements, ef.create_expression_statement(e)) }
	}
}

@(private = "file")
generate_class_element_decoration_expression :: proc(t: ^TL, node, member: ^Node) -> ^Node {
	all, ok := get_all_decorators_of_class_element(member, node, true)
	if !ok { return nil }
	decorator_expressions := transform_all_decorators_of_declaration(t, all)
	prefix := is_static(member) ? ef.get_declaration_name(node) : ef.create_property_access_name(ef.get_declaration_name(node), "prototype")
	member_name := get_expression_for_property_name_l(member, !ast.has_syntactic_modifier(member, .Ambient))
	descriptor := member.kind == .Property_Declaration && !ast.has_syntactic_modifier(member, .Accessor) ? ef.create_void_zero() : ef.create_null()
	helper := create_decorate_helper(t.ctx, decorator_expressions[:], prefix, member_name, descriptor)
	ast.set_emit_flags(helper, ast.EF_NO_COMMENTS)
	ast.set_source_map_range(helper, source_map_range(move_range_past_modifiers(member)))
	return helper
}

@(private = "file")
add_constructor_decoration_statement :: proc(t: ^TL, statements: ^[dynamic]^Node, node: ^Node) {
	expression := generate_constructor_decoration_expression(t, node)
	if expression != nil {
		append(statements, ast.set_original_node(ef.create_expression_statement(expression), node))
	}
}

@(private = "file")
generate_constructor_decoration_expression :: proc(t: ^TL, node: ^Node) -> ^Node {
	all, ok := get_all_decorators_of_class(node, true)
	if !ok { return nil }
	decorator_expressions := transform_all_decorators_of_declaration(t, all)
	class_alias: ^Node
	if t.has_class_aliases { class_alias = t.class_aliases[ast.get_original_node(node)] }
	local_name := t.language_version < .ES2015 ? ef.get_internal_name(node, false, true) : ef.get_declaration_name(node, false, true)
	decorate := create_decorate_helper(t.ctx, decorator_expressions[:], local_name, nil, nil)
	expression := ef.create_assignment(local_name, class_alias != nil ? ef.create_assignment(class_alias, decorate) : decorate)
	ast.set_emit_flags(expression, ast.EF_NO_COMMENTS)
	ast.set_source_map_range(expression, source_map_range(move_range_past_modifiers(node)))
	return expression
}

create_decorate_helper :: proc(ctx: ^Context, decorator_expressions: []^Node, target: ^Node, member_name: ^Node, descriptor: ^Node) -> ^Node {
	request_emit_helper(ctx, &DECORATE_HELPER)
	args := make([dynamic]^Node)
	de := make([dynamic]^Node)
	append(&de, ..decorator_expressions)
	append(&args, ef.create_array_literal(ef.list_of(de), true))
	append(&args, target)
	if member_name != nil {
		append(&args, member_name)
		if descriptor != nil { append(&args, descriptor) }
	}
	return ef.create_call(get_unscoped_helper_name("__decorate"), nil, ef.list_of(args))
}

create_param_helper :: proc(ctx: ^Context, expression: ^Node, parameter_offset: int) -> ^Node {
	request_emit_helper(ctx, &PARAM_HELPER)
	return ef.create_call(get_unscoped_helper_name("__param"), nil, ef.lists(ef.create_numeric_literal_f64(f64(parameter_offset)), expression))
}

create_metadata_helper :: proc(ctx: ^Context, key: string, value: ^Node) -> ^Node {
	request_emit_helper(ctx, &METADATA_HELPER)
	return ef.create_call(get_unscoped_helper_name("__metadata"), nil, ef.lists(ef.create_string_literal(key), value))
}

@(private = "file")
get_expression_for_property_name_l :: proc(member: ^Node, generate_name_for_computed: bool) -> ^Node {
	name := ast.get_name_of_declaration(member)
	#partial switch name.kind {
	case .Private_Identifier: return ef.create_identifier("")
	case .Computed_Property_Name:
		e := name.data.(ast.Single).child
		return generate_name_for_computed && !is_simple_inlineable_expression(e) ? ef.get_generated_name_for_node(name) : e
	case .Identifier: return ef.create_string_literal(ast.identifier_text(name))
	}
	return ef.clone_node(name)
}

@(private = "file")
get_class_alias_if_needed :: proc(t: ^TL, node: ^Node) -> ^Node {
	if checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Contains_Constructor_Reference) {
		if !t.has_class_aliases {
			enable_substitution(t.ctx, .Identifier)
			t.has_class_aliases = true
			t.class_aliases = make(map[^Node]^Node)
		}
		name := node.data.(ast.Class_Like).name
		class_alias := ef.create_unique_name(name != nil && !ast.is_generated_identifier(name) ? ast.identifier_text(name) : "default")
		t.class_aliases[ast.get_original_node(node)] = class_alias
		hoist_variable_declaration(t.ctx, class_alias)
		return class_alias
	}
	return nil
}

@(private = "file")
legacy_on_substitute_node :: proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node_in: ^Node) -> ^Node {
	t := cast(^TL)user
	node := ctx_substitute_prev(ctx, prev, hint, node_in)
	if hint == .Expression && node.kind == .Identifier && t.has_class_aliases {
		if checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Constructor_Reference) {
			declaration := checker.resolver_get_referenced_value_declaration(t.resolver, node)
			if declaration != nil {
				if class_alias, ok := t.class_aliases[ast.get_original_node(declaration)]; ok {
					clone := ef.clone_node(class_alias)
					ast.set_source_map_range(clone, ast.Source_Map_Range{pos = node.pos, end = node.end})
					ast.set_comment_range(clone, ast.Text_Range{node.pos, node.end})
					return clone
				}
			}
		}
	}
	return node
}
