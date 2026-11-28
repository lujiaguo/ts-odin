package transformers

// Class fields transform, part 2: class declarations/expressions,
// constructors, property initializers, private environments, destructuring
// targets and the emit hooks (TS transformers/classFields.ts).

import "../ast"
import "../checker"
import ef "../emitter"

@(private = "file")
get_private_instance_methods_and_accessors :: proc(node: ^Node) -> [dynamic]^Node {
	r := make([dynamic]^Node)
	for m in class_members_of(node) {
		if is_non_static_method_or_accessor_with_private_name(m) { append(&r, m) }
	}
	return r
}

@(private = "file")
get_class_facts :: proc(t: ^CF, node: ^Node) -> CF_Facts {
	facts: CF_Facts
	original := ast.get_original_node(node)
	if ast.is_class_like(original) && class_or_constructor_parameter_is_decorated(t.legacy_decorators, original) {
		facts += {.Class_Was_Decorated}
	}
	if t.transform_private_elements_or_class_static_blocks && (class_has_class_this_assignment(node) || class_has_explicitly_assigned_name(node)) {
		facts += {.Needs_Class_Constructor_Reference}
	}
	contains_public_instance_fields := false
	contains_initialized_public_instance_fields := false
	contains_instance_private_elements := false
	contains_instance_auto_accessors := false
	class_name := node.data.(ast.Class_Like).name
	for member in class_members_of(node) {
		if is_static_element(member) {
			name := ast.get_name_of_declaration(member)
			if name != nil && (name.kind == .Private_Identifier || ast.is_auto_accessor_property_declaration(member)) && t.transform_private_elements_or_class_static_blocks {
				facts += {.Needs_Class_Constructor_Reference}
			} else if ast.is_auto_accessor_property_declaration(member) && t.transform_auto_accessors == .True && class_name == nil && (node.emit_node == nil || node.emit_node.class_this == nil) {
				facts += {.Needs_Class_Constructor_Reference}
			}
			if member.kind == .Property_Declaration || member.kind == .Class_Static_Block_Declaration {
				tf := ast.get_transform_flags(member)
				if t.transform_this_in_static_initializers && tf & ast.TF_CONTAINS_LEXICAL_THIS != 0 {
					facts += {.Needs_Substitution_For_This_In_Class_Static_Field}
					if .Class_Was_Decorated not_in facts { facts += {.Needs_Class_Constructor_Reference} }
				}
				if t.transform_super_in_static_initializers && tf & ast.TF_CONTAINS_LEXICAL_SUPER != 0 {
					if .Class_Was_Decorated not_in facts { facts += {.Needs_Class_Constructor_Reference, .Needs_Class_Super_Reference} }
				}
			}
		} else if !ast.has_syntactic_modifier(ast.get_original_node(member), .Abstract) {
			if ast.is_auto_accessor_property_declaration(member) {
				contains_instance_auto_accessors = true
				contains_instance_private_elements ||= ast.is_private_identifier_class_element_declaration(member)
			} else if ast.is_private_identifier_class_element_declaration(member) {
				contains_instance_private_elements = true
				if checker.resolver_has_node_check_flag(t.resolver, member, checker.NCF_Contains_Constructor_Reference) {
					facts += {.Needs_Class_Constructor_Reference}
				}
			} else if member.kind == .Property_Declaration {
				contains_public_instance_fields = true
				contains_initialized_public_instance_fields ||= member.data.(ast.Variable_Like).initializer != nil
			}
		}
	}
	will_hoist := t.transform_initializers_using_define && contains_public_instance_fields ||
		t.transform_initializers_using_set && contains_initialized_public_instance_fields ||
		t.transform_private_elements_or_class_static_blocks && contains_instance_private_elements ||
		t.transform_private_elements_or_class_static_blocks && contains_instance_auto_accessors && t.transform_auto_accessors == .True
	if will_hoist { facts += {.Will_Hoist_Initializers_To_Constructor} }
	return facts
}

visit_expression_with_type_arguments_in_heritage_clause_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	facts: CF_Facts
	if t.lex != nil && t.lex.data != nil { facts = t.lex.data.facts }
	if .Needs_Class_Super_Reference in facts {
		temp := create_temp_variable(t.ctx, true, true)
		get_class_lexical_environment(t).super_class_reference = temp
		d := node.data.(ast.Type_Reference)
		return ef.update_node(node, ast.Type_Reference{name = ef.create_assignment(temp, visit_node(d.name, cfv(t)))})
	}
	return visit_each_child(node, cfv(t), t.ctx)
}

@(private = "file")
Class_Visit_Proc :: proc(t: ^CF, node: ^Node, facts: CF_Facts) -> ^Node

@(private = "file")
visit_in_new_class_lexical_environment :: proc(t: ^CF, node: ^Node, f: Class_Visit_Proc) -> ^Node {
	saved_container := t.current_class_container
	saved_pending := t.pending_expressions
	saved_lex := t.lex
	t.current_class_container = node
	t.pending_expressions = nil
	start_class_lexical_environment(t)
	always_private_static := .Transform_Private_Static_Elements in ast.get_internal_emit_flags(node)
	if t.transform_private_elements_or_class_static_blocks || always_private_static {
		name := ast.get_name_of_declaration(node)
		if name != nil && name.kind == .Identifier {
			get_private_identifier_environment(t).class_name = name
		} else if node.emit_node != nil && node.emit_node.assigned_name != nil {
			an := node.emit_node.assigned_name
			if an.kind == .String_Literal {
				ld := an.data.(ast.Literal)
				if ld.text_source_node != nil && ld.text_source_node.kind == .Identifier {
					get_private_identifier_environment(t).class_name = ld.text_source_node
				} else if checker.is_identifier_text_for_target(ld.text, t.language_version) {
					get_private_identifier_environment(t).class_name = ef.create_identifier(ld.text)
				}
			}
		}
	}
	if t.transform_private_elements_or_class_static_blocks {
		methods := get_private_instance_methods_and_accessors(node)
		if len(methods) > 0 {
			get_private_identifier_environment(t).weak_set_name = create_hoisted_variable_for_class(t, "instances", nil, ast.get_name_of_declaration(methods[0]))
		}
	}
	facts := get_class_facts(t, node)
	if facts != {} { get_class_lexical_environment(t).facts = facts }
	if .Needs_Substitution_For_This_In_Class_Static_Field in facts { enable_substitution_for_class_static_this_or_super_reference(t) }
	result := f(t, node, facts)
	end_class_lexical_environment(t)
	assert(t.lex == saved_lex)
	t.current_class_container = saved_container
	t.pending_expressions = saved_pending
	return result
}

visit_class_declaration_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	return visit_in_new_class_lexical_environment(t, node, visit_class_declaration_in_new_env)
}

@(private = "file")
visit_class_declaration_in_new_env :: proc(t: ^CF, node: ^Node, facts: CF_Facts) -> ^Node {
	pending_class_reference_assignment: ^Node
	class_this := node.emit_node != nil ? node.emit_node.class_this : nil
	if .Needs_Class_Constructor_Reference in facts {
		if t.transform_private_elements_or_class_static_blocks && class_this != nil {
			get_class_lexical_environment(t).class_constructor = class_this
			pending_class_reference_assignment = ef.create_assignment(class_this, ef.get_internal_name(node))
		} else {
			temp := create_temp_variable(t.ctx, true, true)
			get_class_lexical_environment(t).class_constructor = ef.clone_node(temp)
			pending_class_reference_assignment = ef.create_assignment(temp, ef.get_internal_name(node))
		}
	}
	if class_this != nil { get_class_lexical_environment(t).class_this = class_this }
	is_class_with_constructor_reference := checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Contains_Constructor_Reference)
	is_export := ast.has_syntactic_modifier(node, .Export)
	is_default := ast.has_syntactic_modifier(node, .Default)
	d := node.data.(ast.Class_Like)
	modifiers := visit_nodes(d.modifiers, cf_modifier_v(t))
	heritage_clauses := visit_nodes(d.heritage_clauses, cf_heritage_v(t))
	members, prologue := transform_class_members(t, node)
	statements := make([dynamic]^Node)
	if pending_class_reference_assignment != nil {
		inject_at(get_pending_expressions(t), 0, pending_class_reference_assignment)
	}
	if len(t.pending_expressions) > 0 {
		append(&statements, ef.create_expression_statement(ef.inline_expressions(t.pending_expressions[:])))
	}
	if t.transform_initializers_using_set || t.transform_private_elements_or_class_static_blocks || .Transform_Private_Static_Elements in ast.get_internal_emit_flags(node) {
		static_properties := get_static_properties_and_class_static_block(node)
		if len(static_properties) > 0 {
			add_property_or_class_static_block_statements(t, &statements, static_properties[:], ef.get_internal_name(node))
		}
	}
	if len(statements) > 0 && is_export && is_default {
		ms := make([dynamic]^Node)
		for m in list_nodes(modifiers) {
			if m.kind != .Export_Keyword && m.kind != .Default_Keyword { append(&ms, m) }
		}
		modifiers = len(ms) > 0 ? ef.set_list_range(ef.list_of(ms), modifiers) : nil
		append(&statements, ef.create_export_assignment(nil, false, ef.get_local_name(node, false, true)))
	}
	alias := get_class_lexical_environment(t).class_constructor
	if is_class_with_constructor_reference && alias != nil {
		enable_substitution_for_class_aliases(t)
		t.class_aliases[ast.get_original_node(node)] = alias
	}
	nd := d
	nd.modifiers = modifiers
	nd.type_parameters = nil
	nd.heritage_clauses = heritage_clauses
	nd.members = members
	class_decl := ef.update_node(node, nd)
	inject_at(&statements, 0, class_decl)
	if prologue != nil {
		inject_at(&statements, 0, ef.create_expression_statement(prologue))
	}
	return many(statements)
}

visit_class_expression_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	return visit_in_new_class_lexical_environment(t, node, visit_class_expression_in_new_env)
}

@(private = "file")
create_class_temp_var :: proc(t: ^CF, node: ^Node, requires_block_scoped_var: bool) -> ^Node {
	class_this := node.emit_node != nil ? node.emit_node.class_this : nil
	if t.transform_private_elements_or_class_static_blocks && class_this != nil {
		get_class_lexical_environment(t).class_constructor = class_this
		return class_this
	}
	temp := create_temp_variable(t.ctx, !requires_block_scoped_var, true)
	if requires_block_scoped_var { add_block_scoped_variable(t.ctx, temp) }
	get_class_lexical_environment(t).class_constructor = ef.clone_node(temp)
	return temp
}

@(private = "file")
visit_class_expression_in_new_env :: proc(t: ^CF, node: ^Node, facts: CF_Facts) -> ^Node {
	is_decorated_class_declaration := .Class_Was_Decorated in facts
	statics := get_static_properties_and_class_static_block(node)
	is_class_with_constructor_reference := checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Contains_Constructor_Reference)
	requires_block_scoped_var := checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Block_Scoped_Binding_In_Loop)
	temp: ^Node
	class_this := node.emit_node != nil ? node.emit_node.class_this : nil
	if class_this != nil { get_class_lexical_environment(t).class_this = class_this }
	if .Needs_Class_Constructor_Reference in facts {
		temp = create_class_temp_var(t, node, requires_block_scoped_var)
	}
	d := node.data.(ast.Class_Like)
	modifiers := visit_nodes(d.modifiers, cf_modifier_v(t))
	heritage_clauses := visit_nodes(d.heritage_clauses, cf_heritage_v(t))
	members, prologue := transform_class_members(t, node)
	nd := d
	nd.modifiers = modifiers
	nd.type_parameters = nil
	nd.heritage_clauses = heritage_clauses
	nd.members = members
	class_expression := ef.update_node(node, nd)
	expressions := make([dynamic]^Node)
	if prologue != nil { append(&expressions, prologue) }
	has_transformable_statics := false
	if t.transform_private_elements_or_class_static_blocks || .Transform_Private_Static_Elements in ast.get_internal_emit_flags(node) {
		for s in statics {
			if s.kind == .Class_Static_Block_Declaration || ast.is_private_identifier_class_element_declaration(s) || t.transform_initializers && is_initialized_property(s) {
				has_transformable_statics = true
				break
			}
		}
	}
	if has_transformable_statics || len(t.pending_expressions) > 0 {
		if is_decorated_class_declaration {
			assert(t.pending_statements != nil, "Decorated classes transformed by TypeScript are expected to be within a variable declaration.")
			for e in t.pending_expressions { append(t.pending_statements, ef.create_expression_statement(e)) }
			if len(statics) > 0 {
				add_property_or_class_static_block_statements(t, t.pending_statements, statics[:], class_this != nil ? class_this : ef.get_internal_name(node))
			}
			if temp != nil {
				append(&expressions, ef.create_assignment(temp, class_expression))
			} else if t.transform_private_elements_or_class_static_blocks && class_this != nil {
				append(&expressions, ef.create_assignment(class_this, class_expression))
			} else {
				append(&expressions, class_expression)
			}
		} else {
			if temp == nil { temp = create_class_temp_var(t, node, requires_block_scoped_var) }
			if is_class_with_constructor_reference {
				enable_substitution_for_class_aliases(t)
				alias := ef.clone_node(temp)
				if ag := ast.get_auto_generate(alias); ag != nil {
					nag := new(ast.Auto_Generate_Info)
					nag^ = ag^
					nag.flags -= {.Reserved_In_Nested_Scopes}
					alias.emit_node.auto_generate = nag
				}
				t.class_aliases[ast.get_original_node(node)] = alias
			}
			append(&expressions, ef.create_assignment(temp, class_expression))
			append(&expressions, ..t.pending_expressions[:])
			generate_initialized_property_expressions_or_class_static_block(t, &expressions, statics[:], temp)
			append(&expressions, ef.clone_node(temp))
		}
	} else {
		append(&expressions, class_expression)
	}
	if len(expressions) > 1 {
		ast.add_emit_flags(class_expression, {.Indented})
		for e in expressions { start_on_new_line(e) }
	}
	return ef.inline_expressions(expressions[:])
}

@(private = "file")
transform_class_members :: proc(t: ^CF, node: ^Node) -> (members: ^List, prologue: ^Node) {
	should_transform_private_static_elements_in_class := .Transform_Private_Static_Elements in ast.get_internal_emit_flags(node)
	d := node.data.(ast.Class_Like)
	if t.transform_private_elements_or_class_static_blocks || t.transform_private_static_elements_in_file {
		for member in list_nodes(d.members) {
			if ast.is_private_identifier_class_element_declaration(member) {
				name := ast.get_name_of_declaration(member)
				if should_transform_class_element_to_weak_map(t, member) {
					add_private_identifier_to_environment(t, member, name, .Class_Element)
				} else {
					set_private_identifier(get_private_identifier_environment(t), name, new_untransformed_info())
				}
			}
		}
		if t.transform_private_elements_or_class_static_blocks {
			if len(get_private_instance_methods_and_accessors(node)) > 0 { create_brand_check_weak_set_for_private_methods(t) }
		}
		if should_transform_auto_accessors_in_current_class(t) {
			for member in list_nodes(d.members) {
				if ast.is_auto_accessor_property_declaration(member) {
					storage_name := ef.get_generated_private_name_for_node(member.data.(ast.Variable_Like).name, "", "_accessor_storage")
					if t.transform_private_elements_or_class_static_blocks || should_transform_private_static_elements_in_class && has_static_modifier(member) {
						add_private_identifier_to_environment(t, member, storage_name, .Property)
					} else {
						set_private_identifier(get_private_identifier_environment(t), storage_name, new_untransformed_info())
					}
				}
			}
		}
	}
	members = visit_nodes(d.members, cf_class_element_v(t))
	synthetic_constructor: ^Node
	has_ctor := false
	for m in list_nodes(members) { if m.kind == .Constructor { has_ctor = true; break } }
	if !has_ctor { synthetic_constructor = transform_constructor_cf(t, nil, node) }
	synthetic_static_block: ^Node
	if !t.transform_private_elements_or_class_static_blocks && len(t.pending_expressions) > 0 {
		statement := ef.create_expression_statement(ef.inline_expressions(t.pending_expressions[:]))
		if ast.get_transform_flags(statement) & ast.TF_CONTAINS_LEXICAL_THIS_OR_SUPER != 0 {
			temp := create_temp_variable(t.ctx)
			arrow := ef.create_arrow_function(nil, nil, ef.create_node_array(nil), nil, ef.create_block(ef.list1(statement)))
			prologue = ef.create_assignment(temp, arrow)
			statement = ef.create_expression_statement(ef.create_call(temp, nil, nil))
		}
		synthetic_static_block = ef.create_class_static_block_declaration(ef.create_block(ef.list1(statement)))
		t.pending_expressions = nil
	}
	if synthetic_constructor != nil || synthetic_static_block != nil {
		class_this_assignment_block, class_named_evaluation_helper_block: ^Node
		for m in list_nodes(members) {
			if class_this_assignment_block == nil && is_class_this_assignment_block(m) { class_this_assignment_block = m }
			if class_named_evaluation_helper_block == nil && is_class_named_evaluation_helper_block(m) { class_named_evaluation_helper_block = m }
		}
		arr := make([dynamic]^Node)
		if class_this_assignment_block != nil { append(&arr, class_this_assignment_block) }
		if class_named_evaluation_helper_block != nil { append(&arr, class_named_evaluation_helper_block) }
		if synthetic_constructor != nil { append(&arr, synthetic_constructor) }
		if synthetic_static_block != nil { append(&arr, synthetic_static_block) }
		for m in list_nodes(members) {
			if m != class_this_assignment_block && m != class_named_evaluation_helper_block { append(&arr, m) }
		}
		members = ef.set_list_range(ef.list_of(arr), d.members)
	}
	return
}

@(private = "file")
create_brand_check_weak_set_for_private_methods :: proc(t: ^CF) {
	weak_set_name := get_private_identifier_environment(t).weak_set_name
	assert(weak_set_name != nil, "weakSetName should be set in private identifier environment")
	append(get_pending_expressions(t), ef.create_assignment(weak_set_name, ef.create_new(ef.create_identifier("WeakSet"), nil, ef.create_node_array(nil))))
}

transform_constructor_cf :: proc(t: ^CF, constructor_in: ^Node, container: ^Node) -> ^Node {
	constructor := visit_node(constructor_in, cfv(t))
	if t.lex == nil || t.lex.data == nil || .Will_Hoist_Initializers_To_Constructor not_in t.lex.data.facts { return constructor }
	extends_clause_element := checker.get_effective_base_type_node(container)
	is_derived_class := extends_clause_element != nil && ef.skip_outer_expressions(extends_clause_element.data.(ast.Type_Reference).name).kind != .Null_Keyword
	parameters := visit_parameter_list(constructor != nil ? constructor.data.(ast.Function_Like).parameters : nil, cfv(t), t.ctx)
	body := transform_constructor_body_cf(t, container, constructor, is_derived_class)
	if body == nil { return constructor }
	if constructor != nil {
		cd := constructor.data.(ast.Function_Like)
		nd := cd
		nd.modifiers = nil
		nd.parameters = parameters
		nd.body = body
		return ef.update_node(constructor, nd)
	}
	c := ef.create_constructor_declaration(nil, parameters != nil ? parameters : ef.create_node_array(nil), body)
	ef.set_text_range(c, container)
	return start_on_new_line(c)
}

@(private = "file")
transform_constructor_body_worker :: proc(t: ^CF, out: ^[dynamic]^Node, statements_in: ^List, statement_offset_in: int, super_path: []int, depth: int, initializer_statements: []^Node, constructor: ^Node) {
	super_index := super_path[depth]
	super_statement := statements_in.nodes[super_index]
	append(out, ..list_nodes(visit_nodes(statements_in, cfv(t), statement_offset_in, super_index - statement_offset_in)))
	statement_offset := super_index + 1
	if super_statement.kind == .Try_Statement {
		td := super_statement.data.(ast.Triple)
		try_statements := make([dynamic]^Node)
		transform_constructor_body_worker(t, &try_statements, statements_of(td.first), 0, super_path, depth + 1, initializer_statements, constructor)
		arr := ef.set_list_range(ef.list_of(try_statements), statements_of(td.first))
		ntd := td
		ntd.first = ef.update_block(td.first, arr)
		ntd.second = visit_node(td.second, cfv(t))
		ntd.third = visit_node(td.third, cfv(t))
		append(out, ef.update_node(super_statement, ntd))
	} else {
		append(out, ..list_nodes(visit_nodes(statements_in, cfv(t), super_index, 1)))
		for statement_offset < len(statements_in.nodes) {
			if ast.is_parameter_property_declaration(ast.get_original_node(statements_in.nodes[statement_offset]), constructor) {
				statement_offset += 1
			} else {
				break
			}
		}
		append(out, ..initializer_statements)
	}
	append(out, ..list_nodes(visit_nodes(statements_in, cfv(t), statement_offset)))
}

@(private = "file")
transform_constructor_body_cf :: proc(t: ^CF, node: ^Node, constructor: ^Node, is_derived_class: bool) -> ^Node {
	instance_properties := get_properties(node, false, false)
	properties := instance_properties
	if !t.use_define_for_class_fields {
		filtered := make([dynamic]^Node)
		for p in properties {
			pd := p.data.(ast.Variable_Like)
			if pd.initializer != nil || pd.name.kind == .Private_Identifier || ast.has_syntactic_modifier(p, .Accessor) { append(&filtered, p) }
		}
		properties = filtered
	}
	private_methods_and_accessors := get_private_instance_methods_and_accessors(node)
	needs_constructor_body := len(properties) > 0 || len(private_methods_and_accessors) > 0
	if constructor == nil && !needs_constructor_body { return visit_function_body(nil, cfv(t), t.ctx) }
	resume_lexical_environment(t.ctx)
	needs_synthetic_constructor := constructor == nil && is_derived_class
	statement_offset := 0
	statements := make([dynamic]^Node)
	initializer_statements := make([dynamic]^Node)
	receiver := ef.create_this()
	add_instance_method_statements(t, &initializer_statements, private_methods_and_accessors[:], receiver)
	if constructor != nil {
		parameter_properties := make([dynamic]^Node)
		non_parameter_properties := make([dynamic]^Node)
		for p in instance_properties {
			if ast.is_parameter_property_declaration(ast.get_original_node(p), constructor) { append(&parameter_properties, p) }
		}
		for p in properties {
			if !ast.is_parameter_property_declaration(ast.get_original_node(p), constructor) { append(&non_parameter_properties, p) }
		}
		add_property_or_class_static_block_statements(t, &initializer_statements, parameter_properties[:], receiver)
		add_property_or_class_static_block_statements(t, &initializer_statements, non_parameter_properties[:], receiver)
	} else {
		add_property_or_class_static_block_statements(t, &initializer_statements, properties[:], receiver)
	}
	ctor_body := constructor != nil ? constructor.data.(ast.Function_Like).body : nil
	if ctor_body != nil {
		body_statements := statements_of(ctor_body)
		statement_offset = copy_prologue(body_statements.nodes, &statements, false, cfv(t))
		super_statement_indices := find_super_statement_index_path(body_statements.nodes, statement_offset)
		if len(super_statement_indices) > 0 {
			transform_constructor_body_worker(t, &statements, body_statements, statement_offset, super_statement_indices[:], 0, initializer_statements[:], constructor)
		} else {
			for statement_offset < len(body_statements.nodes) {
				if ast.is_parameter_property_declaration(ast.get_original_node(body_statements.nodes[statement_offset]), constructor) {
					statement_offset += 1
				} else {
					break
				}
			}
			append(&statements, ..initializer_statements[:])
			append(&statements, ..list_nodes(visit_nodes(body_statements, cfv(t), statement_offset)))
		}
	} else {
		if needs_synthetic_constructor {
			append(&statements, ef.create_expression_statement(ef.create_call(ef.create_super(), nil, ef.list1(ef.create_spread_element(ef.create_identifier("arguments"))))))
		}
		append(&statements, ..initializer_statements[:])
	}
	merged := ef.merge_lexical_environment(statements[:], end_lexical_environment(t.ctx)[:])
	if len(merged) == 0 && constructor == nil { return nil }
	multi_line: bool
	if ctor_body != nil && len(statements_of(ctor_body).nodes) >= len(merged) {
		ml := ctor_body.data.(ast.List_Node).multiline
		multi_line = ml || len(merged) > 0
		// TS: constructor.body.multiLine ?? statements.length > 0 (parsed blocks always carry multiLine)
		if .Synthesized not_in ctor_body.flags { multi_line = ml }
	} else {
		multi_line = len(merged) > 0
	}
	list := ef.list_of(merged)
	if ctor_body != nil { ef.set_list_range(list, statements_of(ctor_body)) } else { ef.set_list_range(list, node.data.(ast.Class_Like).members) }
	block := ef.create_block(list, multi_line)
	if ctor_body != nil { ef.set_text_range(block, ctor_body) }
	return block
}

add_property_or_class_static_block_statements :: proc(t: ^CF, statements: ^[dynamic]^Node, properties: []^Node, receiver: ^Node) {
	for property in properties {
		if is_static_element(property) && !t.transform_private_elements_or_class_static_blocks { continue }
		statement := transform_property_or_class_static_block(t, property, receiver)
		if statement == nil { continue }
		append(statements, statement)
	}
}

transform_property_or_class_static_block :: proc(t: ^CF, property: ^Node, receiver: ^Node) -> ^Node {
	expression: ^Node
	if property.kind == .Class_Static_Block_Declaration {
		saved := t.current_class_element
		t.current_class_element = property
		expression = transform_class_static_block_declaration_cf(t, property)
		t.current_class_element = saved
	} else {
		expression = transform_property_cf(t, property, receiver)
	}
	if expression == nil { return nil }
	statement := ef.create_expression_statement(expression)
	ast.set_original_node(statement, property)
	ast.add_emit_flags(statement, ast.get_emit_flags(property) & ast.EF_NO_COMMENTS)
	ast.set_comment_range(statement, node_text_range(property))
	property_original_node := ast.get_original_node(property)
	if property_original_node.kind == .Parameter {
		ast.set_source_map_range(statement, source_map_range(node_text_range(property_original_node)))
		remove_all_comments(statement)
	} else {
		ast.set_source_map_range(statement, source_map_range(move_range_past_modifiers(property)))
	}
	clear_synthetic_comments(expression)
	if ast.has_syntactic_modifier(property_original_node, .Accessor) {
		ast.add_emit_flags(statement, ast.EF_NO_COMMENTS)
	}
	return statement
}

generate_initialized_property_expressions_or_class_static_block :: proc(t: ^CF, expressions: ^[dynamic]^Node, properties: []^Node, receiver: ^Node) {
	for property in properties {
		saved := t.current_class_element
		t.current_class_element = property
		expression: ^Node
		if property.kind == .Class_Static_Block_Declaration {
			expression = transform_class_static_block_declaration_cf(t, property)
		} else {
			expression = transform_property_cf(t, property, receiver)
		}
		t.current_class_element = saved
		if expression == nil { continue }
		start_on_new_line(expression)
		ast.set_original_node(expression, property)
		ast.add_emit_flags(expression, ast.get_emit_flags(property) & ast.EF_NO_COMMENTS)
		ast.set_source_map_range(expression, source_map_range(move_range_past_modifiers(property)))
		ast.set_comment_range(expression, node_text_range(property))
		append(expressions, expression)
	}
}

@(private = "file")
transform_property_cf :: proc(t: ^CF, property: ^Node, receiver: ^Node) -> ^Node {
	saved := t.current_class_element
	transformed := transform_property_worker(t, property, receiver)
	if transformed != nil && has_static_modifier(property) && t.lex != nil && t.lex.data != nil && t.lex.data.facts != {} {
		ast.set_original_node(transformed, property)
		ast.add_emit_flags(transformed, {.Advise_On_Emit_Node})
		ast.set_source_map_range(transformed, ast.get_source_map_range(property.data.(ast.Variable_Like).name))
		t.lex_map[ast.get_original_node(property)] = t.lex
	}
	t.current_class_element = saved
	return transformed
}

@(private = "file")
transform_property_worker :: proc(t: ^CF, property_in: ^Node, receiver: ^Node) -> ^Node {
	property := property_in
	emit_assignment := !t.use_define_for_class_fields
	if is_named_evaluation(property, is_anonymous_class_needing_assigned_name, t) {
		property = transform_named_evaluation(t.ctx, property)
	}
	pd := property.data.(ast.Variable_Like)
	property_name: ^Node
	if ast.has_syntactic_modifier(property, .Accessor) {
		property_name = ef.get_generated_private_name_for_node(pd.name)
	} else if pd.name.kind == .Computed_Property_Name && !is_simple_inlineable_expression(pd.name.data.(ast.Single).child) {
		property_name = ef.update_node(pd.name, ast.Single{child = ef.get_generated_name_for_node(pd.name)})
	} else {
		property_name = pd.name
	}
	if has_static_modifier(property) { t.current_class_element = property }
	if property_name.kind == .Private_Identifier && should_transform_class_element_to_weak_map(t, property) {
		info := access_private_identifier_cf(t, property_name)
		assert(info != nil, "Undeclared private name for property declaration.")
		if info.kind == .Field {
			if !info.is_static {
				return create_private_instance_field_initializer(receiver, visit_node(pd.initializer, cfv(t)), info.brand_check_identifier)
			}
			return create_private_static_field_initializer(info.variable_name, visit_node(pd.initializer, cfv(t)))
		}
		return nil
	}
	if (property_name.kind == .Private_Identifier || has_static_modifier(property)) && pd.initializer == nil { return nil }
	property_original_node := ast.get_original_node(property)
	if ast.has_syntactic_modifier(property_original_node, .Abstract) { return nil }
	initializer := visit_node(pd.initializer, cfv(t))
	if property_original_node.kind == .Parameter && property_original_node.parent != nil && ast.is_parameter_property_declaration(property_original_node, property_original_node.parent) && property_name.kind == .Identifier {
		local_name := ef.clone_node(property_name)
		if initializer != nil {
			if initializer.kind == .Parenthesized_Expression {
				inner := initializer.data.(ast.Single).child
				if inner.kind == .Binary_Expression && inner.data.(ast.Binary).operator_token.kind == .Comma_Token {
					ib := inner.data.(ast.Binary)
					if is_call_to_helper(ib.left, "__runInitializers") && ib.right.kind == .Void_Expression && ib.right.data.(ast.Single).child.kind == .Numeric_Literal {
						initializer = ib.left
					}
				}
			}
			initializer = ef.inline_expressions([]^Node{initializer, local_name})
		} else {
			initializer = local_name
		}
		ast.set_emit_flags(property_name, ast.EF_NO_COMMENTS + ast.EF_NO_SOURCE_MAP)
		ast.set_source_map_range(local_name, source_map_range(node_text_range(property_original_node.data.(ast.Variable_Like).name)))
		ast.set_emit_flags(local_name, ast.EF_NO_COMMENTS)
	} else if initializer == nil {
		initializer = ef.create_void_zero()
	}
	if emit_assignment || property_name.kind == .Private_Identifier {
		member_access := create_member_access_for_property_name(receiver, property_name, property_name)
		ast.add_emit_flags(member_access, {.No_Leading_Comments})
		return ef.create_assignment(member_access, initializer)
	}
	name: ^Node
	if property_name.kind == .Computed_Property_Name {
		name = property_name.data.(ast.Single).child
	} else if property_name.kind == .Identifier {
		name = ef.create_string_literal(ast.identifier_text(property_name))
	} else {
		name = property_name
	}
	return ef.create_object_define_property_call(receiver, name, create_property_descriptor_value(initializer))
}

@(private = "file")
create_private_static_field_initializer :: proc(variable_name: ^Node, initializer: ^Node) -> ^Node {
	return ef.create_assignment(variable_name, ef.create_object_literal(ef.list1(ef.create_property_assignment(ef.create_identifier("value"), initializer != nil ? initializer : ef.create_void_zero()))))
}

@(private = "file")
create_private_instance_field_initializer :: proc(receiver, initializer, weak_map_name: ^Node) -> ^Node {
	return ef.create_call(ef.create_property_access_name(weak_map_name, "set"), nil, ef.lists(receiver, initializer != nil ? initializer : ef.create_void_zero()))
}

@(private = "file")
create_private_instance_method_initializer :: proc(receiver, weak_set_name: ^Node) -> ^Node {
	return ef.create_call(ef.create_property_access_name(weak_set_name, "add"), nil, ef.list1(receiver))
}

@(private = "file")
enable_substitution_for_class_aliases :: proc(t: ^CF) {
	if !t.class_aliases_enabled {
		t.class_aliases_enabled = true
		enable_substitution(t.ctx, .Identifier)
	}
}

enable_substitution_for_class_static_this_or_super_reference :: proc(t: ^CF) {
	if !t.static_this_enabled {
		t.static_this_enabled = true
		enable_substitution(t.ctx, .This_Keyword)
		for k in ([]Kind{.Function_Declaration, .Function_Expression, .Constructor, .Get_Accessor, .Set_Accessor, .Method_Declaration, .Property_Declaration, .Computed_Property_Name}) {
			enable_emit_notification(t.ctx, k)
		}
	}
}

@(private = "file")
add_instance_method_statements :: proc(t: ^CF, statements: ^[dynamic]^Node, methods: []^Node, receiver: ^Node) {
	if !t.transform_private_elements_or_class_static_blocks || len(methods) == 0 { return }
	weak_set_name := get_private_identifier_environment(t).weak_set_name
	assert(weak_set_name != nil, "weakSetName should be set in private identifier environment")
	append(statements, ef.create_expression_statement(create_private_instance_method_initializer(receiver, weak_set_name)))
}

get_property_name_expression_if_needed :: proc(t: ^CF, name: ^Node, should_hoist: bool) -> ^Node {
	if name.kind != .Computed_Property_Name { return nil }
	cache_assignment := find_computed_property_name_cache_assignment(name)
	expression := visit_node(name.data.(ast.Single).child, cfv(t))
	inner := ef.skip_outer_expressions(expression, ef.OUTER_PARTIALLY_EMITTED)
	inlinable := is_simple_inlineable_expression(inner)
	already_transformed := cache_assignment != nil || is_assignment_expression_any(inner) && ast.is_generated_identifier(inner.data.(ast.Binary).left)
	if !already_transformed && !inlinable && should_hoist {
		generated_name := ef.get_generated_name_for_node(name)
		if checker.resolver_has_node_check_flag(t.resolver, name, checker.NCF_Block_Scoped_Binding_In_Loop) {
			add_block_scoped_variable(t.ctx, generated_name)
		} else {
			hoist_variable_declaration(t.ctx, generated_name)
		}
		return ef.create_assignment(generated_name, expression)
	}
	return (inlinable || inner.kind == .Identifier) ? nil : expression
}

// ---------------------------------------------------------------------------
// Lexical and private environments

@(private = "file")
start_class_lexical_environment :: proc(t: ^CF) {
	env := new(CF_Lex_Env)
	env.previous = t.lex
	t.lex = env
}

@(private = "file")
end_class_lexical_environment :: proc(t: ^CF) {
	if t.lex != nil { t.lex = t.lex.previous }
}

get_class_lexical_environment :: proc(t: ^CF) -> ^CF_Class_Lex {
	assert(t.lex != nil)
	if t.lex.data == nil { t.lex.data = new(CF_Class_Lex) }
	return t.lex.data
}

@(private = "file")
get_private_identifier_environment :: proc(t: ^CF) -> ^CF_Private_Env {
	assert(t.lex != nil)
	if t.lex.private_env == nil { t.lex.private_env = new(CF_Private_Env) }
	return t.lex.private_env
}

@(private = "file")
new_untransformed_info :: proc() -> ^Private_Identifier_Info {
	info := new(Private_Identifier_Info)
	info.kind = .Untransformed
	return info
}

get_private_identifier :: proc(env: ^CF_Private_Env, name: ^Node) -> ^Private_Identifier_Info {
	if env == nil { return nil }
	if ast.is_generated_private_identifier(name) {
		return env.generated_identifiers[ef.get_node_for_generated_name(name)]
	}
	return env.identifiers[ast.identifier_text(name)]
}

set_private_identifier :: proc(env: ^CF_Private_Env, name: ^Node, entry: ^Private_Identifier_Info) {
	if ast.is_generated_private_identifier(name) {
		env.generated_identifiers[ef.get_node_for_generated_name(name)] = entry
	} else {
		env.identifiers[ast.identifier_text(name)] = entry
	}
}

access_private_identifier_cf :: proc(t: ^CF, name: ^Node) -> ^Private_Identifier_Info {
	for env := t.lex; env != nil; env = env.previous {
		if info := get_private_identifier(env.private_env, name); info != nil {
			return info.kind == .Untransformed ? nil : info
		}
	}
	return nil
}

@(private = "file")
Add_Declaration_Kind :: enum u8 { Class_Element, Property }

@(private = "file")
add_private_identifier_to_environment :: proc(t: ^CF, node: ^Node, name: ^Node, kind: Add_Declaration_Kind) {
	lex := get_class_lexical_environment(t)
	private_env := get_private_identifier_environment(t)
	previous_info := get_private_identifier(private_env, name)
	is_static_ := has_static_modifier(node)
	is_valid := !is_reserved_private_name(name) && previous_info == nil
	static_brand :: proc(lex: ^CF_Class_Lex) -> ^Node {
		b := lex.class_this != nil ? lex.class_this : lex.class_constructor
		assert(b != nil, "classConstructor should be set in private identifier environment")
		return b
	}
	instance_brand :: proc(env: ^CF_Private_Env) -> ^Node {
		assert(env.weak_set_name != nil, "weakSetName should be set in private identifier environment")
		return env.weak_set_name
	}
	if kind == .Property || node.kind == .Property_Declaration && !ast.is_auto_accessor_property_declaration(node) {
		info := new(Private_Identifier_Info)
		info.kind = .Field
		info.is_static = is_static_
		info.is_valid = is_valid
		if is_static_ {
			info.brand_check_identifier = static_brand(lex)
			info.variable_name = create_hoisted_variable_for_private_name(t, name)
		} else {
			weak_map_name := create_hoisted_variable_for_private_name(t, name)
			info.brand_check_identifier = weak_map_name
			append(get_pending_expressions(t), ef.create_assignment(weak_map_name, ef.create_new(ef.create_identifier("WeakMap"), nil, ef.create_node_array(nil))))
		}
		set_private_identifier(private_env, name, info)
		return
	}
	brand := is_static_ ? static_brand(lex) : instance_brand(private_env)
	if ast.is_auto_accessor_property_declaration(node) {
		info := new(Private_Identifier_Info)
		info^ = {kind = .Accessor, brand_check_identifier = brand, is_static = is_static_, is_valid = is_valid}
		info.getter_name = create_hoisted_variable_for_private_name(t, name, "_get")
		info.setter_name = create_hoisted_variable_for_private_name(t, name, "_set")
		// TS evaluates getterName, setterName then brandCheckIdentifier
		set_private_identifier(private_env, name, info)
		return
	}
	#partial switch node.kind {
	case .Method_Declaration:
		method_name := create_hoisted_variable_for_private_name(t, name)
		info := new(Private_Identifier_Info)
		info^ = {kind = .Method, method_name = method_name, brand_check_identifier = brand, is_static = is_static_, is_valid = is_valid}
		set_private_identifier(private_env, name, info)
	case .Get_Accessor:
		getter_name := create_hoisted_variable_for_private_name(t, name, "_get")
		if previous_info != nil && previous_info.kind == .Accessor && previous_info.is_static == is_static_ && previous_info.getter_name == nil {
			previous_info.getter_name = getter_name
		} else {
			info := new(Private_Identifier_Info)
			info^ = {kind = .Accessor, getter_name = getter_name, brand_check_identifier = brand, is_static = is_static_, is_valid = is_valid}
			set_private_identifier(private_env, name, info)
		}
	case .Set_Accessor:
		setter_name := create_hoisted_variable_for_private_name(t, name, "_set")
		if previous_info != nil && previous_info.kind == .Accessor && previous_info.is_static == is_static_ && previous_info.setter_name == nil {
			previous_info.setter_name = setter_name
		} else {
			info := new(Private_Identifier_Info)
			info^ = {kind = .Accessor, setter_name = setter_name, brand_check_identifier = brand, is_static = is_static_, is_valid = is_valid}
			set_private_identifier(private_env, name, info)
		}
	}
}

// create_hoisted_variable_for_class: TS createHoistedVariableForClass. Pass
// either `text` (a unique name), `name` (a private identifier) or neither
// (a temp).
create_hoisted_variable_for_class :: proc(t: ^CF, text: Maybe(string), name: ^Node, node: ^Node, suffix := "") -> ^Node {
	class_name := get_private_identifier_environment(t).class_name
	identifier: ^Node
	if name != nil {
		identifier = ef.get_generated_name_for_node(name, {.Optimistic, .Reserved_In_Nested_Scopes}, "_", suffix)
	} else if tx, ok := text.?; ok {
		identifier = ef.create_unique_name(tx, {.Optimistic}, "_", suffix)
	} else {
		identifier = ef.create_temp_variable(nil, nil, true, "_", suffix)
	}
	if class_name != nil {
		ag := ast.get_auto_generate(identifier)
		ag.prefix = "_"
		ag.prefix_node = class_name
		ag.prefix_node_suffix = "_"
	}
	if checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Block_Scoped_Binding_In_Loop) {
		add_block_scoped_variable(t.ctx, identifier)
	} else {
		hoist_variable_declaration(t.ctx, identifier)
	}
	return identifier
}

@(private = "file")
create_hoisted_variable_for_private_name :: proc(t: ^CF, name: ^Node, suffix := "") -> ^Node {
	if !ast.is_generated_private_identifier(name) {
		text := ast.identifier_text(name)
		return create_hoisted_variable_for_class(t, text[1:], nil, name, suffix)
	}
	return create_hoisted_variable_for_class(t, nil, name, name, suffix)
}

// ---------------------------------------------------------------------------
// Destructuring assignment targets

@(private = "file")
wrap_private_identifier_for_destructuring_target :: proc(t: ^CF, node: ^Node) -> ^Node {
	parameter := ef.get_generated_name_for_node(node)
	d := node.data.(ast.Access)
	info := access_private_identifier_cf(t, d.name)
	if info == nil { return visit_each_child(node, cfv(t), t.ctx) }
	receiver := d.expression
	if is_this_property_node(node) || is_super_property_node(node) || !is_simple_copiable_expression(d.expression) {
		receiver = create_temp_variable(t.ctx, true, true)
		append(get_pending_expressions(t), ef.create_binary(receiver, .Equals_Token, visit_node(d.expression, cfv(t))))
	}
	return create_assignment_target_wrapper(parameter, create_private_identifier_assignment(t, info, receiver, parameter, .Equals_Token))
}

@(private = "file")
visit_destructuring_assignment_target :: proc(t: ^CF, node: ^Node) -> ^Node {
	if node.kind == .Object_Literal_Expression || node.kind == .Array_Literal_Expression { return visit_assignment_pattern_cf(t, node) }
	if is_private_identifier_property_access(node) { return wrap_private_identifier_for_destructuring_target(t, node) }
	if is_super_property_node(node) {
		if data, ok := super_info_cf(t); ok {
			if .Class_Was_Decorated in data.facts { return visit_invalid_super_property(t, node) }
			if data.class_constructor != nil && data.super_class_reference != nil {
				d := node.data.(ast.Access)
				name: ^Node
				if node.kind == .Element_Access_Expression {
					name = visit_node(d.name, cfv(t))
				} else if d.name.kind == .Identifier {
					name = ef.create_string_literal_from_node(d.name)
				}
				if name != nil {
					temp := create_temp_variable(t.ctx, false)
					return create_assignment_target_wrapper(temp, ef.create_reflect_set_call(data.super_class_reference, name, temp, data.class_constructor))
				}
			}
		}
	}
	return visit_each_child(node, cfv(t), t.ctx)
}

@(private = "file")
super_info_cf :: proc(t: ^CF) -> (^CF_Class_Lex, bool) {
	if !t.transform_super_in_static_initializers || t.current_class_element == nil { return nil, false }
	if !is_static_property_declaration_or_class_static_block(t.current_class_element) { return nil, false }
	if t.lex == nil || t.lex.data == nil { return nil, false }
	return t.lex.data, true
}

@(private = "file")
visit_assignment_element :: proc(t: ^CF, node_in: ^Node) -> ^Node {
	node := node_in
	if is_named_evaluation(node, is_anonymous_class_needing_assigned_name, t) {
		node = transform_named_evaluation(t.ctx, node)
	}
	if is_assignment_expression_eq(node) {
		b := node.data.(ast.Binary)
		nb := b
		nb.left = visit_destructuring_assignment_target(t, b.left)
		nb.right = visit_node(b.right, cfv(t))
		return ef.update_node(node, nb)
	}
	return visit_destructuring_assignment_target(t, node)
}

@(private = "file")
is_array_binding_or_assignment_element :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Binding_Element, .Omitted_Expression, .Spread_Element, .Array_Literal_Expression, .Object_Literal_Expression, .Identifier, .Property_Access_Expression, .Element_Access_Expression:
		return true
	}
	return is_assignment_expression_eq(n)
}

@(private = "file")
cf_array_assignment_element_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^CF)user
	if is_array_binding_or_assignment_element(node) {
		if node.kind == .Spread_Element {
			d := node.data.(ast.Single)
			if ast.is_left_hand_side_expression(d.child) {
				return ef.update_node(node, ast.Single{child = visit_destructuring_assignment_target(t, d.child)})
			}
			return visit_each_child(node, cfv(t), t.ctx)
		}
		if node.kind != .Omitted_Expression { return visit_assignment_element(t, node) }
	}
	return visit_each_child(node, cfv(t), t.ctx)
}

@(private = "file")
cf_object_assignment_element_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^CF)user
	#partial switch node.kind {
	case .Spread_Assignment:
		d := node.data.(ast.Single)
		if ast.is_left_hand_side_expression(d.child) {
			return ef.update_node(node, ast.Single{child = visit_destructuring_assignment_target(t, d.child)})
		}
	case .Shorthand_Property_Assignment:
		n := node
		if is_named_evaluation(n, is_anonymous_class_needing_assigned_name, t) { n = transform_named_evaluation(t.ctx, n) }
		return visit_each_child(n, cfv(t), t.ctx)
	case .Property_Assignment:
		d := node.data.(ast.Variable_Like)
		name := visit_node(d.name, cfv(t))
		if is_assignment_expression_eq(d.initializer) {
			nd := d
			nd.name = name
			nd.initializer = visit_assignment_element(t, d.initializer)
			return ef.update_node(node, nd)
		}
		if ast.is_left_hand_side_expression(d.initializer) {
			nd := d
			nd.name = name
			nd.initializer = visit_destructuring_assignment_target(t, d.initializer)
			return ef.update_node(node, nd)
		}
	}
	return visit_each_child(node, cfv(t), t.ctx)
}

visit_assignment_pattern_cf :: proc(t: ^CF, node: ^Node) -> ^Node {
	d := node.data.(ast.List_Node)
	nd := d
	if node.kind == .Array_Literal_Expression {
		nd.list = visit_nodes(d.list, Visitor{cf_array_assignment_element_visitor, t})
	} else {
		nd.list = visit_nodes(d.list, Visitor{cf_object_assignment_element_visitor, t})
	}
	return ef.update_node(node, nd)
}

// ---------------------------------------------------------------------------
// Emit hooks

cf_on_emit_node :: proc(user: rawptr, ctx: ^Context, prev: int, p: ^ef.Printer, hint: Emit_Hint, node: ^Node) {
	t := cast(^CF)user
	original := ast.get_original_node(node)
	if lex, ok := t.lex_map[original]; ok {
		saved_lex := t.lex
		saved_prev := t.previous_substitute_this_with_class_this
		t.lex = lex
		t.previous_substitute_this_with_class_this = t.substitute_this_with_class_this
		t.substitute_this_with_class_this = original.kind != .Class_Static_Block_Declaration || .Transform_Private_Static_Elements not_in ast.get_internal_emit_flags(original)
		ctx_emit_prev(ctx, prev, p, hint, node)
		t.substitute_this_with_class_this = t.previous_substitute_this_with_class_this
		t.previous_substitute_this_with_class_this = saved_prev
		t.lex = saved_lex
		return
	}
	#partial switch node.kind {
	case .Function_Expression, .Function_Declaration, .Constructor, .Get_Accessor, .Set_Accessor, .Method_Declaration, .Property_Declaration:
		if node.kind == .Function_Expression && (original.kind == .Arrow_Function || .Async_Function_Body in ast.get_emit_flags(node)) { break }
		saved_lex := t.lex
		saved_prev := t.previous_substitute_this_with_class_this
		t.lex = nil
		t.previous_substitute_this_with_class_this = t.substitute_this_with_class_this
		t.substitute_this_with_class_this = false
		ctx_emit_prev(ctx, prev, p, hint, node)
		t.substitute_this_with_class_this = t.previous_substitute_this_with_class_this
		t.previous_substitute_this_with_class_this = saved_prev
		t.lex = saved_lex
		return
	case .Computed_Property_Name:
		saved_lex := t.lex
		saved := t.substitute_this_with_class_this
		t.lex = t.lex != nil ? t.lex.previous : nil
		t.substitute_this_with_class_this = t.previous_substitute_this_with_class_this
		ctx_emit_prev(ctx, prev, p, hint, node)
		t.substitute_this_with_class_this = saved
		t.lex = saved_lex
		return
	}
	ctx_emit_prev(ctx, prev, p, hint, node)
}

cf_on_substitute_node :: proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node_in: ^Node) -> ^Node {
	t := cast(^CF)user
	node := ctx_substitute_prev(ctx, prev, hint, node_in)
	if hint != .Expression { return node }
	#partial switch node.kind {
	case .Identifier:
		if t.class_aliases_enabled && checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Constructor_Reference) {
			if declaration := checker.resolver_get_referenced_value_declaration(t.resolver, node); declaration != nil {
				if class_alias, ok := t.class_aliases[declaration]; ok && class_alias != nil {
					clone := ef.clone_node(class_alias)
					ast.set_source_map_range(clone, source_map_range(node_text_range(node)))
					ast.set_comment_range(clone, node_text_range(node))
					return clone
				}
			}
		}
	case .This_Keyword:
		if t.static_this_enabled && t.lex != nil && t.lex.data != nil && !t.no_substitution[node] {
			data := t.lex.data
			substitute_this: ^Node
			if t.substitute_this_with_class_this {
				substitute_this = data.class_this != nil ? data.class_this : data.class_constructor
			} else {
				substitute_this = data.class_constructor
			}
			if substitute_this != nil {
				return ef.set_text_range(ast.set_original_node(ef.clone_node(substitute_this), node), node)
			}
			if .Class_Was_Decorated in data.facts && t.legacy_decorators {
				return ef.create_parenthesized_expression(ef.create_void_zero())
			}
		}
	}
	return node
}
