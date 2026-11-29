package checker

import "core:strings"
import "../ast"
import diag "../diagnostics"
import "../scanner"

// Declaration checks: type parameters, parameters, signatures, class
// members and type nodes (checker.ts checkTypeParameter ..
// getEffectiveDeclarationFlags).

check_type_parameter :: proc(c: ^Checker, node: ^Node) {
	check_grammar_modifiers(c, node)
	tp := node.data.(ast.Type_Parameter)
	if tp.expression != nil {
		grammar_error_on_first_token(c, tp.expression, diag.Type_expected)
	}
	check_source_element(c, tp.constraint)
	check_source_element(c, tp.default_)
	type_parameter := get_declared_type_of_type_parameter(c, get_symbol_of_declaration(c, node))
	get_base_constraint_of_type(c, type_parameter)
	if !has_non_circular_type_parameter_default(c, type_parameter) {
		error(c, tp.default_, diag.Type_parameter_0_has_a_circular_default, type_to_string(c, type_parameter))
	}
	constraint_type := get_constraint_of_type_parameter(c, type_parameter)
	default_type := get_default_from_type_parameter(c, type_parameter)
	if constraint_type != nil && default_type != nil {
		check_type_assignable_to(c, default_type, get_type_with_this_argument(c, instantiate_type(c, constraint_type, make_unary_type_mapper(c, type_parameter, default_type)), default_type), tp.default_, diag.Type_0_does_not_satisfy_the_constraint_1)
	}
	check_node_deferred(c, node)
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		n := cast(^Node)data
		check_type_name_is_reserved(c, n.data.(ast.Type_Parameter).name, diag.Type_parameter_name_cannot_be_0)
	}, node)
}

check_type_parameter_deferred :: proc(c: ^Checker, node: ^Node) {
	parent := node.parent
	if parent.kind == .Interface_Declaration || ast.is_class_like(parent) || parent.kind == .Type_Alias_Declaration {
		type_parameter := get_declared_type_of_type_parameter(c, get_symbol_of_declaration(c, node))
		modifiers := get_type_parameter_modifiers(c, type_parameter) & {.In, .Out}
		if modifiers != {} {
			symbol := get_symbol_of_declaration(c, parent)
			if parent.kind == .Type_Alias_Declaration && get_object_flags(get_declared_type_of_symbol(c, symbol)) & (OF_Anonymous | OF_Mapped) == 0 {
				error(c, node, diag.Variance_annotations_are_only_supported_in_type_aliases_for_object_function_constructor_and_mapped_types)
			} else if modifiers == {.In} || modifiers == {.Out} {
				is_out := modifiers == {.Out}
				source := create_marker_type(c, symbol, type_parameter, is_out ? c.marker_sub_type_for_check : c.marker_super_type_for_check)
				target := create_marker_type(c, symbol, type_parameter, is_out ? c.marker_super_type_for_check : c.marker_sub_type_for_check)
				save := c.variance_type_parameter
				c.variance_type_parameter = type_parameter
				check_type_assignable_to(c, source, target, node, diag.Type_0_is_not_assignable_to_type_1_as_implied_by_variance_annotation)
				c.variance_type_parameter = save
			}
		}
	}
}

check_parameter :: proc(c: ^Checker, node: ^Node) {
	check_grammar_modifiers(c, node)
	check_variable_like_declaration(c, node)
	fn := get_containing_function(node)
	v := node.data.(ast.Variable_Like)
	if ast.node_modifiers(node) != nil && ast.get_effective_modifier_flags(node) & ast.MODIFIER_PARAMETER_PROPERTY != {} && ast.has_syntactic_modifiers(node, ast.MODIFIER_PARAMETER_PROPERTY) {
		if c.options.erasable_syntax_only.? or_else false {
			error(c, node, diag.This_syntax_is_not_allowed_when_erasableSyntaxOnly_is_enabled)
		}
		if !(fn.kind == .Constructor && ast.body_of(fn) != nil) {
			error(c, node, diag.A_parameter_property_is_only_allowed_in_a_constructor_implementation)
		}
		if fn.kind == .Constructor && v.name.kind == .Identifier && ast.identifier_text(v.name) == "constructor" {
			error(c, v.name, diag.constructor_cannot_be_used_as_a_parameter_property_name)
		}
	}
	if v.initializer == nil && is_optional_declaration(c, node) && ast.is_binding_pattern(v.name) && ast.body_of(fn) != nil {
		error(c, node, diag.A_binding_pattern_parameter_cannot_be_optional_in_an_implementation_signature)
	}
	if v.name != nil && v.name.kind == .Identifier {
		text := ast.identifier_text(v.name)
		if text == "this" || text == "new" {
			params := ast.nodes(ast.parameters_of(fn))
			if len(params) == 0 || params[0] != node {
				error(c, node, diag.A_0_parameter_must_be_the_first_parameter, text)
			}
			if fn.kind == .Constructor || fn.kind == .Construct_Signature || fn.kind == .Constructor_Type {
				error(c, node, diag.A_constructor_cannot_have_a_this_parameter)
			}
			if fn.kind == .Arrow_Function {
				error(c, node, diag.An_arrow_function_cannot_have_a_this_parameter)
			}
			if fn.kind == .Get_Accessor || fn.kind == .Set_Accessor {
				error(c, node, diag.get_and_set_accessors_cannot_declare_this_parameters)
			}
		}
	}
	if v.dot_dot_dot_token != nil && !ast.is_binding_pattern(v.name) && !is_type_assignable_to(c, get_reduced_type(c, get_type_of_symbol(c, node.symbol)), c.any_readonly_array_type) {
		error(c, node, diag.A_rest_parameter_must_be_of_an_array_type)
	}
}

check_type_predicate :: proc(c: ^Checker, node: ^Node) {
	parent := get_type_predicate_parent(node)
	if parent == nil {
		error(c, node, diag.A_type_predicate_is_only_allowed_in_return_type_position_for_functions_and_methods)
		return
	}
	signature := get_signature_from_declaration(c, parent)
	type_predicate := get_type_predicate_of_signature(c, signature)
	if type_predicate == nil { return }
	t := node.data.(ast.Triple)
	check_source_element(c, t.third)
	parameter_name := t.second
	if type_predicate.kind != .This && type_predicate.kind != .Asserts_This {
		if type_predicate.parameter_index >= 0 {
			if signature_has_rest_parameter(signature) && type_predicate.parameter_index == len(signature.parameters) - 1 {
				error(c, parameter_name, diag.A_type_predicate_cannot_reference_a_rest_parameter)
			} else if type_predicate.type != nil {
				chain := Message_Chain_Thunk{func = proc(c: ^Checker, _: rawptr) -> ^Message_Chain {
					return chain_diagnostic_messages(c, nil, diag.A_type_predicate_s_type_must_be_assignable_to_its_parameter_s_type)
				}}
				check_type_assignable_to(c, type_predicate.type, get_type_of_symbol(c, signature.parameters[type_predicate.parameter_index]), t.third, nil, &chain)
			}
		} else if parameter_name != nil {
			has_reported_error := false
			for p in ast.nodes(ast.parameters_of(parent)) {
				name := p.data.(ast.Variable_Like).name
				if ast.is_binding_pattern(name) && check_if_type_predicate_variable_is_declared_in_binding_pattern(c, name, parameter_name, type_predicate.parameter_name) {
					has_reported_error = true
					break
				}
			}
			if !has_reported_error {
				error(c, parameter_name, diag.Cannot_find_parameter_0, type_predicate.parameter_name)
			}
		}
	}
}

get_type_predicate_parent :: proc(node: ^Node) -> ^Node {
	#partial switch node.parent.kind {
	case .Arrow_Function, .Call_Signature, .Function_Declaration, .Function_Expression, .Function_Type, .Method_Declaration, .Method_Signature:
		parent := node.parent
		if node == parent.data.(ast.Function_Like).type { return parent }
	}
	return nil
}

check_if_type_predicate_variable_is_declared_in_binding_pattern :: proc(c: ^Checker, pattern: ^Node, predicate_variable_node: ^Node, predicate_variable_name: string) -> bool {
	for element in ast.nodes(pattern.data.(ast.List_Node).list) {
		if element.kind == .Omitted_Expression { continue }
		name := element.data.(ast.Variable_Like).name
		if name.kind == .Identifier && ast.identifier_text(name) == predicate_variable_name {
			error(c, predicate_variable_node, diag.A_type_predicate_cannot_reference_element_0_in_a_binding_pattern, predicate_variable_name)
			return true
		} else if name.kind == .Array_Binding_Pattern || name.kind == .Object_Binding_Pattern {
			if check_if_type_predicate_variable_is_declared_in_binding_pattern(c, name, predicate_variable_node, predicate_variable_name) {
				return true
			}
		}
	}
	return false
}

check_signature_declaration :: proc(c: ^Checker, node: ^Node) {
	#partial switch node.kind {
	case .Index_Signature:
		check_grammar_index_signature(c, node)
	case .Function_Type, .Function_Declaration, .Constructor_Type, .Call_Signature, .Constructor, .Construct_Signature:
		check_grammar_function_like_declaration(c, node)
	}
	function_flags := get_function_flags(node)
	if function_flags & FF_Invalid == 0 {
		if function_flags & FF_Async_Generator == FF_Async_Generator && c.language_version < .ES2018 {
			check_external_emit_helpers(c, node, EEH_Async_Generator_Includes)
		}
		if function_flags & FF_Async_Generator == FF_Async && c.language_version < .ES2017 {
			check_external_emit_helpers(c, node, EEH_Awaiter)
		}
		if function_flags & FF_Async_Generator != FF_Normal && c.language_version < .ES2015 {
			check_external_emit_helpers(c, node, EEH_Generator)
		}
	}
	check_type_parameters(c, get_effective_type_parameter_declarations(node))
	check_unmatched_jsdoc_parameters(c, node)
	for p in ast.nodes(ast.parameters_of(node)) { check_parameter(c, p) }
	type := node.data.(ast.Function_Like).type
	if type != nil { check_source_element(c, type) }
	add_lazy_diagnostic(c, check_signature_declaration_diagnostics, node)
}

@(private = "file")
check_signature_declaration_diagnostics :: proc(c: ^Checker, data: rawptr) {
	node := cast(^Node)data
	check_collision_with_arguments_in_generated_code(c, node)
	return_type_node := ast.get_effective_return_type_node(node)
	return_type_error_location := return_type_node
	if ast.is_in_js_file(node) {
		type_tag := ast.get_jsdoc_type_tag(node)
		if type_tag != nil {
			te := ast.jsdoc_tag(type_tag).type_expression
			if te != nil && te.data.(ast.Single).child.kind == .Type_Reference {
				signature := get_single_call_signature(c, get_type_from_type_node(c, te))
				if signature != nil && signature.declaration != nil {
					return_type_node = ast.get_effective_return_type_node(signature.declaration)
					return_type_error_location = te.data.(ast.Single).child
				}
			}
		}
	}
	if c.no_implicit_any && return_type_node == nil {
		#partial switch node.kind {
		case .Construct_Signature:
			error(c, node, diag.Construct_signature_which_lacks_return_type_annotation_implicitly_has_an_any_return_type)
		case .Call_Signature:
			error(c, node, diag.Call_signature_which_lacks_return_type_annotation_implicitly_has_an_any_return_type)
		}
	}
	if return_type_node != nil && return_type_error_location != nil {
		function_flags := get_function_flags(node)
		if function_flags & (FF_Invalid | FF_Generator) == FF_Generator {
			return_type := get_type_from_type_node(c, return_type_node)
			if return_type == c.void_type {
				error(c, return_type_error_location, diag.A_generator_cannot_have_a_void_type_annotation)
			} else {
				check_generator_instantiation_assignability_to_return_type(c, return_type, function_flags, return_type_error_location)
			}
		} else if function_flags & FF_Async_Generator == FF_Async {
			check_async_function_return_type(c, node, return_type_node, return_type_error_location)
		}
	}
	if node.kind != .Index_Signature && node.kind != .JSDoc_Function_Type {
		register_for_unused_identifiers_check(c, node)
	}
}

check_generator_instantiation_assignability_to_return_type :: proc(c: ^Checker, return_type: ^Type, function_flags: int, error_node: ^Node) -> bool {
	is_async := function_flags & FF_Async != 0
	generator_yield_type := get_iteration_type_of_generator_function_return_type(c, .Yield, return_type, is_async)
	if generator_yield_type == nil { generator_yield_type = c.any_type }
	generator_return_type := get_iteration_type_of_generator_function_return_type(c, .Return, return_type, is_async)
	if generator_return_type == nil { generator_return_type = generator_yield_type }
	generator_next_type := get_iteration_type_of_generator_function_return_type(c, .Next, return_type, is_async)
	if generator_next_type == nil { generator_next_type = c.unknown_type }
	generator_instantiation := create_generator_type(c, generator_yield_type, generator_return_type, generator_next_type, is_async)
	return check_type_assignable_to(c, generator_instantiation, return_type, error_node)
}

@(private = "file")
add_class_member_name :: proc(c: ^Checker, names: ^map[string]u8, location: ^Node, name: string, meaning: u8) {
	PRIVATE_STATIC :: u8(Declaration_Meaning.Private_Static)
	METHOD :: u8(Declaration_Meaning.Method)
	prev, found := names[name]
	if found && prev != 0 {
		if prev & PRIVATE_STATIC != meaning & PRIVATE_STATIC {
			error(c, location, diag.Duplicate_identifier_0_Static_and_instance_elements_cannot_share_the_same_private_name, text_of_node(location))
		} else {
			prev_is_method := prev & METHOD != 0
			is_method := meaning & METHOD != 0
			if prev_is_method || is_method {
				if prev_is_method != is_method {
					error(c, location, diag.Duplicate_identifier_0, text_of_node(location))
				}
			} else if prev & meaning & ~PRIVATE_STATIC != 0 {
				error(c, location, diag.Duplicate_identifier_0, text_of_node(location))
			} else {
				names[name] = prev | meaning
			}
		}
	} else {
		names[name] = meaning
	}
}

check_class_for_duplicate_declarations :: proc(c: ^Checker, node: ^Node) {
	instance_names := make(map[string]u8, 8, context.temp_allocator)
	static_names := make(map[string]u8, 8, context.temp_allocator)
	private_identifiers := make(map[string]u8, 8, context.temp_allocator)
	GETSET :: u8(Declaration_Meaning.Get_Or_Set_Accessor)
	for member in ast.nodes(node.data.(ast.Class_Like).members) {
		if member.kind == .Constructor {
			for param in ast.nodes(ast.parameters_of(member)) {
				pname := param.data.(ast.Variable_Like).name
				if ast.is_parameter_property_declaration(param, member) && !ast.is_binding_pattern(pname) {
					add_class_member_name(c, &instance_names, pname, ast.identifier_text(pname), GETSET)
				}
			}
			continue
		}
		is_static_member := ast.is_static(member)
		name := ast.node_name(member)
		if name == nil { continue }
		is_private := name.kind == .Private_Identifier
		private_static_flags: u8 = is_private && is_static_member ? u8(Declaration_Meaning.Private_Static) : 0
		names := is_private ? &private_identifiers : is_static_member ? &static_names : &instance_names
		member_name, ok := get_effective_property_name_for_property_name_node(c, name)
		if !ok { continue }
		#partial switch member.kind {
		case .Get_Accessor: add_class_member_name(c, names, name, member_name, u8(Declaration_Meaning.Get_Accessor) | private_static_flags)
		case .Set_Accessor: add_class_member_name(c, names, name, member_name, u8(Declaration_Meaning.Set_Accessor) | private_static_flags)
		case .Property_Declaration: add_class_member_name(c, names, name, member_name, GETSET | private_static_flags)
		case .Method_Declaration: add_class_member_name(c, names, name, member_name, u8(Declaration_Meaning.Method) | private_static_flags)
		}
	}
}

check_class_for_static_property_name_conflicts :: proc(c: ^Checker, node: ^Node) {
	for member in ast.nodes(node.data.(ast.Class_Like).members) {
		member_name_node := ast.node_name(member)
		if !ast.is_static(member) || member_name_node == nil { continue }
		member_name, ok := get_effective_property_name_for_property_name_node(c, member_name_node)
		if !ok { continue }
		report := false
		switch member_name {
		case "name", "length", "caller", "arguments":
			report = !c.use_define_for_class_fields
		case "prototype":
			report = true
		}
		if report {
			pr := Printer{c = c, no_context = true}
			class_name := get_name_of_symbol_as_written(&pr, get_symbol_of_declaration(c, node), false)
			error(c, member_name_node, diag.Static_property_0_conflicts_with_built_in_property_Function_0_of_constructor_function_1, member_name, class_name)
		}
	}
}

check_object_type_for_duplicate_declarations :: proc(c: ^Checker, node: ^Node, members: ^ast.Node_List) {
	names := make(map[string]bool, 8, context.temp_allocator)
	for member in ast.nodes(members) {
		if member.kind != .Property_Signature { continue }
		name := ast.node_name(member)
		member_name: string
		#partial switch name.kind {
		case .String_Literal, .Numeric_Literal: member_name = name.data.(ast.Literal).text
		case .Identifier: member_name = ast.identifier_text(name)
		case: continue
		}
		if names[member_name] {
			error(c, ast.get_name_of_declaration(member.symbol.value_declaration), diag.Duplicate_identifier_0, member_name)
			error(c, name, diag.Duplicate_identifier_0, member_name)
		} else {
			names[member_name] = true
		}
	}
}

check_type_for_duplicate_index_signatures :: proc(c: ^Checker, node: ^Node) {
	if node.kind == .Interface_Declaration {
		node_symbol := get_symbol_of_declaration(c, node)
		if len(node_symbol.declarations) > 0 && node_symbol.declarations[0] != node { return }
	}
	index_symbol := get_index_symbol(c, get_symbol_of_declaration(c, node))
	if index_symbol == nil || len(index_symbol.declarations) == 0 { return }
	Entry :: struct { type: ^Type, declarations: [dynamic]^Node }
	entries := make([dynamic]Entry, context.temp_allocator)
	for declaration in index_symbol.declarations {
		if declaration.kind != .Index_Signature { continue }
		params := ast.nodes(ast.parameters_of(declaration))
		if len(params) != 1 || params[0].data.(ast.Variable_Like).type == nil { continue }
		t := get_type_from_type_node(c, params[0].data.(ast.Variable_Like).type)
		ts := t.flags & TF_Union != 0 ? union_types(t) : []^Type{t}
		outer: for type in ts {
			for &e in entries {
				if e.type == type { append(&e.declarations, declaration); continue outer }
			}
			e := Entry{type = type, declarations = make([dynamic]^Node, context.temp_allocator)}
			append(&e.declarations, declaration)
			append(&entries, e)
		}
	}
	for e in entries {
		if len(e.declarations) > 1 {
			for declaration in e.declarations {
				error(c, declaration, diag.Duplicate_index_signature_for_type_0, type_to_string(c, e.type))
			}
		}
	}
}

check_property_declaration :: proc(c: ^Checker, node: ^Node) {
	v := node.data.(ast.Variable_Like)
	if !check_grammar_modifiers(c, node) && !check_grammar_property(c, node) {
		check_grammar_computed_property_name(c, v.name)
	}
	check_variable_like_declaration(c, node)
	set_node_links_for_private_identifier_scope(c, node)
	if ast.has_syntactic_modifier(node, .Abstract) && node.kind == .Property_Declaration && v.initializer != nil {
		error(c, node, diag.Property_0_cannot_have_an_initializer_because_it_is_marked_abstract, declaration_name_to_string(v.name))
	}
}

check_property_signature :: proc(c: ^Checker, node: ^Node) {
	if node.data.(ast.Variable_Like).name.kind == .Private_Identifier {
		error(c, node, diag.Private_identifiers_are_not_allowed_outside_class_bodies)
	}
	check_property_declaration(c, node)
}

check_method_declaration :: proc(c: ^Checker, node: ^Node) {
	f := node.data.(ast.Function_Like)
	if !check_grammar_method(c, node) { check_grammar_computed_property_name(c, f.name) }
	if node.kind == .Method_Declaration && f.asterisk_token != nil && f.name.kind == .Identifier && ast.identifier_text(f.name) == "constructor" {
		error(c, f.name, diag.Class_constructor_may_not_be_a_generator)
	}
	check_function_or_method_declaration(c, node)
	if ast.has_syntactic_modifier(node, .Abstract) && node.kind == .Method_Declaration && f.body != nil {
		error(c, node, diag.Method_0_cannot_have_an_implementation_because_it_is_marked_abstract, declaration_name_to_string(f.name))
	}
	if f.name.kind == .Private_Identifier && ast.get_containing_class(node) == nil {
		error(c, node, diag.Private_identifiers_are_not_allowed_outside_class_bodies)
	}
	set_node_links_for_private_identifier_scope(c, node)
}

check_class_static_block_declaration :: proc(c: ^Checker, node: ^Node) {
	check_grammar_modifiers(c, node)
	check_children(c, node)
}

// check_children runs check_source_element on every child of node.
check_children :: proc(c: ^Checker, node: ^Node) {
	ast.for_each_child(node, proc(n: ^Node, user: rawptr) -> bool {
		check_source_element(cast(^Checker)user, n)
		return false
	}, c)
}

check_constructor_declaration :: proc(c: ^Checker, node: ^Node) {
	check_signature_declaration(c, node)
	if !check_grammar_constructor_type_parameters(c, node) { check_grammar_constructor_type_annotation(c, node) }
	f := node.data.(ast.Function_Like)
	check_source_element(c, f.body)
	symbol := get_symbol_of_declaration(c, node)
	first_declaration := get_declaration_of_kind(symbol, node.kind)
	if node == first_declaration {
		check_function_or_constructor_symbol(c, symbol)
	}
	if f.body == nil { return }
	add_lazy_diagnostic(c, check_constructor_declaration_diagnostics, node)
}

@(private = "file")
is_instance_property_with_initializer_or_private_identifier_property :: proc(n: ^Node) -> bool {
	if ast.is_private_identifier_class_element_declaration(n) { return true }
	return n.kind == .Property_Declaration && !ast.is_static(n) && n.data.(ast.Variable_Like).initializer != nil
}

@(private = "file")
check_constructor_declaration_diagnostics :: proc(c: ^Checker, data: rawptr) {
	node := cast(^Node)data
	containing_class_decl := node.parent
	if get_class_extends_heritage_element(containing_class_decl) == nil { return }
	capture_lexical_this(c, node.parent, containing_class_decl)
	class_extends_null := class_declaration_extends_null(c, containing_class_decl)
	body := node.data.(ast.Function_Like).body
	super_call := find_first_super_call(body)
	if super_call != nil {
		if class_extends_null {
			error(c, super_call, diag.A_constructor_cannot_contain_a_super_call_when_its_class_extends_null)
		}
		should_be_root := false
		if !c.emit_standard_class_fields {
			for m in ast.nodes(node.parent.data.(ast.Class_Like).members) {
				if is_instance_property_with_initializer_or_private_identifier_property(m) { should_be_root = true; break }
			}
			if !should_be_root {
				for p in ast.nodes(ast.parameters_of(node)) {
					if ast.has_syntactic_modifiers(p, ast.MODIFIER_PARAMETER_PROPERTY) { should_be_root = true; break }
				}
			}
		}
		if should_be_root {
			if !super_call_is_root_level_in_constructor(super_call, body) {
				error(c, super_call, diag.A_super_call_must_be_a_root_level_statement_within_a_constructor_of_a_derived_class_that_contains_initialized_properties_parameter_properties_or_private_identifiers)
			} else {
				found := false
				for statement in ast.nodes(body.data.(ast.List_Node).list) {
					if statement.kind == .Expression_Statement && is_super_call(skip_outer_expressions(ast.expression_of(statement))) {
						found = true
						break
					}
					if node_immediately_references_super_or_this(statement) { break }
				}
				if !found {
					error(c, node, diag.A_super_call_must_be_the_first_statement_in_the_constructor_to_refer_to_super_or_this_when_a_derived_class_contains_initialized_properties_parameter_properties_or_private_identifiers)
				}
			}
		}
	} else if !class_extends_null {
		error(c, node, diag.Constructors_for_derived_classes_must_contain_a_super_call)
	}
}

super_call_is_root_level_in_constructor :: proc(super_call: ^Node, body: ^Node) -> bool {
	super_call_parent := walk_up_parenthesized_expressions(super_call.parent)
	return super_call_parent.kind == .Expression_Statement && super_call_parent.parent == body
}

is_this_container_or_function_block :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Arrow_Function, .Function_Expression, .Function_Declaration, .Property_Declaration:
		return true
	case .Block:
		return ast.is_function_like(node.parent)
	}
	return false
}

node_immediately_references_super_or_this :: proc(node: ^Node) -> bool {
	if node.kind == .Super_Keyword || node.kind == .This_Keyword { return true }
	if is_this_container_or_function_block(node) { return false }
	return ast.for_each_child(node, proc(n: ^Node, _: rawptr) -> bool { return node_immediately_references_super_or_this(n) }, nil)
}

check_accessor_declaration :: proc(c: ^Checker, node: ^Node) {
	f := node.data.(ast.Function_Like)
	if f.name.kind == .Identifier && ast.identifier_text(f.name) == "constructor" && ast.is_class_like(node.parent) {
		error(c, f.name, diag.Class_constructor_may_not_be_an_accessor)
	}
	add_lazy_diagnostic(c, check_accessor_declaration_diagnostics, node)
	check_source_element(c, f.body)
	set_node_links_for_private_identifier_scope(c, node)
}

@(private = "file")
check_accessor_declaration_diagnostics :: proc(c: ^Checker, data: rawptr) {
	node := cast(^Node)data
	f := node.data.(ast.Function_Like)
	if !check_grammar_function_like_declaration(c, node) && !check_grammar_accessor(c, node) {
		check_grammar_computed_property_name(c, f.name)
	}
	check_decorators(c, node)
	check_signature_declaration(c, node)
	if node.kind == .Get_Accessor {
		if .Ambient not_in node.flags && f.body != nil && .Has_Implicit_Return in node.flags {
			if .Has_Explicit_Return not_in node.flags {
				error(c, f.name, diag.A_get_accessor_must_return_a_value)
			}
		}
	}
	if f.name.kind == .Computed_Property_Name {
		check_computed_property_name(c, f.name)
	}
	if has_bindable_name(c, node) {
		symbol := get_symbol_of_declaration(c, node)
		getter := get_declaration_of_kind(symbol, .Get_Accessor)
		setter := get_declaration_of_kind(symbol, .Set_Accessor)
		if getter != nil && setter != nil && get_node_links(c, getter).flags & NCF_Type_Checked == 0 {
			get_node_links(c, getter).flags |= NCF_Type_Checked
			getter_flags := ast.get_effective_modifier_flags(getter)
			setter_flags := ast.get_effective_modifier_flags(setter)
			gname := getter.data.(ast.Function_Like).name
			sname := setter.data.(ast.Function_Like).name
			if (.Abstract in getter_flags) != (.Abstract in setter_flags) {
				error(c, gname, diag.Accessors_must_both_be_abstract_or_non_abstract)
				error(c, sname, diag.Accessors_must_both_be_abstract_or_non_abstract)
			}
			if (.Protected in getter_flags && setter_flags & {.Protected, .Private} == {}) || (.Private in getter_flags && .Private not_in setter_flags) {
				error(c, gname, diag.A_get_accessor_must_be_at_least_as_accessible_as_the_setter)
				error(c, sname, diag.A_get_accessor_must_be_at_least_as_accessible_as_the_setter)
			}
		}
	}
	return_type := get_type_of_accessors(c, get_symbol_of_declaration(c, node))
	if node.kind == .Get_Accessor {
		check_all_code_paths_in_non_void_function_return_or_throw(c, node, return_type)
	}
}

check_missing_declaration :: proc(c: ^Checker, node: ^Node) {
	check_decorators(c, node)
}

check_type_argument_constraints :: proc(c: ^Checker, node: ^Node, type_parameters: []^Type) -> bool {
	type_arguments: []^Type
	mapper: ^Type_Mapper
	result := true
	type_argument_nodes := type_arguments_of(node)
	for tp, i in type_parameters {
		constraint := get_constraint_of_type_parameter(c, tp)
		if constraint == nil { continue }
		if type_arguments == nil {
			type_arguments = get_effective_type_arguments(c, node, type_parameters)
			mapper = create_type_mapper(c, type_parameters, type_arguments)
		}
		error_node := i < len(type_argument_nodes) ? type_argument_nodes[i] : node
		result = result && check_type_assignable_to(c, type_arguments[i], instantiate_type(c, constraint, mapper), error_node, diag.Type_0_does_not_satisfy_the_constraint_1)
	}
	return result
}

check_type_reference_node :: proc(c: ^Checker, node: ^Node) {
	tr := node.data.(ast.Type_Reference)
	check_grammar_type_arguments(c, node, tr.type_arguments)
	if node.kind == .Type_Reference && !ast.is_in_js_file(node) && .JSDoc not_in node.flags && tr.type_arguments != nil && tr.name.end != tr.type_arguments.pos {
		sf := ast.get_source_file_of_node(node)
		p := scanner.skip_trivia(sf.text, tr.name.end)
		if p < len(sf.text) && sf.text[p] == '.' {
			grammar_error_at_pos(c, node, p, 1, diag.JSDoc_types_can_only_be_used_inside_documentation_comments)
		}
	}
	for t in ast.nodes(tr.type_arguments) { check_source_element(c, t) }
	check_type_reference_or_import(c, node)
}

check_type_reference_or_import :: proc(c: ^Checker, node: ^Node) {
	type := get_type_from_type_node(c, node)
	if is_error_type(c, type) { return }
	if len(type_arguments_of(node)) > 0 {
		add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
			n := cast(^Node)data
			type_parameters := get_type_parameters_for_type_reference_or_import(c, n)
			if type_parameters != nil {
				check_type_argument_constraints(c, n, type_parameters)
			}
		}, node)
	}
	symbol := get_node_links(c, node).resolved_symbol
	if symbol != nil {
		for d in symbol.declarations {
			if is_type_declaration(d) && .Deprecated in d.flags {
				add_deprecated_suggestion(c, get_deprecated_suggestion_node(node), symbol.declarations[:], symbol.escaped_name)
				break
			}
		}
	}
}

get_type_argument_constraint :: proc(c: ^Checker, node: ^Node) -> ^Type {
	if node.parent == nil || !is_type_reference_type(node.parent) { return nil }
	type_reference_node := node.parent
	type_parameters := get_type_parameters_for_type_reference_or_import(c, type_reference_node)
	if type_parameters == nil { return nil }
	args := type_arguments_of(type_reference_node)
	index := -1
	for a, i in args { if a == node { index = i; break } }
	if index < 0 || index >= len(type_parameters) { return nil }
	constraint := get_constraint_of_type_parameter(c, type_parameters[index])
	if constraint == nil { return nil }
	return instantiate_type(c, constraint, create_type_mapper(c, type_parameters, get_effective_type_arguments(c, type_reference_node, type_parameters)))
}

check_type_query :: proc(c: ^Checker, node: ^Node) {
	get_type_from_type_query_node(c, node)
}

check_type_literal :: proc(c: ^Checker, node: ^Node) {
	for m in ast.nodes(node.data.(ast.List_Node).list) { check_source_element(c, m) }
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		n := cast(^Node)data
		type := get_type_from_type_literal_or_function_or_constructor_type_node(c, n)
		check_index_constraints(c, type, type.symbol)
		check_type_for_duplicate_index_signatures(c, n)
		check_object_type_for_duplicate_declarations(c, n, n.data.(ast.List_Node).list)
	}, node)
}

check_array_type :: proc(c: ^Checker, node: ^Node) {
	check_source_element(c, node.data.(ast.Single).child)
}

check_tuple_type :: proc(c: ^Checker, node: ^Node) {
	seen_optional_element := false
	seen_rest_element := false
	elements := ast.nodes(node.data.(ast.List_Node).list)
	for e in elements {
		flags := get_tuple_element_flags(e)
		if flags & EF_Variadic != 0 {
			tn := e.kind == .Rest_Type ? e.data.(ast.Single).child : e.data.(ast.Variable_Like).type
			type := get_type_from_type_node(c, tn)
			if !is_array_like_type(c, type) {
				error(c, e, diag.A_rest_element_type_must_be_an_array_type)
				break
			}
			if is_array_type(c, type) || is_tuple_type(type) && iface(type_target(type)).tuple.combined_flags & EF_Rest != 0 {
				flags |= EF_Rest
			}
		}
		if flags & EF_Rest != 0 {
			if seen_rest_element {
				grammar_error_on_node(c, e, diag.A_rest_element_cannot_follow_another_rest_element)
				break
			}
			seen_rest_element = true
		} else if flags & EF_Optional != 0 {
			if seen_rest_element {
				grammar_error_on_node(c, e, diag.An_optional_element_cannot_follow_a_rest_element)
				break
			}
			seen_optional_element = true
		} else if flags & EF_Required != 0 && seen_optional_element {
			grammar_error_on_node(c, e, diag.A_required_element_cannot_follow_an_optional_element)
			break
		}
	}
	for e in elements { check_source_element(c, e) }
	get_type_from_type_node(c, node)
}

check_union_or_intersection_type :: proc(c: ^Checker, node: ^Node) {
	for t in ast.nodes(node.data.(ast.List_Node).list) { check_source_element(c, t) }
	get_type_from_type_node(c, node)
}

check_indexed_access_type :: proc(c: ^Checker, node: ^Node) {
	p := node.data.(ast.Pair)
	check_source_element(c, p.first)
	check_source_element(c, p.second)
	check_indexed_access_index_type(c, get_type_from_indexed_access_type_node(c, node), node)
}

check_mapped_type :: proc(c: ^Checker, node: ^Node) {
	m := node.data.(ast.Mapped_Type)
	check_grammar_mapped_type(c, node)
	check_source_element(c, m.type_parameter)
	check_source_element(c, m.name_type)
	check_source_element(c, m.type)
	if m.type == nil {
		report_implicit_any(c, node, c.any_type)
	}
	type := get_type_from_mapped_type_node(c, node)
	name_type := get_name_type_from_mapped_type(c, type)
	if name_type != nil {
		check_type_assignable_to(c, name_type, c.string_number_symbol_type, m.name_type)
	} else {
		constraint_type := get_constraint_type_from_mapped_type(c, type)
		check_type_assignable_to(c, constraint_type, c.string_number_symbol_type, get_effective_constraint_of_type_parameter(m.type_parameter))
	}
}

check_grammar_mapped_type :: proc(c: ^Checker, node: ^Node) -> bool {
	members := ast.nodes(node.data.(ast.Mapped_Type).members)
	if len(members) > 0 {
		return grammar_error_on_node(c, members[0], diag.A_mapped_type_may_not_declare_properties_or_methods)
	}
	return false
}

check_this_type :: proc(c: ^Checker, node: ^Node) {
	get_type_from_this_type_node(c, node)
}

check_type_operator :: proc(c: ^Checker, node: ^Node) {
	check_grammar_type_operator_node(c, node)
	check_source_element(c, node.data.(ast.Single).child)
}

check_conditional_type :: proc(c: ^Checker, node: ^Node) {
	check_children(c, node)
}

check_infer_type :: proc(c: ^Checker, node: ^Node) {
	found := ast.find_ancestor(node, proc(n: ^Node) -> bool {
		return n.parent != nil && n.parent.kind == .Conditional_Type && n.parent.data.(ast.Conditional_Type).extends_type == n
	})
	if found == nil {
		grammar_error_on_node(c, node, diag.infer_declarations_are_only_permitted_in_the_extends_clause_of_a_conditional_type)
	}
	type_parameter_node := node.data.(ast.Single).child
	check_source_element(c, type_parameter_node)
	symbol := get_symbol_of_declaration(c, type_parameter_node)
	if len(symbol.declarations) > 1 {
		links := get_symbol_links(c, symbol)
		if !links.type_parameters_checked {
			links.type_parameters_checked = true
			type_parameter := get_declared_type_of_type_parameter(c, symbol)
			declarations := get_declarations_of_kind(symbol, .Type_Parameter)
			if !are_type_parameters_identical(c, declarations, []^Type{type_parameter}, proc(decl: ^Node) -> []^Node {
				r := make([]^Node, 1, context.temp_allocator)
				r[0] = decl
				return r
			}) {
				name := symbol_to_string(c, symbol)
				for declaration in declarations {
					error(c, declaration.data.(ast.Type_Parameter).name, diag.All_declarations_of_0_must_have_identical_constraints, name)
				}
			}
		}
	}
	register_for_unused_identifiers_check(c, node)
}

get_declarations_of_kind :: proc(symbol: ^Symbol, kind: ast.Kind) -> []^Node {
	result := make([dynamic]^Node, context.temp_allocator)
	for d in symbol.declarations {
		if d.kind == kind { append(&result, d) }
	}
	return result[:]
}

check_template_literal_type :: proc(c: ^Checker, node: ^Node) {
	for span in ast.nodes(node.data.(ast.Template).spans) {
		type_node := span.data.(ast.Pair).first
		check_source_element(c, type_node)
		type := get_type_from_type_node(c, type_node)
		check_type_assignable_to(c, type, c.template_constraint_type, type_node)
	}
	get_type_from_type_node(c, node)
}

check_import_type :: proc(c: ^Checker, node: ^Node) {
	it := node.data.(ast.Import_Type)
	check_source_element(c, it.argument)
	if it.attributes != nil {
		get_resolution_mode_override(c, it.attributes, true)
	}
	check_type_reference_or_import(c, node)
}

check_named_tuple_member :: proc(c: ^Checker, node: ^Node) {
	v := node.data.(ast.Variable_Like)
	if v.dot_dot_dot_token != nil && v.question_token != nil {
		grammar_error_on_node(c, node, diag.A_tuple_member_cannot_be_both_optional_and_rest)
	}
	if v.type.kind == .Optional_Type {
		grammar_error_on_node(c, v.type, diag.A_labeled_tuple_element_is_declared_as_optional_with_a_question_mark_after_the_name_and_before_the_colon_rather_than_after_the_type)
	}
	if v.type.kind == .Rest_Type {
		grammar_error_on_node(c, v.type, diag.A_labeled_tuple_element_is_declared_as_rest_with_a_before_the_name_rather_than_before_the_type)
	}
	check_source_element(c, v.type)
	get_type_from_type_node(c, node)
}

// get_resolution_mode_override validates an import type's `with { "resolution-mode": ... }`
// attributes and returns the requested mode.
get_resolution_mode_override :: proc(c: ^Checker, node: ^Node, report: bool) -> ast.Resolution_Mode {
	elements := ast.nodes(node.data.(ast.List_Node).list)
	is_assert := node.data.(ast.List_Node).op == .Assert_Keyword
	if len(elements) != 1 {
		if report {
			grammar_error_on_node(c, node, is_assert ? diag.Type_import_assertions_should_have_exactly_one_key_resolution_mode_with_value_import_or_require : diag.Type_import_attributes_should_have_exactly_one_key_resolution_mode_with_value_import_or_require)
		}
		return .None
	}
	elem := elements[0].data.(ast.Pair)
	if !ast.is_string_literal_like(elem.first) { return .None }
	if elem.first.data.(ast.Literal).text != "resolution-mode" {
		if report {
			grammar_error_on_node(c, elem.first, is_assert ? diag.resolution_mode_is_the_only_valid_key_for_type_import_assertions : diag.resolution_mode_is_the_only_valid_key_for_type_import_attributes)
		}
		return .None
	}
	if !ast.is_string_literal_like(elem.second) { return .None }
	value := elem.second.data.(ast.Literal).text
	if value != "import" && value != "require" {
		if report {
			grammar_error_on_node(c, elem.second, diag.resolution_mode_should_be_either_require_or_import)
		}
		return .None
	}
	return value == "import" ? .ES_Next : .Common_JS
}

get_enclosing_container :: proc(node: ^Node) -> ^Node {
	for n := node.parent; n != nil; n = n.parent {
		if is_container_kind(n.kind) { return n }
	}
	return nil
}

@(private = "file")
is_container_kind :: proc(kind: ast.Kind) -> bool {
	#partial switch kind {
	case .Class_Expression, .Class_Declaration, .Enum_Declaration, .Object_Literal_Expression, .Type_Literal,
	     .Jsx_Attributes, .Interface_Declaration, .Module_Declaration, .Type_Alias_Declaration,
	     .Mapped_Type, .Index_Signature, .Source_File, .Get_Accessor, .Set_Accessor, .Method_Declaration,
	     .Constructor, .Function_Declaration, .Method_Signature, .Call_Signature,
	     .JSDoc_Function_Type, .Function_Type, .Construct_Signature, .Constructor_Type,
	     .Class_Static_Block_Declaration, .Function_Expression, .Arrow_Function:
		return true
	}
	return false
}

get_effective_declaration_flags :: proc(c: ^Checker, n: ^Node, flags_to_check: ast.Modifier_Flags) -> ast.Modifier_Flags {
	flags := get_combined_modifier_flags_cached(c, n)
	pk := n.parent.kind
	if pk != .Interface_Declaration && pk != .Class_Declaration && pk != .Class_Expression && .Ambient in n.flags {
		container := get_enclosing_container(n)
		if container != nil && .Export_Context in container.flags && .Ambient not_in flags &&
		   !(n.parent.kind == .Module_Block && n.parent.parent.kind == .Module_Declaration && ast.is_global_scope_augmentation(n.parent.parent)) {
			flags += {.Export}
		}
		flags += {.Ambient}
	}
	return flags & flags_to_check
}

_ :: strings
