package checker

import "core:strings"
import "../ast"
import "../binder"
import "../scanner"
import diag "../diagnostics"

// Overloads, merged exports, async return types, decorators, function
// declarations, unused identifiers, blocks and emit-collision checks.

has_question_token :: proc(node: ^Node) -> bool {
	#partial switch d in node.data {
	case ast.Variable_Like: return d.question_token != nil
	case ast.Function_Like: return d.question_token != nil
	}
	return false
}

check_function_or_constructor_symbol :: proc(c: ^Checker, symbol: ^Symbol) {
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		check_function_or_constructor_symbol_worker(c, cast(^Symbol)data)
	}, symbol)
}

@(private = "file")
get_canonical_overload :: proc(overloads: []^Node, implementation: ^Node) -> ^Node {
	shares := implementation != nil && implementation.parent == overloads[0].parent
	return shares ? implementation : overloads[0]
}

@(private = "file")
check_flag_agreement_between_overloads :: proc(c: ^Checker, overloads: []^Node, implementation: ^Node, flags_to_check, some_overload_flags, all_overload_flags: ast.Modifier_Flags) {
	some_but_not_all := some_overload_flags ~ all_overload_flags
	if some_but_not_all == {} { return }
	canonical_flags := get_effective_declaration_flags(c, get_canonical_overload(overloads, implementation), flags_to_check)
	// group by file, preserving first-seen order
	files := make([dynamic]string, context.temp_allocator)
	groups := make(map[string][dynamic]^Node, 4, context.temp_allocator)
	for o in overloads {
		name := ast.get_source_file_of_node(o).file_name
		if name not_in groups {
			append(&files, name)
			groups[name] = make([dynamic]^Node, context.temp_allocator)
		}
		g := &groups[name]
		append(g, o)
	}
	for f in files {
		in_file := groups[f][:]
		canonical_for_file := get_effective_declaration_flags(c, get_canonical_overload(in_file, implementation), flags_to_check)
		for o in in_file {
			flags := get_effective_declaration_flags(c, o, flags_to_check)
			deviation := flags ~ canonical_flags
			deviation_in_file := flags ~ canonical_for_file
			if .Export in deviation_in_file {
				error(c, ast.get_name_of_declaration(o), diag.Overload_signatures_must_all_be_exported_or_non_exported)
			} else if .Ambient in deviation_in_file {
				error(c, ast.get_name_of_declaration(o), diag.Overload_signatures_must_all_be_ambient_or_non_ambient)
			} else if deviation & {.Private, .Protected} != {} {
				n := ast.get_name_of_declaration(o)
				error(c, n != nil ? n : o, diag.Overload_signatures_must_all_be_public_private_or_protected)
			} else if .Abstract in deviation {
				error(c, ast.get_name_of_declaration(o), diag.Overload_signatures_must_all_be_abstract_or_non_abstract)
			}
		}
	}
}

@(private = "file")
Overload_Check :: struct {
	c:              ^Checker,
	is_constructor: bool,
}

@(private = "file")
report_implementation_expected_error :: proc(oc: ^Overload_Check, node: ^Node) {
	c := oc.c
	name := ast.node_name(node)
	if name != nil && name.pos == name.end && name.kind == .Identifier && ast.identifier_text(name) == "" { return }
	Find :: struct { target: ^Node, seen: bool, result: ^Node }
	find := Find{target = node}
	ast.for_each_child(node.parent, proc(n: ^Node, user: rawptr) -> bool {
		f := cast(^Find)user
		if f.seen { f.result = n; return true }
		f.seen = n == f.target
		return false
	}, &find)
	subsequent_node := find.result
	if subsequent_node != nil && subsequent_node.pos == node.end {
		if subsequent_node.kind == node.kind {
			subsequent_name := ast.node_name(subsequent_node)
			error_node := subsequent_name != nil ? subsequent_name : subsequent_node
			if name != nil && subsequent_name != nil && (
				name.kind == .Private_Identifier && subsequent_name.kind == .Private_Identifier && ast.identifier_text(name) == ast.identifier_text(subsequent_name) ||
				name.kind == .Computed_Property_Name && subsequent_name.kind == .Computed_Property_Name && is_type_identical_to(c, check_computed_property_name(c, name), check_computed_property_name(c, subsequent_name)) ||
				ast.is_property_name_literal(name) && ast.is_property_name_literal(subsequent_name) && ast.get_text_of_identifier_or_literal(name) == ast.get_text_of_identifier_or_literal(subsequent_name)) {
				report_error := (node.kind == .Method_Declaration || node.kind == .Method_Signature) && ast.is_static(node) != ast.is_static(subsequent_node)
				if report_error {
					error(c, error_node, ast.is_static(node) ? diag.Function_overload_must_be_static : diag.Function_overload_must_not_be_static)
				}
				return
			}
			if body_is_present_of(subsequent_node) {
				error(c, error_node, diag.Function_implementation_name_must_be_0, declaration_name_to_string(name))
				return
			}
		}
	}
	error_node := name != nil ? name : node
	if oc.is_constructor {
		error(c, error_node, diag.Constructor_implementation_is_missing)
	} else if ast.has_syntactic_modifier(node, .Abstract) {
		error(c, error_node, diag.All_declarations_of_an_abstract_method_must_be_consecutive)
	} else {
		error(c, error_node, diag.Function_implementation_is_missing_or_not_immediately_following_the_declaration)
	}
}

check_function_or_constructor_symbol_worker :: proc(c: ^Checker, symbol: ^Symbol) {
	FLAGS_TO_CHECK :: ast.Modifier_Flags{.Export, .Ambient, .Private, .Protected, .Abstract}
	some_node_flags: ast.Modifier_Flags
	all_node_flags := FLAGS_TO_CHECK
	some_have_question_token := false
	all_have_question_token := true
	has_overloads := false
	body_declaration: ^Node
	last_seen_non_ambient_declaration: ^Node
	previous_declaration: ^Node
	declarations := symbol.declarations[:]
	is_constructor := .Constructor in symbol.flags
	oc := Overload_Check{c = c, is_constructor = is_constructor}
	duplicate_function_declaration := false
	multiple_constructor_implementation := false
	has_non_ambient_class := false
	function_declarations := make([dynamic]^Node, context.temp_allocator)
	for node in declarations {
		in_ambient_context := .Ambient in node.flags
		in_ambient_context_or_interface := node.parent != nil && (node.parent.kind == .Interface_Declaration || node.parent.kind == .Type_Literal) || in_ambient_context
		if in_ambient_context_or_interface { previous_declaration = nil }
		if (node.kind == .Class_Declaration || node.kind == .Class_Expression) && !in_ambient_context {
			has_non_ambient_class = true
		}
		if node.kind == .Function_Declaration || node.kind == .Method_Declaration || node.kind == .Method_Signature || node.kind == .Constructor {
			append(&function_declarations, node)
			current_node_flags := get_effective_declaration_flags(c, node, FLAGS_TO_CHECK)
			some_node_flags += current_node_flags
			all_node_flags &= current_node_flags
			hq := has_question_token(node)
			some_have_question_token = some_have_question_token || hq
			all_have_question_token = all_have_question_token && hq
			body_is_present := body_is_present_of(node)
			if body_is_present && body_declaration != nil {
				if is_constructor { multiple_constructor_implementation = true } else { duplicate_function_declaration = true }
			} else if previous_declaration != nil && previous_declaration.parent == node.parent && previous_declaration.end != node.pos {
				report_implementation_expected_error(&oc, previous_declaration)
			}
			if body_is_present {
				if body_declaration == nil { body_declaration = node }
			} else {
				has_overloads = true
			}
			previous_declaration = node
			if !in_ambient_context_or_interface { last_seen_non_ambient_declaration = node }
		}
		if ast.is_in_js_file(node) && ast.is_function_like(node) && len(node.jsdoc) > 0 {
			has_overloads = len(ast.get_all_jsdoc_tags_of_kind(node, .JSDoc_Overload_Tag)) > 0
		}
	}
	if multiple_constructor_implementation {
		for d in function_declarations { error(c, d, diag.Multiple_constructor_implementations_are_not_allowed) }
	}
	if duplicate_function_declaration {
		for d in function_declarations {
			n := ast.get_name_of_declaration(d)
			error(c, n != nil ? n : d, diag.Duplicate_function_implementation)
		}
	}
	if has_non_ambient_class && !is_constructor && .Function in symbol.flags && len(declarations) > 0 {
		related := make([dynamic]^Diagnostic, context.temp_allocator)
		for d in declarations {
			if d.kind == .Class_Declaration {
				append(&related, create_diagnostic_for_node(c, d, diag.Consider_adding_a_declare_modifier_to_this_class))
			}
		}
		for d in declarations {
			message: Maybe(Message)
			if d.kind == .Class_Declaration { message = diag.Class_declaration_cannot_implement_overload_list_for_0 }
			else if d.kind == .Function_Declaration { message = diag.Function_with_bodies_can_only_merge_with_classes_that_are_ambient }
			if m, ok := message.?; ok {
				n := ast.get_name_of_declaration(d)
				add_related_info(error(c, n != nil ? n : d, m, ast.symbol_name(symbol)), ..related[:])
			}
		}
	}
	if last_seen_non_ambient_declaration != nil && ast.body_of(last_seen_non_ambient_declaration) == nil &&
	   !ast.has_syntactic_modifier(last_seen_non_ambient_declaration, .Abstract) && !has_question_token(last_seen_non_ambient_declaration) {
		report_implementation_expected_error(&oc, last_seen_non_ambient_declaration)
	}
	if has_overloads {
		if len(declarations) > 0 {
			check_flag_agreement_between_overloads(c, declarations, body_declaration, FLAGS_TO_CHECK, some_node_flags, all_node_flags)
			if some_have_question_token != all_have_question_token {
				canonical := has_question_token(get_canonical_overload(declarations, body_declaration))
				for o in declarations {
					if has_question_token(o) != canonical {
						error(c, ast.get_name_of_declaration(o), diag.Overload_signatures_must_all_be_optional_or_required)
					}
				}
			}
		}
		if body_declaration != nil {
			signatures := get_signatures_of_symbol(c, symbol)
			body_signature := get_signature_from_declaration(c, body_declaration)
			for signature in signatures {
				if !is_implementation_compatible_with_overload(c, body_signature, signature) {
					error_node := signature.declaration
					if error_node != nil && error_node.kind == .JSDoc_Signature { error_node = ast.jsdoc_tag(error_node.parent).tag_name }
					add_related_info(error(c, error_node, diag.This_overload_signature_is_not_compatible_with_its_implementation_signature),
						create_diagnostic_for_node(c, body_declaration, diag.The_implementation_signature_is_declared_here))
					break
				}
			}
		}
	}
}

// ---------------------------------------------------------------------------
// Merged declarations

DS_None      :: 0
DS_Export_Value :: 1 << 0
DS_Export_Type :: 1 << 1
DS_Export_Namespace :: 1 << 2

check_exports_on_merged_declarations :: proc(c: ^Checker, node: ^Node) {
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		check_exports_on_merged_declarations_worker(c, cast(^Node)data)
	}, node)
}

@(private = "file")
get_declaration_spaces :: proc(c: ^Checker, decl: ^Node) -> int {
	d := decl
	#partial switch d.kind {
	case .Interface_Declaration, .Type_Alias_Declaration, .JSDoc_Typedef_Tag, .JSDoc_Callback_Tag, .JSDoc_Enum_Tag:
		return DS_Export_Type
	case .Module_Declaration:
		return ast.is_ambient_module(d) || binder.get_module_instance_state(d) != .Non_Instantiated ? DS_Export_Namespace | DS_Export_Value : DS_Export_Namespace
	case .Class_Declaration, .Enum_Declaration, .Enum_Member:
		return DS_Export_Type | DS_Export_Value
	case .Source_File:
		return DS_Export_Type | DS_Export_Value | DS_Export_Namespace
	case .Export_Assignment, .Binary_Expression:
		expression := d.kind == .Export_Assignment ? ast.expression_of(d) : d.data.(ast.Binary).right
		if !ast.is_entity_name_expression(expression) { return DS_Export_Value }
		fallthrough
	case .Import_Equals_Declaration, .Namespace_Import, .Import_Clause:
		result := 0
		target := resolve_alias(c, get_symbol_of_declaration(c, d))
		for td in target.declarations { result |= get_declaration_spaces(c, td) }
		return result
	case .Method_Signature, .Property_Signature:
		return DS_Export_Type
	}
	return DS_Export_Value
}

check_exports_on_merged_declarations_worker :: proc(c: ^Checker, node: ^Node) {
	symbol := node.local_symbol
	if symbol == nil {
		symbol = get_symbol_of_declaration(c, node)
		if symbol.export_symbol == nil { return }
	}
	if get_declaration_of_kind(symbol, node.kind) != node { return }
	exported := 0
	non_exported := 0
	default_exported := 0
	for d in symbol.declarations {
		spaces := get_declaration_spaces(c, d)
		flags := get_effective_declaration_flags(c, d, {.Export, .Default})
		if .Export in flags {
			if .Default in flags { default_exported |= spaces } else { exported |= spaces }
		} else {
			non_exported |= spaces
		}
	}
	non_default_exported := exported | non_exported
	common_exports_and_locals := exported & non_exported
	common_default_and_non_default := default_exported & non_default_exported
	if common_exports_and_locals != 0 || common_default_and_non_default != 0 {
		for d in symbol.declarations {
			spaces := get_declaration_spaces(c, d)
			name := ast.get_name_of_declaration(d)
			if spaces & common_default_and_non_default != 0 {
				error(c, name, diag.Merged_declaration_0_cannot_include_a_default_export_declaration_Consider_adding_a_separate_export_default_0_declaration_instead, declaration_name_to_string(name))
			} else if spaces & common_exports_and_locals != 0 {
				error(c, name, diag.Individual_declarations_in_merged_declaration_0_must_be_all_exported_or_all_local, declaration_name_to_string(name))
			}
		}
	}
}

// ---------------------------------------------------------------------------
// Async functions

get_entity_name_from_type_node :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Type_Reference:
		return node.data.(ast.Type_Reference).name
	case .Expression_With_Type_Arguments:
		e := node.data.(ast.Type_Reference).name
		return ast.is_entity_name_expression(e) ? e : nil
	case .Identifier, .Qualified_Name:
		return node
	}
	return nil
}

@(private = "file")
report_error_for_invalid_return_type :: proc(c: ^Checker, message: Message, return_type_node, return_type_error_location: ^Node, type_name: string) {
	if return_type_node == return_type_error_location {
		error(c, return_type_error_location, message, type_name)
	} else {
		d := error(c, return_type_error_location, diag.The_return_type_of_an_async_function_or_method_must_be_the_global_Promise_T_type)
		add_related_info(d, create_diagnostic_for_node(c, return_type_node, message, type_name))
	}
}

check_async_function_return_type :: proc(c: ^Checker, node: ^Node, return_type_node: ^Node, return_type_error_location: ^Node) {
	return_type := get_type_from_type_node(c, return_type_node)
	if c.language_version >= .ES2015 {
		if is_error_type(c, return_type) { return }
		global_promise_type := get_global_promise_type(c, true)
		if global_promise_type != c.empty_generic_type && !is_reference_to_type(return_type, global_promise_type) {
			awaited := get_awaited_type_no_alias(c, return_type)
			report_error_for_invalid_return_type(c, diag.The_return_type_of_an_async_function_or_method_must_be_the_global_Promise_T_type_Did_you_mean_to_write_Promise_0, return_type_node, return_type_error_location, type_to_string(c, awaited != nil ? awaited : c.void_type))
			return
		}
	} else {
		mark_linked_references(c, node, .Async_Function)
		if is_error_type(c, return_type) { return }
		NOT_VALID :: diag.Type_0_is_not_a_valid_async_function_return_type_in_ES5_because_it_does_not_refer_to_a_Promise_compatible_constructor_value
		promise_constructor_name := get_entity_name_from_type_node(return_type_node)
		if promise_constructor_name == nil {
			report_error_for_invalid_return_type(c, NOT_VALID, return_type_node, return_type_error_location, type_to_string(c, return_type))
			return
		}
		promise_constructor_symbol := resolve_entity_name(c, promise_constructor_name, ast.SYMBOL_VALUE, true)
		promise_constructor_type := promise_constructor_symbol != nil ? get_type_of_symbol(c, promise_constructor_symbol) : c.error_type
		if is_error_type(c, promise_constructor_type) {
			if promise_constructor_name.kind == .Identifier && ast.identifier_text(promise_constructor_name) == "Promise" && get_target_type(return_type) == get_global_promise_type(c, false) {
				error(c, return_type_error_location, diag.An_async_function_or_method_in_ES5_requires_the_Promise_constructor_Make_sure_you_have_a_declaration_for_the_Promise_constructor_or_include_ES2015_in_your_lib_option)
			} else {
				report_error_for_invalid_return_type(c, NOT_VALID, return_type_node, return_type_error_location, entity_name_to_string(promise_constructor_name))
			}
			return
		}
		global_promise_constructor_like_type := get_global_promise_constructor_like_type(c, true)
		if global_promise_constructor_like_type == c.empty_object_type {
			report_error_for_invalid_return_type(c, NOT_VALID, return_type_node, return_type_error_location, entity_name_to_string(promise_constructor_name))
			return
		}
		chain: ^Message_Chain_Thunk
		thunk := Message_Chain_Thunk{func = proc(c: ^Checker, _: rawptr) -> ^Message_Chain {
			return chain_diagnostic_messages(c, nil, diag.The_return_type_of_an_async_function_or_method_must_be_the_global_Promise_T_type)
		}}
		if return_type_node != return_type_error_location { chain = &thunk }
		if !check_type_assignable_to(c, promise_constructor_type, global_promise_constructor_like_type, return_type_error_location, NOT_VALID, chain) {
			return
		}
		root_name := get_first_identifier(promise_constructor_name)
		colliding_symbol := get_symbol(c, node.locals, escaped_text_of(root_name), ast.SYMBOL_VALUE)
		if colliding_symbol != nil {
			error(c, colliding_symbol.value_declaration, diag.Duplicate_identifier_0_Compiler_uses_declaration_1_to_support_async_functions, ast.identifier_text(root_name), entity_name_to_string(promise_constructor_name))
			return
		}
	}
	check_awaited_type(c, return_type, false, node, diag.The_return_type_of_an_async_function_must_either_be_a_valid_promise_or_must_not_contain_a_callable_then_member)
}

// ---------------------------------------------------------------------------
// Decorators

check_grammar_decorator :: proc(c: ^Checker, decorator: ^Node) -> bool {
	sf := ast.get_source_file_of_node(decorator)
	if has_parse_diagnostics(sf) { return false }
	node := ast.expression_of(decorator)
	if node.kind == .Parenthesized_Expression { return false }
	can_have_call_expression := true
	error_node: ^Node
	for {
		if node.kind == .Expression_With_Type_Arguments {
			node = node.data.(ast.Type_Reference).name
			continue
		}
		if node.kind == .Non_Null_Expression {
			node = node.data.(ast.Single).child
			continue
		}
		if node.kind == .Call_Expression {
			call := node.data.(ast.Call)
			if !can_have_call_expression { error_node = node }
			if call.question_dot_token != nil { error_node = call.question_dot_token }
			node = call.expression
			can_have_call_expression = false
			continue
		}
		if node.kind == .Property_Access_Expression {
			a := node.data.(ast.Access)
			if a.question_dot_token != nil { error_node = a.question_dot_token }
			node = a.expression
			can_have_call_expression = false
			continue
		}
		if node.kind != .Identifier { error_node = node }
		break
	}
	if error_node != nil {
		add_related_info(error(c, ast.expression_of(decorator), diag.Expression_must_be_enclosed_in_parentheses_to_be_used_as_a_decorator),
			create_diagnostic_for_node(c, error_node, diag.Invalid_syntax_in_decorator))
		return true
	}
	return false
}

check_decorator :: proc(c: ^Checker, node: ^Node) {
	check_grammar_decorator(c, node)
	signature := get_resolved_signature(c, node)
	check_deprecated_signature(c, signature, node)
	return_type := get_return_type_of_signature(c, signature)
	if return_type.flags & TF_Any != 0 { return }
	decorator_signature := get_decorator_call_signature(c, node)
	if decorator_signature == nil || decorator_signature.resolved_return_type == nil { return }
	head_message: Message
	#partial switch node.parent.kind {
	case .Class_Declaration, .Class_Expression, .Method_Declaration, .Get_Accessor, .Set_Accessor:
		head_message = diag.Decorator_function_return_type_0_is_not_assignable_to_type_1
	case .Property_Declaration:
		head_message = c.legacy_decorators ? diag.Decorator_function_return_type_is_0_but_is_expected_to_be_void_or_any : diag.Decorator_function_return_type_0_is_not_assignable_to_type_1
	case .Parameter:
		head_message = diag.Decorator_function_return_type_is_0_but_is_expected_to_be_void_or_any
	case:
		return
	}
	check_type_assignable_to(c, return_type, decorator_signature.resolved_return_type, ast.expression_of(node), head_message)
}

check_decorators :: proc(c: ^Checker, node: ^Node) {
	if !has_decorators(node) || node.parent == nil || !node_can_be_decorated(c.legacy_decorators, node, node.parent, node.parent.parent) { return }
	check_decorators_external_helpers(c, node)
	mark_linked_references(c, node, .Decorator)
	for m in ast.nodes(ast.node_modifiers(node)) {
		if m.kind == .Decorator { check_decorator(c, m) }
	}
}

// ---------------------------------------------------------------------------
// Functions

check_function_declaration :: proc(c: ^Checker, node: ^Node) {
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		n := cast(^Node)data
		check_function_or_method_declaration(c, n)
		check_grammar_for_generator(c, n)
		check_collisions_for_declaration_name(c, n, n.data.(ast.Function_Like).name)
	}, node)
}

check_function_or_method_declaration :: proc(c: ^Checker, node: ^Node) {
	check_decorators(c, node)
	check_signature_declaration(c, node)
	f := node.data.(ast.Function_Like)
	if f.name != nil && f.name.kind == .Computed_Property_Name {
		check_computed_property_name(c, f.name)
	}
	if has_bindable_name(c, node) {
		symbol := get_symbol_of_declaration(c, node)
		local_symbol := node.local_symbol != nil ? node.local_symbol : symbol
		first_declaration: ^Node
		for d in local_symbol.declarations {
			if d.kind == node.kind && .JavaScript_File not_in d.flags { first_declaration = d; break }
		}
		if node == first_declaration {
			check_function_or_constructor_symbol(c, local_symbol)
		}
		if symbol.parent != nil {
			check_function_or_constructor_symbol(c, symbol)
		}
	}
	body := node.kind == .Method_Signature ? nil : f.body
	check_source_element(c, body)
	check_all_code_paths_in_non_void_function_return_or_throw(c, node, get_return_type_from_annotation(c, node))
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		node := cast(^Node)data
		body := node.kind == .Method_Signature ? nil : node.data.(ast.Function_Like).body
		if ast.get_effective_return_type_node(node) == nil {
			if body == nil && !is_private_within_ambient(node) {
				report_implicit_any(c, node, c.any_type)
			}
			if get_function_flags(node) & FF_Generator != 0 && body != nil {
				get_return_type_of_signature(c, get_signature_from_declaration(c, node))
			}
		}
	}, node)
	// A js function declaration can have a @type tag instead of a return type node, but that type must have a call signature
	if ast.is_in_js_file(node) {
		type_tag := ast.get_jsdoc_type_tag(node)
		if type_tag != nil {
			te := ast.jsdoc_tag(type_tag).type_expression
			if te != nil && get_contextual_call_signature(c, get_type_from_type_node(c, te), node) == nil {
				error(c, te.data.(ast.Single).child, diag.The_type_of_a_function_declaration_must_match_the_function_s_signature)
			}
		}
	}
}

// ---------------------------------------------------------------------------
// Unused identifiers

Unused_Kind :: enum u8 { Local, Parameter }

Add_Unused_Diagnostic :: #type proc(c: ^Checker, containing_node: ^Node, kind: Unused_Kind, d: ^Diagnostic)

register_for_unused_identifiers_check :: proc(c: ^Checker, node: ^Node) {
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		node := cast(^Node)data
		sf := ast.get_source_file_of_node(node)
		key := rawptr(sf)
		if key not_in c.all_potentially_unused_identifiers {
			c.all_potentially_unused_identifiers[key] = make([dynamic]^Node, c.allocator)
		}
		list := &c.all_potentially_unused_identifiers[key]
		append(list, node)
	}, node)
}

check_unused_identifiers :: proc(c: ^Checker, potentially_unused_identifiers: []^Node, add: Add_Unused_Diagnostic) {
	for node in potentially_unused_identifiers {
		#partial switch node.kind {
		case .Class_Declaration, .Class_Expression:
			check_unused_class_members(c, node, add)
			check_unused_type_parameters(c, node, add)
		case .Source_File, .Module_Declaration, .Block, .Case_Block, .For_Statement, .For_In_Statement, .For_Of_Statement:
			check_unused_locals_and_parameters(c, node, add)
		case .Constructor, .Function_Expression, .Function_Declaration, .Arrow_Function, .Method_Declaration, .Get_Accessor, .Set_Accessor:
			if ast.body_of(node) != nil { check_unused_locals_and_parameters(c, node, add) }
			check_unused_type_parameters(c, node, add)
		case .Method_Signature, .Call_Signature, .Construct_Signature, .Function_Type, .Constructor_Type, .Type_Alias_Declaration, .Interface_Declaration:
			check_unused_type_parameters(c, node, add)
		case .Infer_Type:
			check_unused_infer_type_parameter(c, node, add)
		}
	}
}

error_unused_local :: proc(c: ^Checker, declaration: ^Node, name: string, add: Add_Unused_Diagnostic) {
	n := ast.get_name_of_declaration(declaration)
	if n == nil { n = declaration }
	message := is_type_declaration(declaration) ? diag._0_is_declared_but_never_used : diag._0_is_declared_but_its_value_is_never_read
	add(c, declaration, .Local, create_diagnostic_for_node(c, n, message, name))
}

is_identifier_that_starts_with_underscore :: proc(node: ^Node) -> bool {
	return node != nil && node.kind == .Identifier && strings.has_prefix(ast.identifier_text(node), "_")
}

check_unused_class_members :: proc(c: ^Checker, node: ^Node, add: Add_Unused_Diagnostic) {
	for member in ast.nodes(node.data.(ast.Class_Like).members) {
		#partial switch member.kind {
		case .Method_Declaration, .Property_Declaration, .Get_Accessor, .Set_Accessor:
			if member.kind == .Set_Accessor && .Get_Accessor in member.symbol.flags { continue }
			symbol := get_symbol_of_declaration(c, member)
			name := ast.node_name(member)
			if symbol.is_referenced == {} && (ast.get_effective_modifier_flags(member) & {.Private} != {} || name != nil && name.kind == .Private_Identifier) && .Ambient not_in member.flags {
				add(c, member, .Local, create_diagnostic_for_node(c, name, diag._0_is_declared_but_its_value_is_never_read, symbol_to_string(c, symbol)))
			}
		case .Constructor:
			for parameter in ast.nodes(ast.parameters_of(member)) {
				if parameter.symbol.is_referenced == {} && ast.has_syntactic_modifier(parameter, .Private) {
					add(c, parameter, .Local, create_diagnostic_for_node(c, parameter.data.(ast.Variable_Like).name, diag.Property_0_is_declared_but_its_value_is_never_read, ast.symbol_name(parameter.symbol)))
				}
			}
		}
	}
}

check_unused_infer_type_parameter :: proc(c: ^Checker, node: ^Node, add: Add_Unused_Diagnostic) {
	type_parameter := node.data.(ast.Single).child
	if is_type_parameter_unused(c, type_parameter) {
		add(c, node, .Parameter, create_diagnostic_for_node(c, node, diag._0_is_declared_but_its_value_is_never_read, ast.identifier_text(type_parameter.data.(ast.Type_Parameter).name)))
	}
}

check_unused_type_parameters :: proc(c: ^Checker, node: ^Node, add: Add_Unused_Diagnostic) {
	declarations := get_symbol_of_declaration(c, node).declarations
	if len(declarations) == 0 || declarations[len(declarations) - 1] != node { return }
	type_parameters := get_effective_type_parameter_declarations(node)
	seen_parents := make(map[^Node]struct{}, 4, context.temp_allocator)
	for type_parameter in type_parameters {
		if !is_type_parameter_unused(c, type_parameter) { continue }
		name := ast.identifier_text(type_parameter.data.(ast.Type_Parameter).name)
		parent := type_parameter.parent
		parent_tps := type_parameter_list_of(parent)
		if parent.kind == .JSDoc_Template_Tag { parent_tps = parent.data.(ast.JSDoc_Tag).type_parameters }
		every_unused := parent.kind != .Infer_Type && parent_tps != nil
		if every_unused {
			for tp in ast.nodes(parent_tps) {
				if !is_type_parameter_unused(c, tp) { every_unused = false; break }
			}
		}
		if every_unused {
			if parent not_in seen_parents {
				seen_parents[parent] = {}
				sf := ast.get_source_file_of_node(parent)
				pos := parent_tps.pos - 1
				end := scanner.skip_trivia(sf.text, parent_tps.end) + 1
				if parent.kind == .JSDoc_Template_Tag {
					// the whole @template tag
					pos = scanner.skip_trivia(sf.text, parent.pos)
					end = parent.end
				}
				only := len(parent_tps.nodes) == 1
				d := only ? create_file_diagnostic(c, sf, pos, end - pos, diag._0_is_declared_but_its_value_is_never_read, name) : create_file_diagnostic(c, sf, pos, end - pos, diag.All_type_parameters_are_unused)
				add(c, type_parameter, .Parameter, d)
			}
		} else {
			add(c, type_parameter, .Parameter, create_diagnostic_for_node(c, type_parameter, diag._0_is_declared_but_its_value_is_never_read, name))
		}
	}
}

is_type_parameter_unused :: proc(c: ^Checker, type_parameter: ^Node) -> bool {
	return .Type_Parameter not_in get_merged_symbol(c, type_parameter.symbol).is_referenced && !is_identifier_that_starts_with_underscore(type_parameter.data.(ast.Type_Parameter).name)
}

try_get_root_parameter_declaration :: proc(node: ^Node) -> ^Node {
	r := ast.get_root_declaration(node)
	return r != nil && r.kind == .Parameter ? r : nil
}

is_imported_declaration :: proc(node: ^Node) -> bool {
	return node.kind == .Import_Clause || node.kind == .Import_Specifier || node.kind == .Namespace_Import
}

import_clause_from_imported :: proc(decl: ^Node) -> ^Node {
	if decl.kind == .Import_Clause { return decl }
	if decl.kind == .Namespace_Import { return decl.parent }
	return decl.parent.parent
}

is_valid_unused_local_declaration :: proc(declaration: ^Node) -> bool {
	if declaration.kind == .Binding_Element {
		v := declaration.data.(ast.Variable_Like)
		if declaration.parent.kind == .Object_Binding_Pattern {
			return v.property_name != nil && is_identifier_that_starts_with_underscore(v.name)
		}
		return is_identifier_that_starts_with_underscore(v.name)
	}
	if ast.is_ambient_module(declaration) { return true }
	is_for := declaration.kind == .Variable_Declaration && (declaration.parent.parent.kind == .For_In_Statement || declaration.parent.parent.kind == .For_Of_Statement)
	return (is_for || is_imported_declaration(declaration)) && is_identifier_that_starts_with_underscore(ast.get_name_of_declaration(declaration))
}

binding_name_text :: proc(name: ^Node) -> string {
	#partial switch name.kind {
	case .Identifier:
		return ast.identifier_text(name)
	case .Array_Binding_Pattern, .Object_Binding_Pattern:
		elements := ast.nodes(name.data.(ast.List_Node).list)
		if len(elements) > 0 && elements[0].kind == .Binding_Element {
			return binding_name_text(elements[0].data.(ast.Variable_Like).name)
		}
	}
	return ""
}

@(private = "file")
Group :: struct { key: ^Node, values: [dynamic]^Node }

@(private = "file")
add_to_group :: proc(groups: ^[dynamic]Group, key: ^Node, value: ^Node) {
	for &g in groups {
		if g.key == key { append(&g.values, value); return }
	}
	g := Group{key = key, values = make([dynamic]^Node, context.temp_allocator)}
	append(&g.values, value)
	append(groups, g)
}

check_unused_locals_and_parameters :: proc(c: ^Checker, node_with_locals: ^Node, add: Add_Unused_Diagnostic) {
	unused_imports := make([dynamic]Group, context.temp_allocator)
	unused_destructures := make([dynamic]Group, context.temp_allocator)
	unused_variables := make([dynamic]Group, context.temp_allocator)
	if node_with_locals.locals == nil { return }
	for local in node_with_locals.locals.symbols {
		if .Type_Parameter in local.flags {
			if !(local.flags & ast.SYMBOL_VARIABLE != {} && local.is_referenced & ast.SYMBOL_VARIABLE == {}) { continue }
		} else if local.is_referenced != {} || local.export_symbol != nil {
			continue
		}
		for declaration in local.declarations {
			if is_valid_unused_local_declaration(declaration) { continue }
			if is_imported_declaration(declaration) {
				add_to_group(&unused_imports, import_clause_from_imported(declaration), declaration)
			} else if declaration.kind == .Binding_Element && declaration.parent.kind == .Object_Binding_Pattern {
				elements := ast.nodes(declaration.parent.data.(ast.List_Node).list)
				last_element := elements[len(elements) - 1]
				if declaration == last_element || last_element.data.(ast.Variable_Like).dot_dot_dot_token == nil {
					add_to_group(&unused_destructures, declaration.parent, declaration)
				}
			} else if declaration.kind == .Variable_Declaration {
				block_scope_kind := get_combined_node_flags_cached(c, declaration) & ast.BLOCK_SCOPED_FLAGS
				name := ast.get_name_of_declaration(declaration)
				if block_scope_kind != {.Using} && block_scope_kind != ast.AWAIT_USING_FLAGS || name == nil || !is_identifier_that_starts_with_underscore(name) {
					add_to_group(&unused_variables, declaration.parent, declaration)
				}
			} else {
				parameter := local.value_declaration != nil ? try_get_root_parameter_declaration(local.value_declaration) : nil
				name := local.value_declaration != nil ? ast.get_name_of_declaration(local.value_declaration) : nil
				if parameter != nil && name != nil {
					if !ast.is_parameter_property_declaration(parameter, parameter.parent) && !ast.parameter_is_this_keyword(parameter) && !is_identifier_that_starts_with_underscore(name) {
						if declaration.kind == .Binding_Element && declaration.parent.kind == .Array_Binding_Pattern {
							add_to_group(&unused_destructures, declaration.parent, declaration)
						} else {
							add(c, parameter, .Parameter, create_diagnostic_for_node(c, name, diag._0_is_declared_but_its_value_is_never_read, ast.symbol_name(local)))
						}
					}
				} else {
					error_unused_local(c, declaration, ast.symbol_name(local), add)
				}
			}
		}
	}
	for g in unused_imports {
		import_clause := g.key
		import_decl := import_clause.parent
		p := import_clause.data.(ast.Pair)
		n_declarations := p.first != nil ? 1 : 0
		if p.second != nil {
			n_declarations += p.second.kind == .Namespace_Import ? 1 : len(ast.nodes(p.second.data.(ast.List_Node).list))
		}
		if n_declarations == len(g.values) {
			d := len(g.values) == 1 ? create_diagnostic_for_node(c, import_decl, diag._0_is_declared_but_its_value_is_never_read, ast.identifier_text(ast.get_name_of_declaration(g.values[0]))) : create_diagnostic_for_node(c, import_decl, diag.All_imports_in_import_declaration_are_unused)
			add(c, import_decl, .Local, d)
		} else {
			for unused in g.values { error_unused_local(c, unused, ast.identifier_text(ast.get_name_of_declaration(unused)), add) }
		}
	}
	for g in unused_destructures {
		binding_pattern := g.key
		kind: Unused_Kind = try_get_root_parameter_declaration(binding_pattern.parent) != nil ? .Parameter : .Local
		if len(ast.nodes(binding_pattern.data.(ast.List_Node).list)) == len(g.values) {
			if len(g.values) == 1 && binding_pattern.parent.kind == .Variable_Declaration && binding_pattern.parent.parent.kind == .Variable_Declaration_List {
				add_to_group(&unused_variables, binding_pattern.parent.parent, binding_pattern.parent)
			} else {
				d := len(g.values) == 1 ? create_diagnostic_for_node(c, binding_pattern, diag._0_is_declared_but_its_value_is_never_read, binding_name_text(g.values[0].data.(ast.Variable_Like).name)) : create_diagnostic_for_node(c, binding_pattern, diag.All_destructured_elements_are_unused)
				add(c, binding_pattern, kind, d)
			}
		} else {
			for e in g.values {
				add(c, e, kind, create_diagnostic_for_node(c, e, diag._0_is_declared_but_its_value_is_never_read, binding_name_text(e.data.(ast.Variable_Like).name)))
			}
		}
	}
	for g in unused_variables {
		declaration_list := g.key
		if len(ast.nodes(declaration_list.data.(ast.List_Node).list)) == len(g.values) {
			d: ^Diagnostic
			if len(g.values) == 1 {
				first_name := g.values[0].data.(ast.Variable_Like).name
				d = create_diagnostic_for_node(c, first_name, diag._0_is_declared_but_its_value_is_never_read, binding_name_text(first_name))
			} else {
				d = create_diagnostic_for_node(c, declaration_list.parent.kind == .Variable_Statement ? declaration_list.parent : declaration_list, diag.All_variables_are_unused)
			}
			add(c, declaration_list, .Local, d)
		} else {
			for decl in g.values {
				add(c, decl, .Local, create_diagnostic_for_node(c, decl, diag._0_is_declared_but_its_value_is_never_read, binding_name_text(decl.data.(ast.Variable_Like).name)))
			}
		}
	}
}

check_potential_unchecked_renamed_binding_elements_in_types :: proc(c: ^Checker) {
	for node in c.potential_unused_renamed_binding_elements_in_types {
		symbol := get_symbol_of_declaration(c, node)
		if symbol != nil && symbol.is_referenced != {} { continue }
		wrapping_declaration := ast.walk_up_binding_elements_and_patterns(node)
		v := node.data.(ast.Variable_Like)
		d := create_diagnostic_for_node(c, v.name, diag._0_is_an_unused_renaming_of_1_Did_you_intend_to_use_it_as_a_type_annotation, declaration_name_to_string(v.name), declaration_name_to_string(v.property_name))
		if wrapping_declaration.data.(ast.Variable_Like).type == nil {
			add_related_info(d, create_file_diagnostic(c, ast.get_source_file_of_node(wrapping_declaration), wrapping_declaration.end, 0, diag.We_can_only_write_a_type_for_0_by_adding_a_type_for_the_entire_parameter_here, declaration_name_to_string(v.property_name)))
		}
		diagnostic_collection_add(&c.diagnostics, d)
	}
}

// ---------------------------------------------------------------------------
// Blocks

is_function_or_module_block :: proc(node: ^Node) -> bool {
	if node.kind == .Source_File || node.kind == .Module_Block { return true }
	return node.kind == .Block && node.parent != nil && ast.is_function_like(node.parent)
}

check_block :: proc(c: ^Checker, node: ^Node) {
	if node.kind == .Block {
		check_grammar_statement_in_ambient_context(c, node)
	}
	save := c.flow_analysis_disabled
	for s in ast.nodes(node.data.(ast.List_Node).list) { check_source_element(c, s) }
	if is_function_or_module_block(node) { c.flow_analysis_disabled = save }
	if node.locals != nil {
		register_for_unused_identifiers_check(c, node)
	}
}

// ---------------------------------------------------------------------------
// Downlevel-emit name collisions

get_node_check_flags :: proc(c: ^Checker, node: ^Node) -> Node_Check_Flags {
	return node.links != nil ? (^Node_Links)(node.links).flags : 0
}

check_collision_with_arguments_in_generated_code :: proc(c: ^Checker, node: ^Node) {
	if c.language_version >= .ES2015 || !has_rest_parameter(node) || .Ambient in node.flags || ast.body_of(node) == nil { return }
	for p in ast.nodes(ast.parameters_of(node)) {
		name := p.data.(ast.Variable_Like).name
		if name != nil && name.kind == .Identifier && ast.identifier_text(name) == "arguments" {
			error_skipped_on(c, "noEmit", p, diag.Duplicate_identifier_arguments_Compiler_uses_arguments_to_initialize_rest_parameters)
		}
	}
}

need_collision_check_for_identifier :: proc(node: ^Node, identifier: ^Node, name: string) -> bool {
	if identifier == nil || identifier.kind != .Identifier || ast.identifier_text(identifier) != name { return false }
	#partial switch node.kind {
	case .Property_Declaration, .Property_Signature, .Method_Declaration, .Method_Signature, .Get_Accessor, .Set_Accessor, .Property_Assignment:
		return false
	}
	if .Ambient in node.flags { return false }
	if node.kind == .Import_Clause || node.kind == .Import_Equals_Declaration || node.kind == .Import_Specifier {
		if is_type_only_import_or_export_declaration(node) { return false }
	}
	root := ast.get_root_declaration(node)
	if root.kind == .Parameter && ast.body_of(root.parent) == nil { return false }
	return true
}

check_if_this_is_captured_in_enclosing_scope :: proc(c: ^Checker, node: ^Node) {
	for current := node; current != nil; current = current.parent {
		if get_node_check_flags(c, current) & NCF_Capture_This != 0 {
			if node.kind != .Identifier {
				error(c, ast.get_name_of_declaration(node), diag.Duplicate_identifier_this_Compiler_uses_variable_declaration_this_to_capture_this_reference)
			} else {
				error(c, node, diag.Expression_resolves_to_variable_declaration_this_that_compiler_uses_to_capture_this_reference)
			}
			return
		}
	}
}

check_if_new_target_is_captured_in_enclosing_scope :: proc(c: ^Checker, node: ^Node) {
	for current := node; current != nil; current = current.parent {
		if get_node_check_flags(c, current) & NCF_Capture_New_Target != 0 {
			if node.kind != .Identifier {
				error(c, ast.get_name_of_declaration(node), diag.Duplicate_identifier_newTarget_Compiler_uses_variable_declaration_newTarget_to_capture_new_target_meta_property_reference)
			} else {
				error(c, node, diag.Expression_resolves_to_variable_declaration_newTarget_that_compiler_uses_to_capture_new_target_meta_property_reference)
			}
			return
		}
	}
}

check_collision_with_require_exports_in_generated_code :: proc(c: ^Checker, node: ^Node, name: ^Node) {
	if get_emit_module_format_of_file(c, ast.get_source_file_of_node(node)) >= .ES2015 { return }
	if name == nil || !need_collision_check_for_identifier(node, name, "require") && !need_collision_check_for_identifier(node, name, "exports") { return }
	if node.kind == .Module_Declaration && binder.get_module_instance_state(node) != .Instantiated { return }
	parent := get_declaration_container(node)
	if parent != nil && parent.kind == .Source_File && ast.is_external_or_common_js_module(parent.data.(ast.Source_File_Data).file) {
		error_skipped_on(c, "noEmit", name, diag.Duplicate_identifier_0_Compiler_reserves_name_1_in_top_level_scope_of_a_module, declaration_name_to_string(name), declaration_name_to_string(name))
	}
}

check_collision_with_global_promise_in_generated_code :: proc(c: ^Checker, node: ^Node, name: ^Node) {
	if name == nil || c.language_version >= .ES2017 || !need_collision_check_for_identifier(node, name, "Promise") { return }
	if node.kind == .Module_Declaration && binder.get_module_instance_state(node) != .Instantiated { return }
	parent := get_declaration_container(node)
	if parent != nil && parent.kind == .Source_File && ast.is_external_or_common_js_module(parent.data.(ast.Source_File_Data).file) && .Has_Async_Functions in parent.flags {
		error_skipped_on(c, "noEmit", name, diag.Duplicate_identifier_0_Compiler_reserves_name_1_in_top_level_scope_of_a_module_containing_async_functions, declaration_name_to_string(name), declaration_name_to_string(name))
	}
}

record_potential_collision_with_weak_map_set_in_generated_code :: proc(c: ^Checker, node: ^Node, name: ^Node) {
	if c.language_version <= .ES2021 && (need_collision_check_for_identifier(node, name, "WeakMap") || need_collision_check_for_identifier(node, name, "WeakSet")) {
		append(&c.potential_weak_map_set_collisions, node)
	}
}

check_weak_map_set_collision :: proc(c: ^Checker, node: ^Node) {
	enclosing_block_scope := get_enclosing_block_scope_container(node)
	if enclosing_block_scope != nil && get_node_check_flags(c, enclosing_block_scope) & NCF_Contains_Class_With_Private_Identifiers != 0 {
		error_skipped_on(c, "noEmit", node, diag.Compiler_reserves_name_0_when_emitting_private_identifier_downlevel, ast.identifier_text(ast.node_name(node)))
	}
}

record_potential_collision_with_reflect_in_generated_code :: proc(c: ^Checker, node: ^Node, name: ^Node) {
	if name != nil && c.language_version >= .ES2015 && c.language_version <= .ES2021 && need_collision_check_for_identifier(node, name, "Reflect") {
		append(&c.potential_reflect_collisions, node)
	}
}

check_reflect_collision :: proc(c: ^Checker, node: ^Node) {
	has_collision := false
	if node.kind == .Class_Expression {
		for member in ast.nodes(node.data.(ast.Class_Like).members) {
			if get_node_check_flags(c, member) & NCF_Contains_Super_Property_In_Static_Initializer != 0 { has_collision = true; break }
		}
	} else if node.kind == .Function_Expression {
		has_collision = get_node_check_flags(c, node) & NCF_Contains_Super_Property_In_Static_Initializer != 0
	} else {
		container := get_enclosing_block_scope_container(node)
		has_collision = container != nil && get_node_check_flags(c, container) & NCF_Contains_Super_Property_In_Static_Initializer != 0
	}
	if has_collision {
		error_skipped_on(c, "noEmit", node, diag.Duplicate_identifier_0_Compiler_reserves_name_1_when_emitting_super_references_in_static_initializers, declaration_name_to_string(ast.node_name(node)), "Reflect")
	}
}

check_collisions_for_declaration_name :: proc(c: ^Checker, node: ^Node, name: ^Node) {
	if name == nil { return }
	check_collision_with_require_exports_in_generated_code(c, node, name)
	check_collision_with_global_promise_in_generated_code(c, node, name)
	record_potential_collision_with_weak_map_set_in_generated_code(c, node, name)
	record_potential_collision_with_reflect_in_generated_code(c, node, name)
	if ast.is_class_like(node) {
		check_type_name_is_reserved(c, name, diag.Class_name_cannot_be_0)
		if .Ambient not_in node.flags {
			check_class_name_collision_with_object(c, name)
		}
	} else if node.kind == .Enum_Declaration {
		check_type_name_is_reserved(c, name, diag.Enum_name_cannot_be_0)
	}
}

check_var_declared_names_not_shadowed :: proc(c: ^Checker, node: ^Node) {
	if get_combined_node_flags_cached(c, node) & ast.BLOCK_SCOPED_FLAGS != {} || ast.is_part_of_parameter_declaration(node) { return }
	symbol := get_symbol_of_declaration(c, node)
	if .Function_Scoped_Variable not_in symbol.flags { return }
	name := node.data.(ast.Variable_Like).name
	if name.kind != .Identifier { return }
	local_declaration_symbol := resolve_name(c, node, escaped_text_of(name), ast.SYMBOL_VARIABLE, nil, false)
	if local_declaration_symbol == nil || local_declaration_symbol == symbol || .Block_Scoped_Variable not_in local_declaration_symbol.flags { return }
	if get_declaration_node_flags_from_symbol(c, local_declaration_symbol) & ast.BLOCK_SCOPED_FLAGS == {} { return }
	var_decl_list := get_ancestor(local_declaration_symbol.value_declaration, .Variable_Declaration_List)
	if var_decl_list == nil { return }
	container := var_decl_list.parent.kind == .Variable_Statement ? var_decl_list.parent.parent : nil
	names_share_scope := container != nil && (container.kind == .Block && ast.is_function_like(container.parent) ||
		container.kind == .Module_Block || container.kind == .Module_Declaration || container.kind == .Source_File)
	if !names_share_scope {
		n := symbol_to_string(c, local_declaration_symbol)
		error(c, node, diag.Cannot_initialize_outer_scoped_variable_0_in_the_same_scope_as_block_scoped_declaration_1, n, n)
	}
}

set_node_links_for_private_identifier_scope :: proc(c: ^Checker, node: ^Node) {
	name := ast.node_name(node)
	if name == nil || name.kind != .Private_Identifier { return }
	if c.language_version < .ES2022 || !c.use_define_for_class_fields {
		for scope := get_enclosing_block_scope_container(node); scope != nil; scope = get_enclosing_block_scope_container(scope) {
			get_node_links(c, scope).flags |= NCF_Contains_Class_With_Private_Identifiers
		}
		if node.parent.kind == .Class_Expression {
			enclosing := get_enclosing_iteration_statement(node.parent)
			if enclosing != nil {
				get_node_links(c, name).flags |= NCF_Block_Scoped_Binding_In_Loop
				get_node_links(c, enclosing).flags |= NCF_Loop_With_Captured_Block_Scoped_Binding
			}
		}
	}
}

// body_is_present_of: TS nodeIsPresent(node.body).
body_is_present_of :: proc(node: ^Node) -> bool {
	body := ast.body_of(node)
	return body != nil && !ast.node_is_missing(body)
}
