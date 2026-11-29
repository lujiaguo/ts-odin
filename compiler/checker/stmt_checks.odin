package checker

import "../ast"
import "../scanner"
import diag "../diagnostics"

// Variable-like declarations and statements (checker.ts
// checkVariableLikeDeclaration .. checkTryStatement).

is_variable_like :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Binding_Element, .Enum_Member, .Parameter, .Property_Assignment, .Property_Declaration,
	     .Property_Signature, .Shorthand_Property_Assignment, .Variable_Declaration:
		return true
	}
	return false
}

get_selected_effective_modifier_flags :: proc(node: ^Node, flags: ast.Modifier_Flags) -> ast.Modifier_Flags {
	return ast.get_effective_modifier_flags(node) & flags
}

check_variable_like_declaration :: proc(c: ^Checker, node: ^Node) {
	check_decorators(c, node)
	v := node.data.(ast.Variable_Like)
	if node.kind != .Binding_Element {
		check_source_element(c, v.type)
	}
	if v.name == nil { return }
	if v.name.kind == .Computed_Property_Name {
		check_computed_property_name(c, v.name)
		if has_only_expression_initializer(node) && v.initializer != nil {
			check_expression_cached(c, v.initializer)
		}
	}
	if node.kind == .Binding_Element {
		if v.property_name != nil && v.name.kind == .Identifier && ast.is_part_of_parameter_declaration(node) && ast.body_of(get_containing_function(node)) == nil {
			append(&c.potential_unused_renamed_binding_elements_in_types, node)
			return
		}
		if node.parent.kind == .Object_Binding_Pattern && v.dot_dot_dot_token != nil && c.language_version < .ES2018 {
			check_external_emit_helpers(c, node, EEH_Rest)
		}
		if v.property_name != nil && v.property_name.kind == .Computed_Property_Name {
			check_computed_property_name(c, v.property_name)
		}
		parent := node.parent.parent
		parent_check_mode := v.dot_dot_dot_token != nil ? CM_Rest_Binding_Element : CM_Normal
		parent_type := get_type_for_binding_element_parent(c, parent, parent_check_mode)
		name := v.property_name != nil ? v.property_name : v.name
		if parent_type != nil && !ast.is_binding_pattern(name) {
			expr_type := get_literal_type_from_property_name(c, name)
			if is_type_usable_as_property_name(expr_type) {
				name_text := get_property_name_from_type(expr_type)
				property := get_property_of_type(c, parent_type, name_text)
				if property != nil {
					mark_property_as_referenced(c, property, nil, false)
					pinit := parent.data.(ast.Variable_Like).initializer
					check_property_accessibility(c, node, pinit != nil && pinit.kind == .Super_Keyword, false, parent_type, property)
				}
			}
		}
	}
	if ast.is_binding_pattern(v.name) {
		if v.name.kind == .Array_Binding_Pattern && c.language_version < .ES2015 && (c.options.downlevel_iteration.? or_else false) {
			check_external_emit_helpers(c, node, EEH_Read)
		}
		for e in ast.nodes(v.name.data.(ast.List_Node).list) { check_source_element(c, e) }
	}
	if v.initializer != nil && ast.is_part_of_parameter_declaration(node) && ast.node_is_missing(ast.body_of(get_containing_function(node))) {
		error(c, node, diag.A_parameter_initializer_is_only_allowed_in_a_function_or_constructor_implementation)
		return
	}
	if ast.is_binding_pattern(v.name) {
		if is_in_ambient_or_type_node(node) { return }
		need_check_initializer := has_only_expression_initializer(node) && v.initializer != nil && node.parent.parent.kind != .For_In_Statement
		need_check_widened_type := true
		for e in ast.nodes(v.name.data.(ast.List_Node).list) {
			if e.kind != .Omitted_Expression { need_check_widened_type = false; break }
		}
		if need_check_initializer || need_check_widened_type {
			widened_type := get_widened_type_for_variable_like_declaration(c, node)
			if need_check_initializer {
				initializer_type := check_expression_cached(c, v.initializer)
				if c.strict_null_checks && need_check_widened_type {
					check_non_null_non_void_type(c, initializer_type, node)
				} else {
					check_type_assignable_to_and_optionally_elaborate(c, initializer_type, get_widened_type_for_variable_like_declaration(c, node), node, v.initializer)
				}
			}
			if need_check_widened_type {
				if v.name.kind == .Array_Binding_Pattern {
					check_iterated_type_or_element_type(c, IU_Destructuring, widened_type, c.undefined_type, node)
				} else if c.strict_null_checks {
					check_non_null_non_void_type(c, widened_type, node)
				}
			}
		}
		return
	}
	symbol := get_symbol_of_declaration(c, node)
	if .Alias in symbol.flags && (ast.is_variable_declaration_initialized_to_bare_or_accessed_require(node) ||
	   node.kind == .Binding_Element && node.parent.parent.kind == .Variable_Declaration && ast.is_variable_declaration_initialized_to_bare_or_accessed_require(node.parent.parent)) {
		check_alias_symbol(c, node)
		return
	}
	if v.name.kind == .Big_Int_Literal {
		error(c, v.name, diag.A_bigint_literal_cannot_be_used_as_a_property_name)
	}
	type := convert_auto_to_any(c, get_type_of_symbol(c, symbol))
	if node == symbol.value_declaration {
		initializer: ^Node
		if has_only_expression_initializer(node) { initializer = get_effective_initializer(node) }
		if initializer != nil {
			is_js_object_literal_initializer := ast.is_in_js_file(node) && initializer.kind == .Object_Literal_Expression &&
				(len(ast.nodes(initializer.data.(ast.List_Node).list)) == 0 || ast.is_prototype_access(v.name)) &&
				symbol.exports != nil && len(symbol.exports.symbols) > 0
			if !is_js_object_literal_initializer && node.parent.parent.kind != .For_In_Statement {
				initializer_type := check_expression_cached(c, initializer)
				check_type_assignable_to_and_optionally_elaborate(c, initializer_type, type, node, initializer)
				block_scope_kind := get_combined_node_flags_cached(c, node) & ast.BLOCK_SCOPED_FLAGS
				if block_scope_kind == ast.AWAIT_USING_FLAGS {
					global_async_disposable_type := get_global_async_disposable_type(c, true)
					global_disposable_type := get_global_disposable_type(c, true)
					if global_async_disposable_type != c.empty_object_type && global_disposable_type != c.empty_object_type {
						optional_disposable_type := get_union_type(c, {global_async_disposable_type, global_disposable_type, c.null_type, c.undefined_type})
						check_type_assignable_to(c, widen_type_for_variable_like_declaration(c, initializer_type, node), optional_disposable_type, initializer, diag.The_initializer_of_an_await_using_declaration_must_be_either_an_object_with_a_Symbol_asyncDispose_or_Symbol_dispose_method_or_be_null_or_undefined)
					}
				} else if block_scope_kind == {.Using} {
					global_disposable_type := get_global_disposable_type(c, true)
					if global_disposable_type != c.empty_object_type {
						optional_disposable_type := get_union_type(c, {global_disposable_type, c.null_type, c.undefined_type})
						check_type_assignable_to(c, widen_type_for_variable_like_declaration(c, initializer_type, node), optional_disposable_type, initializer, diag.The_initializer_of_a_using_declaration_must_be_either_an_object_with_a_Symbol_dispose_method_or_be_null_or_undefined)
					}
				}
			}
		}
		if len(symbol.declarations) > 1 {
			for d in symbol.declarations {
				if d != node && is_variable_like(d) && !are_declaration_flags_identical(d, node) {
					error(c, v.name, diag.All_declarations_of_0_must_have_identical_modifiers, declaration_name_to_string(v.name))
					break
				}
			}
		}
	} else {
		declaration_type := convert_auto_to_any(c, get_widened_type_for_variable_like_declaration(c, node))
		if !is_error_type(c, type) && !is_error_type(c, declaration_type) && !is_type_identical_to(c, type, declaration_type) && .Assignment not_in symbol.flags {
			error_next_variable_or_property_declaration_must_have_same_type(c, symbol.value_declaration, type, node, declaration_type)
		}
		if has_only_expression_initializer(node) && v.initializer != nil {
			check_type_assignable_to_and_optionally_elaborate(c, check_expression_cached(c, v.initializer), declaration_type, node, v.initializer)
		}
		if symbol.value_declaration != nil && !are_declaration_flags_identical(node, symbol.value_declaration) {
			error(c, v.name, diag.All_declarations_of_0_must_have_identical_modifiers, declaration_name_to_string(v.name))
		}
	}
	if node.kind != .Property_Declaration && node.kind != .Property_Signature {
		check_exports_on_merged_declarations(c, node)
		if node.kind == .Variable_Declaration || node.kind == .Binding_Element {
			check_var_declared_names_not_shadowed(c, node)
		}
		check_collisions_for_declaration_name(c, node, v.name)
	}
}

error_next_variable_or_property_declaration_must_have_same_type :: proc(c: ^Checker, first_declaration: ^Node, first_type: ^Type, next_declaration: ^Node, next_type: ^Type) {
	next_declaration_name := ast.get_name_of_declaration(next_declaration)
	message := diag.Subsequent_variable_declarations_must_have_the_same_type_Variable_0_must_be_of_type_1_but_here_has_type_2
	if next_declaration.kind == .Property_Declaration || next_declaration.kind == .Property_Signature {
		message = diag.Subsequent_property_declarations_must_have_the_same_type_Property_0_must_be_of_type_1_but_here_has_type_2
	}
	decl_name := declaration_name_to_string(next_declaration_name)
	err := error(c, next_declaration_name, message, decl_name, type_to_string(c, first_type), type_to_string(c, next_type))
	if first_declaration != nil {
		add_related_info(err, create_diagnostic_for_node(c, first_declaration, diag._0_was_also_declared_here, decl_name))
	}
}

are_declaration_flags_identical :: proc(left, right: ^Node) -> bool {
	if left.kind == .Parameter && right.kind == .Variable_Declaration || left.kind == .Variable_Declaration && right.kind == .Parameter {
		return true
	}
	if has_question_token(left) != has_question_token(right) { return false }
	INTERESTING :: ast.Modifier_Flags{.Private, .Protected, .Async, .Abstract, .Readonly, .Static}
	return get_selected_effective_modifier_flags(left, INTERESTING) == get_selected_effective_modifier_flags(right, INTERESTING)
}

check_variable_declaration :: proc(c: ^Checker, node: ^Node) {
	check_grammar_variable_declaration(c, node)
	check_variable_like_declaration(c, node)
}

check_binding_element :: proc(c: ^Checker, node: ^Node) {
	check_grammar_binding_element(c, node)
	check_variable_like_declaration(c, node)
}

check_variable_declaration_list :: proc(c: ^Checker, node: ^Node) {
	if .Using in node.flags {
		if c.language_version < .ESNext { check_external_emit_helpers(c, node, EEH_Add_Disposable_Resource_And_Dispose_Resources) }
	}
	for d in ast.nodes(node.data.(ast.List_Node).list) { check_source_element(c, d) }
}

check_variable_statement :: proc(c: ^Checker, node: ^Node) {
	list := node.data.(ast.Statement_Like).child
	if !check_grammar_modifiers(c, node) && !check_grammar_variable_declaration_list(c, list) {
		check_grammar_for_disallowed_block_scoped_variable_statement(c, node)
	}
	check_variable_declaration_list(c, list)
}

check_expression_statement :: proc(c: ^Checker, node: ^Node) {
	check_grammar_statement_in_ambient_context(c, node)
	check_expression(c, ast.expression_of(node))
}

check_if_statement :: proc(c: ^Checker, node: ^Node) {
	check_grammar_statement_in_ambient_context(c, node)
	t := node.data.(ast.Triple)
	type := check_truthiness_expression(c, t.first)
	check_testing_known_truthy_callable_or_awaitable_or_enum_member_type(c, t.first, type, t.second)
	check_source_element(c, t.second)
	if t.second.kind == .Empty_Statement {
		error(c, t.second, diag.The_body_of_an_if_statement_cannot_be_the_empty_statement)
	}
	check_source_element(c, t.third)
}

@(private = "file")
Truthy_Ctx :: struct {
	c:         ^Checker,
	cond_type: ^Type,
}

check_testing_known_truthy_callable_or_awaitable_or_enum_member_type :: proc(c: ^Checker, cond_expr: ^Node, cond_type: ^Type, body: ^Node) {
	if !c.strict_null_checks { return }
	ctx := Truthy_Ctx{c, cond_type}
	truthy_both_helper(&ctx, cond_expr, body)
}

@(private = "file")
truthy_both_helper :: proc(ctx: ^Truthy_Ctx, cond_expr_in: ^Node, body: ^Node) {
	cond_expr := ast.skip_parentheses(cond_expr_in)
	truthy_helper(ctx, cond_expr, body)
	for cond_expr.kind == .Binary_Expression {
		op := cond_expr.data.(ast.Binary).operator_token.kind
		if op != .Bar_Bar_Token && op != .Question_Question_Token { break }
		cond_expr = ast.skip_parentheses(cond_expr.data.(ast.Binary).left)
		truthy_helper(ctx, cond_expr, body)
	}
}

@(private = "file")
truthy_helper :: proc(ctx: ^Truthy_Ctx, cond_expr: ^Node, body: ^Node) {
	c := ctx.c
	location := ast.is_logical_or_coalescing_binary_expression(cond_expr) ? ast.skip_parentheses(cond_expr.data.(ast.Binary).right) : cond_expr
	if ast.is_module_exports_access_expression(location) { return }
	if ast.is_logical_or_coalescing_binary_expression(location) {
		truthy_both_helper(ctx, location, body)
		return
	}
	type := location == cond_expr ? ctx.cond_type : check_expression(c, location)
	if type.flags & TF_Enum_Literal != 0 && location.kind == .Property_Access_Expression {
		rs := get_node_links(c, location.data.(ast.Access).expression).resolved_symbol
		if rs == nil { rs = c.unknown_symbol }
		if rs.flags & ast.SYMBOL_ENUM != {} {
			error(c, location, diag.This_condition_will_always_return_0, literal_is_truthy(type) ? "true" : "false")
			return
		}
	}
	is_property_expression_cast := location.kind == .Property_Access_Expression && is_type_assertion(location.data.(ast.Access).expression)
	if !has_type_facts(c, type, TFA_Truthy) || is_property_expression_cast { return }
	call_signatures := get_signatures_of_type(c, type, .Call)
	is_promise := get_awaited_type_of_promise(c, type) != nil
	if len(call_signatures) == 0 && !is_promise { return }
	tested_node: ^Node
	if location.kind == .Identifier { tested_node = location }
	else if location.kind == .Property_Access_Expression { tested_node = location.data.(ast.Access).name }
	tested_symbol := tested_node != nil ? get_symbol_at_location(c, tested_node) : nil
	if tested_symbol == nil && !is_promise { return }
	is_used := tested_symbol != nil && cond_expr.parent.kind == .Binary_Expression && is_symbol_used_in_binary_expression_chain(c, cond_expr.parent, tested_symbol) ||
		tested_symbol != nil && body != nil && is_symbol_used_in_condition_body(c, cond_expr, body, tested_node, tested_symbol)
	if !is_used {
		if is_promise {
			error_and_maybe_suggest_await(c, location, true, diag.This_condition_will_always_return_true_since_this_0_is_always_defined, get_type_name_for_error_display(c, type))
		} else {
			error(c, location, diag.This_condition_will_always_return_true_since_this_function_is_always_defined_Did_you_mean_to_call_it_instead)
		}
	}
}

@(private = "file")
literal_is_truthy :: proc(type: ^Type) -> bool {
	#partial switch v in type.data.(Literal_Data).value {
	case string: return v != ""
	case f64: return v != 0
	}
	return true
}

@(private = "file")
Cond_Body_Ctx :: struct {
	c:             ^Checker,
	expr:          ^Node,
	tested_node:   ^Node,
	tested_symbol: ^Symbol,
}

@(private = "file")
cond_body_check :: proc(child_node: ^Node, user: rawptr) -> bool {
	ctx := cast(^Cond_Body_Ctx)user
	c := ctx.c
	if child_node.kind == .Identifier {
		child_symbol := get_symbol_at_location(c, child_node)
		if child_symbol != nil && child_symbol == ctx.tested_symbol {
			if ctx.expr.kind == .Identifier || ctx.tested_node.kind == .Identifier && ctx.tested_node.parent.kind == .Binary_Expression {
				return true
			}
			tested_expression := ctx.tested_node.parent
			child_expression := child_node.parent
			for tested_expression != nil && child_expression != nil {
				if tested_expression.kind == .Identifier && child_expression.kind == .Identifier ||
				   tested_expression.kind == .This_Keyword && child_expression.kind == .This_Keyword {
					return get_symbol_at_location(c, tested_expression) == get_symbol_at_location(c, child_expression)
				} else if tested_expression.kind == .Property_Access_Expression && child_expression.kind == .Property_Access_Expression {
					if get_symbol_at_location(c, tested_expression.data.(ast.Access).name) != get_symbol_at_location(c, child_expression.data.(ast.Access).name) {
						return false
					}
					child_expression = child_expression.data.(ast.Access).expression
					tested_expression = tested_expression.data.(ast.Access).expression
				} else if tested_expression.kind == .Call_Expression && child_expression.kind == .Call_Expression {
					child_expression = child_expression.data.(ast.Call).expression
					tested_expression = tested_expression.data.(ast.Call).expression
				} else {
					return false
				}
			}
		}
	}
	return ast.for_each_child(child_node, cond_body_check, user)
}

is_symbol_used_in_condition_body :: proc(c: ^Checker, expr: ^Node, body: ^Node, tested_node: ^Node, tested_symbol: ^Symbol) -> bool {
	ctx := Cond_Body_Ctx{c, expr, tested_node, tested_symbol}
	return ast.for_each_child(body, cond_body_check, &ctx)
}

@(private = "file")
Chain_Ctx :: struct { c: ^Checker, tested_symbol: ^Symbol }

@(private = "file")
chain_visit :: proc(child: ^Node, user: rawptr) -> bool {
	ctx := cast(^Chain_Ctx)user
	if child.kind == .Identifier {
		symbol := get_symbol_at_location(ctx.c, child)
		if symbol != nil && symbol == ctx.tested_symbol { return true }
	}
	return ast.for_each_child(child, chain_visit, user)
}

is_symbol_used_in_binary_expression_chain :: proc(c: ^Checker, node_in: ^Node, tested_symbol: ^Symbol) -> bool {
	node := node_in
	ctx := Chain_Ctx{c, tested_symbol}
	for node != nil && node.kind == .Binary_Expression && node.data.(ast.Binary).operator_token.kind == .Ampersand_Ampersand_Token {
		if ast.for_each_child(node.data.(ast.Binary).right, chain_visit, &ctx) { return true }
		node = node.parent
	}
	return false
}

check_do_statement :: proc(c: ^Checker, node: ^Node) {
	check_grammar_statement_in_ambient_context(c, node)
	p := node.data.(ast.Pair)
	check_source_element(c, p.first)
	check_truthiness_expression(c, p.second)
}

check_while_statement :: proc(c: ^Checker, node: ^Node) {
	check_grammar_statement_in_ambient_context(c, node)
	p := node.data.(ast.Pair)
	check_truthiness_expression(c, p.first)
	check_source_element(c, p.second)
}

check_for_statement :: proc(c: ^Checker, node: ^Node) {
	f := node.data.(ast.For_Like)
	if !check_grammar_statement_in_ambient_context(c, node) {
		if f.initializer != nil && f.initializer.kind == .Variable_Declaration_List {
			check_grammar_variable_declaration_list(c, f.initializer)
		}
	}
	if f.initializer != nil {
		if f.initializer.kind == .Variable_Declaration_List {
			check_variable_declaration_list(c, f.initializer)
		} else {
			check_expression(c, f.initializer)
		}
	}
	if f.condition != nil { check_truthiness_expression(c, f.condition) }
	if f.incrementor != nil { check_expression(c, f.incrementor) }
	check_source_element(c, f.statement)
	if node.locals != nil { register_for_unused_identifiers_check(c, node) }
}

check_for_of_statement :: proc(c: ^Checker, node: ^Node) {
	check_grammar_for_in_or_for_of_statement(c, node)
	f := node.data.(ast.For_Like)
	container := get_containing_function_or_class_static_block(node)
	if f.await_modifier != nil {
		if container != nil && container.kind == .Class_Static_Block_Declaration {
			grammar_error_on_node(c, f.await_modifier, diag.for_await_loops_cannot_be_used_inside_a_class_static_block)
		} else if get_function_flags(container) & (FF_Invalid | FF_Async) == FF_Async && c.language_version < .ES2018 {
			check_external_emit_helpers(c, node, EEH_For_Await_Of_Includes)
		}
	} else if (c.options.downlevel_iteration.? or_else false) && c.language_version < .ES2015 {
		check_external_emit_helpers(c, node, EEH_For_Of_Includes)
	}
	if f.initializer.kind == .Variable_Declaration_List {
		check_variable_declaration_list(c, f.initializer)
	} else {
		var_expr := f.initializer
		iterated_type := check_right_hand_side_of_for_of(c, node)
		if var_expr.kind == .Array_Literal_Expression || var_expr.kind == .Object_Literal_Expression {
			check_destructuring_assignment(c, var_expr, iterated_type != nil ? iterated_type : c.error_type)
		} else {
			left_type := check_expression(c, var_expr)
			check_reference_expression(c, var_expr, diag.The_left_hand_side_of_a_for_of_statement_must_be_a_variable_or_a_property_access, diag.The_left_hand_side_of_a_for_of_statement_may_not_be_an_optional_property_access)
			if iterated_type != nil {
				check_type_assignable_to_and_optionally_elaborate(c, iterated_type, left_type, var_expr, f.condition)
			}
		}
	}
	check_source_element(c, f.statement)
	if node.locals != nil { register_for_unused_identifiers_check(c, node) }
}

check_for_in_statement :: proc(c: ^Checker, node: ^Node) {
	check_grammar_for_in_or_for_of_statement(c, node)
	f := node.data.(ast.For_Like)
	right_type := get_non_nullable_type_if_needed(c, check_expression(c, f.condition))
	if f.initializer.kind == .Variable_Declaration_List {
		decls := ast.nodes(f.initializer.data.(ast.List_Node).list)
		if len(decls) > 0 && ast.is_binding_pattern(decls[0].data.(ast.Variable_Like).name) {
			error(c, decls[0].data.(ast.Variable_Like).name, diag.The_left_hand_side_of_a_for_in_statement_cannot_be_a_destructuring_pattern)
		}
		check_variable_declaration_list(c, f.initializer)
	} else {
		var_expr := f.initializer
		left_type := check_expression(c, var_expr)
		if var_expr.kind == .Array_Literal_Expression || var_expr.kind == .Object_Literal_Expression {
			error(c, var_expr, diag.The_left_hand_side_of_a_for_in_statement_cannot_be_a_destructuring_pattern)
		} else if !is_type_assignable_to(c, get_index_type_or_string(c, right_type), left_type) {
			error(c, var_expr, diag.The_left_hand_side_of_a_for_in_statement_must_be_of_type_string_or_any)
		} else {
			check_reference_expression(c, var_expr, diag.The_left_hand_side_of_a_for_in_statement_must_be_a_variable_or_a_property_access, diag.The_left_hand_side_of_a_for_in_statement_may_not_be_an_optional_property_access)
		}
	}
	if right_type == c.never_type || !is_type_assignable_to_kind(c, right_type, TF_Non_Primitive | TF_Instantiable_Non_Primitive) {
		error(c, f.condition, diag.The_right_hand_side_of_a_for_in_statement_must_be_of_type_any_an_object_type_or_a_type_parameter_but_here_has_type_0, type_to_string(c, right_type))
	}
	check_source_element(c, f.statement)
	if node.locals != nil { register_for_unused_identifiers_check(c, node) }
}

check_break_or_continue_statement :: proc(c: ^Checker, node: ^Node) {
	if !check_grammar_statement_in_ambient_context(c, node) {
		check_grammar_break_or_continue_statement(c, node)
	}
}

check_return_statement :: proc(c: ^Checker, node: ^Node) {
	if check_grammar_statement_in_ambient_context(c, node) { return }
	container := get_containing_function_or_class_static_block(node)
	if container != nil && container.kind == .Class_Static_Block_Declaration {
		grammar_error_on_first_token(c, node, diag.A_return_statement_cannot_be_used_inside_a_class_static_block)
		return
	}
	if container == nil {
		grammar_error_on_first_token(c, node, diag.A_return_statement_can_only_be_used_within_a_function_body)
		return
	}
	signature := get_signature_from_declaration(c, container)
	return_type := get_return_type_of_signature(c, signature)
	expr := ast.expression_of(node)
	if c.strict_null_checks || expr != nil || return_type.flags & TF_Never != 0 {
		expr_type := expr != nil ? check_expression_cached(c, expr) : c.undefined_type
		if container.kind == .Set_Accessor {
			if expr != nil { error(c, node, diag.Setters_cannot_return_a_value) }
		} else if container.kind == .Constructor {
			if expr != nil && !check_type_assignable_to_and_optionally_elaborate(c, expr_type, return_type, node, expr) {
				error(c, node, diag.Return_type_of_constructor_signature_must_be_assignable_to_the_instance_type_of_the_class)
			}
		} else if get_return_type_from_annotation(c, container) != nil {
			unwrapped := unwrap_return_type(c, return_type, get_function_flags(container))
			if unwrapped == nil { unwrapped = return_type }
			check_return_expression(c, container, unwrapped, node, expr, expr_type)
		}
	} else if container.kind != .Constructor && (c.options.no_implicit_returns.? or_else false) && !is_unwrapped_return_type_undefined_void_or_any(c, container, return_type) {
		error(c, node, diag.Not_all_code_paths_return_a_value)
	}
}

check_return_expression :: proc(c: ^Checker, container: ^Node, unwrapped_return_type: ^Type, node: ^Node, expr: ^Node, expr_type: ^Type, in_conditional_expression := false) {
	function_flags := get_function_flags(container)
	if expr != nil {
		unwrapped_expr := ast.is_in_js_file(node) ? ast.skip_parentheses_excluding_jsdoc_assertions(expr) : ast.skip_parentheses(expr)
		if unwrapped_expr.kind == .Conditional_Expression {
			ce := unwrapped_expr.data.(ast.Conditional_Expression)
			check_return_expression(c, container, unwrapped_return_type, node, ce.when_true, check_expression(c, ce.when_true), true)
			check_return_expression(c, container, unwrapped_return_type, node, ce.when_false, check_expression(c, ce.when_false), true)
			return
		}
	}
	in_return_statement := node.kind == .Return_Statement
	unwrapped_expr_type := expr_type
	if function_flags & FF_Async != 0 {
		unwrapped_expr_type = check_awaited_type(c, expr_type, false, node, diag.The_return_type_of_an_async_function_must_either_be_a_valid_promise_or_must_not_contain_a_callable_then_member)
	}
	effective_expr := expr != nil ? get_effective_check_node(expr) : nil
	error_node := in_return_statement && !in_conditional_expression ? node : effective_expr
	check_type_assignable_to_and_optionally_elaborate(c, unwrapped_expr_type, unwrapped_return_type, error_node, effective_expr)
}

check_with_statement :: proc(c: ^Checker, node: ^Node) {
	if !check_grammar_statement_in_ambient_context(c, node) {
		if .Await_Context in node.flags {
			grammar_error_on_first_token(c, node, diag.with_statements_are_not_allowed_in_an_async_function_block)
		}
	}
	p := node.data.(ast.Pair)
	check_expression(c, p.first)
	sf := ast.get_source_file_of_node(node)
	if !has_parse_diagnostics(sf) {
		start := scanner.skip_trivia(sf.text, node.pos)
		end := p.second.pos
		grammar_error_at_pos(c, node, start, end - start, diag.The_with_statement_is_not_supported_All_symbols_in_a_with_block_will_have_type_any)
	}
}

@(private = "file")
Case_Ctx :: struct { clause: ^Node, expression_type: ^Type }

check_switch_statement :: proc(c: ^Checker, node: ^Node) {
	check_grammar_statement_in_ambient_context(c, node)
	p := node.data.(ast.Pair)
	first_default_clause: ^Node
	has_duplicate_default_clause := false
	expression_type := check_expression(c, p.first)
	case_block := p.second
	for clause in ast.nodes(case_block.data.(ast.List_Node).list) {
		if clause.kind == .Default_Clause && !has_duplicate_default_clause {
			if first_default_clause == nil {
				first_default_clause = clause
			} else {
				grammar_error_on_node(c, clause, diag.A_default_clause_cannot_appear_more_than_once_in_a_switch_statement)
				has_duplicate_default_clause = true
			}
		}
		cc := clause.data.(ast.Case_Clause)
		if clause.kind == .Case_Clause {
			ctx := new(Case_Ctx, c.allocator)
			ctx^ = {clause, expression_type}
			add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
				ctx := cast(^Case_Ctx)data
				e := ctx.clause.data.(ast.Case_Clause).expression
				case_type := check_expression(c, e)
				if !is_type_equality_comparable_to(c, ctx.expression_type, case_type) {
					check_type_comparable_to(c, case_type, ctx.expression_type, e)
				}
			}, ctx)
		}
		for s in ast.nodes(cc.statements) { check_source_element(c, s) }
		if (c.options.no_fallthrough_cases_in_switch.? or_else false) && cc.fallthrough_flow_node != nil && is_reachable_flow_node(c, cc.fallthrough_flow_node) {
			error(c, clause, diag.Fallthrough_case_in_switch)
		}
	}
	if case_block.locals != nil {
		register_for_unused_identifiers_check(c, case_block)
	}
}

check_labeled_statement :: proc(c: ^Checker, node: ^Node) {
	p := node.data.(ast.Pair)
	if !check_grammar_statement_in_ambient_context(c, node) {
		label_text := ast.identifier_text(p.first)
		for current := node.parent; current != nil; current = current.parent {
			if ast.is_function_like(current) { break }
			if current.kind == .Labeled_Statement && ast.identifier_text(current.data.(ast.Pair).first) == label_text {
				grammar_error_on_node(c, p.first, diag.Duplicate_label_0, text_of_node(p.first))
				break
			}
		}
	}
	check_source_element(c, p.second)
}

check_throw_statement :: proc(c: ^Checker, node: ^Node) {
	expr := ast.expression_of(node)
	if !check_grammar_statement_in_ambient_context(c, node) {
		if expr != nil && expr.kind == .Identifier && ast.identifier_text(expr) == "" {
			grammar_error_after_first_token(c, node, diag.Line_break_not_permitted_here)
		}
	}
	if expr != nil { check_expression(c, expr) }
}

check_try_statement :: proc(c: ^Checker, node: ^Node) {
	check_grammar_statement_in_ambient_context(c, node)
	t := node.data.(ast.Triple)
	check_block(c, t.first)
	catch_clause := t.second
	if catch_clause != nil {
		cp := catch_clause.data.(ast.Pair)
		if cp.first != nil {
			declaration := cp.first
			check_variable_like_declaration(c, declaration)
			type_node := ast.get_effective_type_annotation_node(declaration)
			dv := declaration.data.(ast.Variable_Like)
			if type_node != nil {
				type := get_type_from_type_node(c, type_node)
				if type != nil && type.flags & TF_Any_Or_Unknown == 0 {
					grammar_error_on_first_token(c, type_node, diag.Catch_clause_variable_type_annotation_must_be_any_or_unknown_if_specified)
				}
			} else if dv.initializer != nil {
				grammar_error_on_first_token(c, dv.initializer, diag.Catch_clause_variable_cannot_have_an_initializer)
			} else {
				block_locals := cp.second.locals
				if block_locals != nil && catch_clause.locals != nil {
					for caught_name in catch_clause.locals.names {
						block_local := ast.symbol_table_get(block_locals, caught_name)
						if block_local != nil && block_local.value_declaration != nil && .Block_Scoped_Variable in block_local.flags {
							grammar_error_on_node(c, block_local.value_declaration, diag.Cannot_redeclare_identifier_0_in_catch_clause, ast.unescape_leading_underscores(caught_name))
						}
					}
				}
			}
		}
		check_block(c, cp.second)
	}
	if t.third != nil { check_block(c, t.third) }
}
