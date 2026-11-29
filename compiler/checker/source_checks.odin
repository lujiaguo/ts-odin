package checker

import "../ast"
import diag "../diagnostics"

// check_source_element: TS checkSourceElement.
check_source_element :: proc(c: ^Checker, node: ^Node) {
	if node == nil { return }
	save_current_node := c.current_node
	c.current_node = node
	c.instantiation_count = 0
	check_source_element_worker(c, node)
	c.current_node = save_current_node
}

@(private="file")
is_statement_kind :: proc(k: ast.Kind) -> bool {
	return k >= .Block && k <= .Debugger_Statement
}

check_source_element_worker :: proc(c: ^Checker, node: ^Node) {
	if get_node_check_flags(c, node) & NCF_Partially_Type_Checked != 0 { return }
	check_jsdoc_tags_of_node(c, node)
	kind := node.kind
	if is_statement_kind(kind) && node.flow_node != nil && !is_reachable_flow_node(c, node.flow_node) {
		auc, has := c.options.allow_unreachable_code.?
		error_or_suggestion(c, has && !auc, node, diag.Unreachable_code_detected)
	}
	#partial switch kind {
	case .Type_Parameter: check_type_parameter(c, node)
	case .Parameter: check_parameter(c, node)
	case .Property_Declaration: check_property_declaration(c, node)
	case .Property_Signature: check_property_signature(c, node)
	case .Constructor_Type, .Function_Type, .Call_Signature, .Construct_Signature, .Index_Signature:
		check_signature_declaration(c, node)
	case .Method_Declaration, .Method_Signature: check_method_declaration(c, node)
	case .Class_Static_Block_Declaration: check_class_static_block_declaration(c, node)
	case .Constructor: check_constructor_declaration(c, node)
	case .Get_Accessor, .Set_Accessor: check_accessor_declaration(c, node)
	case .Type_Reference: check_type_reference_node(c, node)
	case .Type_Predicate: check_type_predicate(c, node)
	case .Type_Query: check_type_query(c, node)
	case .Type_Literal: check_type_literal(c, node)
	case .Array_Type: check_array_type(c, node)
	case .Tuple_Type: check_tuple_type(c, node)
	case .Union_Type, .Intersection_Type: check_union_or_intersection_type(c, node)
	case .Parenthesized_Type, .Optional_Type, .Rest_Type: check_source_element(c, node.data.(ast.Single).child)
	case .This_Type: check_this_type(c, node)
	case .Type_Operator: check_type_operator(c, node)
	case .Conditional_Type: check_conditional_type(c, node)
	case .Infer_Type: check_infer_type(c, node)
	case .Template_Literal_Type: check_template_literal_type(c, node)
	case .Import_Type: check_import_type(c, node)
	case .Named_Tuple_Member: check_named_tuple_member(c, node)
	case .Indexed_Access_Type: check_indexed_access_type(c, node)
	case .Mapped_Type: check_mapped_type(c, node)
	case .Function_Declaration: check_function_declaration(c, node)
	case .Block, .Module_Block: check_block(c, node)
	case .Variable_Statement: check_variable_statement(c, node)
	case .Expression_Statement: check_expression_statement(c, node)
	case .If_Statement: check_if_statement(c, node)
	case .Do_Statement: check_do_statement(c, node)
	case .While_Statement: check_while_statement(c, node)
	case .For_Statement: check_for_statement(c, node)
	case .For_In_Statement: check_for_in_statement(c, node)
	case .For_Of_Statement: check_for_of_statement(c, node)
	case .Continue_Statement, .Break_Statement: check_break_or_continue_statement(c, node)
	case .Return_Statement: check_return_statement(c, node)
	case .With_Statement: check_with_statement(c, node)
	case .Switch_Statement: check_switch_statement(c, node)
	case .Labeled_Statement: check_labeled_statement(c, node)
	case .Throw_Statement: check_throw_statement(c, node)
	case .Try_Statement: check_try_statement(c, node)
	case .Variable_Declaration: check_variable_declaration(c, node)
	case .Binding_Element: check_binding_element(c, node)
	case .Class_Declaration: check_class_declaration(c, node)
	case .Interface_Declaration: check_interface_declaration(c, node)
	case .Type_Alias_Declaration: check_type_alias_declaration(c, node)
	case .Enum_Declaration: check_enum_declaration(c, node)
	case .Enum_Member: check_enum_member(c, node)
	case .Module_Declaration: check_module_declaration(c, node)
	case .Import_Declaration: check_import_declaration(c, node)
	case .Import_Equals_Declaration: check_import_equals_declaration(c, node)
	case .Export_Declaration: check_export_declaration(c, node)
	case .Export_Assignment: check_export_assignment(c, node)
	case .Empty_Statement, .Debugger_Statement: check_grammar_statement_in_ambient_context(c, node)
	case .Missing_Declaration: check_missing_declaration(c, node)
	case .JSDoc_Function_Type, .JSDoc_Non_Nullable_Type, .JSDoc_Nullable_Type, .JSDoc_All_Type, .JSDoc_Unknown_Type:
		if kind == .JSDoc_Function_Type { check_jsdoc_function_type(c, node) }
		check_jsdoc_type_is_in_js_file(c, node)
		ast.for_each_child(node, proc(n: ^Node, user: rawptr) -> bool {
			check_source_element(cast(^Checker)user, n)
			return false
		}, c)
	case .JSDoc_Variadic_Type:
		check_jsdoc_variadic_type(c, node)
	case:
		check_jsdoc_node(c, node)
	}
}

// check_jsdoc_type_is_in_js_file: TS checkJSDocTypeIsInJsFile.
check_jsdoc_type_is_in_js_file :: proc(c: ^Checker, node: ^Node) {
	if ast.is_in_js_file(node) { return }
	if node.kind == .JSDoc_Non_Nullable_Type || node.kind == .JSDoc_Nullable_Type {
		token := node.kind == .JSDoc_Non_Nullable_Type ? "!" : "?"
		child := node.data.(ast.Single).child
		postfix := child != nil && child.pos == node.pos
		message := postfix ? diag._0_at_the_end_of_a_type_is_not_valid_TypeScript_syntax_Did_you_mean_to_write_1 : diag._0_at_the_start_of_a_type_is_not_valid_TypeScript_syntax_Did_you_mean_to_write_1
		type := get_type_from_type_node(c, child)
		shown := type
		if node.kind == .JSDoc_Nullable_Type && !(type == c.never_type || type == c.void_type) {
			if postfix { shown = get_union_type(c, {type, c.undefined_type}) } else { shown = get_union_type(c, {type, c.undefined_type, c.null_type}) }
		}
		grammar_error_on_node(c, node, message, token, type_to_string(c, shown))
	} else {
		grammar_error_on_node(c, node, diag.JSDoc_types_can_only_be_used_inside_documentation_comments)
	}
}

// check_node_deferred: TS checkNodeDeferred.
check_node_deferred :: proc(c: ^Checker, node: ^Node) {
	enclosing := node
	for enclosing != nil && enclosing.kind != .Source_File { enclosing = enclosing.parent }
	if enclosing == nil { return }
	links := get_node_links(c, enclosing)
	if links.flags & NCF_Type_Checked != 0 { return }
	if links.deferred_nodes == nil {
		links.deferred_nodes = new([dynamic]^Node, c.allocator)
		links.deferred_nodes^ = make([dynamic]^Node, c.allocator)
	}
	for n in links.deferred_nodes^ { if n == node { return } }
	append(links.deferred_nodes, node)
}

check_deferred_nodes :: proc(c: ^Checker, ctx: ^Node) {
	links := get_node_links(c, ctx)
	if links.deferred_nodes != nil {
		// nodes may be added while iterating
		for i := 0; i < len(links.deferred_nodes^); i += 1 {
			check_deferred_node(c, links.deferred_nodes^[i])
		}
	}
	links.deferred_nodes = nil
}

is_instance_of_expression :: proc(node: ^Node) -> bool {
	if node.kind != .Binary_Expression { return false }
	return node.data.(ast.Binary).operator_token.kind == .Instance_Of_Keyword
}

check_deferred_node :: proc(c: ^Checker, node: ^Node) {
	save_current_node := c.current_node
	c.current_node = node
	c.instantiation_count = 0
	#partial switch node.kind {
	case .Call_Expression, .New_Expression, .Tagged_Template_Expression, .Decorator:
		resolve_untyped_call(c, node)
	case .Function_Expression, .Arrow_Function, .Method_Declaration, .Method_Signature:
		check_function_expression_or_object_literal_method_deferred(c, node)
	case .Get_Accessor, .Set_Accessor:
		check_accessor_declaration(c, node)
	case .Class_Expression:
		check_class_expression_deferred(c, node)
	case .Type_Parameter:
		check_type_parameter_deferred(c, node)
	case .Type_Assertion_Expression, .As_Expression, .Parenthesized_Expression:
		check_assertion_deferred(c, node)
	case .Void_Expression:
		check_expression(c, ast.expression_of(node))
	case .Binary_Expression:
		if is_instance_of_expression(node) { resolve_untyped_call(c, node) }
	case .Jsx_Self_Closing_Element:
		check_jsx_self_closing_element_deferred(c, node)
	case .Jsx_Element:
		check_jsx_element_deferred(c, node)
	}
	c.current_node = save_current_node
}

// skip_type_checking: TS skipTypeChecking / canIncludeBindAndCheckDiagnostics.
skip_type_checking :: proc(c: ^Checker, sf: ^ast.Source_File) -> bool {
	o := c.options
	if sf.is_json { return true }
	if v, ok := o.skip_lib_check.?; ok && v && sf.is_declaration_file { return true }
	if v, ok := o.skip_default_lib_check.?; ok && v && sf.has_no_default_lib { return true }
	if v, ok := o.no_check.?; ok && v { return true }
	if d, ok := sf.check_js_directive.?; ok && !d.enabled { return true }
	if sf.is_js && !sf.is_declaration_file {
		if d, ok := sf.check_js_directive.?; ok { return !d.enabled }
		v, has := o.check_js.?
		// plain JS (checkJs unset) is checked, with only plainJSErrors kept
		return has && !v
	}
	return false
}


// contains_parse_error: TS containsParseError (approximated by a walk for
// nodes the parser marked as erroneous).
contains_parse_error :: proc(node: ^Node) -> bool {
	if .This_Node_Has_Error in node.flags || .This_Node_Or_Any_Sub_Nodes_Has_Error in node.flags { return true }
	return ast.for_each_child(node, proc(n: ^Node, user: rawptr) -> bool {
		return contains_parse_error(n)
	}, nil)
}

@(private="file")
unused_is_error :: proc(c: ^Checker, kind: Unused_Kind, is_ambient: bool) -> bool {
	if is_ambient { return false }
	switch kind {
	case .Local:
		v, ok := c.options.no_unused_locals.?
		return ok && v
	case .Parameter:
		v, ok := c.options.no_unused_parameters.?
		return ok && v
	}
	return false
}

@(private="file")
source_file_unused_diagnostics :: proc(c: ^Checker, data: rawptr) {
	node := cast(^Node)data
	sf := node.data.(ast.Source_File_Data).file
	nul, _ := c.options.no_unused_locals.?
	nup, _ := c.options.no_unused_parameters.?
	if !sf.is_declaration_file && (nul || nup) {
		ids: []^Node
		if l, ok := c.all_potentially_unused_identifiers[rawptr(sf)]; ok { ids = l[:] }
		check_unused_identifiers(c, ids, proc(c: ^Checker, containing_node: ^Node, kind: Unused_Kind, d: ^Diagnostic) {
			if !contains_parse_error(containing_node) && unused_is_error(c, kind, .Ambient in containing_node.flags) {
				diagnostic_collection_add(&c.diagnostics, d)
			}
		})
	}
	if !sf.is_declaration_file {
		check_potential_unchecked_renamed_binding_elements_in_types(c)
	}
}

// check_source_file: TS checkSourceFile / checkSourceFileWorker.
check_source_file :: proc(c: ^Checker, sf: ^ast.Source_File) {
	node := sf.root
	links := get_node_links(c, node)
	if links.flags & NCF_Type_Checked != 0 { return }
	if skip_type_checking(c, sf) { return }
	check_grammar_source_file(c, node)
	clear(&c.potential_this_collisions)
	clear(&c.potential_new_target_collisions)
	clear(&c.potential_weak_map_set_collisions)
	clear(&c.potential_reflect_collisions)
	clear(&c.potential_unused_renamed_binding_elements_in_types)

	data := node.data.(ast.Source_File_Data)
	for s in ast.nodes(data.statements) { check_source_element(c, s) }
	check_source_element(c, data.end_of_file_token)
	check_deferred_nodes(c, node)

	is_module := ast.is_external_or_common_js_module(sf)
	if is_module { register_for_unused_identifiers_check(c, node) }
	add_lazy_diagnostic(c, source_file_unused_diagnostics, node)
	if is_module { check_external_module_exports(c, node) }

	if len(c.potential_this_collisions) > 0 {
		for n in c.potential_this_collisions { check_if_this_is_captured_in_enclosing_scope(c, n) }
		clear(&c.potential_this_collisions)
	}
	if len(c.potential_new_target_collisions) > 0 {
		for n in c.potential_new_target_collisions { check_if_new_target_is_captured_in_enclosing_scope(c, n) }
		clear(&c.potential_new_target_collisions)
	}
	if len(c.potential_weak_map_set_collisions) > 0 {
		for n in c.potential_weak_map_set_collisions { check_weak_map_set_collision(c, n) }
		clear(&c.potential_weak_map_set_collisions)
	}
	if len(c.potential_reflect_collisions) > 0 {
		for n in c.potential_reflect_collisions { check_reflect_collision(c, n) }
		clear(&c.potential_reflect_collisions)
	}
	links.flags |= NCF_Type_Checked
}

ensure_pending_diagnostic_work_complete :: proc(c: ^Checker) {
	// callbacks may enqueue more callbacks
	for len(c.deferred_diagnostics_callbacks) > 0 {
		cbs := c.deferred_diagnostics_callbacks
		c.deferred_diagnostics_callbacks = make([dynamic]Deferred_Callback, c.allocator)
		for cb in cbs { cb.run(c, cb.data) }
	}
}

check_source_file_with_eager_diagnostics :: proc(c: ^Checker, sf: ^ast.Source_File) {
	ensure_pending_diagnostic_work_complete(c)
	old := c.eager_lazy_diagnostics
	c.eager_lazy_diagnostics = true
	check_source_file(c, sf)
	c.eager_lazy_diagnostics = old
}

// get_diagnostics: TS getDiagnostics for one file: the file's semantic
// diagnostics, sorted and deduplicated, preceded by any global diagnostics
// that checking this file produced.
get_diagnostics :: proc(c: ^Checker, sf: ^ast.Source_File, allocator := context.allocator) -> [dynamic]^Diagnostic {
	ensure_pending_diagnostic_work_complete(c)
	prev_global := len(c.diagnostics.non_file)
	check_source_file_with_eager_diagnostics(c, sf)
	out := make([dynamic]^Diagnostic, allocator)
	if len(c.diagnostics.non_file) > prev_global {
		g := sort_and_deduplicate(c.diagnostics.non_file[prev_global:], allocator)
		append(&out, ..g[:])
	}
	if l, ok := c.diagnostics.file_diags[rawptr(sf)]; ok {
		f := sort_and_deduplicate(l[:], allocator)
		append(&out, ..f[:])
	}
	return out
}

get_global_diagnostics :: proc(c: ^Checker, allocator := context.allocator) -> [dynamic]^Diagnostic {
	ensure_pending_diagnostic_work_complete(c)
	return sort_and_deduplicate(c.diagnostics.non_file[:], allocator)
}

get_suggestion_diagnostics :: proc(c: ^Checker, sf: ^ast.Source_File, allocator := context.allocator) -> [dynamic]^Diagnostic {
	check_source_file_with_eager_diagnostics(c, sf)
	if l, ok := c.suggestion_diagnostics.file_diags[rawptr(sf)]; ok {
		return sort_and_deduplicate(l[:], allocator)
	}
	return make([dynamic]^Diagnostic, allocator)
}
