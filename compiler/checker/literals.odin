package checker

import "../ast"
import diag "../diagnostics"
import "../scanner"
import "core:strings"

// Array/object literal checking (TS checker.ts checkRegularExpressionLiteral ..
// isValidSpreadType) and const contexts.

check_regular_expression_literal :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.flags & NCF_Type_Checked == 0 {
		links.flags |= NCF_Type_Checked
		add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) { check_grammar_regular_expression_literal(c, (^Node)(data)) }, node)
	}
	return c.global_reg_exp_type
}

check_spread_expression :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	array_or_iterable_type := check_expression(c, ast.expression_of(node), check_mode)
	return check_iterated_type_or_element_type(c, IU_Spread, array_or_iterable_type, c.undefined_type, ast.expression_of(node))
}

has_default_value :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Binding_Element:
		return node.data.(ast.Variable_Like).initializer != nil
	case .Property_Assignment:
		return has_default_value(node.data.(ast.Variable_Like).initializer)
	case .Shorthand_Property_Assignment:
		return node.data.(ast.Variable_Like).initializer != nil
	case .Binary_Expression:
		return node.data.(ast.Binary).operator_token.kind == .Equals_Token
	}
	return false
}

is_spread_into_call_or_new :: proc(node: ^Node) -> bool {
	parent := walk_up_parenthesized_expressions(node.parent)
	return parent.kind == .Spread_Element && (parent.parent.kind == .Call_Expression || parent.parent.kind == .New_Expression)
}

is_valid_const_assertion_argument :: proc(c: ^Checker, node: ^Node) -> bool {
	#partial switch node.kind {
	case .String_Literal, .No_Substitution_Template_Literal, .Numeric_Literal, .Big_Int_Literal, .True_Keyword, .False_Keyword,
	     .Array_Literal_Expression, .Object_Literal_Expression, .Template_Expression:
		return true
	case .Parenthesized_Expression:
		return is_valid_const_assertion_argument(c, ast.expression_of(node))
	case .Prefix_Unary_Expression:
		s := node.data.(ast.Single)
		return s.op == .Minus_Token && (s.child.kind == .Numeric_Literal || s.child.kind == .Big_Int_Literal) || s.op == .Plus_Token && s.child.kind == .Numeric_Literal
	case .Property_Access_Expression, .Element_Access_Expression:
		expr := skip_parentheses(ast.expression_of(node))
		symbol := ast.is_entity_name_expression(expr) ? resolve_entity_name(c, expr, ast.SYMBOL_VALUE, true) : nil
		return symbol != nil && symbol.flags & ast.SYMBOL_ENUM != {}
	}
	return false
}

is_const_context :: proc(c: ^Checker, node: ^Node) -> bool {
	parent := node.parent
	if parent.kind == .As_Expression && is_const_type_reference(parent.data.(ast.Pair).second) { return true }
	if parent.kind == .Type_Assertion_Expression && is_const_type_reference(parent.data.(ast.Pair).first) { return true }
	if is_valid_const_assertion_argument(c, node) && is_const_type_variable(c, get_contextual_type(c, node, CTX_None)) { return true }
	#partial switch parent.kind {
	case .Parenthesized_Expression, .Array_Literal_Expression, .Spread_Element:
		return is_const_context(c, parent)
	case .Property_Assignment, .Shorthand_Property_Assignment, .Template_Span:
		return is_const_context(c, parent.parent)
	}
	return false
}

Tuple_Context_Pred :: proc(c: ^Checker, t: ^Type, _: rawptr) -> bool {
	if is_tuple_like_type(c, t) { return true }
	if is_generic_mapped_type(c, t) && mapped_data(t).name_type == nil {
		target := mapped_data(t).target
		return get_homomorphic_type_variable(c, target != nil ? target : t) != nil
	}
	return false
}

check_array_literal :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode, force_tuple: bool) -> ^Type {
	elements := ast.list_of(node).nodes
	element_types := make([dynamic]^Type, c.allocator)
	element_flags := make([dynamic]Element_Flags, c.allocator)
	push_cached_contextual_type(c, node)
	in_destructuring_pattern := ast.is_assignment_target(node)
	in_const_context := is_const_context(c, node)
	contextual_type := get_apparent_type_of_contextual_type(c, node, CTX_None)
	in_tuple_context := is_spread_into_call_or_new(node) || contextual_type != nil && some_type(c, contextual_type, Tuple_Context_Pred)
	has_omitted_expression := false
	exact_optional := c.options.exact_optional_property_types.? or_else false
	for e in elements {
		if e.kind == .Spread_Element {
			spread_type := check_expression(c, ast.expression_of(e), check_mode, force_tuple)
			if is_array_like_type(c, spread_type) {
				append(&element_types, spread_type)
				append(&element_flags, EF_Variadic)
			} else if in_destructuring_pattern {
				rest_element_type := get_index_type_of_type(c, spread_type, c.number_type)
				if rest_element_type == nil { rest_element_type = get_iterated_type_or_element_type(c, IU_Destructuring, spread_type, c.undefined_type, nil, false) }
				if rest_element_type == nil { rest_element_type = c.unknown_type }
				append(&element_types, rest_element_type)
				append(&element_flags, EF_Rest)
			} else {
				append(&element_types, check_iterated_type_or_element_type(c, IU_Spread, spread_type, c.undefined_type, ast.expression_of(e)))
				append(&element_flags, EF_Rest)
			}
		} else if exact_optional && e.kind == .Omitted_Expression {
			has_omitted_expression = true
			append(&element_types, c.undefined_or_missing_type)
			append(&element_flags, EF_Optional)
		} else {
			type := check_expression_for_mutable_location(c, e, check_mode, force_tuple)
			append(&element_types, add_optionality(c, type, true, has_omitted_expression))
			append(&element_flags, has_omitted_expression ? EF_Optional : EF_Required)
			if in_tuple_context && check_mode & CM_Inferential != 0 && check_mode & CM_Skip_Context_Sensitive == 0 && is_context_sensitive(c, e) {
				inference_context := get_inference_context(c, node)
				add_intra_expression_inference_site(inference_context, e, type)
			}
		}
	}
	pop_contextual_type(c)
	if in_destructuring_pattern {
		return create_tuple_type(c, element_types[:], element_flags[:])
	}
	if force_tuple || in_const_context || in_tuple_context {
		readonly := in_const_context && !(contextual_type != nil && some_type(c, contextual_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_mutable_array_like_type(c, t) }))
		return create_array_literal_type(c, create_tuple_type(c, element_types[:], element_flags[:], readonly))
	}
	element_type: ^Type
	if len(element_types) > 0 {
		mapped := make([]^Type, len(element_types), c.allocator)
		for t, i in element_types {
			if element_flags[i] & EF_Variadic != 0 {
				x := get_indexed_access_type_or_undefined(c, t, c.number_type)
				mapped[i] = x != nil ? x : c.any_type
			} else {
				mapped[i] = t
			}
		}
		element_type = get_union_type(c, mapped, .Subtype)
	} else {
		element_type = c.strict_null_checks ? c.implicit_never_type : c.undefined_widening_type
	}
	return create_array_literal_type(c, create_array_type(c, element_type, in_const_context))
}

create_array_literal_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if get_object_flags(type) & OF_Reference == 0 { return type }
	rd := type_ref(type)
	if rd.literal_type == nil {
		rd.literal_type = clone_type_reference(c, type)
		rd.literal_type.object_flags |= OF_Array_Literal | OF_Contains_Object_Or_Array_Literal
	}
	return rd.literal_type
}

is_numeric_name :: proc(c: ^Checker, name: ^Node) -> bool {
	#partial switch name.kind {
	case .Computed_Property_Name:
		return is_numeric_computed_name(c, name)
	case .Identifier:
		return is_numeric_literal_name(ast.identifier_text(name))
	case .Numeric_Literal, .String_Literal:
		return is_numeric_literal_name(ast.get_text_of_identifier_or_literal(name))
	}
	return false
}

is_numeric_computed_name :: proc(c: ^Checker, name: ^Node) -> bool {
	return is_type_assignable_to_kind(c, check_computed_property_name(c, name), TF_Number_Like)
}

check_computed_property_name :: proc(c: ^Checker, node: ^Node) -> ^Type {
	expression := ast.expression_of(node)
	links := get_node_links(c, expression)
	if links.resolved_type == nil {
		gp := node.parent.parent
		if (gp.kind == .Type_Literal || ast.is_class_like(gp) || gp.kind == .Interface_Declaration) &&
		   expression.kind == .Binary_Expression && expression.data.(ast.Binary).operator_token.kind == .In_Keyword &&
		   node.parent.kind != .Get_Accessor && node.parent.kind != .Set_Accessor {
			links.resolved_type = c.error_type
			return links.resolved_type
		}
		links.resolved_type = check_expression(c, expression)
		if node.parent.kind == .Property_Declaration && !has_static_modifier(node.parent) && gp.kind == .Class_Expression {
			container := get_enclosing_block_scope_container(gp)
			enclosing_iteration_statement := get_enclosing_iteration_statement(container)
			if enclosing_iteration_statement != nil {
				get_node_links(c, enclosing_iteration_statement).flags |= NCF_Loop_With_Captured_Block_Scoped_Binding
				get_node_links(c, node).flags |= NCF_Block_Scoped_Binding_In_Loop
				get_node_links(c, gp).flags |= NCF_Block_Scoped_Binding_In_Loop
			}
		}
		if links.resolved_type.flags & TF_Nullable != 0 ||
		   !is_type_assignable_to_kind(c, links.resolved_type, TF_String_Like | TF_Number_Like | TF_ES_Symbol_Like) && !is_type_assignable_to(c, links.resolved_type, c.string_number_symbol_type) {
			error(c, node, diag.A_computed_property_name_must_be_of_type_string_number_symbol_or_any)
		}
	}
	return links.resolved_type
}

first_named_declaration_name :: proc(symbol: ^Symbol) -> ^Node {
	if len(symbol.declarations) == 0 { return nil }
	return ast.node_name(symbol.declarations[0])
}

is_symbol_with_numeric_name :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	if is_numeric_literal_name(symbol.escaped_name) { return true }
	name := first_named_declaration_name(symbol)
	return name != nil && is_numeric_name(c, name)
}

is_symbol_with_symbol_name :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	if is_known_symbol(symbol) { return true }
	name := first_named_declaration_name(symbol)
	return name != nil && name.kind == .Computed_Property_Name && is_type_assignable_to_kind(c, check_computed_property_name(c, name), TF_ES_Symbol)
}

is_symbol_with_computed_name :: proc(symbol: ^Symbol) -> bool {
	name := first_named_declaration_name(symbol)
	return name != nil && name.kind == .Computed_Property_Name
}

get_object_literal_index_info :: proc(c: ^Checker, is_readonly: bool, offset: int, properties: []^Symbol, key_type: ^Type) -> ^Index_Info {
	prop_types := make([dynamic]^Type, c.allocator)
	components: [dynamic]^Node
	for i in offset ..< len(properties) {
		prop := properties[i]
		if key_type == c.string_type && !is_symbol_with_symbol_name(c, prop) ||
		   key_type == c.number_type && is_symbol_with_numeric_name(c, prop) ||
		   key_type == c.es_symbol_type && is_symbol_with_symbol_name(c, prop) {
			append(&prop_types, get_type_of_symbol(c, prop))
			if is_symbol_with_computed_name(prop) { append(&components, prop.declarations[0]) }
		}
	}
	union_type := len(prop_types) > 0 ? get_union_type(c, prop_types[:], .Subtype) : c.undefined_type
	return create_index_info(c, key_type, union_type, is_readonly, nil, components[:])
}

check_spread_prop_overrides :: proc(c: ^Checker, type: ^Type, props: ^Symbol_Table, spread: ^Node) {
	for right in get_properties_of_type(c, type) {
		if .Optional in right.flags { continue }
		left := ast.symbol_table_get(props, right.escaped_name)
		if left != nil {
			d := error(c, left.value_declaration, diag._0_is_specified_more_than_once_so_this_usage_will_be_overwritten, ast.unescape_leading_underscores(left.escaped_name))
			add_related_info(d, create_diagnostic_for_node(c, spread, diag.This_spread_always_overwrites_this_property))
		}
	}
}

Object_Literal_State :: struct {
	node: ^Node,
	properties_table: ^Symbol_Table,
	properties_array: [dynamic]^Symbol,
	object_flags: Object_Flags,
	offset: int,
	has_computed_string_property, has_computed_number_property, has_computed_symbol_property: bool,
	pattern_with_computed_properties, in_destructuring_pattern, is_js_object_literal: bool,
}

create_object_literal_type :: proc(c: ^Checker, st: ^Object_Literal_State) -> ^Type {
	index_infos := make([dynamic]^Index_Info, c.allocator)
	is_readonly := is_const_context(c, st.node)
	if st.has_computed_string_property { append(&index_infos, get_object_literal_index_info(c, is_readonly, st.offset, st.properties_array[:], c.string_type)) }
	if st.has_computed_number_property { append(&index_infos, get_object_literal_index_info(c, is_readonly, st.offset, st.properties_array[:], c.number_type)) }
	if st.has_computed_symbol_property { append(&index_infos, get_object_literal_index_info(c, is_readonly, st.offset, st.properties_array[:], c.es_symbol_type)) }
	result := create_anonymous_type(c, st.node.symbol, st.properties_table, nil, nil, index_infos[:])
	result.object_flags |= st.object_flags | OF_Object_Literal | OF_Contains_Object_Or_Array_Literal
	if st.is_js_object_literal { result.object_flags |= OF_JS_Literal }
	if st.pattern_with_computed_properties { result.object_flags |= OF_Object_Literal_Pattern_With_Computed_Properties }
	if st.in_destructuring_pattern { result.pattern = st.node }
	return result
}

reset_object_literal_state :: proc(c: ^Checker, st: ^Object_Literal_State) {
	st.properties_array = make([dynamic]^Symbol, c.allocator)
	st.properties_table = ast.symbol_table_make(c.allocator)
	st.has_computed_string_property = false
	st.has_computed_number_property = false
	st.has_computed_symbol_property = false
}

check_object_literal :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	st: Object_Literal_State
	st.node = node
	st.in_destructuring_pattern = ast.is_assignment_target(node)
	check_grammar_object_literal_expression(c, node, st.in_destructuring_pattern)
	all_properties_table: ^Symbol_Table
	if c.strict_null_checks { all_properties_table = ast.symbol_table_make(c.allocator) }
	reset_object_literal_state(c, &st)
	spread := c.empty_object_type
	push_cached_contextual_type(c, node)
	contextual_type := get_apparent_type_of_contextual_type(c, node, CTX_None)
	contextual_type_has_pattern := contextual_type != nil && contextual_type.pattern != nil &&
		(contextual_type.pattern.kind == .Object_Binding_Pattern || contextual_type.pattern.kind == .Object_Literal_Expression)
	in_const_context := is_const_context(c, node)
	check_flags := in_const_context ? CF_Readonly : 0
	is_in_javascript := ast.is_in_js_file(node) && !ast.get_source_file_of_node(node).is_json
	st.is_js_object_literal = contextual_type == nil && is_in_javascript
	st.object_flags = OF_Fresh_Literal
	properties := ast.list_of(node).nodes
	for elem in properties {
		name := ast.node_name(elem)
		if name != nil && name.kind == .Computed_Property_Name { check_computed_property_name(c, name) }
	}
	for member_decl in properties {
		member := get_symbol_of_declaration(c, member_decl)
		decl_name := ast.node_name(member_decl)
		computed_name_type: ^Type
		if decl_name != nil && decl_name.kind == .Computed_Property_Name { computed_name_type = check_computed_property_name(c, decl_name) }
		if member_decl.kind == .Property_Assignment || member_decl.kind == .Shorthand_Property_Assignment || ast.is_object_literal_method(member_decl) {
			type: ^Type
			if member_decl.kind == .Property_Assignment {
				type = check_property_assignment(c, member_decl, check_mode)
			} else if member_decl.kind == .Shorthand_Property_Assignment {
				vl := member_decl.data.(ast.Variable_Like)
				type = check_expression_for_mutable_location(c, !st.in_destructuring_pattern && vl.initializer != nil ? vl.initializer : vl.name, check_mode)
			} else {
				type = check_object_literal_method(c, member_decl, check_mode)
			}
			st.object_flags |= get_object_flags(type) & OF_Propagating_Flags
			name_type: ^Type
			if computed_name_type != nil && is_type_usable_as_property_name(computed_name_type) { name_type = computed_name_type }
			prop: ^Symbol
			if name_type != nil {
				prop = create_symbol(c, {.Property} + member.flags, get_property_name_from_type(name_type), check_flags | CF_Late)
				get_symbol_links(c, prop).name_type = name_type
			} else {
				prop = create_symbol(c, {.Property} + member.flags, member.escaped_name, check_flags)
			}
			if st.in_destructuring_pattern && has_default_value(member_decl) {
				prop.flags += {.Optional}
			} else if contextual_type_has_pattern && get_object_flags(contextual_type) & OF_Object_Literal_Pattern_With_Computed_Properties == 0 {
				implied_prop := get_property_of_type(c, contextual_type, member.escaped_name)
				if implied_prop != nil {
					if .Optional in implied_prop.flags { prop.flags += {.Optional} }
				} else if get_index_info_of_type(c, contextual_type, c.string_type) == nil {
					error(c, decl_name, diag.Object_literal_may_only_specify_known_properties_and_0_does_not_exist_in_type_1, symbol_to_string(c, member), type_to_string(c, contextual_type))
				}
			}
			prop.declarations = member.declarations
			prop.parent = member.parent
			if member.value_declaration != nil { prop.value_declaration = member.value_declaration }
			pl := get_symbol_links(c, prop)
			pl.type = type
			pl.target = member
			member = prop
			if all_properties_table != nil { ast.symbol_table_set(all_properties_table, prop.escaped_name, prop) }
			if contextual_type != nil && check_mode & CM_Inferential != 0 && check_mode & CM_Skip_Context_Sensitive == 0 &&
			   (member_decl.kind == .Property_Assignment || member_decl.kind == .Method_Declaration) && is_context_sensitive(c, member_decl) {
				inference_context := get_inference_context(c, node)
				inference_node := member_decl.kind == .Property_Assignment ? member_decl.data.(ast.Variable_Like).initializer : member_decl
				add_intra_expression_inference_site(inference_context, inference_node, type)
			}
		} else if member_decl.kind == .Spread_Assignment {
			if len(st.properties_array) > 0 {
				spread = get_spread_type(c, spread, create_object_literal_type(c, &st), node.symbol, st.object_flags, in_const_context)
				reset_object_literal_state(c, &st)
			}
			type := get_reduced_type(c, check_expression(c, ast.expression_of(member_decl), check_mode & CM_Inferential))
			if is_valid_spread_type(c, type) {
				merged_type := try_merge_union_of_object_type_and_empty_object(c, type, in_const_context)
				if all_properties_table != nil { check_spread_prop_overrides(c, merged_type, all_properties_table, member_decl) }
				st.offset = len(st.properties_array)
				if is_error_type(c, spread) { continue }
				spread = get_spread_type(c, spread, merged_type, node.symbol, st.object_flags, in_const_context)
			} else {
				error(c, member_decl, diag.Spread_types_may_only_be_created_from_object_types)
				spread = c.error_type
			}
			continue
		} else {
			check_node_deferred(c, member_decl)
		}
		if computed_name_type != nil && computed_name_type.flags & TF_String_Or_Number_Literal_Or_Unique == 0 {
			if is_type_assignable_to(c, computed_name_type, c.string_number_symbol_type) {
				if is_type_assignable_to(c, computed_name_type, c.number_type) {
					st.has_computed_number_property = true
				} else if is_type_assignable_to(c, computed_name_type, c.es_symbol_type) {
					st.has_computed_symbol_property = true
				} else {
					st.has_computed_string_property = true
				}
				if st.in_destructuring_pattern { st.pattern_with_computed_properties = true }
			}
		} else {
			ast.symbol_table_set(st.properties_table, member.escaped_name, member)
		}
		append(&st.properties_array, member)
	}
	pop_contextual_type(c)
	if is_error_type(c, spread) { return c.error_type }
	if spread != c.empty_object_type {
		if len(st.properties_array) > 0 {
			spread = get_spread_type(c, spread, create_object_literal_type(c, &st), node.symbol, st.object_flags, in_const_context)
			reset_object_literal_state(c, &st)
		}
		return map_type(c, spread, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
			return t == c.empty_object_type ? create_object_literal_type(c, cast(^Object_Literal_State)data) : t
		}, &st)
	}
	return create_object_literal_type(c, &st)
}

is_valid_spread_type :: proc(c: ^Checker, type: ^Type) -> bool {
	t := remove_definitely_falsy_types(c, map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_base_constraint_or_type(c, t) }))
	if t.flags & (TF_Any | TF_Non_Primitive | TF_Object | TF_Instantiable_Non_Primitive) != 0 { return true }
	if t.flags & TF_Union_Or_Intersection != 0 {
		for x in union_types(t) { if !is_valid_spread_type(c, x) { return false } }
		return true
	}
	return false
}

// ---------------------------------------------------------------------------
// JSX is not supported yet: these keep the checker total.

check_jsx_unsupported :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.flags & NCF_Type_Checked == 0 {
		links.flags |= NCF_Type_Checked
		error(c, node, diag.Jsx_Not_Supported)
		walk_jsx_for_references(c, node)
	}
	return c.any_type
}

// walk_jsx_for_references checks the expressions embedded in JSX and marks
// the factory / tag aliases referenced, so that import elision keeps them.
walk_jsx_for_references :: proc(c: ^Checker, node: ^Node) {
	if node == nil { return }
	#partial switch node.kind {
	case .Jsx_Element:
		d := node.data.(ast.Jsx_Element)
		walk_jsx_for_references(c, d.opening)
		for child in ast.nodes(d.children) { walk_jsx_for_references(c, child) }
	case .Jsx_Fragment:
		d := node.data.(ast.Jsx_Element)
		mark_jsx_alias_referenced(c, d.opening)
		for child in ast.nodes(d.children) { walk_jsx_for_references(c, child) }
	case .Jsx_Opening_Element, .Jsx_Self_Closing_Element:
		mark_jsx_alias_referenced(c, node)
		d := node.data.(ast.Jsx_Opening)
		tag := d.tag_name
		if !(tag.kind == .Identifier && is_intrinsic_jsx_name(ast.identifier_text(tag))) && tag.kind != .Jsx_Namespaced_Name {
			check_expression(c, tag)
		}
		if d.attributes != nil {
			for attr in ast.nodes(d.attributes.data.(ast.List_Node).list) {
				if attr.kind == .Jsx_Spread_Attribute {
					check_expression(c, attr.data.(ast.Single).child)
				} else if attr.kind == .Jsx_Attribute {
					walk_jsx_for_references(c, attr.data.(ast.Pair).second)
				}
			}
		}
	case .Jsx_Expression:
		if e := node.data.(ast.Pair).second; e != nil { check_expression(c, e) }
	}
}

is_intrinsic_jsx_name :: proc(name: string) -> bool {
	if len(name) == 0 { return false }
	ch := name[0]
	return ch >= 'a' && ch <= 'z' || strings.contains(name, "-")
}

discriminate_contextual_type_by_jsx_attributes :: proc(c: ^Checker, node: ^Node, contextual_type: ^Type) -> ^Type { return contextual_type }
get_contextual_type_for_jsx_expression :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type { return nil }
get_contextual_type_for_jsx_attribute :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type { return nil }
get_contextual_jsx_element_attributes_type :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type { return nil }
get_effective_first_argument_for_jsx_signature :: proc(c: ^Checker, signature: ^Signature, node: ^Node) -> ^Type { return c.any_type }

@(private = "file")
Regex_Error_Ctx :: struct {
	c:          ^Checker,
	sf:         ^ast.Source_File,
	last_error: ^Diagnostic,
}

// check_grammar_regular_expression_literal: TS checkGrammarRegularExpressionLiteral.
check_grammar_regular_expression_literal :: proc(c: ^Checker, node: ^Node) -> bool {
	sf := ast.get_source_file_of_node(node)
	lit := node.data.(ast.Literal)
	unterminated := transmute(scanner.Token_Flags)lit.token_flags
	if has_parse_diagnostics(sf) || .Unterminated in unterminated { return false }
	ctx := Regex_Error_Ctx{c = c, sf = sf}
	s: scanner.Scanner
	scanner.init(&s, sf.text, true, .Standard, context.temp_allocator)
	s.language_version = int(c.language_version)
	s.on_error_user = &ctx
	s.on_error = proc(user: rawptr, message: diag.Message, start, length: int, arg: string) {
		ctx := (^Regex_Error_Ctx)(user)
		if message.category == .Message && ctx.last_error != nil && start == ctx.last_error.start && length == ctx.last_error.length {
			d := create_file_diagnostic(ctx.c, ctx.sf, start, length, message, arg)
			add_related_info(ctx.last_error, d)
		} else if ctx.last_error == nil || start != ctx.last_error.start {
			ctx.last_error = create_file_diagnostic(ctx.c, ctx.sf, start, length, message, arg)
			diagnostic_collection_add(&ctx.c.diagnostics, ctx.last_error)
		}
	}
	scanner.set_text(&s, sf.text, node.pos, node.end - node.pos)
	scanner.scan(&s)
	scanner.re_scan_slash_token(&s, true)
	return ctx.last_error != nil
}
