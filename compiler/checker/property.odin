package checker

import "core:fmt"
import "core:strings"

import "../ast"
import diag "../diagnostics"

// Property access checking (TS checker.ts isKnownProperty ..
// checkElementAccessExpression), plus spelling suggestions.

is_hyphenated_jsx_name :: proc(name: string) -> bool {
	return strings.contains(name, "-")
}

is_known_property :: proc(c: ^Checker, target_type: ^Type, name: string, is_comparing_jsx_attributes: bool) -> bool {
	if target_type.flags & TF_Object != 0 {
		if get_property_of_object_type(c, target_type, name) != nil ||
		   get_applicable_index_info_for_name(c, target_type, name) != nil ||
		   is_late_bound_name(name) && get_index_info_of_type(c, target_type, c.string_type) != nil ||
		   is_comparing_jsx_attributes && is_hyphenated_jsx_name(name) {
			return true
		}
	}
	if target_type.flags & TF_Substitution != 0 {
		return is_known_property(c, substitution_data(target_type).base_type, name, is_comparing_jsx_attributes)
	}
	if target_type.flags & TF_Union_Or_Intersection != 0 && is_excess_property_check_target(target_type) {
		for t in union_types(target_type) {
			if is_known_property(c, t, name, is_comparing_jsx_attributes) { return true }
		}
	}
	return false
}

is_excess_property_check_target :: proc(type: ^Type) -> bool {
	if type.flags & TF_Object != 0 && get_object_flags(type) & OF_Object_Literal_Pattern_With_Computed_Properties == 0 { return true }
	if type.flags & TF_Non_Primitive != 0 { return true }
	if type.flags & TF_Substitution != 0 { return is_excess_property_check_target(substitution_data(type).base_type) }
	if type.flags & TF_Union != 0 {
		for t in union_types(type) { if is_excess_property_check_target(t) { return true } }
		return false
	}
	if type.flags & TF_Intersection != 0 {
		for t in union_types(type) { if !is_excess_property_check_target(t) { return false } }
		return true
	}
	return false
}

is_prototype_property :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	if .Method in symbol.flags || get_check_flags(symbol) & CF_Synthetic_Method != 0 { return true }
	if symbol.value_declaration != nil && ast.is_in_js_file(symbol.value_declaration) {
		parent := symbol.value_declaration.parent
		return parent != nil && parent.kind == .Binary_Expression && ast.get_assignment_declaration_kind(parent) == .Prototype_Property
	}
	return false
}

check_property_accessibility :: proc(c: ^Checker, node: ^Node, is_super, writing: bool, type: ^Type, prop: ^Symbol, report_error := true) -> bool {
	error_node: ^Node
	if report_error {
		#partial switch node.kind {
		case .Qualified_Name: error_node = node.data.(ast.Pair).second
		case .Import_Type: error_node = node
		case .Binding_Element:
			vl := node.data.(ast.Variable_Like)
			error_node = vl.property_name != nil ? vl.property_name : vl.name
		case: error_node = ast.node_name(node)
		}
	}
	return check_property_accessibility_at_location(c, node, is_super, writing, type, prop, error_node)
}

is_class_instance_property :: proc(node: ^Node) -> bool {
	if ast.is_in_js_file(node) && (ast.is_access_expression(node) || node.kind == .Binary_Expression) {
		return (!ast.is_bindable_static_access_expression(node) || !ast.is_prototype_access(ast.expression_of(node))) && !ast.is_bindable_static_name_expression(node, true)
	}
	return node.parent != nil && ast.is_class_like(node.parent) && node.kind == .Property_Declaration && !ast.has_syntactic_modifier(node, .Accessor)
}

is_this_initialized_object_binding_expression :: proc(node: ^Node) -> bool {
	if node == nil || !(node.kind == .Shorthand_Property_Assignment || node.kind == .Property_Assignment) { return false }
	gp := node.parent.parent
	if gp == nil || gp.kind != .Binary_Expression { return false }
	b := gp.data.(ast.Binary)
	return b.operator_token.kind == .Equals_Token && b.right.kind == .This_Keyword
}

is_node_used_during_class_initialization :: proc(node: ^Node) -> bool {
	for n := node; n != nil; n = n.parent {
		if n.kind == .Constructor && ast.body_of(n) != nil || n.kind == .Property_Declaration { return true }
		if ast.is_class_like(n) || ast.is_function_like_declaration(n) { return false }
	}
	return false
}

is_node_within_class :: proc(node, class_declaration: ^Node) -> bool {
	for cls := ast.get_containing_class(node); cls != nil; cls = ast.get_containing_class(cls) {
		if cls == class_declaration { return true }
	}
	return false
}

check_property_accessibility_at_location :: proc(c: ^Checker, location: ^Node, is_super, writing: bool, containing_type_in: ^Type, prop: ^Symbol, error_node: ^Node = nil) -> bool {
	containing_type := containing_type_in
	flags := get_declaration_modifier_flags_from_symbol(c, prop, writing)
	if is_super {
		if c.language_version < .ES2015 && symbol_has_non_method_declaration(c, prop) {
			if error_node != nil { error(c, error_node, diag.Only_public_and_protected_methods_of_the_base_class_are_accessible_via_the_super_keyword) }
			return false
		}
		if .Abstract in flags {
			if error_node != nil { error(c, error_node, diag.Abstract_method_0_in_class_1_cannot_be_accessed_via_super_expression, symbol_to_string(c, prop), type_to_string(c, get_declaring_class(c, prop))) }
			return false
		}
		if .Static not_in flags {
			for d in prop.declarations {
				if is_class_instance_property(d) {
					if error_node != nil { error(c, error_node, diag.Class_field_0_defined_by_the_parent_class_is_not_accessible_in_the_child_class_via_super, symbol_to_string(c, prop)) }
					return false
				}
			}
		}
	}
	if .Abstract in flags && symbol_has_non_method_declaration(c, prop) &&
	   (is_this_property(location) || is_this_initialized_object_binding_expression(location) || location.parent.kind == .Object_Binding_Pattern && ast.is_this_initialized_declaration(location.parent.parent)) {
		declaring_class_declaration := get_class_like_declaration_of_symbol(get_parent_of_symbol(c, prop))
		if declaring_class_declaration != nil && is_node_used_during_class_initialization(location) {
			if error_node != nil {
				error(c, error_node, diag.Abstract_property_0_in_class_1_cannot_be_accessed_in_the_constructor, symbol_to_string(c, prop), ast.get_text_of_identifier_or_literal(ast.node_name(declaring_class_declaration)))
			}
			return false
		}
	}
	if flags & ast.MODIFIER_NON_PUBLIC_ACCESSIBILITY == {} { return true }
	if .Private in flags {
		declaring_class_declaration := get_class_like_declaration_of_symbol(get_parent_of_symbol(c, prop))
		if !is_node_within_class(location, declaring_class_declaration) {
			if error_node != nil { error(c, error_node, diag.Property_0_is_private_and_only_accessible_within_class_1, symbol_to_string(c, prop), type_to_string(c, get_declaring_class(c, prop))) }
			return false
		}
		return true
	}
	if is_super { return true }
	enclosing_class: ^Type
	for cls := ast.get_containing_class(location); cls != nil; cls = ast.get_containing_class(cls) {
		ec := get_declared_type_of_symbol(c, get_symbol_of_declaration(c, cls))
		if r := is_class_derived_from_declaring_classes(c, ec, prop, writing); r != nil { enclosing_class = r; break }
	}
	if enclosing_class == nil {
		enclosing_class = get_enclosing_class_from_this_parameter(c, location)
		if enclosing_class != nil { enclosing_class = is_class_derived_from_declaring_classes(c, enclosing_class, prop, writing) }
		if .Static in flags || enclosing_class == nil {
			if error_node != nil {
				dc := get_declaring_class(c, prop)
				error(c, error_node, diag.Property_0_is_protected_and_only_accessible_within_class_1_and_its_subclasses, symbol_to_string(c, prop), type_to_string(c, dc != nil ? dc : containing_type))
			}
			return false
		}
	}
	if .Static in flags { return true }
	if containing_type.flags & TF_Type_Parameter != 0 {
		containing_type = type_parameter_data(containing_type).is_this_type ? get_constraint_of_type_parameter(c, containing_type) : get_base_constraint_of_type(c, containing_type)
	}
	if containing_type == nil || !has_base_type(c, containing_type, enclosing_class) {
		if error_node != nil {
			error(c, error_node, diag.Property_0_is_protected_and_only_accessible_through_an_instance_of_class_1_This_is_an_instance_of_class_2, symbol_to_string(c, prop), type_to_string(c, enclosing_class), containing_type != nil ? type_to_string(c, containing_type) : "")
		}
		return false
	}
	return true
}

get_enclosing_class_from_this_parameter :: proc(c: ^Checker, node: ^Node) -> ^Type {
	this_parameter := get_this_parameter_from_node_context(node)
	this_type: ^Type
	if this_parameter != nil && this_parameter.data.(ast.Variable_Like).type != nil {
		this_type = get_type_from_type_node(c, this_parameter.data.(ast.Variable_Like).type)
	}
	if this_type != nil {
		if this_type.flags & TF_Type_Parameter != 0 { this_type = get_constraint_of_type_parameter(c, this_type) }
	} else {
		this_container := ast.get_this_container(node, false, false)
		if ast.is_function_like(this_container) { this_type = get_contextual_this_parameter_type(c, this_container) }
	}
	if this_type != nil && get_object_flags(this_type) & (OF_Class_Or_Interface | OF_Reference) != 0 {
		return get_target_type(this_type)
	}
	return nil
}

get_this_parameter_from_node_context :: proc(node: ^Node) -> ^Node {
	this_container := ast.get_this_container(node, false, false)
	return this_container != nil && ast.is_function_like(this_container) ? get_this_parameter(this_container) : nil
}

symbol_has_non_method_declaration :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	return for_each_property(c, symbol, proc(c: ^Checker, p: ^Symbol, _: rawptr) -> bool { return .Method not_in p.flags }, nil)
}

check_non_null_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	return check_non_null_type(c, check_expression(c, node), node)
}

report_object_possibly_null_or_undefined_error :: proc(c: ^Checker, node: ^Node, facts: Type_Facts) {
	node_text: string
	has_text := false
	if ast.is_entity_name_expression(node) {
		node_text = entity_name_to_string(node)
		has_text = true
	}
	if node.kind == .Null_Keyword {
		error(c, node, diag.The_value_0_cannot_be_used_here, "null")
		return
	}
	if has_text && len(node_text) < 100 {
		if node.kind == .Identifier && node_text == "undefined" {
			error(c, node, diag.The_value_0_cannot_be_used_here, "undefined")
			return
		}
		error(c, node, facts & TFA_Is_Undefined != 0 ? (facts & TFA_Is_Null != 0 ? diag._0_is_possibly_null_or_undefined : diag._0_is_possibly_undefined) : diag._0_is_possibly_null, node_text)
	} else {
		error(c, node, facts & TFA_Is_Undefined != 0 ? (facts & TFA_Is_Null != 0 ? diag.Object_is_possibly_null_or_undefined : diag.Object_is_possibly_undefined) : diag.Object_is_possibly_null)
	}
}

report_cannot_invoke_possibly_null_or_undefined_error :: proc(c: ^Checker, node: ^Node, facts: Type_Facts) {
	error(c, node, facts & TFA_Is_Undefined != 0 ? (facts & TFA_Is_Null != 0 ? diag.Cannot_invoke_an_object_which_is_possibly_null_or_undefined : diag.Cannot_invoke_an_object_which_is_possibly_undefined) : diag.Cannot_invoke_an_object_which_is_possibly_null)
}

Null_Reporter :: proc(c: ^Checker, node: ^Node, facts: Type_Facts)

check_non_null_type_with_reporter :: proc(c: ^Checker, type: ^Type, node: ^Node, report_error: Null_Reporter) -> ^Type {
	if c.strict_null_checks && type.flags & TF_Unknown != 0 {
		if ast.is_entity_name_expression(node) {
			node_text := entity_name_to_string(node)
			if len(node_text) < 100 {
				error(c, node, diag._0_is_of_type_unknown, node_text)
				return c.error_type
			}
		}
		error(c, node, diag.Object_is_of_type_unknown)
		return c.error_type
	}
	facts := get_type_facts(c, type, TFA_Is_Undefined_Or_Null)
	if facts & TFA_Is_Undefined_Or_Null != 0 {
		report_error(c, node, facts)
		t := get_non_nullable_type(c, type)
		return t.flags & (TF_Nullable | TF_Never) != 0 ? c.error_type : t
	}
	return type
}

check_non_null_type :: proc(c: ^Checker, type: ^Type, node: ^Node) -> ^Type {
	return check_non_null_type_with_reporter(c, type, node, report_object_possibly_null_or_undefined_error)
}

check_non_null_non_void_type :: proc(c: ^Checker, type: ^Type, node: ^Node) -> ^Type {
	non_null_type := check_non_null_type(c, type, node)
	if non_null_type.flags & TF_Void != 0 {
		if ast.is_entity_name_expression(node) {
			node_text := entity_name_to_string(node)
			if node.kind == .Identifier && node_text == "undefined" {
				error(c, node, diag.The_value_0_cannot_be_used_here, node_text)
				return non_null_type
			}
			if len(node_text) < 100 {
				error(c, node, diag._0_is_possibly_undefined, node_text)
				return non_null_type
			}
		}
		error(c, node, diag.Object_is_possibly_undefined)
	}
	return non_null_type
}

check_property_access_expression :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode, write_only := false) -> ^Type {
	if .Optional_Chain in node.flags { return check_property_access_chain(c, node, check_mode) }
	a := node.data.(ast.Access)
	return check_property_access_expression_or_qualified_name(c, node, a.expression, check_non_null_expression(c, a.expression), a.name, check_mode, write_only)
}

check_property_access_chain :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	a := node.data.(ast.Access)
	left_type := check_expression(c, a.expression)
	non_optional_type := get_optional_expression_type(c, left_type, a.expression)
	return propagate_optional_type_marker(c, check_property_access_expression_or_qualified_name(c, node, a.expression, check_non_null_type(c, non_optional_type, a.expression), a.name, check_mode), node, non_optional_type != left_type)
}

check_qualified_name :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	p := node.data.(ast.Pair)
	left_type: ^Type
	if ast.is_part_of_type_query(node) && ast.is_this_identifier(p.first) {
		left_type = check_non_null_type(c, check_this_expression(c, p.first), p.first)
	} else {
		left_type = check_non_null_expression(c, p.first)
	}
	return check_property_access_expression_or_qualified_name(c, node, p.first, left_type, p.second, check_mode)
}

is_method_access_for_call :: proc(node_in: ^Node) -> bool {
	node := node_in
	for node.parent.kind == .Parenthesized_Expression { node = node.parent }
	return (node.parent.kind == .Call_Expression || node.parent.kind == .New_Expression) && ast.expression_of(node.parent) == node
}

get_symbol_name_for_private_identifier :: proc(c: ^Checker, containing_class_symbol: ^Symbol, description: string) -> string {
	return fmt.aprintf("__#%d@%s", symbol_id(containing_class_symbol), description, allocator = c.allocator)
}

get_containing_class_excluding_class_decorators :: proc(node: ^Node) -> ^Node {
	decorator: ^Node
	for n := node; n != nil; n = n.parent {
		if ast.is_class_like(n) { break }
		if n.kind == .Decorator { decorator = n; break }
	}
	return decorator != nil && ast.is_class_like(decorator.parent) ? ast.get_containing_class(decorator.parent) : ast.get_containing_class(node)
}

lookup_symbol_for_private_identifier_declaration :: proc(c: ^Checker, prop_name: string, location: ^Node) -> ^Symbol {
	for containing_class := get_containing_class_excluding_class_decorators(location); containing_class != nil; containing_class = ast.get_containing_class(containing_class) {
		symbol := containing_class.symbol
		name := get_symbol_name_for_private_identifier(c, symbol, prop_name)
		prop: ^Symbol
		if symbol.members != nil { prop = ast.symbol_table_get(symbol.members, name) }
		if prop == nil && symbol.exports != nil { prop = ast.symbol_table_get(symbol.exports, name) }
		if prop != nil { return prop }
	}
	return nil
}

check_grammar_private_identifier_expression :: proc(c: ^Checker, priv_id: ^Node) -> bool {
	if ast.get_containing_class(priv_id) == nil {
		return grammar_error_on_node(c, priv_id, diag.Private_identifiers_are_not_allowed_outside_class_bodies)
	}
	if priv_id.parent.kind != .For_In_Statement {
		if !ast.is_expression_node(priv_id) {
			return grammar_error_on_node(c, priv_id, diag.Private_identifiers_are_only_allowed_in_class_bodies_and_may_only_be_used_as_part_of_a_class_member_declaration_property_access_or_on_the_left_hand_side_of_an_in_expression)
		}
		is_in_operation := priv_id.parent.kind == .Binary_Expression && priv_id.parent.data.(ast.Binary).operator_token.kind == .In_Keyword
		if get_symbol_for_private_identifier_expression(c, priv_id) == nil && !is_in_operation {
			return grammar_error_on_node(c, priv_id, diag.Cannot_find_name_0, ast.identifier_text(priv_id))
		}
	}
	return false
}

check_private_identifier_expression :: proc(c: ^Checker, priv_id: ^Node) -> ^Type {
	check_grammar_private_identifier_expression(c, priv_id)
	symbol := get_symbol_for_private_identifier_expression(c, priv_id)
	if symbol != nil { mark_property_as_referenced(c, symbol, nil, false) }
	return c.any_type
}

get_symbol_for_private_identifier_expression :: proc(c: ^Checker, priv_id: ^Node) -> ^Symbol {
	if !ast.is_expression_node(priv_id) { return nil }
	links := get_node_links(c, priv_id)
	if !links.resolved_symbol_set {
		links.resolved_symbol = lookup_symbol_for_private_identifier_declaration(c, ast.identifier_text(priv_id), priv_id)
		links.resolved_symbol_set = true
	}
	return links.resolved_symbol
}

get_private_identifier_property_of_type :: proc(c: ^Checker, left_type: ^Type, lexically_scoped_identifier: ^Symbol) -> ^Symbol {
	return get_property_of_type(c, left_type, lexically_scoped_identifier.escaped_name)
}

check_private_identifier_property_access :: proc(c: ^Checker, left_type: ^Type, right: ^Node, lexically_scoped_identifier: ^Symbol) -> bool {
	property_on_type: ^Symbol
	right_text := escaped_text_of(right)
	for symbol in get_properties_of_type(c, left_type) {
		decl := symbol.value_declaration
		if decl == nil { continue }
		name := ast.node_name(decl)
		if name != nil && name.kind == .Private_Identifier && ast.identifier_text(name) == right_text {
			property_on_type = symbol
			break
		}
	}
	diag_name := declaration_name_to_string(right)
	if property_on_type != nil {
		type_value_decl := property_on_type.value_declaration
		type_class := ast.get_containing_class(type_value_decl)
		if lexically_scoped_identifier != nil && lexically_scoped_identifier.value_declaration != nil {
			lexical_value_decl := lexically_scoped_identifier.value_declaration
			lexical_class := ast.get_containing_class(lexical_value_decl)
			for n := lexical_class; n != nil; n = n.parent {
				if n == type_class {
					d := error(c, right, diag.The_property_0_cannot_be_accessed_on_type_1_within_this_class_because_it_is_shadowed_by_another_private_identifier_with_the_same_spelling, diag_name, type_to_string(c, left_type))
					add_related_info(d,
						create_diagnostic_for_node(c, lexical_value_decl, diag.The_shadowing_declaration_of_0_is_defined_here, diag_name),
						create_diagnostic_for_node(c, type_value_decl, diag.The_declaration_of_0_that_you_probably_intended_to_use_is_defined_here, diag_name))
					return true
				}
			}
		}
		class_name := ast.node_name(type_class)
		error(c, right, diag.Property_0_is_not_accessible_outside_class_1_because_it_has_a_private_identifier, diag_name, class_name != nil ? declaration_name_to_string(class_name) : "(anonymous)")
		return true
	}
	return false
}

is_this_property_access_in_constructor :: proc(c: ^Checker, node: ^Node, prop: ^Symbol) -> bool {
	return (is_constructor_declared_property(c, prop) || is_this_property(node) && is_auto_typed_property(c, prop)) &&
		ast.get_this_container(node, true, false) == get_declaring_constructor(c, prop)
}

is_const_enum_object_type :: proc(type: ^Type) -> bool {
	return get_object_flags(type) & OF_Anonymous != 0 && type.symbol != nil && .Const_Enum in type.symbol.flags
}

is_this_type_parameter :: proc(type: ^Type) -> bool {
	return type.flags & TF_Type_Parameter != 0 && type_parameter_data(type).is_this_type
}

is_delete_target :: proc(node: ^Node) -> bool {
	if !ast.is_access_expression(node) { return false }
	n := walk_up_parenthesized_expressions(node.parent)
	return n != nil && n.kind == .Delete_Expression
}

is_deprecated_declaration :: proc(c: ^Checker, declaration: ^Node) -> bool {
	return .Deprecated in get_combined_node_flags_cached(c, declaration)
}

check_property_access_expression_or_qualified_name :: proc(c: ^Checker, node, left: ^Node, left_type: ^Type, right: ^Node, check_mode: Check_Mode, write_only := false) -> ^Type {
	parent_symbol := get_node_links(c, left).resolved_symbol
	assignment_kind := ast.get_assignment_target_kind(node)
	apparent_type := get_apparent_type(c, assignment_kind != .None || is_method_access_for_call(node) ? get_widened_type(c, left_type) : left_type)
	is_any_like := is_type_any(apparent_type) || apparent_type == c.silent_never_type
	right_text := escaped_text_of(right)
	prop: ^Symbol
	if right.kind == .Private_Identifier {
		if c.language_version < .ESNext || !c.use_define_for_class_fields {
			if assignment_kind != .None { check_external_emit_helpers(c, node, EEH_Class_Private_Field_Set) }
			if assignment_kind != .Definite { check_external_emit_helpers(c, node, EEH_Class_Private_Field_Get) }
		}
		lexically_scoped_symbol := lookup_symbol_for_private_identifier_declaration(c, right_text, right)
		if assignment_kind != .None && lexically_scoped_symbol != nil && lexically_scoped_symbol.value_declaration != nil && lexically_scoped_symbol.value_declaration.kind == .Method_Declaration {
			grammar_error_on_node(c, right, diag.Cannot_assign_to_private_method_0_Private_methods_are_not_writable, right_text)
		}
		if is_any_like {
			if lexically_scoped_symbol != nil { return is_error_type(c, apparent_type) ? c.error_type : apparent_type }
			if get_containing_class_excluding_class_decorators(right) == nil {
				grammar_error_on_node(c, right, diag.Private_identifiers_are_not_allowed_outside_class_bodies)
				return c.any_type
			}
		}
		if lexically_scoped_symbol != nil { prop = get_private_identifier_property_of_type(c, left_type, lexically_scoped_symbol) }
		if prop == nil {
			if check_private_identifier_property_access(c, left_type, right, lexically_scoped_symbol) { return c.error_type }
			containing_class := get_containing_class_excluding_class_decorators(right)
			if containing_class != nil && is_plain_js_file(ast.get_source_file_of_node(containing_class), c.options.check_js) {
				grammar_error_on_node(c, right, diag.Private_field_0_must_be_declared_in_an_enclosing_class, right_text)
			}
		} else {
			is_setonly_accessor := .Set_Accessor in prop.flags && .Get_Accessor not_in prop.flags
			if is_setonly_accessor && assignment_kind != .Definite {
				error(c, node, diag.Private_accessor_was_defined_without_a_getter)
			}
		}
	} else {
		if is_any_like {
			if left.kind == .Identifier && parent_symbol != nil {
				mark_linked_references(c, node, .Property, nil, left_type)
			}
			return is_error_type(c, apparent_type) ? c.error_type : apparent_type
		}
		prop = get_property_of_type(c, apparent_type, right_text, is_const_enum_object_type(apparent_type), node.kind == .Qualified_Name)
	}
	mark_linked_references(c, node, .Property, prop, left_type)
	prop_type: ^Type
	if prop == nil {
		index_info: ^Index_Info
		if right.kind != .Private_Identifier && (assignment_kind == .None || !is_generic_object_type(c, left_type) || is_this_type_parameter(left_type)) {
			index_info = get_applicable_index_info_for_name(c, apparent_type, right_text)
		}
		if index_info == nil || index_info.type == nil {
			is_unchecked_js := is_unchecked_js_suggestion(c, node, left_type.symbol, true)
			if !is_unchecked_js && is_js_literal_type(c, left_type) { return c.any_type }
			if left_type.symbol == c.global_this_symbol {
				g := ast.symbol_table_get(c.global_this_symbol.exports, right_text)
				if g != nil && g.flags & ast.SYMBOL_BLOCK_SCOPED != {} {
					error(c, right, diag.Property_0_does_not_exist_on_type_1, ast.unescape_leading_underscores(right_text), type_to_string(c, left_type))
				} else if c.no_implicit_any {
					error(c, right, diag.Element_implicitly_has_an_any_type_because_type_0_has_no_index_signature, type_to_string(c, left_type))
				}
				return c.any_type
			}
			if right_text != "" && !check_and_report_error_for_extending_interface(c, node) {
				report_nonexistent_property(c, right, is_this_type_parameter(left_type) ? apparent_type : left_type, is_unchecked_js)
			}
			return c.error_type
		}
		if index_info.is_readonly && (ast.is_assignment_target(node) || is_delete_target(node)) {
			error(c, node, diag.Index_signature_in_type_0_only_permits_reading, type_to_string(c, apparent_type))
		}
		prop_type = index_info.type
		if (c.options.no_unchecked_indexed_access.? or_else false) && ast.get_assignment_target_kind(node) != .Definite {
			prop_type = get_union_type(c, {prop_type, c.missing_type})
		}
		if (c.options.no_property_access_from_index_signature.? or_else false) && node.kind == .Property_Access_Expression {
			error(c, right, diag.Property_0_comes_from_an_index_signature_so_it_must_be_accessed_with_0, ast.unescape_leading_underscores(right_text))
		}
		if index_info.declaration != nil && is_deprecated_declaration(c, index_info.declaration) {
			add_deprecated_suggestion(c, right, {index_info.declaration}, right_text)
		}
	} else {
		target_prop_symbol := resolve_alias_with_deprecation_check(c, prop, right)
		if is_deprecated_symbol(target_prop_symbol) && is_uncalled_function_reference(c, node, target_prop_symbol) && len(target_prop_symbol.declarations) > 0 {
			add_deprecated_suggestion(c, right, target_prop_symbol.declarations[:], right_text)
		}
		check_property_not_used_before_declaration(c, prop, node, right)
		mark_property_as_referenced(c, prop, node, is_self_type_access(c, left, parent_symbol))
		get_node_links(c, node).resolved_symbol = prop
		check_property_accessibility(c, node, left.kind == .Super_Keyword, is_write_access(node), apparent_type, prop)
		if is_assignment_to_readonly_entity(c, node, prop, assignment_kind) {
			error(c, right, diag.Cannot_assign_to_0_because_it_is_a_read_only_property, right_text)
			return c.error_type
		}
		if is_this_property_access_in_constructor(c, node, prop) {
			prop_type = c.auto_type
		} else if write_only || is_write_only_access(node) {
			prop_type = get_write_type_of_symbol(c, prop)
		} else {
			prop_type = get_type_of_symbol(c, prop)
		}
	}
	return get_flow_type_of_access_expression(c, node, prop, prop_type, right, check_mode)
}

is_unchecked_js_suggestion :: proc(c: ^Checker, node: ^Node, suggestion: ^Symbol, exclude_classes: bool) -> bool {
	if node == nil { return false }
	file := ast.get_source_file_of_node(node)
	if file == nil { return false }
	_, check_js_set := c.options.check_js.?
	if !check_js_set && file.check_js_directive == nil && file.is_js {
		declaration_file: ^ast.Source_File
		if suggestion != nil && len(suggestion.declarations) > 0 { declaration_file = ast.get_source_file_of_node(suggestion.declarations[0]) }
		vd := suggestion != nil ? suggestion.value_declaration : nil
		suggestion_has_no_extends_or_decorators := vd == nil || !ast.is_class_like(vd) || vd.data.(ast.Class_Like).heritage_clauses != nil || class_or_constructor_parameter_is_decorated(false, vd)
		return !(file != declaration_file && declaration_file != nil && is_global_source_file(declaration_file.root)) &&
			!(exclude_classes && suggestion != nil && .Class in suggestion.flags && suggestion_has_no_extends_or_decorators) &&
			!(exclude_classes && node.kind == .Property_Access_Expression && ast.expression_of(node).kind == .This_Keyword && suggestion_has_no_extends_or_decorators)
	}
	return false
}

is_duplicated_common_js_export :: proc(declarations: []^Node) -> bool {
	if len(declarations) <= 1 { return false }
	for d in declarations {
		if !(ast.is_in_js_file(d) && ast.is_access_expression(d) && (ast.is_exports_identifier(ast.expression_of(d)) || ast.is_module_exports_access_expression(ast.expression_of(d)))) { return false }
	}
	return true
}

is_property_without_initializer :: proc(node: ^Node) -> bool {
	if node.kind != .Property_Declaration { return false }
	vl := node.data.(ast.Variable_Like)
	return !ast.has_syntactic_modifier(node, .Abstract) && vl.exclamation_token == nil && vl.initializer == nil
}

get_flow_type_of_access_expression :: proc(c: ^Checker, node: ^Node, prop: ^Symbol, prop_type_in: ^Type, error_node: ^Node, check_mode: Check_Mode) -> ^Type {
	prop_type := prop_type_in
	assignment_kind := ast.get_assignment_target_kind(node)
	if assignment_kind == .Definite {
		return remove_missing_type(c, prop_type, prop != nil && .Optional in prop.flags)
	}
	if prop != nil && prop.flags & (ast.SYMBOL_VARIABLE | {.Property} | ast.SYMBOL_ACCESSOR) == {} &&
	   !(.Method in prop.flags && prop_type.flags & TF_Union != 0) && !is_duplicated_common_js_export(prop.declarations[:]) {
		return prop_type
	}
	if prop_type == c.auto_type { return get_flow_type_of_property(c, node, prop) }
	prop_type = get_narrowable_type_for_reference(c, prop_type, node, check_mode)
	assume_uninitialized := false
	if c.strict_null_checks && c.strict_property_initialization && ast.is_access_expression(node) && ast.expression_of(node).kind == .This_Keyword {
		declaration := prop != nil ? prop.value_declaration : nil
		if declaration != nil && is_property_without_initializer(declaration) && !ast.is_static(declaration) {
			flow_container := get_control_flow_container(node)
			if flow_container.kind == .Constructor && flow_container.parent == declaration.parent && .Ambient not_in declaration.flags {
				assume_uninitialized = true
			}
		}
	} else if c.strict_null_checks && prop != nil && prop.value_declaration != nil && prop.value_declaration.kind == .Property_Access_Expression &&
	          ast.get_assignment_declaration_property_access_kind(prop.value_declaration) != .None &&
	          get_control_flow_container(node) == get_control_flow_container(prop.value_declaration) {
		assume_uninitialized = true
	}
	flow_type := get_flow_type_of_reference(c, node, prop_type, assume_uninitialized ? get_optional_type(c, prop_type) : prop_type)
	if assume_uninitialized && !contains_undefined_type(prop_type) && contains_undefined_type(flow_type) {
		error(c, error_node, diag.Property_0_is_used_before_being_assigned, symbol_to_string(c, prop))
		return prop_type
	}
	return assignment_kind != .None ? get_base_type_of_literal_type(c, flow_type) : flow_type
}

check_property_not_used_before_declaration :: proc(c: ^Checker, prop: ^Symbol, node, right: ^Node) {
	value_declaration := prop.value_declaration
	if value_declaration == nil || ast.get_source_file_of_node(node).is_declaration_file { return }
	d: ^Diagnostic
	declaration_name := ast.identifier_text(right)
	if is_in_property_initializer_or_class_static_block(node) && !is_optional_property_declaration(value_declaration) &&
	   !(ast.is_access_expression(node) && ast.is_access_expression(ast.expression_of(node))) &&
	   !is_block_scoped_name_declared_before_use(c, value_declaration, right) &&
	   !(value_declaration.kind == .Method_Declaration && .Static in get_combined_modifier_flags_cached(c, value_declaration)) &&
	   (c.use_define_for_class_fields || !is_property_declared_in_ancestor_class(c, prop)) {
		d = error(c, right, diag.Property_0_is_used_before_its_initialization, declaration_name)
	} else if value_declaration.kind == .Class_Declaration && node.parent.kind != .Type_Reference && .Ambient not_in value_declaration.flags &&
	          !is_block_scoped_name_declared_before_use(c, value_declaration, right) {
		d = error(c, right, diag.Class_0_used_before_its_declaration, declaration_name)
	}
	if d != nil {
		add_related_info(d, create_diagnostic_for_node(c, value_declaration, diag._0_is_declared_here, declaration_name))
	}
}

is_property_declared_in_ancestor_class :: proc(c: ^Checker, prop: ^Symbol) -> bool {
	if .Class not_in prop.parent.flags { return false }
	class_type := get_type_of_symbol(c, prop.parent)
	for {
		class_type = class_type.symbol != nil ? get_super_class(c, class_type) : nil
		if class_type == nil { return false }
		super_property := get_property_of_type(c, class_type, prop.escaped_name)
		if super_property != nil && super_property.value_declaration != nil { return true }
	}
}

get_super_class :: proc(c: ^Checker, class_type: ^Type) -> ^Type {
	x := get_base_types(c, class_type)
	if len(x) == 0 { return nil }
	return get_intersection_type(c, x)
}

report_nonexistent_property :: proc(c: ^Checker, prop_node: ^Node, containing_type: ^Type, is_unchecked_js: bool) {
	links := get_node_links(c, prop_node)
	if links.non_existent_prop_check_cache == nil {
		links.non_existent_prop_check_cache = new(map[string]struct{}, c.allocator)
		links.non_existent_prop_check_cache^ = make(map[string]struct{}, c.allocator)
	}
	key := fmt.aprintf("%d|%v", containing_type.id, is_unchecked_js, allocator = c.allocator)
	if key in links.non_existent_prop_check_cache^ { return }
	links.non_existent_prop_check_cache^[key] = {}
	prop_text := escaped_text_of(prop_node)
	error_info: ^Message_Chain
	related_info: ^Diagnostic
	if prop_node.kind != .Private_Identifier && containing_type.flags & TF_Union != 0 && containing_type.flags & TF_Primitive == 0 {
		for subtype in union_types(containing_type) {
			if get_property_of_type(c, subtype, prop_text) == nil && get_applicable_index_info_for_name(c, subtype, prop_text) == nil {
				error_info = chain_diagnostic_messages(c, error_info, diag.Property_0_does_not_exist_on_type_1, declaration_name_to_string(prop_node), type_to_string(c, subtype))
				break
			}
		}
	}
	if type_has_static_property(c, prop_text, containing_type) {
		prop_name := declaration_name_to_string(prop_node)
		type_name := type_to_string(c, containing_type)
		error_info = chain_diagnostic_messages(c, error_info, diag.Property_0_does_not_exist_on_type_1_Did_you_mean_to_access_the_static_member_2_instead, prop_name, type_name, concat(type_name, ".", prop_name))
	} else {
		promised_type := get_promised_type_of_promise(c, containing_type)
		if promised_type != nil && get_property_of_type(c, promised_type, prop_text) != nil {
			error_info = chain_diagnostic_messages(c, error_info, diag.Property_0_does_not_exist_on_type_1, declaration_name_to_string(prop_node), type_to_string(c, containing_type))
			related_info = create_diagnostic_for_node(c, prop_node, diag.Did_you_forget_to_use_await)
		} else {
			missing_property := declaration_name_to_string(prop_node)
			container := type_to_string(c, containing_type)
			lib_suggestion, has_lib := get_suggested_lib_for_non_existent_property(c, missing_property, containing_type)
			if has_lib {
				error_info = chain_diagnostic_messages(c, error_info, diag.Property_0_does_not_exist_on_type_1_Do_you_need_to_change_your_target_library_Try_changing_the_lib_compiler_option_to_2_or_later, missing_property, container, lib_suggestion)
			} else {
				suggestion := get_suggested_symbol_for_nonexistent_property(c, prop_node, prop_text, containing_type)
				if suggestion != nil {
					suggested_name := ast.symbol_name(suggestion)
					message := is_unchecked_js ? diag.Property_0_may_not_exist_on_type_1_Did_you_mean_2 : diag.Property_0_does_not_exist_on_type_1_Did_you_mean_2
					error_info = chain_diagnostic_messages(c, error_info, message, missing_property, container, suggested_name)
					if suggestion.value_declaration != nil {
						related_info = create_diagnostic_for_node(c, suggestion.value_declaration, diag._0_is_declared_here, suggested_name)
					}
				} else {
					message := container_seems_to_be_empty_dom_element(c, containing_type) ? diag.Property_0_does_not_exist_on_type_1_Try_changing_the_lib_compiler_option_to_include_dom : diag.Property_0_does_not_exist_on_type_1
					error_info = chain_diagnostic_messages(c, elaborate_never_intersection(c, error_info, containing_type), message, missing_property, container)
				}
			}
		}
	}
	result_diagnostic := create_diagnostic_for_node_from_message_chain(c, ast.get_source_file_of_node(prop_node), prop_node, error_info)
	if related_info != nil { add_related_info(result_diagnostic, related_info) }
	add_error_or_suggestion(c, !is_unchecked_js || error_info.code != diag.Property_0_may_not_exist_on_type_1_Did_you_mean_2.code, result_diagnostic)
}

container_seems_to_be_empty_dom_element :: proc(c: ^Checker, containing_type: ^Type) -> bool {
	if len(c.options.lib) == 0 { return false }
	for l in c.options.lib { if l == "dom" || l == "lib.dom.d.ts" { return false } }
	if !every_contained_type_simple(containing_type, proc(t: ^Type) -> bool {
		if t.symbol == nil { return false }
		n := t.symbol.escaped_name
		if n == "EventTarget" || n == "Node" || n == "Element" { return true }
		return strings.has_prefix(n, "HTML") && strings.has_suffix(n, "Element")
	}) { return false }
	return is_empty_object_type(c, containing_type)
}

every_contained_type_simple :: proc(type: ^Type, f: proc(t: ^Type) -> bool) -> bool {
	if type.flags & TF_Union_Or_Intersection != 0 {
		for t in union_types(type) { if !f(t) { return false } }
		return true
	}
	return f(type)
}

type_has_static_property :: proc(c: ^Checker, prop_name: string, containing_type: ^Type) -> bool {
	if containing_type.symbol == nil { return false }
	prop := get_property_of_type(c, get_type_of_symbol(c, containing_type.symbol), prop_name)
	return prop != nil && prop.value_declaration != nil && ast.is_static(prop.value_declaration)
}

// TODO: port the lib feature table (getScriptTargetFeatures) for lib suggestions.
get_suggested_lib_for_non_existent_name :: proc(c: ^Checker, name: string) -> (string, bool) {
	missing := ast.unescape_leading_underscores(name)
	for &f in TARGET_FEATURES {
		if f.type_name == missing { return f.lib, true }
	}
	return "", false
}

get_suggested_lib_for_non_existent_property :: proc(c: ^Checker, missing_property: string, containing_type: ^Type) -> (string, bool) {
	container := get_apparent_type(c, containing_type).symbol
	if container == nil { return "", false }
	name := ast.symbol_name(container)
	for &f in TARGET_FEATURES {
		if f.type_name != name { continue }
		for m in f.members {
			if m == missing_property { return f.lib, true }
		}
	}
	return "", false
}

get_suggested_symbol_for_nonexistent_class_member :: proc(c: ^Checker, name: string, base_type: ^Type) -> ^Symbol {
	return get_spelling_suggestion_for_name(c, name, get_properties_of_type(c, base_type), ast.SYMBOL_CLASS_MEMBER)
}

Completions_Filter_Ctx :: struct { parent: ^Node, containing_type: ^Type }

get_suggested_symbol_for_nonexistent_property :: proc(c: ^Checker, name_node: ^Node, name: string, containing_type: ^Type) -> ^Symbol {
	props := get_properties_of_type(c, containing_type)
	if name_node != nil {
		parent := name_node.parent
		if parent.kind == .Property_Access_Expression {
			filtered := make([dynamic]^Symbol, c.allocator)
			for prop in props {
				if is_valid_property_access_for_completions(c, parent, containing_type, prop) { append(&filtered, prop) }
			}
			props = filtered[:]
		}
	}
	return get_spelling_suggestion_for_name(c, name, props, ast.SYMBOL_VALUE)
}

get_suggested_symbol_for_nonexistent_jsx_attribute :: proc(c: ^Checker, name: string, containing_type: ^Type) -> ^Symbol {
	properties := get_properties_of_type(c, containing_type)
	want := name == "for" ? "htmlFor" : name == "class" ? "className" : ""
	if want != "" {
		for p in properties { if ast.symbol_name(p) == want { return p } }
	}
	return get_spelling_suggestion_for_name(c, name, properties, ast.SYMBOL_VALUE)
}

get_suggestion_for_nonexistent_property :: proc(c: ^Checker, name_node: ^Node, name: string, containing_type: ^Type) -> (string, bool) {
	suggestion := get_suggested_symbol_for_nonexistent_property(c, name_node, name, containing_type)
	if suggestion == nil { return "", false }
	return ast.symbol_name(suggestion), true
}

get_suggestion_for_symbol_name_lookup :: proc(c: ^Checker, symbols: ^Symbol_Table, name: string, meaning: Symbol_Flags) -> ^Symbol {
	symbol := get_symbol(c, symbols, name, meaning)
	if symbol != nil { return symbol }
	candidates := make([dynamic]^Symbol, c.allocator)
	if symbols == c.globals {
		for s in ([]string{"string", "number", "boolean", "object", "bigint", "symbol"}) {
			capitalized := concat(strings.to_upper(s[:1], c.allocator), s[1:])
			if ast.symbol_table_get(symbols, capitalized) != nil {
				append(&candidates, create_symbol(c, {.Type_Alias}, s))
			}
		}
	}
	for s in symbols.symbols { append(&candidates, s) }
	return get_spelling_suggestion_for_name(c, ast.unescape_leading_underscores(name), candidates[:], meaning)
}

get_suggested_symbol_for_nonexistent_symbol :: proc(c: ^Checker, location: ^Node, outer_name: string, meaning: Symbol_Flags) -> ^Symbol {
	return resolve_name_for_symbol_suggestion(c, location, outer_name, meaning)
}

get_suggested_symbol_for_nonexistent_module :: proc(c: ^Checker, name: ^Node, target_module: ^Symbol) -> ^Symbol {
	if target_module.exports == nil { return nil }
	return get_spelling_suggestion_for_name(c, ast.identifier_text(name), get_exports_of_module_as_array(c, target_module), ast.SYMBOL_MODULE_MEMBER)
}

Has_Prop_Ctx :: struct { object_type, keyed_type: ^Type }

get_suggestion_for_nonexistent_index_signature :: proc(c: ^Checker, object_type: ^Type, expr: ^Node, keyed_type: ^Type) -> (string, bool) {
	has_prop :: proc(c: ^Checker, object_type, keyed_type: ^Type, name: string) -> bool {
		prop := get_property_of_object_type(c, object_type, name)
		if prop != nil {
			s := get_single_call_signature(c, get_type_of_symbol(c, prop))
			return s != nil && get_min_argument_count(c, s) >= 1 && is_type_assignable_to(c, keyed_type, get_type_at_position(c, s, 0))
		}
		return false
	}
	suggested_method := ast.is_assignment_target(expr) ? "set" : "get"
	if !has_prop(c, object_type, keyed_type, suggested_method) { return "", false }
	suggestion, ok := try_get_property_access_or_identifier_to_string(c, ast.expression_of(expr))
	if !ok { return suggested_method, true }
	return concat(suggestion, ".", suggested_method), true
}

try_get_property_access_or_identifier_to_string :: proc(c: ^Checker, expr: ^Node) -> (string, bool) {
	#partial switch expr.kind {
	case .Identifier:
		return ast.identifier_text(expr), true
	case .Property_Access_Expression:
		base, ok := try_get_property_access_or_identifier_to_string(c, ast.expression_of(expr))
		if !ok { return "", false }
		return concat(base, ".", entity_name_to_string(expr.data.(ast.Access).name)), true
	case .Element_Access_Expression:
		base, ok := try_get_property_access_or_identifier_to_string(c, ast.expression_of(expr))
		arg := expr.data.(ast.Access).name
		if ok && ast.is_property_name_literal(arg) {
			return concat(base, ".", ast.get_text_of_identifier_or_literal(arg)), true
		}
		return "", false
	}
	return "", false
}

get_suggested_type_for_nonexistent_string_literal_type :: proc(c: ^Checker, source, target: ^Type) -> ^Type {
	best: ^Type
	name := literal_data(source).value.(string)
	max_length_difference := max(2, int(f64(len(name)) * 0.34))
	best_distance := f64(int(f64(len(name)) * 0.4) + 1)
	for t in union_types(target) {
		if t.flags & TF_String_Literal == 0 { continue }
		candidate_name := literal_data(t).value.(string)
		if abs(len(candidate_name) - len(name)) > max_length_difference || candidate_name == name { continue }
		if len(candidate_name) < 3 && strings.to_lower(candidate_name, context.temp_allocator) != strings.to_lower(name, context.temp_allocator) { continue }
		if distance, ok := levenshtein_with_max(name, candidate_name, best_distance - 0.1); ok {
			best_distance = distance
			best = t
		}
	}
	return best
}

levenshtein_with_max :: proc(s1, s2: string, max_d: f64) -> (f64, bool) {
	previous := make([]f64, len(s2) + 1, context.temp_allocator)
	current := make([]f64, len(s2) + 1, context.temp_allocator)
	big := max_d + 0.01
	for i in 0 ..= len(s2) { previous[i] = f64(i) }
	lower :: proc(b: u8) -> u8 { return b >= 'A' && b <= 'Z' ? b + 32 : b }
	for i in 1 ..= len(s1) {
		c1 := s1[i - 1]
		min_j := int(f64(i) > max_d ? f64(i) - max_d + 0.999999 : 1)
		if min_j < 1 { min_j = 1 }
		max_j := int(f64(len(s2)) > max_d + f64(i) ? max_d + f64(i) : f64(len(s2)))
		current[0] = f64(i)
		col_min := f64(i)
		for j in 1 ..< min_j { current[j] = big }
		for j := min_j; j <= max_j; j += 1 {
			substitution_distance := lower(s1[i - 1]) == lower(s2[j - 1]) ? previous[j - 1] + 0.1 : previous[j - 1] + 2
			dist := c1 == s2[j - 1] ? previous[j - 1] : min(previous[j] + 1, current[j - 1] + 1, substitution_distance)
			current[j] = dist
			col_min = min(col_min, dist)
		}
		for j := max_j + 1; j <= len(s2); j += 1 { current[j] = big }
		if col_min > max_d { return 0, false }
		previous, current = current, previous
	}
	res := previous[len(s2)]
	return res, res <= max_d
}

Spelling_Ctx :: struct { c: ^Checker, meaning: Symbol_Flags }

get_spelling_suggestion_for_name :: proc(c: ^Checker, name: string, symbols: []^Symbol, meaning: Symbol_Flags) -> ^Symbol {
	max_length_difference := max(2, int(f64(len(name)) * 0.34))
	best_distance := f64(int(f64(len(name)) * 0.4) + 1)
	best_candidate: ^Symbol
	for candidate in symbols {
		candidate_name := ast.symbol_name(candidate)
		if strings.has_prefix(candidate_name, "\"") { continue }
		ok := candidate.flags & meaning != {}
		if !ok && .Alias in candidate.flags {
			alias := try_resolve_alias(c, candidate)
			ok = alias != nil && alias.flags & meaning != {}
		}
		if !ok { continue }
		if abs(len(candidate_name) - len(name)) > max_length_difference || candidate_name == name { continue }
		if len(candidate_name) < 3 && strings.to_lower(candidate_name, context.temp_allocator) != strings.to_lower(name, context.temp_allocator) { continue }
		if distance, found := levenshtein_with_max(name, candidate_name, best_distance - 0.1); found {
			best_distance = distance
			best_candidate = candidate
		}
	}
	return best_candidate
}

mark_property_as_referenced :: proc(c: ^Checker, prop: ^Symbol, node_for_check_write_only: ^Node, is_self_type_access: bool) {
	if prop == nil || prop.flags & ast.SYMBOL_CLASS_MEMBER == {} { return }
	value_declaration := prop.value_declaration
	if value_declaration == nil { return }
	has_private_modifier := .Private in ast.get_effective_modifier_flags(value_declaration)
	name := ast.node_name(value_declaration)
	has_private_identifier := name != nil && name.kind == .Private_Identifier
	if !has_private_modifier && !has_private_identifier { return }
	if node_for_check_write_only != nil && is_write_only_access(node_for_check_write_only) && .Set_Accessor not_in prop.flags { return }
	if is_self_type_access {
		for n := node_for_check_write_only; n != nil; n = n.parent {
			if ast.is_function_like_declaration(n) {
				if n.symbol == prop { return }
				break
			}
		}
	}
	target := get_check_flags(prop) & CF_Instantiated != 0 ? get_symbol_links(c, prop).target : prop
	target.is_referenced = ast.SYMBOL_ALL
}

is_self_type_access :: proc(c: ^Checker, name: ^Node, parent: ^Symbol) -> bool {
	return name.kind == .This_Keyword || parent != nil && ast.is_entity_name_expression(name) && parent == get_resolved_symbol(c, get_first_identifier(name))
}

is_valid_property_access :: proc(c: ^Checker, node: ^Node, property_name: string) -> bool {
	#partial switch node.kind {
	case .Property_Access_Expression:
		e := ast.expression_of(node)
		return is_valid_property_access_with_type(c, node, e.kind == .Super_Keyword, property_name, get_widened_type(c, check_expression(c, e)))
	case .Qualified_Name:
		return is_valid_property_access_with_type(c, node, false, property_name, get_widened_type(c, check_expression(c, node.data.(ast.Pair).first)))
	case .Import_Type:
		return is_valid_property_access_with_type(c, node, false, property_name, get_type_from_type_node(c, node))
	}
	return false
}

is_valid_property_access_for_completions :: proc(c: ^Checker, node: ^Node, type: ^Type, property: ^Symbol) -> bool {
	is_super := node.kind == .Property_Access_Expression && ast.expression_of(node).kind == .Super_Keyword
	return is_property_accessible(c, node, is_super, false, type, property)
}

is_valid_property_access_with_type :: proc(c: ^Checker, node: ^Node, is_super: bool, property_name: string, type: ^Type) -> bool {
	if is_type_any(type) { return true }
	prop := get_property_of_type(c, type, property_name)
	return prop != nil && is_property_accessible(c, node, is_super, false, type, prop)
}

is_property_accessible :: proc(c: ^Checker, node: ^Node, is_super, is_write: bool, containing_type: ^Type, property: ^Symbol) -> bool {
	if is_type_any(containing_type) { return true }
	vd := property.value_declaration
	if vd != nil && ast.is_private_identifier_class_element_declaration(vd) {
		decl_class := ast.get_containing_class(vd)
		if ast.is_optional_chain(node) { return false }
		for n := node; n != nil; n = n.parent { if n == decl_class { return true } }
		return false
	}
	return check_property_accessibility_at_location(c, node, is_super, is_write, containing_type, property)
}

get_for_in_variable_symbol :: proc(c: ^Checker, node: ^Node) -> ^Symbol {
	initializer := node.data.(ast.For_Like).initializer
	if initializer.kind == .Variable_Declaration_List {
		decls := ast.list_of(initializer).nodes
		if len(decls) > 0 {
			variable := decls[0]
			if !ast.is_binding_pattern(variable.data.(ast.Variable_Like).name) { return get_symbol_of_declaration(c, variable) }
		}
	} else if initializer.kind == .Identifier {
		return get_resolved_symbol(c, initializer)
	}
	return nil
}

has_numeric_property_names :: proc(c: ^Checker, type: ^Type) -> bool {
	return len(get_index_infos_of_type(c, type)) == 1 && get_index_info_of_type(c, type, c.number_type) != nil
}

is_for_in_variable_for_numeric_property_names :: proc(c: ^Checker, expr: ^Node) -> bool {
	e := skip_parentheses(expr)
	if e.kind == .Identifier {
		symbol := get_resolved_symbol(c, e)
		if symbol.flags & ast.SYMBOL_VARIABLE != {} {
			child := expr
			for node := expr.parent; node != nil; node = node.parent {
				if node.kind == .For_In_Statement {
					f := node.data.(ast.For_Like)
					if child == f.statement && get_for_in_variable_symbol(c, node) == symbol && has_numeric_property_names(c, get_type_of_expression(c, f.condition)) {
						return true
					}
				}
				child = node
			}
		}
	}
	return false
}

check_indexed_access :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	if .Optional_Chain in node.flags { return check_element_access_chain(c, node, check_mode) }
	return check_element_access_expression(c, node, check_non_null_expression(c, ast.expression_of(node)), check_mode)
}

check_element_access_chain :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	e := ast.expression_of(node)
	expr_type := check_expression(c, e)
	non_optional_type := get_optional_expression_type(c, expr_type, e)
	return propagate_optional_type_marker(c, check_element_access_expression(c, node, check_non_null_type(c, non_optional_type, e), check_mode), node, non_optional_type != expr_type)
}

check_element_access_expression :: proc(c: ^Checker, node: ^Node, expr_type: ^Type, check_mode: Check_Mode) -> ^Type {
	object_type := ast.get_assignment_target_kind(node) != .None || is_method_access_for_call(node) ? get_widened_type(c, expr_type) : expr_type
	index_expression := node.data.(ast.Access).name
	index_type := check_expression(c, index_expression)
	if is_error_type(c, object_type) || object_type == c.silent_never_type { return object_type }
	if is_const_enum_object_type(object_type) && !ast.is_string_literal_like(index_expression) {
		error(c, index_expression, diag.A_const_enum_member_can_only_be_accessed_using_a_string_literal)
		return c.error_type
	}
	effective_index_type := is_for_in_variable_for_numeric_property_names(c, index_expression) ? c.number_type : index_type
	assignment_target_kind := ast.get_assignment_target_kind(node)
	access_flags: Access_Flags
	if assignment_target_kind == .None {
		access_flags = AF_Expression_Position
	} else {
		access_flags = AF_Writing | (is_generic_object_type(c, object_type) && !is_this_type_parameter(object_type) ? AF_No_Index_Signatures : AF_None)
		if assignment_target_kind == .Compound { access_flags |= AF_Expression_Position }
	}
	indexed_access_type := get_indexed_access_type_or_undefined(c, object_type, effective_index_type, access_flags, node)
	if indexed_access_type == nil { indexed_access_type = c.error_type }
	return check_indexed_access_index_type(c, get_flow_type_of_access_expression(c, node, get_node_links(c, node).resolved_symbol, indexed_access_type, index_expression, check_mode), node)
}

check_indexed_access_index_type :: proc(c: ^Checker, type: ^Type, access_node: ^Node) -> ^Type {
	if type.flags & TF_Indexed_Access == 0 { return type }
	ia := indexed_access_data(type)
	object_type := ia.object_type
	index_type := ia.index_type
	object_index_type := is_generic_mapped_type(c, object_type) && get_mapped_type_name_type_kind(c, object_type) == .Remapping ? get_index_type_for_mapped_type(c, object_type, IXF_None) : get_index_type(c, object_type, IXF_None)
	has_number_index_info := get_index_info_of_type(c, object_type, c.number_type) != nil
	all_ok := true
	for t in (index_type.flags & TF_Union != 0 ? union_types(index_type) : []^Type{index_type}) {
		if !(is_type_assignable_to(c, t, object_index_type) || has_number_index_info && is_applicable_index_type(c, t, c.number_type)) { all_ok = false; break }
	}
	if all_ok {
		if access_node.kind == .Element_Access_Expression && ast.is_assignment_target(access_node) &&
		   get_object_flags(object_type) & OF_Mapped != 0 && get_mapped_type_modifiers(object_type) & MTM_Include_Readonly != 0 {
			error(c, access_node, diag.Index_signature_in_type_0_only_permits_reading, type_to_string(c, object_type))
		}
		return type
	}
	if is_generic_object_type(c, object_type) {
		if property_name, ok := get_property_name_from_index(index_type, access_node); ok {
			property_symbol: ^Symbol
			apparent := get_apparent_type(c, object_type)
			for t in (apparent.flags & TF_Union != 0 ? union_types(apparent) : []^Type{apparent}) {
				if p := get_property_of_type(c, t, property_name); p != nil { property_symbol = p; break }
			}
			if property_symbol != nil && get_declaration_modifier_flags_from_symbol(c, property_symbol) & ast.MODIFIER_NON_PUBLIC_ACCESSIBILITY != {} {
				error(c, access_node, diag.Private_or_protected_member_0_cannot_be_accessed_on_a_type_parameter, ast.unescape_leading_underscores(property_name))
				return c.error_type
			}
		}
	}
	error(c, access_node, diag.Type_0_cannot_be_used_to_index_type_1, type_to_string(c, index_type), type_to_string(c, object_type))
	return c.error_type
}
