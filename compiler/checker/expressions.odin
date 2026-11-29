package checker

import "../ast"
import diag "../diagnostics"

// Expression checking: this/super (TS checker.ts captureLexicalThis ..
// checkSuperExpression).

capture_lexical_this :: proc(c: ^Checker, node, container: ^Node) {
	get_node_links(c, node).flags |= NCF_Lexical_This
	if container.kind == .Property_Declaration || container.kind == .Constructor {
		get_node_links(c, container.parent).flags |= NCF_Capture_This
	} else {
		get_node_links(c, container).flags |= NCF_Capture_This
	}
}

is_super_call :: proc(n: ^Node) -> bool {
	return n.kind == .Call_Expression && n.data.(ast.Call).expression.kind == .Super_Keyword
}

find_first_super_call :: proc(node: ^Node) -> ^Node {
	if is_super_call(node) { return node }
	if ast.is_function_like(node) { return nil }
	result: ^Node
	ast.for_each_child(node, proc(n: ^Node, user: rawptr) -> bool {
		r := find_first_super_call(n)
		if r != nil { (cast(^^Node)user)^ = r; return true }
		return false
	}, &result)
	return result
}

class_declaration_extends_null :: proc(c: ^Checker, class_decl: ^Node) -> bool {
	class_symbol := get_symbol_of_declaration(c, class_decl)
	class_instance_type := get_declared_type_of_symbol(c, class_symbol)
	base_constructor_type := get_base_constructor_type_of_class(c, class_instance_type)
	return base_constructor_type == c.null_widening_type
}

check_this_before_super :: proc(c: ^Checker, node, container: ^Node, diagnostic_message: Message) {
	containing_class_decl := container.parent
	base_type_node := get_class_extends_heritage_element(containing_class_decl)
	if base_type_node != nil && !class_declaration_extends_null(c, containing_class_decl) {
		if node.flow_node != nil && !is_post_super_flow_node(c, node.flow_node, false) {
			error(c, node, diagnostic_message)
		}
	}
}

has_decorators :: proc(node: ^Node) -> bool {
	mods := ast.node_modifiers(node)
	if mods == nil { return false }
	for m in mods.nodes { if m.kind == .Decorator { return true } }
	return false
}

check_this_in_static_class_field_initializer_in_decorated_class :: proc(c: ^Checker, this_expression, container: ^Node) {
	if container.kind == .Property_Declaration && has_static_modifier(container) && c.legacy_decorators {
		init := container.data.(ast.Variable_Like).initializer
		if init != nil && init.pos <= this_expression.pos && this_expression.pos <= init.end && has_decorators(container.parent) {
			error(c, this_expression, diag.Cannot_use_this_in_a_static_property_initializer_of_a_decorated_class)
		}
	}
}

check_this_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	is_node_in_type_query := is_in_type_query(node)
	container := ast.get_this_container(node, true, true)
	captured_by_arrow_function := false
	this_in_computed_property_name := false
	if container.kind == .Constructor {
		check_this_before_super(c, node, container, diag.super_must_be_called_before_accessing_this_in_the_constructor_of_a_derived_class)
	}
	for {
		if container.kind == .Arrow_Function {
			container = ast.get_this_container(container, false, !this_in_computed_property_name)
			captured_by_arrow_function = true
		}
		if container.kind == .Computed_Property_Name {
			container = ast.get_this_container(container, !captured_by_arrow_function, false)
			this_in_computed_property_name = true
			continue
		}
		break
	}
	check_this_in_static_class_field_initializer_in_decorated_class(c, node, container)
	if this_in_computed_property_name {
		error(c, node, diag.this_cannot_be_referenced_in_a_computed_property_name)
	} else {
		#partial switch container.kind {
		case .Module_Declaration:
			error(c, node, diag.this_cannot_be_referenced_in_a_module_or_namespace_body)
		case .Enum_Declaration:
			error(c, node, diag.this_cannot_be_referenced_in_current_location)
		}
	}
	if !is_node_in_type_query && captured_by_arrow_function && c.language_version < .ES2015 {
		capture_lexical_this(c, node, container)
	}
	type := try_get_this_type_at(c, node, true, container)
	if c.no_implicit_this {
		global_this_type := get_type_of_symbol(c, c.global_this_symbol)
		if type == global_this_type && captured_by_arrow_function {
			error(c, node, diag.The_containing_arrow_function_captures_the_global_value_of_this)
		} else if type == nil {
			d := error(c, node, diag.this_implicitly_has_type_any_because_it_does_not_have_a_type_annotation)
			if container.kind != .Source_File {
				outside_this := try_get_this_type_at(c, container)
				if outside_this != nil && outside_this != global_this_type {
					add_related_info(d, create_diagnostic_for_node(c, container, diag.An_outer_value_of_this_is_shadowed_by_this_container))
				}
			}
		}
	}
	return type != nil ? type : c.any_type
}

try_get_this_type_at :: proc(c: ^Checker, node: ^Node, include_global_this := true, container_in: ^Node = nil) -> ^Type {
	container := container_in
	if container == nil { container = ast.get_this_container(node, false, false) }
	is_in_js := ast.is_in_js_file(node)
	if ast.is_function_like(container) && (!is_in_parameter_initializer_before_containing_function(node) || get_this_parameter(container) != nil) {
		this_type := get_this_type_of_declaration(c, container)
		if this_type == nil && is_in_js { this_type = get_type_for_this_expression_from_jsdoc(c, container) }
		if this_type == nil {
			class_name := get_class_name_from_prototype_method(container)
			if is_in_js && class_name != nil {
				class_symbol := check_expression(c, class_name).symbol
				if class_symbol != nil && class_symbol.members != nil && .Function in class_symbol.flags {
					this_type = iface(get_declared_type_of_symbol(c, class_symbol)).this_type
				}
			} else if is_js_constructor(c, container) {
				this_type = iface(get_declared_type_of_symbol(c, get_merged_symbol(c, container.symbol))).this_type
			}
			if this_type == nil { this_type = get_contextual_this_parameter_type(c, container) }
		}
		if this_type != nil { return get_flow_type_of_reference(c, node, this_type) }
	}
	if container.parent != nil && ast.is_class_like(container.parent) {
		symbol := get_symbol_of_declaration(c, container.parent)
		type := ast.is_static(container) ? get_type_of_symbol(c, symbol) : iface(get_declared_type_of_symbol(c, symbol)).this_type
		return get_flow_type_of_reference(c, node, type)
	}
	if container.kind == .Source_File {
		sf := container.data.(ast.Source_File_Data).file
		if sf.common_js_module_indicator != nil {
			file_symbol := get_symbol_of_declaration(c, container)
			return file_symbol != nil ? get_type_of_symbol(c, file_symbol) : nil
		} else if sf.external_module_indicator != nil {
			return c.undefined_type
		} else if include_global_this {
			return get_type_of_symbol(c, c.global_this_symbol)
		}
	}
	return nil
}

get_explicit_this_type :: proc(c: ^Checker, node: ^Node) -> ^Type {
	container := ast.get_this_container(node, false, false)
	if ast.is_function_like(container) {
		signature := get_signature_from_declaration(c, container)
		if signature.this_parameter != nil { return get_explicit_type_of_symbol(c, signature.this_parameter) }
	}
	if container.parent != nil && ast.is_class_like(container.parent) {
		symbol := get_symbol_of_declaration(c, container.parent)
		return ast.is_static(container) ? get_type_of_symbol(c, symbol) : iface(get_declared_type_of_symbol(c, symbol)).this_type
	}
	return nil
}

get_class_name_from_prototype_method :: proc(container: ^Node) -> ^Node {
	if container.kind == .Function_Expression && container.parent.kind == .Binary_Expression &&
	   ast.get_assignment_declaration_kind(container.parent) == .Prototype_Property {
		return ast.expression_of(ast.expression_of(container.parent.data.(ast.Binary).left))
	}
	if container.kind == .Method_Declaration && container.parent.kind == .Object_Literal_Expression &&
	   container.parent.parent.kind == .Binary_Expression && ast.get_assignment_declaration_kind(container.parent.parent) == .Prototype {
		return ast.expression_of(container.parent.parent.data.(ast.Binary).left)
	}
	if container.kind == .Function_Expression && container.parent.kind == .Property_Assignment &&
	   container.parent.parent.kind == .Object_Literal_Expression && container.parent.parent.parent.kind == .Binary_Expression &&
	   ast.get_assignment_declaration_kind(container.parent.parent.parent) == .Prototype {
		return ast.expression_of(container.parent.parent.parent.data.(ast.Binary).left)
	}
	return nil
}

is_in_constructor_argument_initializer :: proc(node, constructor_decl: ^Node) -> bool {
	for n := node; n != nil; n = n.parent {
		if ast.is_function_like_declaration(n) { return false }
		if n.kind == .Parameter && n.parent == constructor_decl { return true }
	}
	return false
}

get_super_container :: proc(node_in: ^Node, stop_on_functions: bool) -> ^Node {
	node := node_in
	for {
		node = node.parent
		if node == nil { return nil }
		#partial switch node.kind {
		case .Computed_Property_Name:
			node = node.parent
		case .Function_Declaration, .Function_Expression, .Arrow_Function:
			if stop_on_functions { return node }
		case .Property_Declaration, .Property_Signature, .Method_Declaration, .Method_Signature, .Constructor,
		     .Get_Accessor, .Set_Accessor, .Class_Static_Block_Declaration:
			return node
		case .Decorator:
			if node.parent.kind == .Parameter && ast.is_class_element(node.parent.parent) {
				node = node.parent.parent
			} else if ast.is_class_element(node.parent) {
				node = node.parent
			}
		}
	}
}

is_super_property :: proc(n: ^Node) -> bool {
	return (n.kind == .Property_Access_Expression || n.kind == .Element_Access_Expression) && ast.expression_of(n).kind == .Super_Keyword
}

check_super_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	is_call_expression := node.parent.kind == .Call_Expression && node.parent.data.(ast.Call).expression == node
	immediate_container := get_super_container(node, true)
	container := immediate_container
	need_to_capture_lexical_this := false
	in_async_function := false
	if !is_call_expression {
		for container != nil && container.kind == .Arrow_Function {
			if ast.has_syntactic_modifier(container, .Async) { in_async_function = true }
			container = get_super_container(container, true)
			need_to_capture_lexical_this = c.language_version < .ES2015
		}
		if container != nil && ast.has_syntactic_modifier(container, .Async) { in_async_function = true }
	}
	node_check_flag: Node_Check_Flags
	if container == nil || !is_legal_usage_of_super_expression(container, is_call_expression) {
		current: ^Node
		for n := node; n != nil && n != container; n = n.parent {
			if n.kind == .Computed_Property_Name { current = n; break }
		}
		if current != nil {
			error(c, node, diag.super_cannot_be_referenced_in_a_computed_property_name)
		} else if is_call_expression {
			error(c, node, diag.Super_calls_are_not_permitted_outside_constructors_or_in_nested_functions_inside_constructors)
		} else if container == nil || container.parent == nil || !(ast.is_class_like(container.parent) || container.parent.kind == .Object_Literal_Expression) {
			error(c, node, diag.super_can_only_be_referenced_in_members_of_derived_classes_or_object_literal_expressions)
		} else {
			error(c, node, diag.super_property_access_is_permitted_only_in_a_constructor_member_function_or_member_accessor_of_a_derived_class)
		}
		return c.error_type
	}
	if !is_call_expression && immediate_container.kind == .Constructor {
		check_this_before_super(c, node, container, diag.super_must_be_called_before_accessing_a_property_of_super_in_the_constructor_of_a_derived_class)
	}
	if ast.is_static(container) || is_call_expression {
		node_check_flag = NCF_Super_Static
		if !is_call_expression && c.language_version >= .ES2015 && c.language_version <= .ES2021 &&
		   (container.kind == .Property_Declaration || container.kind == .Class_Static_Block_Declaration) {
			for current := node.parent; current != nil; current = current.parent {
				if is_block_scope_container(current) {
					if current.kind != .Source_File || ast.is_external_or_common_js_module(current.data.(ast.Source_File_Data).file) {
						get_node_links(c, current).flags |= NCF_Contains_Super_Property_In_Static_Initializer
					}
				}
			}
		}
	} else {
		node_check_flag = NCF_Super_Instance
	}
	get_node_links(c, node).flags |= node_check_flag
	if container.kind == .Method_Declaration && in_async_function {
		if is_super_property(node.parent) && ast.is_assignment_target(node.parent) {
			get_node_links(c, container).flags |= NCF_Method_With_Super_Property_Assignment_In_Async
		} else {
			get_node_links(c, container).flags |= NCF_Method_With_Super_Property_Access_In_Async
		}
	}
	if need_to_capture_lexical_this { capture_lexical_this(c, node.parent, container) }
	if container.parent.kind == .Object_Literal_Expression {
		if c.language_version < .ES2015 {
			error(c, node, diag.super_is_only_allowed_in_members_of_object_literal_expressions_when_option_target_is_ES2015_or_higher)
			return c.error_type
		}
		return c.any_type
	}
	class_like_declaration := container.parent
	if get_class_extends_heritage_element(class_like_declaration) == nil {
		error(c, node, diag.super_can_only_be_referenced_in_a_derived_class)
		return c.error_type
	}
	if class_declaration_extends_null(c, class_like_declaration) {
		return is_call_expression ? c.error_type : c.null_widening_type
	}
	class_type := get_declared_type_of_symbol(c, get_symbol_of_declaration(c, class_like_declaration))
	base_types := get_base_types(c, class_type)
	if len(base_types) == 0 { return c.error_type }
	base_class_type := base_types[0]
	if container.kind == .Constructor && is_in_constructor_argument_initializer(node, container) {
		error(c, node, diag.super_cannot_be_referenced_in_constructor_arguments)
		return c.error_type
	}
	return node_check_flag == NCF_Super_Static ? get_base_constructor_type_of_class(c, class_type) : get_type_with_this_argument(c, base_class_type, iface(class_type).this_type)
}

is_legal_usage_of_super_expression :: proc(container: ^Node, is_call_expression: bool) -> bool {
	if is_call_expression { return container.kind == .Constructor }
	if container.parent != nil && (ast.is_class_like(container.parent) || container.parent.kind == .Object_Literal_Expression) {
		if ast.is_static(container) {
			#partial switch container.kind {
			case .Method_Declaration, .Method_Signature, .Get_Accessor, .Set_Accessor, .Property_Declaration, .Class_Static_Block_Declaration:
				return true
			}
		} else {
			#partial switch container.kind {
			case .Method_Declaration, .Method_Signature, .Get_Accessor, .Set_Accessor, .Property_Declaration, .Property_Signature, .Constructor:
				return true
			}
		}
	}
	return false
}

is_block_scope_container :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Source_File, .Case_Block, .Catch_Clause, .Module_Declaration, .For_Statement, .For_In_Statement, .For_Of_Statement,
	     .Constructor, .Method_Declaration, .Get_Accessor, .Set_Accessor, .Function_Declaration, .Function_Expression,
	     .Arrow_Function, .Property_Declaration, .Class_Static_Block_Declaration:
		return true
	case .Block:
		return !ast.is_function_like(n.parent)
	}
	return false
}

is_in_parameter_initializer_before_containing_function :: proc(node: ^Node) -> bool {
	in_binding_initializer := false
	for n := node; n.parent != nil && !ast.is_function_like(n.parent); n = n.parent {
		if n.parent.kind == .Parameter && (in_binding_initializer || n.parent.data.(ast.Variable_Like).initializer == n) { return true }
		if n.parent.kind == .Binding_Element && n.parent.data.(ast.Variable_Like).initializer == n { in_binding_initializer = true }
	}
	return false
}
