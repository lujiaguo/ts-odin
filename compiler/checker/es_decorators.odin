package checker

import "core:fmt"
import "../ast"

@(private="file")
create_function_type_simple :: proc(c: ^Checker, this_param: ^Symbol, params: []^Symbol, return_type: ^Type, min_arg := -1) -> ^Type {
	sig := create_call_signature(c, nil, this_param, params, return_type, nil, min_arg)
	return create_anonymous_type(c, nil, c.empty_symbols, clone_slice([]^Signature{sig}, c.allocator), nil, nil)
}

create_getter_function_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return create_function_type_simple(c, nil, nil, type)
}

create_setter_function_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return create_function_type_simple(c, nil, {create_parameter(c, "value", type)}, c.void_type)
}

get_class_member_decorator_context_override_type :: proc(c: ^Checker, name_type: ^Type, is_private, is_static: bool) -> ^Type {
	key := fmt.aprintf("%s%s%d", is_private ? "p" : "P", is_static ? "s" : "S", name_type.id, allocator = c.allocator)
	if t, ok := c.decorator_context_override_type_cache[key]; ok { return t }
	members := ast.symbol_table_make(c.allocator)
	ast.symbol_table_set(members, "name", create_property(c, "name", name_type))
	ast.symbol_table_set(members, "private", create_property(c, "private", is_private ? c.true_type : c.false_type))
	ast.symbol_table_set(members, "static", create_property(c, "static", is_static ? c.true_type : c.false_type))
	t := create_anonymous_type(c, nil, members, nil, nil, nil)
	c.decorator_context_override_type_cache[key] = t
	return t
}

create_class_member_decorator_context_type_for_node :: proc(c: ^Checker, node: ^Node, this_type, value_type: ^Type) -> ^Type {
	is_static := has_static_modifier(node)
	name := ast.get_name_of_declaration(node)
	is_private := name != nil && name.kind == .Private_Identifier
	name_type: ^Type
	if is_private { name_type = get_string_literal_type(c, ast.get_text_of_identifier_or_literal(name)) } else { name_type = get_literal_type_from_property_name(c, name) }
	global: ^Type
	#partial switch node.kind {
	case .Method_Declaration: global = get_global_class_method_decorator_context_type(c, true)
	case .Get_Accessor: global = get_global_class_getter_decorator_context_type(c, true)
	case .Set_Accessor: global = get_global_class_setter_decorator_context_type(c, true)
	case:
		if ast.is_auto_accessor_property_declaration(node) { global = get_global_class_accessor_decorator_context_type(c, true) } else { global = get_global_class_field_decorator_context_type(c, true) }
	}
	context_type := try_create_type_reference(c, global, {this_type, value_type})
	override_type := get_class_member_decorator_context_override_type(c, name_type, is_private, is_static)
	return get_intersection_type(c, {context_type, override_type})
}

create_es_decorator_call_signature :: proc(c: ^Checker, target_type, context_type, non_optional_return_type: ^Type) -> ^Signature {
	target_param := create_parameter(c, "target", target_type)
	context_param := create_parameter(c, "context", context_type)
	return_type := get_union_type(c, {non_optional_return_type, c.void_type})
	return create_call_signature(c, nil, nil, {target_param, context_param}, return_type)
}

get_es_decorator_call_signature :: proc(c: ^Checker, decorator: ^Node) -> ^Signature {
	parent := decorator.parent
	links := get_node_links(c, parent)
	if links.decorator_signature == nil {
		links.decorator_signature = c.any_signature
		#partial switch parent.kind {
		case .Class_Declaration, .Class_Expression:
			target_type := get_type_of_symbol(c, get_symbol_of_declaration(c, parent))
			context_type := try_create_type_reference(c, get_global_class_decorator_context_type(c, true), {target_type})
			links.decorator_signature = create_es_decorator_call_signature(c, target_type, context_type, target_type)
		case .Method_Declaration, .Get_Accessor, .Set_Accessor:
			if !ast.is_class_like(parent.parent) { break }
			value_type: ^Type
			if parent.kind == .Method_Declaration { value_type = get_or_create_type_from_signature(c, get_signature_from_declaration(c, parent)) } else { value_type = get_type_of_node(c, parent) }
			this_type: ^Type
			if has_static_modifier(parent) { this_type = get_type_of_symbol(c, get_symbol_of_declaration(c, parent.parent)) } else { this_type = get_declared_type_of_class_or_interface(c, get_symbol_of_declaration(c, parent.parent)) }
			target_type := value_type
			if parent.kind == .Get_Accessor { target_type = create_getter_function_type(c, value_type) } else if parent.kind == .Set_Accessor { target_type = create_setter_function_type(c, value_type) }
			context_type := create_class_member_decorator_context_type_for_node(c, parent, this_type, value_type)
			links.decorator_signature = create_es_decorator_call_signature(c, target_type, context_type, target_type)
		case .Property_Declaration:
			if !ast.is_class_like(parent.parent) { break }
			value_type := get_type_of_node(c, parent)
			this_type: ^Type
			if has_static_modifier(parent) { this_type = get_type_of_symbol(c, get_symbol_of_declaration(c, parent.parent)) } else { this_type = get_declared_type_of_class_or_interface(c, get_symbol_of_declaration(c, parent.parent)) }
			target_type, return_type: ^Type
			if has_accessor_modifier(parent) {
				target_type = try_create_type_reference(c, get_global_class_accessor_decorator_target_type(c, true), {this_type, value_type})
				return_type = try_create_type_reference(c, get_global_class_accessor_decorator_result_type(c, true), {this_type, value_type})
			} else {
				target_type = c.undefined_type
				return_type = create_function_type_simple(c, create_parameter(c, "this", this_type), {create_parameter(c, "value", value_type)}, value_type, 1)
			}
			context_type := create_class_member_decorator_context_type_for_node(c, parent, this_type, value_type)
			links.decorator_signature = create_es_decorator_call_signature(c, target_type, context_type, return_type)
		}
	}
	return links.decorator_signature == c.any_signature ? nil : links.decorator_signature
}

// JSX is not supported by this port; these are minimal stand-ins used by the relater and symbol code.
JSX_NAMES_INTRINSIC_ATTRIBUTES :: "IntrinsicAttributes"
JSX_NAMES_INTRINSIC_CLASS_ATTRIBUTES :: "IntrinsicClassAttributes"

get_jsx_type :: proc(c: ^Checker, name: string, location: ^Node) -> ^Type {
	return c.error_type
}

check_jsx_attribute :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	init := ast.initializer(node)
	if init == nil { return c.true_type }
	return check_expression_for_mutable_location(c, init, check_mode)
}
