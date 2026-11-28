package checker

// JSX type checking (TS checker.ts checkJsx*, getJsx*, resolveJsxOpeningLikeElement,
// checkApplicableSignatureForJsxCallLikeElement, elaborateJsxComponents).

import "core:fmt"
import "core:strings"

import "../ast"
import "../core"
import diag "../diagnostics"

JSX_NAMES_JSX :: "JSX"
JSX_NAMES_INTRINSIC_ELEMENTS :: "IntrinsicElements"
JSX_NAMES_ELEMENT_CLASS :: "ElementClass"
JSX_NAMES_ELEMENT_ATTRIBUTES_PROPERTY_NAME_CONTAINER :: "ElementAttributesProperty"
JSX_NAMES_ELEMENT_CHILDREN_ATTRIBUTE_NAME_CONTAINER :: "ElementChildrenAttribute"
JSX_NAMES_ELEMENT :: "Element"
JSX_NAMES_ELEMENT_TYPE :: "ElementType"
JSX_NAMES_INTRINSIC_ATTRIBUTES :: "IntrinsicAttributes"
JSX_NAMES_INTRINSIC_CLASS_ATTRIBUTES :: "IntrinsicClassAttributes"
JSX_NAMES_LIBRARY_MANAGED_ATTRIBUTES :: "LibraryManagedAttributes"
REACT_NAMES_FRAGMENT :: "Fragment"

JSX_FLAGS_INTRINSIC_NAMED_ELEMENT :: u8(1 << 0)
JSX_FLAGS_INTRINSIC_INDEXED_ELEMENT :: u8(1 << 1)

Jsx_Reference_Kind :: enum u8 { Component, Function, Mixed }

// ---------------------------------------------------------------------------
// Names

is_intrinsic_jsx_name :: proc(name: string) -> bool {
	if len(name) == 0 { return false }
	ch := name[0]
	return ch >= 'a' && ch <= 'z' || strings.contains(name, "-")
}

is_jsx_intrinsic_tag_name :: proc(tag_name: ^Node) -> bool {
	return tag_name.kind == .Identifier && is_intrinsic_jsx_name(ast.identifier_text(tag_name)) || tag_name.kind == .Jsx_Namespaced_Name
}

get_text_of_jsx_namespaced_name :: proc(c: ^Checker, node: ^Node) -> string {
	d := node.data.(ast.Pair)
	return strings.concatenate({ast.identifier_text(d.first), ":", ast.identifier_text(d.second)}, c.allocator)
}

get_escaped_text_of_jsx_attribute_name :: proc(c: ^Checker, node: ^Node) -> string {
	return node.kind == .Identifier ? ast.identifier_text(node) : get_text_of_jsx_namespaced_name(c, node)
}

intrinsic_tag_name_to_string :: proc(c: ^Checker, node: ^Node) -> string {
	return node.kind == .Identifier ? ast.identifier_text(node) : get_text_of_jsx_namespaced_name(c, node)
}

get_jsx_transform_enabled :: proc(o: ^core.Compiler_Options) -> bool {
	jsx := o.jsx.? or_else .None
	return jsx == .React || jsx == .React_JSX || jsx == .React_JSXDev
}

get_semantic_jsx_children :: proc(c: ^Checker, children: []^Node) -> [dynamic]^Node {
	out := make([dynamic]^Node, c.allocator)
	for ch in children {
		#partial switch ch.kind {
		case .Jsx_Expression:
			if ch.data.(ast.Pair).second != nil { append(&out, ch) }
		case .Jsx_Text:
			if ch.data.(ast.Literal).token_flags & ast.JSX_TEXT_ALL_WHITE_SPACES == 0 { append(&out, ch) }
		case:
			append(&out, ch)
		}
	}
	return out
}

jsx_attributes_of :: proc(node: ^Node) -> []^Node {
	if node.kind == .Jsx_Opening_Fragment { return nil }
	a := node.data.(ast.Jsx_Opening).attributes
	if a == nil { return nil }
	return ast.nodes(a.data.(ast.List_Node).list)
}

jsx_tag_name :: proc(node: ^Node) -> ^Node {
	if node.kind == .Jsx_Closing_Element { return node.data.(ast.Single).child }
	return node.data.(ast.Jsx_Opening).tag_name
}

@(private = "file")
jsx_spread_child :: proc(n: ^Node) -> bool {
	return n.kind == .Jsx_Expression && n.data.(ast.Pair).first != nil
}

// ---------------------------------------------------------------------------
// Element checks

check_jsx_self_closing_element_deferred :: proc(c: ^Checker, node: ^Node) {
	check_jsx_opening_like_element_or_opening_fragment(c, node)
}

check_jsx_self_closing_element :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	check_node_deferred(c, node)
	t := get_jsx_element_type_at(c, node)
	return t != nil ? t : c.any_type
}

check_jsx_element_deferred :: proc(c: ^Checker, node: ^Node) {
	d := node.data.(ast.Jsx_Element)
	check_jsx_opening_like_element_or_opening_fragment(c, d.opening)
	if d.closing != nil {
		tag := jsx_tag_name(d.closing)
		if is_jsx_intrinsic_tag_name(tag) {
			get_intrinsic_tag_symbol(c, d.closing)
		} else {
			check_expression(c, tag)
		}
	}
	check_jsx_children(c, node)
}

check_jsx_element :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	check_node_deferred(c, node)
	t := get_jsx_element_type_at(c, node)
	return t != nil ? t : c.any_type
}

check_jsx_fragment :: proc(c: ^Checker, node: ^Node) -> ^Type {
	d := node.data.(ast.Jsx_Element)
	check_jsx_opening_like_element_or_opening_fragment(c, d.opening)
	file := ast.get_source_file_of_node(node)
	_, has_jsx_pragma := file.jsx_pragmas[.Jsx].?
	_, has_jsx_frag_pragma := file.jsx_pragmas[.Jsx_Frag].?
	jsx_factory, has_jsx_factory := c.options.jsx_factory.?
	_, has_jsx_fragment_factory := c.options.jsx_fragment_factory.?
	has_jsx_factory = has_jsx_factory && jsx_factory != ""
	if get_jsx_transform_enabled(c.options) && (has_jsx_factory || has_jsx_pragma) && !has_jsx_fragment_factory && !has_jsx_frag_pragma {
		error(c, node, has_jsx_factory ? diag.The_jsxFragmentFactory_compiler_option_must_be_provided_to_use_JSX_fragments_with_the_jsxFactory_compiler_option : diag.An_jsxFrag_pragma_is_required_when_using_an_jsx_pragma_with_JSX_fragments)
	}
	check_jsx_children(c, node)
	jsx_element_type := get_jsx_element_type_at(c, node)
	return is_error_type(c, jsx_element_type) ? c.any_type : jsx_element_type
}

check_jsx_attribute :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	init := node.data.(ast.Pair).second
	if init == nil { return c.true_type }
	return check_expression_for_mutable_location(c, init, check_mode)
}

@(private = "file")
Jsx_Attr_State :: struct {
	object_flags:      Object_Flags,
	attributes_symbol: ^Symbol,
	attributes_table:  ^Symbol_Table,
}

@(private = "file")
create_jsx_attributes_type_helper :: proc(c: ^Checker, st: ^Jsx_Attr_State) -> ^Type {
	st.object_flags |= OF_Fresh_Literal
	return create_jsx_attributes_type(c, st.object_flags, st.attributes_symbol, st.attributes_table)
}

create_jsx_attributes_type_from_attributes_property :: proc(c: ^Checker, opening_like_element: ^Node, check_mode := CM_Normal) -> ^Type {
	all_attributes_table: ^Symbol_Table
	if c.strict_null_checks { all_attributes_table = ast.symbol_table_make(c.allocator) }
	st := Jsx_Attr_State{object_flags = OF_Jsx_Attributes, attributes_table = ast.symbol_table_make(c.allocator)}
	spread := c.empty_jsx_object_type
	has_spread_any_type := false
	type_to_intersect: ^Type
	explicitly_specify_children_attribute := false
	jsx_children_property_name, has_children_name := get_jsx_element_children_property_name(c, get_jsx_namespace_at(c, opening_like_element))
	is_jsx_open_fragment := opening_like_element.kind == .Jsx_Opening_Fragment
	attribute_parent := opening_like_element
	if !is_jsx_open_fragment {
		attributes := opening_like_element.data.(ast.Jsx_Opening).attributes
		st.attributes_symbol = attributes.symbol
		attribute_parent = attributes
		contextual_type := get_contextual_type(c, attributes, CTX_None)
		for attribute_decl in ast.nodes(attributes.data.(ast.List_Node).list) {
			member := attribute_decl.symbol
			if attribute_decl.kind == .Jsx_Attribute {
				expr_type := check_jsx_attribute(c, attribute_decl, check_mode)
				st.object_flags |= get_object_flags(expr_type) & OF_Propagating_Flags
				attribute_symbol := create_symbol(c, {.Property} + member.flags, member.escaped_name)
				attribute_symbol.declarations = member.declarations
				attribute_symbol.parent = member.parent
				if member.value_declaration != nil { attribute_symbol.value_declaration = member.value_declaration }
				links := get_symbol_links(c, attribute_symbol)
				links.type = expr_type
				links.target = member
				ast.symbol_table_set(st.attributes_table, attribute_symbol.escaped_name, attribute_symbol)
				if all_attributes_table != nil { ast.symbol_table_set(all_attributes_table, attribute_symbol.escaped_name, attribute_symbol) }
				attr_name := attribute_decl.data.(ast.Pair).first
				if has_children_name && get_escaped_text_of_jsx_attribute_name(c, attr_name) == jsx_children_property_name {
					explicitly_specify_children_attribute = true
				}
				if contextual_type != nil {
					prop := get_property_of_type(c, contextual_type, member.escaped_name)
					if prop != nil && len(prop.declarations) > 0 && is_deprecated_symbol(prop) && attr_name.kind == .Identifier {
						add_deprecated_suggestion(c, attr_name, prop.declarations[:], ast.identifier_text(attr_name))
					}
				}
				if contextual_type != nil && check_mode & CM_Inferential != 0 && check_mode & CM_Skip_Context_Sensitive == 0 && is_context_sensitive(c, attribute_decl) {
					inference_context := get_inference_context(c, attributes)
					init := attribute_decl.data.(ast.Pair).second
					inference_node := init.data.(ast.Pair).second
					add_intra_expression_inference_site(inference_context, inference_node, expr_type)
				}
			} else {
				if ast.symbol_table_len(st.attributes_table) > 0 {
					spread = get_spread_type(c, spread, create_jsx_attributes_type_helper(c, &st), attributes.symbol, st.object_flags, false)
					st.attributes_table = ast.symbol_table_make(c.allocator)
				}
				spread_expr := attribute_decl.data.(ast.Single).child
				expr_type := get_reduced_type(c, check_expression(c, spread_expr, check_mode & CM_Inferential))
				if is_type_any(expr_type) { has_spread_any_type = true }
				if is_valid_spread_type(c, expr_type) {
					spread = get_spread_type(c, spread, expr_type, attributes.symbol, st.object_flags, false)
					if all_attributes_table != nil { check_spread_prop_overrides(c, expr_type, all_attributes_table, attribute_decl) }
				} else {
					error(c, spread_expr, diag.Spread_types_may_only_be_created_from_object_types)
					type_to_intersect = type_to_intersect != nil ? get_intersection_type(c, {type_to_intersect, expr_type}) : expr_type
				}
			}
		}
		if !has_spread_any_type {
			if ast.symbol_table_len(st.attributes_table) > 0 {
				spread = get_spread_type(c, spread, create_jsx_attributes_type_helper(c, &st), attributes.symbol, st.object_flags, false)
			}
		}
	}
	parent := opening_like_element.parent
	if (parent.kind == .Jsx_Element || parent.kind == .Jsx_Fragment) && parent.data.(ast.Jsx_Element).opening == opening_like_element &&
	   len(get_semantic_jsx_children(c, jsx_children_of(parent))) > 0 {
		children_types := check_jsx_children(c, parent, check_mode)
		if !has_spread_any_type && has_children_name && jsx_children_property_name != "" {
			if explicitly_specify_children_attribute {
				error(c, attribute_parent, diag._0_are_specified_twice_The_attribute_named_0_will_be_overwritten, ast.unescape_leading_underscores(jsx_children_property_name))
			}
			contextual_type: ^Type
			if opening_like_element.kind == .Jsx_Opening_Element {
				contextual_type = get_apparent_type_of_contextual_type(c, opening_like_element.data.(ast.Jsx_Opening).attributes, CTX_None)
			}
			children_contextual_type: ^Type
			if contextual_type != nil { children_contextual_type = get_type_of_property_of_contextual_type(c, contextual_type, jsx_children_property_name) }
			children_prop_symbol := create_symbol(c, {.Property}, jsx_children_property_name)
			ct: ^Type
			if len(children_types) == 1 {
				ct = children_types[0]
			} else if children_contextual_type != nil && some_type(c, children_contextual_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_tuple_like_type(c, t) }) {
				ct = create_tuple_type(c, children_types[:])
			} else {
				ct = create_array_type(c, get_union_type(c, children_types[:]))
			}
			get_symbol_links(c, children_prop_symbol).type = ct
			decl := new_synthetic_node(c, .Property_Signature, ast.Variable_Like{name = create_synthetic_identifier(c, jsx_children_property_name)})
			decl.parent = attribute_parent
			decl.symbol = children_prop_symbol
			children_prop_symbol.value_declaration = decl
			child_prop_map := ast.symbol_table_make(c.allocator)
			ast.symbol_table_set(child_prop_map, jsx_children_property_name, children_prop_symbol)
			spread = get_spread_type(c, spread, create_anonymous_type(c, st.attributes_symbol, child_prop_map, nil, nil, nil), st.attributes_symbol, st.object_flags, false)
		}
	}
	if has_spread_any_type { return c.any_type }
	if type_to_intersect != nil && spread != c.empty_jsx_object_type {
		return get_intersection_type(c, {type_to_intersect, spread})
	}
	if type_to_intersect != nil { return type_to_intersect }
	return spread == c.empty_jsx_object_type ? create_jsx_attributes_type_helper(c, &st) : spread
}

create_jsx_attributes_type :: proc(c: ^Checker, object_flags: Object_Flags, attributes_symbol: ^Symbol, attributes_table: ^Symbol_Table) -> ^Type {
	result := create_anonymous_type(c, attributes_symbol, attributes_table, nil, nil, nil)
	result.object_flags |= object_flags | OF_Fresh_Literal | OF_Object_Literal | OF_Contains_Object_Or_Array_Literal
	return result
}

check_jsx_children :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> [dynamic]^Type {
	children_types := make([dynamic]^Type, c.allocator)
	for child in jsx_children_of(node) {
		if child.kind == .Jsx_Text {
			if child.data.(ast.Literal).token_flags & ast.JSX_TEXT_ALL_WHITE_SPACES == 0 { append(&children_types, c.string_type) }
		} else if child.kind == .Jsx_Expression && child.data.(ast.Pair).second == nil {
			continue
		} else {
			append(&children_types, check_expression_for_mutable_location(c, child, check_mode))
		}
	}
	return children_types
}

check_jsx_attributes :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	return create_jsx_attributes_type_from_attributes_property(c, node.parent, check_mode)
}

get_jsx_type :: proc(c: ^Checker, name: string, location: ^Node) -> ^Type {
	namespace := get_jsx_namespace_at(c, location)
	if namespace == nil { return c.error_type }
	exports := get_exports_of_symbol(c, namespace)
	type_symbol := exports != nil ? get_symbol(c, exports, name, ast.SYMBOL_TYPE) : nil
	return type_symbol != nil ? get_declared_type_of_symbol(c, type_symbol) : c.error_type
}

get_intrinsic_tag_symbol :: proc(c: ^Checker, node: ^Node) -> ^Symbol {
	links := get_node_links(c, node)
	if links.resolved_symbol == nil {
		intrinsic_elements_type := get_jsx_type(c, JSX_NAMES_INTRINSIC_ELEMENTS, node)
		if !is_error_type(c, intrinsic_elements_type) {
			tag := jsx_tag_name(node)
			prop_name := tag.kind == .Jsx_Namespaced_Name ? get_text_of_jsx_namespaced_name(c, tag) : ast.identifier_text(tag)
			intrinsic_prop := get_property_of_type(c, intrinsic_elements_type, prop_name)
			if intrinsic_prop != nil {
				links.jsx_flags |= JSX_FLAGS_INTRINSIC_NAMED_ELEMENT
				links.resolved_symbol = intrinsic_prop
				return intrinsic_prop
			}
			index_symbol := get_applicable_index_symbol(c, intrinsic_elements_type, get_string_literal_type(c, ast.unescape_leading_underscores(prop_name)))
			if index_symbol != nil {
				links.jsx_flags |= JSX_FLAGS_INTRINSIC_INDEXED_ELEMENT
				links.resolved_symbol = index_symbol
				return index_symbol
			}
			if get_type_of_property_or_index_signature_of_type(c, intrinsic_elements_type, prop_name) != nil {
				links.jsx_flags |= JSX_FLAGS_INTRINSIC_INDEXED_ELEMENT
				links.resolved_symbol = intrinsic_elements_type.symbol
				return intrinsic_elements_type.symbol
			}
			error(c, node, diag.Property_0_does_not_exist_on_type_1, intrinsic_tag_name_to_string(c, tag), "JSX." + JSX_NAMES_INTRINSIC_ELEMENTS)
			links.resolved_symbol = c.unknown_symbol
			return c.unknown_symbol
		}
		if c.no_implicit_any {
			error(c, node, diag.JSX_element_implicitly_has_type_any_because_no_interface_JSX_0_exists, JSX_NAMES_INTRINSIC_ELEMENTS)
		}
		links.resolved_symbol = c.unknown_symbol
		return c.unknown_symbol
	}
	return links.resolved_symbol
}

get_jsx_namespace_at :: proc(c: ^Checker, location: ^Node) -> ^Symbol {
	links := location != nil ? get_node_links(c, location) : nil
	if links != nil && links.jsx_namespace != nil { return links.jsx_namespace }
	if links == nil || !links.jsx_namespace_set {
		resolved_namespace := get_jsx_namespace_container_for_implicit_import(c, location)
		if resolved_namespace == nil || resolved_namespace == c.unknown_symbol {
			namespace_name := get_jsx_namespace(c, location)
			resolved_namespace = resolve_name(c, location, namespace_name, ast.SYMBOL_NAMESPACE, nil, false)
		}
		if resolved_namespace != nil {
			candidate := resolve_symbol(c, get_symbol(c, get_exports_of_symbol(c, resolve_symbol(c, resolved_namespace)), JSX_NAMES_JSX, ast.SYMBOL_NAMESPACE))
			if candidate != nil && candidate != c.unknown_symbol {
				if links != nil {
					links.jsx_namespace = candidate
					links.jsx_namespace_set = true
				}
				return candidate
			}
		}
		if links != nil { links.jsx_namespace_set = true }
	}
	s := resolve_symbol(c, get_global_symbol(c, JSX_NAMES_JSX, ast.SYMBOL_NAMESPACE, nil))
	if s == c.unknown_symbol { return nil }
	return s
}

get_name_from_jsx_element_attributes_container :: proc(c: ^Checker, name_of_attrib_prop_container: string, jsx_namespace: ^Symbol) -> (string, bool) {
	if jsx_namespace == nil || jsx_namespace.exports == nil { return "", false }
	sym := get_symbol(c, jsx_namespace.exports, name_of_attrib_prop_container, ast.SYMBOL_TYPE)
	if sym == nil { return "", false }
	t := get_declared_type_of_symbol(c, sym)
	if t == nil { return "", false }
	props := get_properties_of_type(c, t)
	if len(props) == 0 { return "", true }
	if len(props) == 1 { return props[0].escaped_name, true }
	if len(sym.declarations) > 0 {
		error(c, sym.declarations[0], diag.The_global_type_JSX_0_may_not_have_more_than_one_property, ast.unescape_leading_underscores(name_of_attrib_prop_container))
	}
	return "", false
}

get_jsx_library_managed_attributes :: proc(c: ^Checker, jsx_namespace: ^Symbol) -> ^Symbol {
	if jsx_namespace == nil || jsx_namespace.exports == nil { return nil }
	return get_symbol(c, jsx_namespace.exports, JSX_NAMES_LIBRARY_MANAGED_ATTRIBUTES, ast.SYMBOL_TYPE)
}

get_jsx_element_type_symbol :: proc(c: ^Checker, jsx_namespace: ^Symbol) -> ^Symbol {
	if jsx_namespace == nil || jsx_namespace.exports == nil { return nil }
	return get_symbol(c, jsx_namespace.exports, JSX_NAMES_ELEMENT_TYPE, ast.SYMBOL_TYPE)
}

get_jsx_element_properties_name :: proc(c: ^Checker, jsx_namespace: ^Symbol) -> (string, bool) {
	return get_name_from_jsx_element_attributes_container(c, JSX_NAMES_ELEMENT_ATTRIBUTES_PROPERTY_NAME_CONTAINER, jsx_namespace)
}

get_jsx_element_children_property_name :: proc(c: ^Checker, jsx_namespace: ^Symbol) -> (string, bool) {
	jsx := c.options.jsx.? or_else .None
	if jsx == .React_JSX || jsx == .React_JSXDev { return "children", true }
	return get_name_from_jsx_element_attributes_container(c, JSX_NAMES_ELEMENT_CHILDREN_ATTRIBUTE_NAME_CONTAINER, jsx_namespace)
}

get_uninstantiated_jsx_signatures_of_type :: proc(c: ^Checker, element_type: ^Type, caller: ^Node) -> []^Signature {
	if element_type.flags & TF_String != 0 {
		r := make([]^Signature, 1, c.allocator)
		r[0] = c.any_signature
		return r
	} else if element_type.flags & TF_String_Literal != 0 {
		value := element_type.data.(Literal_Data).value.(string)
		intrinsic_type := get_intrinsic_attributes_type_from_string_literal_type(c, element_type, caller)
		if intrinsic_type == nil {
			error(c, caller, diag.Property_0_does_not_exist_on_type_1, value, "JSX." + JSX_NAMES_INTRINSIC_ELEMENTS)
			return nil
		}
		r := make([]^Signature, 1, c.allocator)
		r[0] = create_signature_for_jsx_intrinsic(c, caller, intrinsic_type)
		return r
	}
	apparent_elem_type := get_apparent_type(c, element_type)
	signatures := get_signatures_of_type(c, apparent_elem_type, .Construct)
	if len(signatures) == 0 { signatures = get_signatures_of_type(c, apparent_elem_type, .Call) }
	if len(signatures) == 0 && apparent_elem_type.flags & TF_Union != 0 {
		lists := make([dynamic][]^Signature, c.allocator)
		for t in union_types(apparent_elem_type) { append(&lists, get_uninstantiated_jsx_signatures_of_type(c, t, caller)) }
		signatures = get_union_signatures(c, lists[:])
	}
	return signatures
}

get_intrinsic_attributes_type_from_string_literal_type :: proc(c: ^Checker, type: ^Type, location: ^Node) -> ^Type {
	intrinsic_elements_type := get_jsx_type(c, JSX_NAMES_INTRINSIC_ELEMENTS, location)
	if !is_error_type(c, intrinsic_elements_type) {
		value := type.data.(Literal_Data).value.(string)
		intrinsic_prop := get_property_of_type(c, intrinsic_elements_type, value)
		if intrinsic_prop != nil { return get_type_of_symbol(c, intrinsic_prop) }
		index_signature_type := get_index_type_of_type(c, intrinsic_elements_type, c.string_type)
		if index_signature_type != nil { return index_signature_type }
		return nil
	}
	return c.any_type
}

@(private = "file")
Jsx_Chain_Data :: struct { tag_name: ^Node, message: Message }

@(private = "file")
jsx_component_chain :: proc(c: ^Checker, data: rawptr) -> ^Message_Chain {
	d := cast(^Jsx_Chain_Data)data
	return chain_diagnostic_messages(c, nil, diag._0_cannot_be_used_as_a_JSX_component, text_of_node(d.tag_name))
}

check_jsx_return_assignable_to_appropriate_bound :: proc(c: ^Checker, ref_kind: Jsx_Reference_Kind, elem_instance_type: ^Type, opening_like_element: ^Node) {
	tag := jsx_tag_name(opening_like_element)
	data := new(Jsx_Chain_Data, c.allocator)
	data.tag_name = tag
	thunk := new(Message_Chain_Thunk, c.allocator)
	thunk^ = Message_Chain_Thunk{func = jsx_component_chain, data = data}
	switch ref_kind {
	case .Function:
		if sfc_return_constraint := get_jsx_stateless_element_type_at(c, opening_like_element); sfc_return_constraint != nil {
			check_type_related_to(c, elem_instance_type, sfc_return_constraint, &c.assignable_relation, tag, diag.Its_return_type_0_is_not_a_valid_JSX_element, thunk)
		}
	case .Component:
		if class_constraint := get_jsx_element_class_type_at(c, opening_like_element); class_constraint != nil {
			check_type_related_to(c, elem_instance_type, class_constraint, &c.assignable_relation, tag, diag.Its_instance_type_0_is_not_a_valid_JSX_element, thunk)
		}
	case .Mixed:
		sfc_return_constraint := get_jsx_stateless_element_type_at(c, opening_like_element)
		class_constraint := get_jsx_element_class_type_at(c, opening_like_element)
		if sfc_return_constraint == nil || class_constraint == nil { return }
		combined := get_union_type(c, {sfc_return_constraint, class_constraint})
		check_type_related_to(c, elem_instance_type, combined, &c.assignable_relation, tag, diag.Its_element_type_0_is_not_a_valid_JSX_element, thunk)
	}
}

get_intrinsic_attributes_type_from_jsx_opening_like_element :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_jsx_element_attributes_type == nil {
		symbol := get_intrinsic_tag_symbol(c, node)
		if links.jsx_flags & JSX_FLAGS_INTRINSIC_NAMED_ELEMENT != 0 {
			t := get_type_of_symbol(c, symbol)
			links.resolved_jsx_element_attributes_type = t != nil ? t : c.error_type
		} else if links.jsx_flags & JSX_FLAGS_INTRINSIC_INDEXED_ELEMENT != 0 {
			tag := jsx_tag_name(node)
			prop_name := tag.kind == .Jsx_Namespaced_Name ? get_text_of_jsx_namespaced_name(c, tag) : ast.identifier_text(tag)
			info := get_applicable_index_info_for_name(c, get_jsx_type(c, JSX_NAMES_INTRINSIC_ELEMENTS, node), prop_name)
			links.resolved_jsx_element_attributes_type = info != nil ? info.type : c.error_type
		} else {
			links.resolved_jsx_element_attributes_type = c.error_type
		}
	}
	return links.resolved_jsx_element_attributes_type
}

get_jsx_element_class_type_at :: proc(c: ^Checker, location: ^Node) -> ^Type {
	t := get_jsx_type(c, JSX_NAMES_ELEMENT_CLASS, location)
	if is_error_type(c, t) { return nil }
	return t
}

get_jsx_element_type_at :: proc(c: ^Checker, location: ^Node) -> ^Type {
	return get_jsx_type(c, JSX_NAMES_ELEMENT, location)
}

get_jsx_stateless_element_type_at :: proc(c: ^Checker, location: ^Node) -> ^Type {
	jsx_element_type := get_jsx_element_type_at(c, location)
	if jsx_element_type != nil { return get_union_type(c, {jsx_element_type, c.null_type}) }
	return nil
}

get_jsx_element_type_type_at :: proc(c: ^Checker, location: ^Node) -> ^Type {
	ns := get_jsx_namespace_at(c, location)
	if ns == nil { return nil }
	sym := get_jsx_element_type_symbol(c, ns)
	if sym == nil { return nil }
	t := instantiate_alias_or_interface_with_defaults(c, sym, ast.is_in_js_file(location))
	if t == nil || is_error_type(c, t) { return nil }
	return t
}

instantiate_alias_or_interface_with_defaults :: proc(c: ^Checker, managed_sym: ^Symbol, in_js: bool, type_arguments: ..^Type) -> ^Type {
	declared_managed_type := get_declared_type_of_symbol(c, managed_sym)
	if .Type_Alias in managed_sym.flags {
		params := get_symbol_links(c, managed_sym).type_parameters
		if len(params) >= len(type_arguments) {
			args := fill_missing_type_arguments(c, type_arguments, params, len(type_arguments), in_js)
			return len(args) == 0 ? declared_managed_type : get_type_alias_instantiation(c, managed_sym, args)
		}
	}
	tps: []^Type
	if idata, ok := declared_managed_type.data.(Interface_Data); ok { tps = idata.type_parameters }
	if len(tps) >= len(type_arguments) {
		args := fill_missing_type_arguments(c, type_arguments, tps, len(type_arguments), in_js)
		return create_type_reference(c, declared_managed_type, args)
	}
	return nil
}

get_jsx_intrinsic_tag_names_at :: proc(c: ^Checker, location: ^Node) -> []^Symbol {
	intrinsics := get_jsx_type(c, JSX_NAMES_INTRINSIC_ELEMENTS, location)
	return intrinsics != nil ? get_properties_of_type(c, intrinsics) : nil
}

check_jsx_preconditions :: proc(c: ^Checker, error_node: ^Node) {
	if (c.options.jsx.? or_else .None) == .None {
		error(c, error_node, diag.Cannot_use_JSX_unless_the_jsx_flag_is_provided)
	}
	if get_jsx_element_type_at(c, error_node) == nil {
		if c.no_implicit_any {
			error(c, error_node, diag.JSX_element_implicitly_has_type_any_because_the_global_type_JSX_Element_does_not_exist)
		}
	}
}

check_jsx_opening_like_element_or_opening_fragment :: proc(c: ^Checker, node: ^Node) {
	is_node_opening_like_element := ast.is_jsx_opening_like_element(node)
	if is_node_opening_like_element { check_grammar_jsx_element(c, node) }
	check_jsx_preconditions(c, node)
	mark_jsx_alias_referenced(c, node)
	sig := get_resolved_signature(c, node)
	check_deprecated_signature(c, sig, node)
	if is_node_opening_like_element {
		element_type_constraint := get_jsx_element_type_type_at(c, node)
		if element_type_constraint != nil {
			tag_name := jsx_tag_name(node)
			tag_type := is_jsx_intrinsic_tag_name(tag_name) ? get_string_literal_type(c, intrinsic_tag_name_to_string(c, tag_name)) : check_expression(c, tag_name)
			data := new(Jsx_Chain_Data, c.allocator)
			data.tag_name = tag_name
			thunk := new(Message_Chain_Thunk, c.allocator)
			thunk^ = Message_Chain_Thunk{func = jsx_component_chain, data = data}
			check_type_related_to(c, tag_type, element_type_constraint, &c.assignable_relation, tag_name, diag.Its_type_0_is_not_a_valid_JSX_element_type, thunk)
		} else {
			check_jsx_return_assignable_to_appropriate_bound(c, get_jsx_reference_kind(c, node), get_return_type_of_signature(c, sig), node)
		}
	}
}

check_jsx_expression :: proc(c: ^Checker, node: ^Node, check_mode := CM_Normal) -> ^Type {
	check_grammar_jsx_expression(c, node)
	d := node.data.(ast.Pair)
	if d.second != nil {
		type := check_expression(c, d.second, check_mode)
		if d.first != nil && type != c.any_type && !is_array_type(c, type) {
			error(c, node, diag.JSX_spread_child_must_be_an_array_type)
		}
		return type
	}
	return c.error_type
}

// ---------------------------------------------------------------------------
// Grammar

check_grammar_jsx_element :: proc(c: ^Checker, node: ^Node) -> bool {
	d := node.data.(ast.Jsx_Opening)
	check_grammar_jsx_name(c, d.tag_name)
	check_grammar_type_arguments(c, node, d.type_arguments)
	seen := make(map[string]bool, allocator = context.temp_allocator)
	for attr in jsx_attributes_of(node) {
		if attr.kind == .Jsx_Spread_Attribute { continue }
		p := attr.data.(ast.Pair)
		escaped_text := get_escaped_text_of_jsx_attribute_name(c, p.first)
		if !seen[escaped_text] {
			seen[escaped_text] = true
		} else {
			return grammar_error_on_node(c, p.first, diag.JSX_elements_cannot_have_multiple_attributes_with_the_same_name)
		}
		if p.second != nil && p.second.kind == .Jsx_Expression && p.second.data.(ast.Pair).second == nil {
			return grammar_error_on_node(c, p.second, diag.JSX_attributes_must_only_be_assigned_a_non_empty_expression)
		}
	}
	return false
}

check_grammar_jsx_name :: proc(c: ^Checker, node: ^Node) -> bool {
	if node.kind == .Property_Access_Expression && node.data.(ast.Access).expression.kind == .Jsx_Namespaced_Name {
		return grammar_error_on_node(c, node.data.(ast.Access).expression, diag.JSX_property_access_expressions_cannot_include_JSX_namespace_names)
	}
	if node.kind == .Jsx_Namespaced_Name && get_jsx_transform_enabled(c.options) && !is_intrinsic_jsx_name(ast.identifier_text(node.data.(ast.Pair).first)) {
		return grammar_error_on_node(c, node, diag.React_components_cannot_include_JSX_namespace_names)
	}
	return false
}

check_grammar_jsx_expression :: proc(c: ^Checker, node: ^Node) -> bool {
	e := node.data.(ast.Pair).second
	if e != nil && is_comma_sequence(e) {
		return grammar_error_on_node(c, e, diag.JSX_expressions_may_not_use_the_comma_operator_Did_you_mean_to_write_an_array)
	}
	return false
}

is_comma_sequence :: proc(node: ^Node) -> bool {
	return node.kind == .Binary_Expression && node.data.(ast.Binary).operator_token.kind == .Comma_Token || node.kind == .Comma_List_Expression
}

// ---------------------------------------------------------------------------
// Contextual types

get_contextual_type_for_child_jsx_expression :: proc(c: ^Checker, node: ^Node, child: ^Node, context_flags: Context_Flags) -> ^Type {
	opening := node.data.(ast.Jsx_Element).opening
	attributes_type := get_apparent_type_of_contextual_type(c, opening.data.(ast.Jsx_Opening).attributes, context_flags)
	jsx_children_property_name, ok := get_jsx_element_children_property_name(c, get_jsx_namespace_at(c, node))
	if !(attributes_type != nil && !is_type_any(attributes_type) && ok && jsx_children_property_name != "") { return nil }
	real_children := get_semantic_jsx_children(c, jsx_children_of(node))
	child_index := -1
	for ch, i in real_children { if ch == child { child_index = i; break } }
	child_field_type := get_type_of_property_of_contextual_type(c, attributes_type, jsx_children_property_name)
	if child_field_type == nil { return nil }
	if len(real_children) == 1 { return child_field_type }
	Ctx :: struct { index: int }
	ctx := Ctx{child_index}
	return map_type(c, child_field_type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
		x := cast(^Ctx)data
		if is_array_like_type(c, t) { return get_indexed_access_type(c, t, get_number_literal_type(c, f64(x.index))) }
		return t
	}, &ctx, true)
}

get_contextual_type_for_jsx_expression :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type {
	expr_parent := node.parent
	if expr_parent.kind == .Jsx_Attribute || expr_parent.kind == .Jsx_Spread_Attribute { return get_contextual_type(c, node, context_flags) }
	if expr_parent.kind == .Jsx_Element { return get_contextual_type_for_child_jsx_expression(c, expr_parent, node, context_flags) }
	return nil
}

get_contextual_type_for_jsx_attribute :: proc(c: ^Checker, attribute: ^Node, context_flags: Context_Flags) -> ^Type {
	if attribute.kind == .Jsx_Attribute {
		attributes_type := get_apparent_type_of_contextual_type(c, attribute.parent, context_flags)
		if attributes_type == nil || is_type_any(attributes_type) { return nil }
		return get_type_of_property_of_contextual_type(c, attributes_type, get_escaped_text_of_jsx_attribute_name(c, attribute.data.(ast.Pair).first))
	}
	return get_contextual_type(c, attribute.parent, context_flags)
}

discriminate_contextual_type_by_jsx_attributes :: proc(c: ^Checker, node: ^Node, contextual_type: ^Type) -> ^Type {
	key := fmt.aprintf("D%d,%d", node_id(node), contextual_type.id, allocator = c.allocator)
	if t, ok := c.cached_types[key]; ok { return t }
	jsx_children_property_name, has_children_name := get_jsx_element_children_property_name(c, get_jsx_namespace_at(c, node))
	discriminators := make([dynamic]Discriminator, c.allocator)
	for p in ast.nodes(node.data.(ast.List_Node).list) {
		if p.symbol == nil || p.kind != .Jsx_Attribute { continue }
		init := p.data.(ast.Pair).second
		if !is_discriminant_property(c, contextual_type, p.symbol.escaped_name) { continue }
		if init != nil && !is_possibly_discriminant_value(init) { continue }
		if init == nil {
			append(&discriminators, Discriminator{discriminator_true, nil, p.symbol.escaped_name})
		} else {
			append(&discriminators, Discriminator{discriminator_context_free, init, p.symbol.escaped_name})
		}
	}
	for s in get_properties_of_type(c, contextual_type) {
		if .Optional not_in s.flags || node.symbol == nil || node.symbol.members == nil { continue }
		element := node.parent.parent
		if has_children_name && s.escaped_name == jsx_children_property_name && element.kind == .Jsx_Element && len(get_semantic_jsx_children(c, jsx_children_of(element))) > 0 { continue }
		if ast.symbol_table_get(node.symbol.members, s.escaped_name) == nil && is_discriminant_property(c, contextual_type, s.escaped_name) {
			append(&discriminators, Discriminator{discriminator_undefined, nil, s.escaped_name})
		}
	}
	result := discriminate_type_by_discriminable_items(c, contextual_type, discriminators[:], type_assignable_predicate)
	c.cached_types[key] = result
	return result
}

get_contextual_jsx_element_attributes_type :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type {
	if node.kind == .Jsx_Opening_Element && context_flags != CTX_Completions {
		index := find_contextual_node(c, node.parent, context_flags == CTX_None)
		if index >= 0 { return c.contextual_types[index] }
	}
	return get_contextual_type_for_argument_at_index(c, node, 0)
}

get_effective_first_argument_for_jsx_signature :: proc(c: ^Checker, signature: ^Signature, node: ^Node) -> ^Type {
	if node.kind == .Jsx_Opening_Fragment || get_jsx_reference_kind(c, node) != .Component {
		return get_jsx_props_type_from_call_signature(c, signature, node)
	}
	return get_jsx_props_type_from_class_type(c, signature, node)
}

get_jsx_props_type_from_call_signature :: proc(c: ^Checker, sig: ^Signature, ctx: ^Node) -> ^Type {
	props_type := get_type_of_first_parameter_of_signature_with_fallback(c, sig, c.unknown_type)
	props_type = get_jsx_managed_attributes_from_located_attributes(c, ctx, get_jsx_namespace_at(c, ctx), props_type)
	intrinsic_attribs := get_jsx_type(c, JSX_NAMES_INTRINSIC_ATTRIBUTES, ctx)
	if !is_error_type(c, intrinsic_attribs) { props_type = intersect_types(c, intrinsic_attribs, props_type) }
	return props_type
}

get_jsx_props_type_for_signature_from_member :: proc(c: ^Checker, sig: ^Signature, forced_lookup_location: string) -> ^Type {
	if len(sig.composite_signatures) > 0 {
		results := make([dynamic]^Type, c.allocator)
		for signature in sig.composite_signatures {
			instance := get_return_type_of_signature(c, signature)
			if is_type_any(instance) { return instance }
			prop_type := get_type_of_property_of_type(c, instance, forced_lookup_location)
			if prop_type == nil { return nil }
			append(&results, prop_type)
		}
		return get_intersection_type(c, results[:])
	}
	instance_type := get_return_type_of_signature(c, sig)
	return is_type_any(instance_type) ? instance_type : get_type_of_property_of_type(c, instance_type, forced_lookup_location)
}

get_static_type_of_referenced_jsx_constructor :: proc(c: ^Checker, ctx: ^Node) -> ^Type {
	if ctx.kind == .Jsx_Opening_Fragment { return get_jsx_fragment_type(c, ctx) }
	tag := jsx_tag_name(ctx)
	if is_jsx_intrinsic_tag_name(tag) {
		result := get_intrinsic_attributes_type_from_jsx_opening_like_element(c, ctx)
		return get_or_create_type_from_signature(c, create_signature_for_jsx_intrinsic(c, ctx, result))
	}
	tag_type := check_expression_cached(c, tag)
	if tag_type.flags & TF_String_Literal != 0 {
		result := get_intrinsic_attributes_type_from_string_literal_type(c, tag_type, ctx)
		if result == nil { return c.error_type }
		return get_or_create_type_from_signature(c, create_signature_for_jsx_intrinsic(c, ctx, result))
	}
	return tag_type
}

get_jsx_managed_attributes_from_located_attributes :: proc(c: ^Checker, ctx: ^Node, ns: ^Symbol, attributes_type: ^Type) -> ^Type {
	managed_sym := get_jsx_library_managed_attributes(c, ns)
	if managed_sym != nil {
		ctor_type := get_static_type_of_referenced_jsx_constructor(c, ctx)
		result := instantiate_alias_or_interface_with_defaults(c, managed_sym, ast.is_in_js_file(ctx), ctor_type, attributes_type)
		if result != nil { return result }
	}
	return attributes_type
}

get_jsx_props_type_from_class_type :: proc(c: ^Checker, sig: ^Signature, ctx: ^Node) -> ^Type {
	ns := get_jsx_namespace_at(c, ctx)
	forced_lookup_location, has_forced := get_jsx_element_properties_name(c, ns)
	attributes_type: ^Type
	if !has_forced {
		attributes_type = get_type_of_first_parameter_of_signature_with_fallback(c, sig, c.unknown_type)
	} else if forced_lookup_location == "" {
		attributes_type = get_return_type_of_signature(c, sig)
	} else {
		attributes_type = get_jsx_props_type_for_signature_from_member(c, sig, forced_lookup_location)
	}
	if attributes_type == nil {
		if has_forced && forced_lookup_location != "" && len(jsx_attributes_of(ctx)) > 0 {
			error(c, ctx, diag.JSX_element_class_does_not_support_attributes_because_it_does_not_have_a_0_property, ast.unescape_leading_underscores(forced_lookup_location))
		}
		return c.unknown_type
	}
	attributes_type = get_jsx_managed_attributes_from_located_attributes(c, ctx, ns, attributes_type)
	if is_type_any(attributes_type) { return attributes_type }
	apparent_attributes_type := attributes_type
	intrinsic_class_attribs := get_jsx_type(c, JSX_NAMES_INTRINSIC_CLASS_ATTRIBUTES, ctx)
	if !is_error_type(c, intrinsic_class_attribs) {
		type_params := get_local_type_parameters_of_class_or_interface_or_type_alias(c, intrinsic_class_attribs.symbol)
		host_class_type := get_return_type_of_signature(c, sig)
		library_managed_attribute_type: ^Type
		if len(type_params) > 0 {
			inferred_args := fill_missing_type_arguments(c, {host_class_type}, type_params, get_min_type_argument_count(c, type_params), ast.is_in_js_file(ctx))
			library_managed_attribute_type = instantiate_type(c, intrinsic_class_attribs, create_type_mapper(c, type_params, inferred_args))
		} else {
			library_managed_attribute_type = intrinsic_class_attribs
		}
		apparent_attributes_type = intersect_types(c, library_managed_attribute_type, apparent_attributes_type)
	}
	intrinsic_attribs := get_jsx_type(c, JSX_NAMES_INTRINSIC_ATTRIBUTES, ctx)
	if !is_error_type(c, intrinsic_attribs) {
		apparent_attributes_type = intersect_types(c, intrinsic_attribs, apparent_attributes_type)
	}
	return apparent_attributes_type
}

// ---------------------------------------------------------------------------
// Signature resolution

create_signature_for_jsx_intrinsic :: proc(c: ^Checker, node: ^Node, result: ^Type) -> ^Signature {
	namespace := get_jsx_namespace_at(c, node)
	exports := namespace != nil ? get_exports_of_symbol(c, namespace) : nil
	type_symbol := exports != nil ? get_symbol(c, exports, JSX_NAMES_ELEMENT, ast.SYMBOL_TYPE) : nil
	param_decl := new_synthetic_node(c, .Parameter, ast.Variable_Like{name = create_synthetic_identifier(c, "props")})
	params := new(ast.Node_List, c.allocator)
	params.pos, params.end = -1, -1
	params.nodes = make([]^Node, 1, c.allocator)
	params.nodes[0] = param_decl
	declaration := new_synthetic_node(c, .Function_Type, ast.Function_Like{parameters = params})
	param_decl.parent = declaration
	parameter_symbol := create_symbol(c, {.Function_Scoped_Variable}, "props")
	get_symbol_links(c, parameter_symbol).type = result
	ps := make([]^Symbol, 1, c.allocator)
	ps[0] = parameter_symbol
	return create_signature(c, declaration, nil, nil, ps, type_symbol != nil ? get_declared_type_of_symbol(c, type_symbol) : c.error_type, nil, 1, {})
}

get_jsx_fragment_type :: proc(c: ^Checker, node: ^Node) -> ^Type {
	source_file_links := get_node_links(c, ast.get_source_file_of_node(node).root)
	if source_file_links.jsx_fragment_type != nil { return source_file_links.jsx_fragment_type }
	jsx_fragment_factory_name := get_jsx_namespace(c, node)
	jsx := c.options.jsx.? or_else .None
	_, has_fragment_factory := c.options.jsx_fragment_factory.?
	should_resolve_factory_reference := (jsx == .React || has_fragment_factory) && jsx_fragment_factory_name != "null"
	if !should_resolve_factory_reference {
		source_file_links.jsx_fragment_type = c.any_type
		return c.any_type
	}
	should_module_ref_err := jsx != .Preserve && jsx != .React_Native
	jsx_factory_symbol := get_jsx_namespace_container_for_implicit_import(c, node)
	if jsx_factory_symbol == nil {
		jsx_factory_symbol = resolve_name(c, node, jsx_fragment_factory_name, should_module_ref_err ? ast.SYMBOL_VALUE : ast.SYMBOL_VALUE - ast.SYMBOL_ENUM,
			diag.Using_JSX_fragments_requires_fragment_factory_0_to_be_in_scope_but_it_could_not_be_found, true)
	}
	if jsx_factory_symbol == nil {
		source_file_links.jsx_fragment_type = c.error_type
		return c.error_type
	}
	if jsx_factory_symbol.escaped_name == REACT_NAMES_FRAGMENT {
		source_file_links.jsx_fragment_type = get_type_of_symbol(c, jsx_factory_symbol)
		return source_file_links.jsx_fragment_type
	}
	resolved_alias := .Alias not_in jsx_factory_symbol.flags ? jsx_factory_symbol : resolve_alias(c, jsx_factory_symbol)
	react_exports := get_exports_of_symbol(c, resolved_alias)
	type_symbol := react_exports != nil ? get_symbol(c, react_exports, REACT_NAMES_FRAGMENT, {.Block_Scoped_Variable}) : nil
	t := type_symbol != nil ? get_type_of_symbol(c, type_symbol) : nil
	source_file_links.jsx_fragment_type = t != nil ? t : c.error_type
	return source_file_links.jsx_fragment_type
}

resolve_jsx_opening_like_element :: proc(c: ^Checker, node: ^Node, candidates_out_array: ^[dynamic]^Signature, check_mode: Check_Mode) -> ^Signature {
	is_jsx_open_fragment := node.kind == .Jsx_Opening_Fragment
	expr_types: ^Type
	if !is_jsx_open_fragment {
		d := node.data.(ast.Jsx_Opening)
		if is_jsx_intrinsic_tag_name(d.tag_name) {
			result := get_intrinsic_attributes_type_from_jsx_opening_like_element(c, node)
			fake_signature := create_signature_for_jsx_intrinsic(c, node, result)
			check_type_assignable_to_and_optionally_elaborate(c, check_expression_with_contextual_type(c, d.attributes, get_effective_first_argument_for_jsx_signature(c, fake_signature, node), nil, CM_Normal), result, d.tag_name, d.attributes)
			if d.type_arguments != nil && len(d.type_arguments.nodes) > 0 {
				for ta in d.type_arguments.nodes { check_source_element(c, ta) }
				sf := ast.get_source_file_of_node(node)
				start, length := node_array_span(sf, d.type_arguments.pos, d.type_arguments.end)
				diagnostic_collection_add(&c.diagnostics, create_file_diagnostic(c, sf, start, length, diag.Expected_0_type_arguments_but_got_1, "0", itoa(len(d.type_arguments.nodes))))
			}
			return fake_signature
		}
		expr_types = check_expression(c, d.tag_name)
	} else {
		expr_types = get_jsx_fragment_type(c, node)
	}
	apparent_type := get_apparent_type(c, expr_types)
	if is_error_type(c, apparent_type) { return resolve_error_call(c, node) }
	signatures := get_uninstantiated_jsx_signatures_of_type(c, expr_types, node)
	if is_untyped_function_call(c, expr_types, apparent_type, len(signatures), 0) { return resolve_untyped_call(c, node) }
	if len(signatures) == 0 {
		if is_jsx_open_fragment {
			error(c, node, diag.JSX_element_type_0_does_not_have_any_construct_or_call_signatures, text_of_node(node))
		} else {
			tag := jsx_tag_name(node)
			error(c, tag, diag.JSX_element_type_0_does_not_have_any_construct_or_call_signatures, text_of_node(tag))
		}
		return resolve_error_call(c, node)
	}
	return resolve_call(c, node, signatures, candidates_out_array, check_mode, {})
}

infer_jsx_type_arguments :: proc(c: ^Checker, node: ^Node, signature: ^Signature, check_mode: Check_Mode, ctx: ^Inference_Context) -> []^Type {
	param_type := get_effective_first_argument_for_jsx_signature(c, signature, node)
	check_attr_type := check_expression_with_contextual_type(c, node.data.(ast.Jsx_Opening).attributes, param_type, ctx, check_mode)
	infer_types(c, ctx.inferences[:], check_attr_type, param_type)
	return get_inferred_types(c, ctx)
}

get_jsx_reference_kind :: proc(c: ^Checker, node: ^Node) -> Jsx_Reference_Kind {
	tag := jsx_tag_name(node)
	if is_jsx_intrinsic_tag_name(tag) { return .Mixed }
	tag_type := get_apparent_type(c, check_expression(c, tag))
	if len(get_signatures_of_type(c, tag_type, .Construct)) > 0 { return .Component }
	if len(get_signatures_of_type(c, tag_type, .Call)) > 0 { return .Function }
	return .Mixed
}

check_applicable_signature_for_jsx_call_like_element :: proc(c: ^Checker, node: ^Node, signature: ^Signature, relation: ^Relation, check_mode: Check_Mode, report_errors: bool,
	containing_message_chain: ^Message_Chain_Thunk, error_output_container: ^Error_Output_Container) -> bool {
	param_type := get_effective_first_argument_for_jsx_signature(c, signature, node)
	is_fragment := node.kind == .Jsx_Opening_Fragment
	attributes_type: ^Type
	if is_fragment {
		attributes_type = create_jsx_attributes_type_from_attributes_property(c, node)
	} else {
		attributes_type = check_expression_with_contextual_type(c, node.data.(ast.Jsx_Opening).attributes, param_type, nil, check_mode)
	}
	check_attributes_type := check_mode & CM_Skip_Context_Sensitive != 0 ? get_regular_type_of_object_literal(c, attributes_type) : attributes_type
	if !check_tag_name_does_not_expect_too_many_arguments(c, node, report_errors, error_output_container) { return false }
	error_node: ^Node
	if report_errors { error_node = is_fragment ? node : jsx_tag_name(node) }
	expr: ^Node
	if !is_fragment { expr = node.data.(ast.Jsx_Opening).attributes }
	return check_type_related_to_and_optionally_elaborate(c, check_attributes_type, param_type, relation, error_node, expr, nil, containing_message_chain, error_output_container)
}

@(private = "file")
check_tag_name_does_not_expect_too_many_arguments :: proc(c: ^Checker, node: ^Node, report_errors: bool, error_output_container: ^Error_Output_Container) -> bool {
	if get_jsx_namespace_container_for_implicit_import(c, node) != nil { return true }
	tag_type: ^Type
	if (node.kind == .Jsx_Opening_Element || node.kind == .Jsx_Self_Closing_Element) && !is_jsx_intrinsic_tag_name(jsx_tag_name(node)) {
		tag_type = check_expression(c, jsx_tag_name(node))
	}
	if tag_type == nil { return true }
	tag_call_signatures := get_signatures_of_type(c, tag_type, .Call)
	if len(tag_call_signatures) == 0 { return true }
	factory := get_jsx_factory_entity(c, node)
	if factory == nil { return true }
	factory_symbol := resolve_entity_name(c, factory, ast.SYMBOL_VALUE, true, false, node)
	if factory_symbol == nil { return true }
	factory_type := get_type_of_symbol(c, factory_symbol)
	call_signatures := get_signatures_of_type(c, factory_type, .Call)
	if len(call_signatures) == 0 { return true }
	has_first_param_signatures := false
	max_param_count := 0
	for sig in call_signatures {
		firstparam := get_type_at_position(c, sig, 0)
		signatures_of_param := get_signatures_of_type(c, firstparam, .Call)
		if len(signatures_of_param) == 0 { continue }
		for param_sig in signatures_of_param {
			has_first_param_signatures = true
			if has_effective_rest_parameter(c, param_sig) { return true }
			param_count := get_parameter_count(c, param_sig)
			if param_count > max_param_count { max_param_count = param_count }
		}
	}
	if !has_first_param_signatures { return true }
	absolute_min_arg_count := max(int)
	for tag_sig in tag_call_signatures {
		tag_required_arg_count := get_min_argument_count(c, tag_sig)
		if tag_required_arg_count < absolute_min_arg_count { absolute_min_arg_count = tag_required_arg_count }
	}
	if absolute_min_arg_count <= max_param_count { return true }
	if report_errors {
		tag_name := jsx_tag_name(node)
		d := create_diagnostic_for_node(c, tag_name, diag.Tag_0_expects_at_least_1_arguments_but_the_JSX_factory_2_provides_at_most_3,
			entity_name_to_string(tag_name), itoa(absolute_min_arg_count), entity_name_to_string(factory), itoa(max_param_count))
		tag_name_declaration: ^Node
		if s := get_symbol_at_location(c, tag_name); s != nil { tag_name_declaration = s.value_declaration }
		if tag_name_declaration != nil {
			add_related_info(d, create_diagnostic_for_node(c, tag_name_declaration, diag._0_is_declared_here, entity_name_to_string(tag_name)))
		}
		if error_output_container != nil && error_output_container.skip_logging {
			append(&error_output_container.errors, d)
		}
		if error_output_container == nil || !error_output_container.skip_logging {
			diagnostic_collection_add(&c.diagnostics, d)
		}
	}
	return false
}
