package checker

// Array and tuple types (checker.ts getTupleElementFlags .. getTypeFromOptionalTypeNode).

import "core:fmt"
import "core:strings"

import "../ast"
import diag "../diagnostics"

get_tuple_element_flags :: proc(node: ^Node) -> Element_Flags {
	#partial switch node.kind {
	case .Optional_Type:
		return EF_Optional
	case .Rest_Type:
		return get_rest_type_element_flags(node)
	case .Named_Tuple_Member:
		vl := node.data.(ast.Variable_Like)
		if vl.question_token != nil { return EF_Optional }
		if vl.dot_dot_dot_token != nil { return get_rest_type_element_flags(node) }
		return EF_Required
	}
	return EF_Required
}

get_rest_type_element_flags :: proc(node: ^Node) -> Element_Flags {
	type := node.kind == .Rest_Type ? node.data.(ast.Single).child : node.data.(ast.Variable_Like).type
	return get_array_element_type_node(type) != nil ? EF_Rest : EF_Variadic
}

// get_array_element_type_node: the element type node of `T[]`, `[...T[]]`
// or a parenthesized array type.
get_array_element_type_node :: proc(node: ^Node) -> ^Node {
	if node == nil { return nil }
	#partial switch node.kind {
	case .Parenthesized_Type:
		return get_array_element_type_node(node.data.(ast.Single).child)
	case .Tuple_Type:
		elements := node.data.(ast.List_Node).list
		if elements != nil && len(elements.nodes) == 1 {
			n := elements.nodes[0]
			if n.kind == .Rest_Type {
				return get_array_element_type_node(n.data.(ast.Single).child)
			}
			if n.kind == .Named_Tuple_Member && n.data.(ast.Variable_Like).dot_dot_dot_token != nil {
				return get_array_element_type_node(n.data.(ast.Variable_Like).type)
			}
		}
	case .Array_Type:
		return node.data.(ast.Single).child
	}
	return nil
}

get_array_or_tuple_target_type :: proc(c: ^Checker, node: ^Node) -> ^Type {
	readonly := is_readonly_type_operator(node.parent)
	element_type := get_array_element_type_node(node)
	if element_type != nil {
		return readonly ? c.global_readonly_array_type : c.global_array_type
	}
	elements := node.data.(ast.List_Node).list.nodes
	element_flags := make([]Element_Flags, len(elements), c.allocator)
	decls := make([]^Node, len(elements), c.allocator)
	for e, i in elements {
		element_flags[i] = get_tuple_element_flags(e)
		decls[i] = e.kind == .Named_Tuple_Member || e.kind == .Parameter ? e : nil
	}
	return get_tuple_target_type(c, element_flags, readonly, decls)
}

is_deferred_type_reference_node :: proc(c: ^Checker, node: ^Node, has_default_type_arguments := false) -> bool {
	if get_alias_symbol_for_type_node(c, node) != nil { return true }
	if !is_resolved_by_type_alias(node) { return false }
	#partial switch node.kind {
	case .Array_Type:
		return may_resolve_type_alias(c, node.data.(ast.Single).child)
	case .Tuple_Type:
		for e in node.data.(ast.List_Node).list.nodes { if may_resolve_type_alias(c, e) { return true } }
		return false
	}
	if has_default_type_arguments { return true }
	for a in type_arguments_of(node) { if may_resolve_type_alias(c, a) { return true } }
	return false
}

is_resolved_by_type_alias :: proc(node: ^Node) -> bool {
	parent := node.parent
	#partial switch parent.kind {
	case .Parenthesized_Type, .Named_Tuple_Member, .Type_Reference, .Union_Type, .Intersection_Type, .Indexed_Access_Type,
	     .Conditional_Type, .Type_Operator, .Array_Type, .Tuple_Type:
		return is_resolved_by_type_alias(parent)
	case .Type_Alias_Declaration:
		return true
	}
	return false
}

may_resolve_type_alias :: proc(c: ^Checker, node: ^Node) -> bool {
	#partial switch node.kind {
	case .Type_Reference:
		return .Type_Alias in resolve_type_reference_name(c, node, ast.SYMBOL_TYPE).flags
	case .Type_Query:
		return true
	case .Type_Operator:
		return node.data.(ast.Single).op != .Unique_Keyword && may_resolve_type_alias(c, node.data.(ast.Single).child)
	case .Parenthesized_Type, .Optional_Type:
		return may_resolve_type_alias(c, node.data.(ast.Single).child)
	case .Named_Tuple_Member:
		return may_resolve_type_alias(c, node.data.(ast.Variable_Like).type)
	case .Rest_Type:
		t := node.data.(ast.Single).child
		return t.kind != .Array_Type || may_resolve_type_alias(c, t.data.(ast.Single).child)
	case .Union_Type, .Intersection_Type:
		for t in node.data.(ast.List_Node).list.nodes { if may_resolve_type_alias(c, t) { return true } }
		return false
	case .Indexed_Access_Type:
		p := node.data.(ast.Pair)
		return may_resolve_type_alias(c, p.first) || may_resolve_type_alias(c, p.second)
	case .Conditional_Type:
		ct := node.data.(ast.Conditional_Type)
		return may_resolve_type_alias(c, ct.check_type) || may_resolve_type_alias(c, ct.extends_type) ||
			may_resolve_type_alias(c, ct.true_type) || may_resolve_type_alias(c, ct.false_type)
	}
	return false
}

get_type_from_array_or_tuple_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		target := get_array_or_tuple_target_type(c, node)
		if target == c.empty_generic_type {
			links.resolved_type = c.empty_object_type
		} else {
			has_variadic := false
			if node.kind == .Tuple_Type {
				for e in node.data.(ast.List_Node).list.nodes {
					if get_tuple_element_flags(e) & EF_Variadic != 0 { has_variadic = true; break }
				}
			}
			if !has_variadic && is_deferred_type_reference_node(c, node) {
				if node.kind == .Tuple_Type && ast.list_len(node.data.(ast.List_Node).list) == 0 {
					links.resolved_type = target
				} else {
					links.resolved_type = create_deferred_type_reference(c, target, node, nil)
				}
			} else {
				element_types: []^Type
				if node.kind == .Array_Type {
					element_types = make([]^Type, 1, c.allocator)
					element_types[0] = get_type_from_type_node(c, node.data.(ast.Single).child)
				} else {
					elements := node.data.(ast.List_Node).list.nodes
					element_types = make([]^Type, len(elements), c.allocator)
					for e, i in elements { element_types[i] = get_type_from_type_node(c, e) }
				}
				links.resolved_type = create_normalized_type_reference(c, target, element_types)
			}
		}
	}
	return links.resolved_type
}

is_readonly_type_operator :: proc(node: ^Node) -> bool {
	return node != nil && node.kind == .Type_Operator && node.data.(ast.Single).op == .Readonly_Keyword
}

create_tuple_type :: proc(c: ^Checker, element_types: []^Type, element_flags_in: []Element_Flags = nil, readonly := false, named_member_declarations: []^Node = nil) -> ^Type {
	element_flags := element_flags_in
	if element_flags == nil {
		element_flags = make([]Element_Flags, len(element_types), c.allocator)
		for &f in element_flags { f = EF_Required }
	}
	tuple_target := get_tuple_target_type(c, element_flags, readonly, named_member_declarations)
	if tuple_target == c.empty_generic_type { return c.empty_object_type }
	if len(element_types) > 0 { return create_normalized_type_reference(c, tuple_target, element_types) }
	return tuple_target
}

get_tuple_target_type :: proc(c: ^Checker, element_flags: []Element_Flags, readonly: bool, named_member_declarations: []^Node) -> ^Type {
	if len(element_flags) == 1 && element_flags[0] & EF_Rest != 0 {
		return readonly ? c.global_readonly_array_type : c.global_array_type
	}
	b := strings.builder_make(context.temp_allocator)
	for f, i in element_flags {
		if i > 0 { strings.write_byte(&b, ',') }
		strings.write_byte(&b, f & EF_Required != 0 ? '#' : f & EF_Optional != 0 ? '?' : f & EF_Rest != 0 ? '.' : '*')
	}
	if readonly { strings.write_byte(&b, 'R') }
	any_named := false
	for n in named_member_declarations { if n != nil { any_named = true; break } }
	if any_named {
		for n in named_member_declarations {
			strings.write_byte(&b, ',')
			if n != nil { strings.write_uint(&b, uint(node_id(n))) } else { strings.write_byte(&b, '_') }
		}
	}
	key := strings.to_string(b)
	type, ok := c.tuple_types[key]
	if !ok {
		type = create_tuple_target_type(c, element_flags, readonly, named_member_declarations)
		c.tuple_types[strings.clone(key, c.allocator)] = type
	}
	return type
}

create_tuple_target_type :: proc(c: ^Checker, element_flags_in: []Element_Flags, readonly: bool, named_member_declarations_in: []^Node) -> ^Type {
	element_flags := make([]Element_Flags, len(element_flags_in), c.allocator)
	copy(element_flags, element_flags_in)
	named_member_declarations: []^Node
	if named_member_declarations_in != nil {
		named_member_declarations = make([]^Node, len(named_member_declarations_in), c.allocator)
		copy(named_member_declarations, named_member_declarations_in)
	}
	arity := len(element_flags)
	min_length := 0
	for f in element_flags { if f & (EF_Required | EF_Variadic) != 0 { min_length += 1 } }
	type_parameters: []^Type
	properties := make([dynamic]^Symbol, c.allocator)
	combined_flags: Element_Flags
	if arity > 0 {
		type_parameters = make([]^Type, arity, c.allocator)
		for i in 0 ..< arity {
			type_parameter := create_type_parameter(c)
			type_parameters[i] = type_parameter
			flags := element_flags[i]
			combined_flags |= flags
			if combined_flags & EF_Variable == 0 {
				sf := Symbol_Flags{.Property}
				if flags & EF_Optional != 0 { sf += {.Optional} }
				property := create_symbol(c, sf, fmt.aprintf("%d", i, allocator = c.allocator), readonly ? CF_Readonly : 0)
				pl := get_symbol_links(c, property)
				pl.tuple_label_declaration = i < len(named_member_declarations) ? named_member_declarations[i] : nil
				pl.type = type_parameter
				append(&properties, property)
			}
		}
	}
	fixed_length := len(properties)
	length_symbol := create_symbol(c, {.Property}, "length", readonly ? CF_Readonly : 0)
	if combined_flags & EF_Variable != 0 {
		get_symbol_links(c, length_symbol).type = c.number_type
	} else {
		literal_types := make([dynamic]^Type, c.allocator)
		for i in min_length ..= arity { append(&literal_types, get_number_literal_type(c, f64(i))) }
		get_symbol_links(c, length_symbol).type = get_union_type(c, literal_types[:])
	}
	append(&properties, length_symbol)
	type := create_object_type(c, OF_Tuple | OF_Reference, nil)
	type.data = Interface_Data{}
	it := iface(type)
	it.type_parameters = type_parameters
	it.outer_type_parameters = nil
	it.local_type_parameters = type_parameters
	it.generic_instantiations = make(map[string]^Type, c.allocator)
	it.generic_instantiations[get_type_list_id(type_parameters)] = type
	it.target = type
	it.resolved_type_arguments = type_parameters
	it.resolved_type_arguments_set = true
	it.this_type = create_type_parameter(c)
	type_param(it.this_type).is_this_type = true
	type_param(it.this_type).constraint = type
	it.declared_properties = properties[:]
	it.declared_members_resolved = true
	tuple := new(Tuple_Info, c.allocator)
	tuple.element_flags = element_flags
	tuple.min_length = min_length
	tuple.fixed_length = fixed_length
	tuple.combined_flags = combined_flags
	tuple.readonly = readonly
	tuple.labeled_element_declarations = named_member_declarations
	it.tuple = tuple
	return type
}

tuple_has_rest_element :: proc(target: ^Type) -> bool {
	return iface(target).tuple.combined_flags & EF_Variable != 0
}

create_normalized_type_reference :: proc(c: ^Checker, target: ^Type, type_arguments: []^Type) -> ^Type {
	return target.object_flags & OF_Tuple != 0 ? create_normalized_tuple_type(c, target, type_arguments) : create_type_reference(c, target, type_arguments)
}

@(private = "file")
Tuple_Builder :: struct {
	types:        [dynamic]^Type,
	flags:        [dynamic]Element_Flags,
	declarations: [dynamic]^Node,
	last_required_index: int,
	first_rest_index: int,
	last_optional_or_rest_index: int,
}

@(private = "file")
tuple_add_element :: proc(c: ^Checker, b: ^Tuple_Builder, type: ^Type, flags: Element_Flags, declaration: ^Node) {
	if flags & EF_Required != 0 {
		b.last_required_index = len(b.flags)
	}
	if flags & EF_Rest != 0 && b.first_rest_index < 0 {
		b.first_rest_index = len(b.flags)
	}
	if flags & (EF_Optional | EF_Rest) != 0 {
		b.last_optional_or_rest_index = len(b.flags)
	}
	append(&b.types, flags & EF_Optional != 0 ? add_optionality(c, type, true) : type)
	append(&b.flags, flags)
	append(&b.declarations, declaration)
}

create_normalized_tuple_type :: proc(c: ^Checker, target: ^Type, element_types: []^Type) -> ^Type {
	tuple := iface(target).tuple
	if tuple.combined_flags & EF_Non_Required == 0 {
		return create_type_reference(c, target, element_types)
	}
	if tuple.combined_flags & EF_Variadic != 0 {
		union_index := -1
		for t, i in element_types {
			if tuple.element_flags[i] & EF_Variadic != 0 && t.flags & (TF_Never | TF_Union) != 0 { union_index = i; break }
		}
		if union_index >= 0 {
			check := make([]^Type, len(element_types), c.allocator)
			for t, i in element_types { check[i] = tuple.element_flags[i] & EF_Variadic != 0 ? t : c.unknown_type }
			if !check_cross_product_union(c, check) {
				return c.error_type
			}
			Ctx :: struct { target: ^Type, element_types: []^Type, index: int }
			ctx := Ctx{target, element_types, union_index}
			return map_type(c, element_types[union_index], proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
				x := cast(^Ctx)data
				replaced := make([]^Type, len(x.element_types), c.allocator)
				copy(replaced, x.element_types)
				replaced[x.index] = t
				return create_normalized_tuple_type(c, x.target, replaced)
			}, &ctx)
		}
	}
	b := Tuple_Builder{last_required_index = -1, first_rest_index = -1, last_optional_or_rest_index = -1}
	b.types = make([dynamic]^Type, c.allocator)
	b.flags = make([dynamic]Element_Flags, c.allocator)
	b.declarations = make([dynamic]^Node, c.allocator)
	label :: proc(tuple: ^Tuple_Info, i: int) -> ^Node {
		return i < len(tuple.labeled_element_declarations) ? tuple.labeled_element_declarations[i] : nil
	}
	for type, i in element_types {
		flags := tuple.element_flags[i]
		if flags & EF_Variadic != 0 {
			if type.flags & TF_Any != 0 {
				tuple_add_element(c, &b, type, EF_Rest, label(tuple, i))
			} else if type.flags & TF_Instantiable_Non_Primitive != 0 || is_generic_mapped_type(c, type) {
				tuple_add_element(c, &b, type, EF_Variadic, label(tuple, i))
			} else if is_tuple_type(type) {
				elements := get_element_types(c, type)
				if len(elements) + len(b.types) >= 10_000 {
					error(c, c.current_node, ast.is_part_of_type_node(c.current_node) ? diag.Type_produces_a_tuple_type_that_is_too_large_to_represent : diag.Expression_produces_a_tuple_type_that_is_too_large_to_represent)
					return c.error_type
				}
				tt := iface(type_target(type)).tuple
				for t, n in elements {
					tuple_add_element(c, &b, t, tt.element_flags[n], label(tt, n))
				}
			} else {
				t: ^Type
				if is_array_like_type(c, type) { t = get_index_type_of_type(c, type, c.number_type) }
				tuple_add_element(c, &b, t != nil ? t : c.error_type, EF_Rest, label(tuple, i))
			}
		} else {
			tuple_add_element(c, &b, type, flags, label(tuple, i))
		}
	}
	for i in 0 ..< b.last_required_index {
		if b.flags[i] & EF_Optional != 0 { b.flags[i] = EF_Required }
	}
	if b.first_rest_index >= 0 && b.first_rest_index < b.last_optional_or_rest_index {
		first, last := b.first_rest_index, b.last_optional_or_rest_index
		ts := make([]^Type, last - first + 1, c.allocator)
		for i in first ..= last {
			t := b.types[i]
			ts[i - first] = b.flags[i] & EF_Variadic != 0 ? get_indexed_access_type(c, t, c.number_type) : t
		}
		b.types[first] = get_union_type(c, ts)
		remove_range(&b.types, first + 1, last + 1)
		remove_range(&b.flags, first + 1, last + 1)
		remove_range(&b.declarations, first + 1, last + 1)
	}
	tuple_target := get_tuple_target_type(c, b.flags[:], tuple.readonly, b.declarations[:])
	if tuple_target == c.empty_generic_type { return c.empty_object_type }
	if len(b.flags) > 0 { return create_type_reference(c, tuple_target, b.types[:]) }
	return tuple_target
}

slice_tuple_type :: proc(c: ^Checker, type: ^Type, index: int, end_skip_count := 0) -> ^Type {
	target := type_target(type)
	tuple := iface(target).tuple
	end_index := get_type_reference_arity(type) - end_skip_count
	if index > tuple.fixed_length {
		r := get_rest_array_type_of_tuple_type(c, type)
		return r != nil ? r : create_tuple_type(c, nil)
	}
	// Array.prototype.slice semantics: negative indices count from the end, all clamp
	js_range :: proc(lo, hi, n: int) -> (int, int) {
		l := lo < 0 ? max(n + lo, 0) : min(lo, n)
		h := hi < 0 ? max(n + hi, 0) : min(hi, n)
		return l, max(h, l)
	}
	args := get_type_arguments(c, type)
	lo, hi := js_range(index, end_index, len(args))
	flo, fhi := js_range(index, end_index, len(tuple.element_flags))
	labels: []^Node
	if tuple.labeled_element_declarations != nil {
		llo, lhi := js_range(index, end_index, len(tuple.labeled_element_declarations))
		labels = tuple.labeled_element_declarations[llo:lhi]
	}
	return create_tuple_type(c, args[lo:hi], tuple.element_flags[flo:fhi], false, labels)
}

get_known_keys_of_tuple_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	tuple := iface(type_target(type)).tuple
	types := make([dynamic]^Type, c.allocator)
	for i in 0 ..< tuple.fixed_length {
		append(&types, get_string_literal_type(c, fmt.aprintf("%d", i, allocator = c.allocator)))
	}
	append(&types, get_index_type(c, tuple.readonly ? c.global_readonly_array_type : c.global_array_type))
	return get_union_type(c, types[:])
}

get_start_element_count :: proc(type: ^Type, flags: Element_Flags) -> int {
	ef := iface(type).tuple.element_flags
	for f, i in ef { if f & flags == 0 { return i } }
	return len(ef)
}

get_end_element_count :: proc(type: ^Type, flags: Element_Flags) -> int {
	ef := iface(type).tuple.element_flags
	last := -1
	for i := len(ef) - 1; i >= 0; i -= 1 { if ef[i] & flags == 0 { last = i; break } }
	return len(ef) - last - 1
}

get_total_fixed_element_count :: proc(type: ^Type) -> int {
	return iface(type).tuple.fixed_length + get_end_element_count(type, EF_Fixed)
}

get_element_types :: proc(c: ^Checker, type: ^Type) -> []^Type {
	type_arguments := get_type_arguments(c, type)
	arity := get_type_reference_arity(type)
	return len(type_arguments) == arity ? type_arguments : type_arguments[:arity]
}

get_type_from_optional_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	return add_optionality(c, get_type_from_type_node(c, node.data.(ast.Single).child), true)
}
