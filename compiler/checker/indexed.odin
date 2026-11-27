package checker

// Index types, template literal and string mapping types, and indexed
// access types (checker.ts createIndexType .. getTypeFromMappedTypeNode).

import "core:fmt"
import "core:strings"
import "core:unicode/utf8"

import "../ast"
import "../core"
import diag "../diagnostics"
import "../jsnum"

create_index_type :: proc(c: ^Checker, type: ^Type, index_flags: Index_Flags) -> ^Type {
	result := create_type(c, TF_Index)
	result.data = Index_Data{type = type, index_flags = index_flags}
	return result
}

create_origin_index_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	result := create_origin_type(c, TF_Index)
	result.data = Index_Data{type = type}
	return result
}

get_index_type_for_generic_type :: proc(c: ^Checker, type: ^Type, index_flags: Index_Flags) -> ^Type {
	if index_flags & IXF_Strings_Only != 0 {
		if type.resolved_string_index_type == nil { type.resolved_string_index_type = create_index_type(c, type, IXF_Strings_Only) }
		return type.resolved_string_index_type
	}
	if type.resolved_index_type == nil { type.resolved_index_type = create_index_type(c, type, IXF_None) }
	return type.resolved_index_type
}

@(private = "file")
Index_Mapped_Ctx :: struct {
	type:           ^Type,
	type_parameter: ^Type,
	name_type:      ^Type,
	key_types:      [dynamic]^Type,
}

@(private = "file")
index_mapped_add :: proc(c: ^Checker, x: ^Index_Mapped_Ctx, key_type: ^Type) {
	prop_name_type := key_type
	if x.name_type != nil {
		prop_name_type = instantiate_type(c, x.name_type, append_type_mapping(c, mapped_data(x.type).mapper, x.type_parameter, key_type))
	}
	append(&x.key_types, prop_name_type == c.string_type ? c.string_or_number_type : prop_name_type)
}

@(private = "file")
index_mapped_add_each :: proc(c: ^Checker, x: ^Index_Mapped_Ctx, type: ^Type) {
	if type.flags & TF_Union != 0 {
		for t in union_types(type) { index_mapped_add(c, x, t) }
	} else {
		index_mapped_add(c, x, type)
	}
}

get_index_type_for_mapped_type :: proc(c: ^Checker, type: ^Type, index_flags: Index_Flags) -> ^Type {
	md := mapped_data(type)
	x := Index_Mapped_Ctx{type = type}
	x.type_parameter = get_type_parameter_from_mapped_type(c, type)
	constraint_type := get_constraint_type_from_mapped_type(c, type)
	x.name_type = get_name_type_from_mapped_type(c, md.target != nil ? md.target : type)
	if x.name_type == nil && index_flags & IXF_No_Index_Signatures == 0 {
		return constraint_type
	}
	x.key_types = make([dynamic]^Type, c.allocator)
	if is_generic_index_type(c, constraint_type) {
		if is_mapped_type_with_keyof_constraint_declaration(type) {
			return get_index_type_for_generic_type(c, type, index_flags)
		}
		index_mapped_add_each(c, &x, constraint_type)
	} else if is_mapped_type_with_keyof_constraint_declaration(type) {
		modifiers_type := get_apparent_type(c, get_modifiers_type_from_mapped_type(c, type))
		strings_only := index_flags & IXF_Strings_Only != 0
		for prop in get_properties_of_type(c, modifiers_type) {
			index_mapped_add(c, &x, get_literal_type_from_property(c, prop, TF_String_Or_Number_Literal_Or_Unique))
		}
		if modifiers_type.flags & TF_Any != 0 {
			index_mapped_add(c, &x, c.string_type)
		} else {
			for info in get_index_infos_of_type(c, modifiers_type) {
				if !strings_only || info.key_type.flags & (TF_String | TF_Template_Literal) != 0 {
					index_mapped_add(c, &x, info.key_type)
				}
			}
		}
	} else {
		index_mapped_add_each(c, &x, get_lower_bound_of_key_type(c, constraint_type))
	}
	result := get_union_type(c, x.key_types[:])
	if index_flags & IXF_No_Index_Signatures != 0 {
		result = filter_type(c, result, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return t.flags & (TF_Any | TF_String) == 0 }, nil)
	}
	if result.flags & TF_Union != 0 && constraint_type.flags & TF_Union != 0 && get_type_list_id(union_types(result)) == get_type_list_id(union_types(constraint_type)) {
		return constraint_type
	}
	return result
}

has_distributive_name_type :: proc(c: ^Checker, mapped_type: ^Type) -> bool {
	type_variable := get_type_parameter_from_mapped_type(c, mapped_type)
	name_type := get_name_type_from_mapped_type(c, mapped_type)
	return is_distributive_for(name_type != nil ? name_type : type_variable, type_variable)
}

@(private = "file")
is_distributive_for :: proc(type: ^Type, type_variable: ^Type) -> bool {
	if type.flags & (TF_Any_Or_Unknown | TF_Primitive | TF_Never | TF_Type_Parameter | TF_Object | TF_Non_Primitive) != 0 { return true }
	if type.flags & TF_Conditional != 0 {
		cd := conditional_data(type)
		return cd.root.is_distributive && cd.check_type == type_variable
	}
	if type.flags & TF_Union_Or_Intersection != 0 {
		for t in union_types(type) { if !is_distributive_for(t, type_variable) { return false } }
		return true
	}
	if type.flags & TF_Template_Literal != 0 {
		for t in type.data.(Template_Literal_Data).types { if !is_distributive_for(t, type_variable) { return false } }
		return true
	}
	if type.flags & TF_Indexed_Access != 0 {
		ia := indexed_access_data(type)
		return is_distributive_for(ia.object_type, type_variable) && is_distributive_for(ia.index_type, type_variable)
	}
	if type.flags & TF_Substitution != 0 {
		sd := type.data.(Substitution_Data)
		return is_distributive_for(sd.base_type, type_variable) && is_distributive_for(sd.constraint, type_variable)
	}
	if type.flags & TF_String_Mapping != 0 {
		return is_distributive_for(type.data.(String_Mapping_Data).type, type_variable)
	}
	return false
}

get_literal_type_from_property_name :: proc(c: ^Checker, name: ^Node) -> ^Type {
	#partial switch name.kind {
	case .Private_Identifier:
		return c.never_type
	case .Numeric_Literal:
		return get_regular_type_of_literal_type(c, check_expression(c, name))
	case .Computed_Property_Name:
		return get_regular_type_of_literal_type(c, check_computed_property_name(c, name))
	}
	property_name, ok := get_property_name_for_property_name_node(name)
	if ok {
		return get_string_literal_type(c, ast.unescape_leading_underscores(property_name))
	}
	if ast.is_expression_node(name) {
		return get_regular_type_of_literal_type(c, check_expression(c, name))
	}
	return c.never_type
}

get_literal_type_from_property :: proc(c: ^Checker, prop: ^Symbol, include: Type_Flags, include_non_public := false) -> ^Type {
	if include_non_public || get_declaration_modifier_flags_from_symbol(c, prop) & ast.MODIFIER_NON_PUBLIC_ACCESSIBILITY == {} {
		type := get_symbol_links(c, get_late_bound_symbol(c, prop)).name_type
		if type == nil {
			name := ast.get_name_of_declaration(prop.value_declaration)
			if prop.escaped_name == ast.NAME_DEFAULT {
				type = get_string_literal_type(c, "default")
			} else {
				if name != nil { type = get_literal_type_from_property_name(c, name) }
				if type == nil && !is_known_symbol(prop) { type = get_string_literal_type(c, ast.symbol_name(prop)) }
			}
		}
		if type != nil && type.flags & include != 0 { return type }
	}
	return c.never_type
}

is_key_type_included :: proc(key_type: ^Type, include: Type_Flags) -> bool {
	if key_type.flags & include != 0 { return true }
	if key_type.flags & TF_Intersection != 0 {
		for t in union_types(key_type) { if is_key_type_included(t, include) { return true } }
	}
	return false
}

get_literal_type_from_properties :: proc(c: ^Checker, type: ^Type, include: Type_Flags, include_origin: bool) -> ^Type {
	origin: ^Type
	if include_origin && (get_object_flags(type) & (OF_Class_Or_Interface | OF_Reference) != 0 || type.alias_symbol != nil) {
		origin = create_origin_index_type(c, type)
	}
	types := make([dynamic]^Type, c.allocator)
	for prop in get_properties_of_type(c, type) {
		append(&types, get_literal_type_from_property(c, prop, include))
	}
	for info in get_index_infos_of_type(c, type) {
		if info != c.enum_number_index_info && is_key_type_included(info.key_type, include) {
			append(&types, info.key_type == c.string_type && include & TF_Number != 0 ? c.string_or_number_type : info.key_type)
		} else {
			append(&types, c.never_type)
		}
	}
	return get_union_type(c, types[:], .Literal, nil, nil, origin)
}

should_defer_index_type :: proc(c: ^Checker, type: ^Type, index_flags := IXF_None) -> bool {
	if type.flags & TF_Instantiable_Non_Primitive != 0 || is_generic_tuple_type(c, type) { return true }
	if is_generic_mapped_type(c, type) && (!has_distributive_name_type(c, type) || get_mapped_type_name_type_kind(c, type) == .Remapping) { return true }
	if type.flags & TF_Union != 0 && index_flags & IXF_No_Reducible_Check == 0 && is_generic_reducible_type(c, type) { return true }
	if type.flags & TF_Intersection != 0 && maybe_type_of_kind(type, TF_Instantiable) {
		for t in union_types(type) { if is_empty_anonymous_object_type(c, t) { return true } }
	}
	return false
}

get_index_type :: proc(c: ^Checker, type_in: ^Type, index_flags := IXF_None) -> ^Type {
	type := get_reduced_type(c, type_in)
	if is_no_infer_type(type) {
		return get_no_infer_type(c, get_index_type(c, type.data.(Substitution_Data).base_type, index_flags))
	}
	if should_defer_index_type(c, type, index_flags) {
		return get_index_type_for_generic_type(c, type, index_flags)
	}
	if type.flags & TF_Union_Or_Intersection != 0 {
		ts := union_types(type)
		mapped := make([]^Type, len(ts), c.allocator)
		for t, i in ts { mapped[i] = get_index_type(c, t, index_flags) }
		return type.flags & TF_Union != 0 ? get_intersection_type(c, mapped) : get_union_type(c, mapped)
	}
	if get_object_flags(type) & OF_Mapped != 0 { return get_index_type_for_mapped_type(c, type, index_flags) }
	if type == c.wildcard_type { return c.wildcard_type }
	if type.flags & TF_Unknown != 0 { return c.never_type }
	if type.flags & (TF_Any | TF_Never) != 0 { return c.string_number_symbol_type }
	include := (index_flags & IXF_No_Index_Signatures != 0 ? TF_String_Literal : TF_String_Like) | (index_flags & IXF_Strings_Only != 0 ? 0 : TF_Number_Like | TF_ES_Symbol_Like)
	return get_literal_type_from_properties(c, type, include, index_flags == IXF_None)
}

get_extract_string_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	extract_type_alias := get_global_extract_symbol(c)
	return extract_type_alias != nil ? get_type_alias_instantiation(c, extract_type_alias, {type, c.string_type}) : c.string_type
}

get_index_type_or_string :: proc(c: ^Checker, type: ^Type) -> ^Type {
	index_type := get_extract_string_type(c, get_index_type(c, type))
	return index_type.flags & TF_Never != 0 ? c.string_type : index_type
}

get_type_from_type_operator_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		s := node.data.(ast.Single)
		#partial switch s.op {
		case .Key_Of_Keyword:
			links.resolved_type = get_index_type(c, get_type_from_type_node(c, s.child))
		case .Unique_Keyword:
			links.resolved_type = s.child.kind == .Symbol_Keyword ? get_es_symbol_like_type_for_node(c, walk_up_parenthesized_types(node.parent)) : c.error_type
		case .Readonly_Keyword:
			links.resolved_type = get_type_from_type_node(c, s.child)
		case:
			links.resolved_type = c.error_type
		}
	}
	return links.resolved_type
}

get_type_from_template_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		t := node.data.(ast.Template)
		spans := t.spans != nil ? t.spans.nodes : nil
		texts := make([]string, len(spans) + 1, c.allocator)
		types := make([]^Type, len(spans), c.allocator)
		texts[0] = t.head.data.(ast.Literal).text
		for span, i in spans {
			p := span.data.(ast.Pair)
			texts[i + 1] = p.second.data.(ast.Literal).text
			types[i] = get_type_from_type_node(c, p.first)
		}
		links.resolved_type = get_template_literal_type(c, texts, types)
	}
	return links.resolved_type
}

@(private = "file")
Template_Builder :: struct {
	new_types: [dynamic]^Type,
	new_texts: [dynamic]string,
	text:      strings.Builder,
}

@(private = "file")
template_add_spans :: proc(c: ^Checker, b: ^Template_Builder, texts: []string, types: []^Type) -> bool {
	for t, i in types {
		if t.flags & (TF_Literal | TF_Null | TF_Undefined) != 0 {
			s, _ := get_template_string_for_type(t)
			strings.write_string(&b.text, s)
			strings.write_string(&b.text, texts[i + 1])
		} else if t.flags & TF_Template_Literal != 0 {
			tl := t.data.(Template_Literal_Data)
			strings.write_string(&b.text, tl.texts[0])
			if !template_add_spans(c, b, tl.texts, tl.types) { return false }
			strings.write_string(&b.text, texts[i + 1])
		} else if is_generic_index_type(c, t) || is_pattern_literal_placeholder_type(c, t) {
			append(&b.new_types, t)
			append(&b.new_texts, strings.clone(strings.to_string(b.text), c.allocator))
			strings.builder_reset(&b.text)
			strings.write_string(&b.text, texts[i + 1])
		} else {
			return false
		}
	}
	return true
}

get_template_literal_type :: proc(c: ^Checker, texts: []string, types: []^Type) -> ^Type {
	union_index := -1
	for t, i in types { if t.flags & (TF_Never | TF_Union) != 0 { union_index = i; break } }
	if union_index >= 0 {
		if !check_cross_product_union(c, types) { return c.error_type }
		Ctx :: struct { texts: []string, types: []^Type, index: int }
		ctx := Ctx{texts, types, union_index}
		return map_type(c, types[union_index], proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
			x := cast(^Ctx)data
			replaced := make([]^Type, len(x.types), c.allocator)
			copy(replaced, x.types)
			replaced[x.index] = t
			return get_template_literal_type(c, x.texts, replaced)
		}, &ctx)
	}
	for t in types { if t == c.wildcard_type { return c.wildcard_type } }
	b := Template_Builder{}
	b.new_types = make([dynamic]^Type, c.allocator)
	b.new_texts = make([dynamic]string, c.allocator)
	b.text = strings.builder_make(context.temp_allocator)
	strings.write_string(&b.text, texts[0])
	if !template_add_spans(c, &b, texts, types) { return c.string_type }
	if len(b.new_types) == 0 { return get_string_literal_type(c, strings.clone(strings.to_string(b.text), c.allocator)) }
	append(&b.new_texts, strings.clone(strings.to_string(b.text), c.allocator))
	all_empty := true
	for t in b.new_texts { if t != "" { all_empty = false; break } }
	if all_empty {
		all_string := true
		for t in b.new_types { if t.flags & TF_String == 0 { all_string = false; break } }
		if all_string { return c.string_type }
		if len(b.new_types) == 1 && is_pattern_literal_type(c, b.new_types[0]) { return b.new_types[0] }
	}
	idb := strings.builder_make(context.temp_allocator)
	strings.write_string(&idb, get_type_list_id(b.new_types[:]))
	strings.write_byte(&idb, '|')
	for t, i in b.new_texts {
		if i > 0 { strings.write_byte(&idb, ',') }
		strings.write_int(&idb, len(t))
	}
	strings.write_byte(&idb, '|')
	for t in b.new_texts { strings.write_string(&idb, t) }
	id := strings.to_string(idb)
	type, ok := c.template_literal_types[id]
	if !ok {
		type = create_template_literal_type(c, b.new_texts[:], b.new_types[:])
		c.template_literal_types[strings.clone(id, c.allocator)] = type
	}
	return type
}

get_template_string_for_type :: proc(type: ^Type) -> (string, bool) {
	if type.flags & TF_String_Literal != 0 { return type.data.(Literal_Data).value.(string), true }
	if type.flags & TF_Number_Literal != 0 { return jsnum.to_string(type.data.(Literal_Data).value.(f64)), true }
	if type.flags & TF_BigInt_Literal != 0 { return pseudo_big_int_to_string(type.data.(Literal_Data).value.(Pseudo_Big_Int)), true }
	if type.flags & (TF_Boolean_Literal | TF_Nullable) != 0 { return intrinsic_name(type), true }
	return "", false
}

pseudo_big_int_to_string :: proc(v: Pseudo_Big_Int) -> string {
	return v.negative && v.base10_value != "0" ? concat("-", v.base10_value) : v.base10_value
}

create_template_literal_type :: proc(c: ^Checker, texts: []string, types: []^Type) -> ^Type {
	type := create_type(c, TF_Template_Literal)
	type.data = Template_Literal_Data{texts = texts, types = types}
	return type
}

get_string_mapping_type :: proc(c: ^Checker, symbol: ^Symbol, type: ^Type) -> ^Type {
	if type.flags & (TF_Union | TF_Never) != 0 {
		return map_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type { return get_string_mapping_type(c, cast(^Symbol)data, t) }, symbol)
	}
	if type.flags & TF_String_Literal != 0 {
		return get_string_literal_type(c, apply_string_mapping(c, symbol, type.data.(Literal_Data).value.(string)))
	}
	if type.flags & TF_Template_Literal != 0 {
		tl := type.data.(Template_Literal_Data)
		texts, types := apply_template_string_mapping(c, symbol, tl.texts, tl.types)
		return get_template_literal_type(c, texts, types)
	}
	if type.flags & TF_String_Mapping != 0 && symbol == type.symbol { return type }
	if type.flags & (TF_Any | TF_String | TF_String_Mapping) != 0 || is_generic_index_type(c, type) {
		return get_string_mapping_type_for_generic_type(c, symbol, type)
	}
	if is_pattern_literal_placeholder_type(c, type) {
		return get_string_mapping_type_for_generic_type(c, symbol, get_template_literal_type(c, {"", ""}, {type}))
	}
	return type
}

@(private = "file")
map_first_rune :: proc(c: ^Checker, s: string, upper: bool) -> string {
	if s == "" { return s }
	r, size := utf8.decode_rune_in_string(s)
	first := utf8.runes_to_string({r}, context.temp_allocator)
	first = upper ? strings.to_upper(first, context.temp_allocator) : strings.to_lower(first, context.temp_allocator)
	return strings.concatenate({first, s[size:]}, c.allocator)
}

apply_string_mapping :: proc(c: ^Checker, symbol: ^Symbol, str: string) -> string {
	kind, ok := intrinsic_type_kind(symbol.escaped_name)
	if !ok { return str }
	#partial switch kind {
	case .Uppercase: return strings.to_upper(str, c.allocator)
	case .Lowercase: return strings.to_lower(str, c.allocator)
	case .Capitalize: return map_first_rune(c, str, true)
	case .Uncapitalize: return map_first_rune(c, str, false)
	}
	return str
}

apply_template_string_mapping :: proc(c: ^Checker, symbol: ^Symbol, texts: []string, types: []^Type) -> ([]string, []^Type) {
	kind, ok := intrinsic_type_kind(symbol.escaped_name)
	if !ok { return texts, types }
	#partial switch kind {
	case .Uppercase, .Lowercase:
		new_texts := make([]string, len(texts), c.allocator)
		for t, i in texts { new_texts[i] = kind == .Uppercase ? strings.to_upper(t, c.allocator) : strings.to_lower(t, c.allocator) }
		new_types := make([]^Type, len(types), c.allocator)
		for t, i in types { new_types[i] = get_string_mapping_type(c, symbol, t) }
		return new_texts, new_types
	case .Capitalize, .Uncapitalize:
		if texts[0] == "" {
			new_types := make([]^Type, len(types), c.allocator)
			copy(new_types, types)
			new_types[0] = get_string_mapping_type(c, symbol, types[0])
			return texts, new_types
		}
		new_texts := make([]string, len(texts), c.allocator)
		copy(new_texts, texts)
		new_texts[0] = map_first_rune(c, texts[0], kind == .Capitalize)
		return new_texts, types
	}
	return texts, types
}

get_string_mapping_type_for_generic_type :: proc(c: ^Checker, symbol: ^Symbol, type: ^Type) -> ^Type {
	id := fmt.tprintf("%d,%d", symbol_id(symbol), type.id)
	result, ok := c.string_mapping_types[id]
	if !ok {
		result = create_string_mapping_type(c, symbol, type)
		c.string_mapping_types[strings.clone(id, c.allocator)] = result
	}
	return result
}

create_string_mapping_type :: proc(c: ^Checker, symbol: ^Symbol, type: ^Type) -> ^Type {
	result := create_type_with_symbol(c, TF_String_Mapping, symbol)
	result.data = String_Mapping_Data{type = type}
	return result
}

create_indexed_access_type :: proc(c: ^Checker, object_type, index_type: ^Type, access_flags: Access_Flags, alias_symbol: ^Symbol, alias_type_arguments: []^Type) -> ^Type {
	type := create_type(c, TF_Indexed_Access)
	type.data = Indexed_Access_Data{object_type = object_type, index_type = index_type, access_flags = access_flags}
	type.alias_symbol = alias_symbol
	type.alias_type_arguments = alias_type_arguments
	return type
}

is_js_literal_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if c.no_implicit_any { return false }
	if get_object_flags(type) & OF_JS_Literal != 0 { return true }
	if type.flags & TF_Union != 0 {
		for t in union_types(type) { if !is_js_literal_type(c, t) { return false } }
		return true
	}
	if type.flags & TF_Intersection != 0 {
		for t in union_types(type) { if is_js_literal_type(c, t) { return true } }
		return false
	}
	if type.flags & TF_Instantiable != 0 {
		constraint := get_resolved_base_constraint(c, type)
		return constraint != type && is_js_literal_type(c, constraint)
	}
	return false
}

is_type_usable_as_property_name :: proc(type: ^Type) -> bool {
	return type.flags & TF_String_Or_Number_Literal_Or_Unique != 0
}

get_property_name_from_type :: proc(type: ^Type) -> string {
	if type.flags & TF_Unique_ES_Symbol != 0 { return type.data.(Unique_Symbol_Data).escaped_name }
	if type.flags & TF_String_Literal != 0 { return ast.escape_leading_underscores(type.data.(Literal_Data).value.(string)) }
	if type.flags & TF_Number_Literal != 0 { return ast.escape_leading_underscores(jsnum.to_string(type.data.(Literal_Data).value.(f64))) }
	panic("get_property_name_from_type: not a property name type")
}

is_known_symbol :: proc(symbol: ^Symbol) -> bool {
	return strings.has_prefix(symbol.escaped_name, "__@")
}

get_property_name_for_property_name_node :: proc(name: ^Node) -> (string, bool) {
	#partial switch name.kind {
	case .Identifier, .Private_Identifier:
		return escaped_text_of(name), true
	case .String_Literal, .No_Substitution_Template_Literal, .Numeric_Literal, .Big_Int_Literal:
		return ast.escape_leading_underscores(name.data.(ast.Literal).text), true
	case .Computed_Property_Name:
		e := name.data.(ast.Single).child
		if ast.is_string_or_numeric_literal_like(e) {
			return ast.escape_leading_underscores(e.data.(ast.Literal).text), true
		}
		if e.kind == .Prefix_Unary_Expression {
			u := e.data.(ast.Single)
			if (u.op == .Minus_Token || u.op == .Plus_Token) && u.child.kind == .Numeric_Literal {
				text := u.child.data.(ast.Literal).text
				return u.op == .Minus_Token ? concat("-", text) : text, true
			}
		}
		return "", false
	case .Jsx_Namespaced_Name:
		p := name.data.(ast.Pair)
		return concat(escaped_text_of(p.first), ":", ast.identifier_text(p.second)), true
	}
	return "", false
}

get_declaration_modifier_flags_from_symbol :: proc(c: ^Checker, s: ^Symbol, is_write := false) -> ast.Modifier_Flags {
	if s.value_declaration != nil {
		declaration: ^Node
		if is_write {
			for d in s.declarations { if d.kind == .Set_Accessor { declaration = d; break } }
		}
		if declaration == nil && .Get_Accessor in s.flags {
			for d in s.declarations { if d.kind == .Get_Accessor { declaration = d; break } }
		}
		if declaration == nil { declaration = s.value_declaration }
		flags := ast.get_combined_modifier_flags(declaration)
		return s.parent != nil && .Class in s.parent.flags ? flags : flags - ast.MODIFIER_ACCESSIBILITY
	}
	check_flags := get_check_flags(s)
	if check_flags & CF_Synthetic != 0 {
		result: ast.Modifier_Flags
		if check_flags & CF_Contains_Private != 0 {
			result = {.Private}
		} else if check_flags & CF_Contains_Public != 0 {
			result = {.Public}
		} else {
			result = {.Protected}
		}
		if check_flags & CF_Contains_Static != 0 { result += {.Static} }
		return result
	}
	if .Prototype in s.flags { return {.Public, .Static} }
	return {}
}

get_property_name_from_index :: proc(index_type: ^Type, access_node: ^Node) -> (string, bool) {
	if is_type_usable_as_property_name(index_type) { return get_property_name_from_type(index_type), true }
	if access_node != nil && ast.is_property_name(access_node) { return get_property_name_for_property_name_node(access_node) }
	return "", false
}

is_uncalled_function_reference :: proc(c: ^Checker, node: ^Node, symbol: ^Symbol) -> bool {
	if symbol.flags & {.Function, .Method} != {} {
		parent := node.parent
		for p := node.parent; p != nil; p = p.parent {
			if !ast.is_access_expression(p) { parent = p; break }
		}
		if ast.is_call_like_expression(parent) {
			return ast.is_call_or_new_expression(parent) && node.kind == .Identifier && has_matching_argument(c, parent, node)
		}
		for d in symbol.declarations {
			if ast.is_function_like(d) && !is_deprecated_declaration(c, d) { return false }
		}
	}
	return true
}

get_index_node_for_access_expression :: proc(access_node: ^Node) -> ^Node {
	#partial switch access_node.kind {
	case .Element_Access_Expression: return access_node.data.(ast.Access).name
	case .Indexed_Access_Type: return access_node.data.(ast.Pair).second
	case .Computed_Property_Name: return access_node.data.(ast.Single).child
	}
	return access_node
}

@(private = "file")
error_if_writing_to_readonly_index :: proc(c: ^Checker, index_info: ^Index_Info, access_expression: ^Node, object_type: ^Type) {
	if index_info != nil && index_info.is_readonly && access_expression != nil && (ast.is_assignment_target(access_expression) || is_delete_target(access_expression)) {
		error(c, access_expression, diag.Index_signature_in_type_0_only_permits_reading, type_to_string(c, object_type))
	}
}

get_property_type_for_index_type :: proc(c: ^Checker, original_object_type, object_type, index_type, full_index_type: ^Type, access_node: ^Node, access_flags: Access_Flags) -> ^Type {
	access_expression := access_node != nil && access_node.kind == .Element_Access_Expression ? access_node : nil
	prop_name: string
	has_prop_name := false
	if !(access_node != nil && access_node.kind == .Private_Identifier) {
		prop_name, has_prop_name = get_property_name_from_index(index_type, access_node)
	}
	if has_prop_name {
		if access_flags & AF_Contextual != 0 {
			t := get_type_of_property_of_contextual_type(c, object_type, prop_name)
			return t != nil ? t : c.any_type
		}
		prop := get_property_of_type(c, object_type, prop_name)
		if prop != nil {
			if access_flags & AF_Report_Deprecated != 0 && access_node != nil && len(prop.declarations) > 0 && is_deprecated_symbol(c, prop) && is_uncalled_function_reference(c, access_node, prop) {
				deprecated_node: ^Node
				if access_expression != nil {
					deprecated_node = access_expression.data.(ast.Access).name
				} else if access_node.kind == .Indexed_Access_Type {
					deprecated_node = access_node.data.(ast.Pair).second
				} else {
					deprecated_node = access_node
				}
				add_deprecated_suggestion(c, deprecated_node, prop.declarations, prop_name)
			}
			if access_expression != nil {
				ae := access_expression.data.(ast.Access)
				mark_property_as_referenced(c, prop, access_expression, is_self_type_access(c, ae.expression, object_type.symbol))
				if is_assignment_to_readonly_entity(c, access_expression, prop, ast.get_assignment_target_kind(access_expression)) {
					error(c, ae.name, diag.Cannot_assign_to_0_because_it_is_a_read_only_property, symbol_to_string(c, prop))
					return nil
				}
				if access_flags & AF_Cache_Symbol != 0 {
					get_node_links(c, access_node).resolved_symbol = prop
				}
				if is_this_property_access_in_constructor(c, access_expression, prop) {
					return c.auto_type
				}
			}
			prop_type := access_flags & AF_Writing != 0 ? get_write_type_of_symbol(c, prop) : get_type_of_symbol(c, prop)
			if access_expression != nil && ast.get_assignment_target_kind(access_expression) != .Definite {
				return get_flow_type_of_reference(c, access_expression, prop_type)
			}
			if access_node != nil && access_node.kind == .Indexed_Access_Type && contains_missing_type(c, prop_type) {
				return get_union_type(c, {prop_type, c.undefined_type})
			}
			return prop_type
		}
		if every_type(c, object_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_tuple_type(t) }, nil) && is_numeric_literal_name(prop_name) {
			index := string_to_number(prop_name)
			if access_node != nil && every_type(c, object_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return iface(type_target(t)).tuple.combined_flags & EF_Variable == 0 }, nil) && access_flags & AF_Allow_Missing == 0 {
				index_node := get_index_node_for_access_expression(access_node)
				if is_tuple_type(object_type) {
					if index < 0 {
						error(c, index_node, diag.A_tuple_type_cannot_be_indexed_with_a_negative_value)
						return c.undefined_type
					}
					error(c, index_node, diag.Tuple_type_0_of_length_1_has_no_element_at_index_2, type_to_string(c, object_type), fmt.aprintf("%d", get_type_reference_arity(object_type)), ast.unescape_leading_underscores(prop_name))
				} else {
					error(c, index_node, diag.Property_0_does_not_exist_on_type_1, ast.unescape_leading_underscores(prop_name), type_to_string(c, object_type))
				}
			}
			if index >= 0 {
				error_if_writing_to_readonly_index(c, get_index_info_of_type(c, object_type, c.number_type), access_expression, object_type)
				return get_tuple_element_type_out_of_start_count(c, object_type, int(index), access_flags & AF_Include_Undefined != 0 ? c.missing_type : nil)
			}
		}
	}
	if index_type.flags & TF_Nullable == 0 && is_type_assignable_to_kind(c, index_type, TF_String_Like | TF_Number_Like | TF_ES_Symbol_Like) {
		if object_type.flags & (TF_Any | TF_Never) != 0 { return object_type }
		index_info := get_applicable_index_info(c, object_type, index_type)
		if index_info == nil { index_info = get_index_info_of_type(c, object_type, c.string_type) }
		if index_info != nil {
			if access_flags & AF_No_Index_Signatures != 0 && index_info.key_type != c.number_type {
				if access_expression != nil {
					if access_flags & AF_Writing != 0 {
						error(c, access_expression, diag.Type_0_is_generic_and_can_only_be_indexed_for_reading, type_to_string(c, original_object_type))
					} else {
						error(c, access_expression, diag.Type_0_cannot_be_used_to_index_type_1, type_to_string(c, index_type), type_to_string(c, original_object_type))
					}
				}
				return nil
			}
			if access_node != nil && index_info.key_type == c.string_type && !is_type_assignable_to_kind(c, index_type, TF_String | TF_Number) {
				index_node := get_index_node_for_access_expression(access_node)
				error(c, index_node, diag.Type_0_cannot_be_used_as_an_index_type, type_to_string(c, index_type))
				return access_flags & AF_Include_Undefined != 0 ? get_union_type(c, {index_info.type, c.missing_type}) : index_info.type
			}
			error_if_writing_to_readonly_index(c, index_info, access_expression, object_type)
			if access_flags & AF_Include_Undefined != 0 &&
			   !(object_type.symbol != nil && object_type.symbol.flags & {.Regular_Enum, .Const_Enum} != {} &&
				   (index_type.symbol != nil && index_type.flags & TF_Enum_Literal != 0 && get_parent_of_symbol(c, index_type.symbol) == object_type.symbol)) {
				return get_union_type(c, {index_info.type, c.missing_type})
			}
			return index_info.type
		}
		if index_type.flags & TF_Never != 0 { return c.never_type }
		if is_js_literal_type(c, object_type) { return c.any_type }
		if access_expression != nil && !is_const_enum_object_type(c, object_type) {
			ae := access_expression.data.(ast.Access)
			if is_object_literal_type(object_type) {
				if c.no_implicit_any && index_type.flags & (TF_String_Literal | TF_Number_Literal) != 0 {
					s, _ := get_template_string_for_type(index_type)
					diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node(c, access_expression, diag.Property_0_does_not_exist_on_type_1, s, type_to_string(c, object_type)))
					return c.undefined_type
				} else if index_type.flags & (TF_Number | TF_String) != 0 {
					props := object_type.resolved.properties
					types := make([]^Type, len(props) + 1, c.allocator)
					for p, i in props { types[i] = get_type_of_symbol(c, p) }
					types[len(props)] = c.undefined_type
					return get_union_type(c, types)
				}
			}
			global_this_member: ^Symbol
			if object_type.symbol == c.global_this_symbol && has_prop_name {
				global_this_member = ast.symbol_table_get(c.global_this_symbol.exports, prop_name)
			}
			if global_this_member != nil && global_this_member.flags & ast.SYMBOL_BLOCK_SCOPED != {} {
				error(c, access_expression, diag.Property_0_does_not_exist_on_type_1, ast.unescape_leading_underscores(prop_name), type_to_string(c, object_type))
			} else if c.no_implicit_any && access_flags & AF_Suppress_No_Implicit_Any_Error == 0 {
				if has_prop_name && type_has_static_property(c, prop_name, object_type) {
					type_name := type_to_string(c, object_type)
					error(c, access_expression, diag.Property_0_does_not_exist_on_type_1_Did_you_mean_to_access_the_static_member_2_instead, prop_name, type_name, concat(type_name, "[", text_of_node(ae.name), "]"))
				} else if get_index_type_of_type(c, object_type, c.number_type) != nil {
					error(c, ae.name, diag.Element_implicitly_has_an_any_type_because_index_expression_is_not_of_type_number)
				} else {
					suggestion: string
					if has_prop_name { suggestion = get_suggestion_for_nonexistent_property(c, prop_name, object_type) }
					if suggestion != "" {
						error(c, ae.name, diag.Property_0_does_not_exist_on_type_1_Did_you_mean_2, prop_name, type_to_string(c, object_type), suggestion)
					} else {
						suggestion2 := get_suggestion_for_nonexistent_index_signature(c, object_type, access_expression, index_type)
						if suggestion2 != "" {
							error(c, access_expression, diag.Element_implicitly_has_an_any_type_because_type_0_has_no_index_signature_Did_you_mean_to_call_1, type_to_string(c, object_type), suggestion2)
						} else {
							error_info: ^Message_Chain
							if index_type.flags & TF_Enum_Literal != 0 {
								error_info = chain_diagnostic_messages(c, nil, diag.Property_0_does_not_exist_on_type_1, concat("[", type_to_string(c, index_type), "]"), type_to_string(c, object_type))
							} else if index_type.flags & TF_Unique_ES_Symbol != 0 {
								symbol_name := get_fully_qualified_name(c, index_type.symbol, access_expression)
								error_info = chain_diagnostic_messages(c, nil, diag.Property_0_does_not_exist_on_type_1, concat("[", symbol_name, "]"), type_to_string(c, object_type))
							} else if index_type.flags & (TF_String_Literal | TF_Number_Literal) != 0 {
								s, _ := get_template_string_for_type(index_type)
								error_info = chain_diagnostic_messages(c, nil, diag.Property_0_does_not_exist_on_type_1, s, type_to_string(c, object_type))
							} else if index_type.flags & (TF_Number | TF_String) != 0 {
								error_info = chain_diagnostic_messages(c, nil, diag.No_index_signature_with_a_parameter_of_type_0_was_found_on_type_1, type_to_string(c, index_type), type_to_string(c, object_type))
							}
							error_info = chain_diagnostic_messages(c, error_info, diag.Element_implicitly_has_an_any_type_because_expression_of_type_0_can_t_be_used_to_index_type_1, type_to_string(c, full_index_type), type_to_string(c, object_type))
							diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node_from_message_chain(c, ast.get_source_file_of_node(access_expression), access_expression, error_info))
						}
					}
				}
			}
			return nil
		}
	}
	if access_flags & AF_Allow_Missing != 0 && is_object_literal_type(object_type) { return c.undefined_type }
	if is_js_literal_type(c, object_type) { return c.any_type }
	if access_node != nil {
		index_node := get_index_node_for_access_expression(access_node)
		if index_node.kind != .Big_Int_Literal && index_type.flags & (TF_String_Literal | TF_Number_Literal) != 0 {
			s, _ := get_template_string_for_type(index_type)
			error(c, index_node, diag.Property_0_does_not_exist_on_type_1, s, type_to_string(c, object_type))
		} else if index_type.flags & (TF_String | TF_Number) != 0 {
			error(c, index_node, diag.Type_0_has_no_matching_index_signature_for_type_1, type_to_string(c, object_type), type_to_string(c, index_type))
		} else {
			type_string := index_node.kind == .Big_Int_Literal ? string("bigint") : type_to_string(c, index_type)
			error(c, index_node, diag.Type_0_cannot_be_used_as_an_index_type, type_string)
		}
	}
	if is_type_any(index_type) { return index_type }
	return nil
}

is_pattern_literal_placeholder_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Intersection != 0 {
		seen_placeholder := false
		for t in union_types(type) {
			if t.flags & (TF_Literal | TF_Nullable) != 0 || is_pattern_literal_placeholder_type(c, t) {
				seen_placeholder = true
			} else if t.flags & TF_Object == 0 {
				return false
			}
		}
		return seen_placeholder
	}
	return type.flags & (TF_Any | TF_String | TF_Number | TF_BigInt) != 0 || is_pattern_literal_type(c, type)
}

is_pattern_literal_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Template_Literal != 0 {
		for t in type.data.(Template_Literal_Data).types { if !is_pattern_literal_placeholder_type(c, t) { return false } }
		return true
	}
	return type.flags & TF_String_Mapping != 0 && is_pattern_literal_placeholder_type(c, type.data.(String_Mapping_Data).type)
}

is_generic_string_like_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return type.flags & (TF_Template_Literal | TF_String_Mapping) != 0 && !is_pattern_literal_type(c, type)
}

is_generic_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return get_generic_object_flags(c, type) != 0
}

is_generic_object_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return get_generic_object_flags(c, type) & OF_Is_Generic_Object_Type != 0
}

is_generic_index_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return get_generic_object_flags(c, type) & OF_Is_Generic_Index_Type != 0
}

get_generic_object_flags :: proc(c: ^Checker, type: ^Type) -> Object_Flags {
	if type.flags & TF_Union_Or_Intersection != 0 {
		if type.object_flags & OF_Is_Generic_Type_Computed == 0 {
			flags: Object_Flags
			for t in union_types(type) { flags |= get_generic_object_flags(c, t) }
			type.object_flags |= OF_Is_Generic_Type_Computed | flags
		}
		return type.object_flags & OF_Is_Generic_Type
	}
	if type.flags & TF_Substitution != 0 {
		if type.object_flags & OF_Is_Generic_Type_Computed == 0 {
			sd := type.data.(Substitution_Data)
			type.object_flags |= OF_Is_Generic_Type_Computed | get_generic_object_flags(c, sd.base_type) | get_generic_object_flags(c, sd.constraint)
		}
		return type.object_flags & OF_Is_Generic_Type
	}
	result: Object_Flags
	if type.flags & TF_Instantiable_Non_Primitive != 0 || is_generic_mapped_type(c, type) || is_generic_tuple_type(c, type) { result |= OF_Is_Generic_Object_Type }
	if type.flags & (TF_Instantiable_Non_Primitive | TF_Index) != 0 || is_generic_string_like_type(c, type) { result |= OF_Is_Generic_Index_Type }
	return result
}

get_simplified_type :: proc(c: ^Checker, type: ^Type, writing: bool) -> ^Type {
	if type.flags & TF_Indexed_Access != 0 { return get_simplified_indexed_access_type(c, type, writing) }
	if type.flags & TF_Conditional != 0 { return get_simplified_conditional_type(c, type, writing) }
	return type
}

distribute_index_over_object_type :: proc(c: ^Checker, object_type, index_type: ^Type, writing: bool) -> ^Type {
	if object_type.flags & TF_Union != 0 || object_type.flags & TF_Intersection != 0 && !should_defer_index_type(c, object_type) {
		ts := union_types(object_type)
		types := make([]^Type, len(ts), c.allocator)
		for t, i in ts { types[i] = get_simplified_type(c, get_indexed_access_type(c, t, index_type), writing) }
		return object_type.flags & TF_Intersection != 0 || writing ? get_intersection_type(c, types) : get_union_type(c, types)
	}
	return nil
}

distribute_object_over_index_type :: proc(c: ^Checker, object_type, index_type: ^Type, writing: bool) -> ^Type {
	if index_type.flags & TF_Union != 0 {
		ts := union_types(index_type)
		types := make([]^Type, len(ts), c.allocator)
		for t, i in ts { types[i] = get_simplified_type(c, get_indexed_access_type(c, object_type, t), writing) }
		return writing ? get_intersection_type(c, types) : get_union_type(c, types)
	}
	return nil
}

get_simplified_indexed_access_type :: proc(c: ^Checker, type: ^Type, writing: bool) -> ^Type {
	ia := indexed_access_data(type)
	cache := writing ? &ia.simplified_for_writing : &ia.simplified_for_reading
	if cache^ != nil {
		return cache^ == c.circular_constraint_type ? type : cache^
	}
	cache^ = c.circular_constraint_type
	object_type := get_simplified_type(c, ia.object_type, writing)
	index_type := get_simplified_type(c, ia.index_type, writing)
	if d := distribute_object_over_index_type(c, object_type, index_type, writing); d != nil {
		cache^ = d
		return d
	}
	if index_type.flags & TF_Instantiable == 0 {
		if d := distribute_index_over_object_type(c, object_type, index_type, writing); d != nil {
			cache^ = d
			return d
		}
	}
	if is_generic_tuple_type(c, object_type) && index_type.flags & TF_Number_Like != 0 {
		element_type := get_element_type_of_slice_of_tuple_type(c, object_type, index_type.flags & TF_Number != 0 ? 0 : iface(type_target(object_type)).tuple.fixed_length, 0, writing)
		if element_type != nil {
			cache^ = element_type
			return element_type
		}
	}
	if is_generic_mapped_type(c, object_type) {
		if get_mapped_type_name_type_kind(c, object_type) != .Remapping {
			w := writing
			r := map_type(c, substitute_indexed_mapped_type(c, object_type, ia.index_type), proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
				return get_simplified_type(c, t, (cast(^bool)data)^)
			}, &w)
			cache^ = r
			return r
		}
	}
	cache^ = type
	return type
}

get_simplified_conditional_type :: proc(c: ^Checker, type: ^Type, writing: bool) -> ^Type {
	cd := conditional_data(type)
	check_type := cd.check_type
	extends_type := cd.extends_type
	true_type := get_true_type_from_conditional_type(c, type)
	false_type := get_false_type_from_conditional_type(c, type)
	if false_type.flags & TF_Never != 0 && get_actual_type_variable(c, true_type) == get_actual_type_variable(c, check_type) {
		if check_type.flags & TF_Any != 0 || is_type_assignable_to(c, get_restrictive_instantiation(c, check_type), get_restrictive_instantiation(c, extends_type)) {
			return get_simplified_type(c, true_type, writing)
		} else if is_intersection_empty(c, check_type, extends_type) {
			return c.never_type
		}
	} else if true_type.flags & TF_Never != 0 && get_actual_type_variable(c, false_type) == get_actual_type_variable(c, check_type) {
		if check_type.flags & TF_Any == 0 && is_type_assignable_to(c, get_restrictive_instantiation(c, check_type), get_restrictive_instantiation(c, extends_type)) {
			return c.never_type
		} else if check_type.flags & TF_Any != 0 || is_intersection_empty(c, check_type, extends_type) {
			return get_simplified_type(c, false_type, writing)
		}
	}
	return type
}

is_intersection_empty :: proc(c: ^Checker, type1, type2: ^Type) -> bool {
	return get_union_type(c, {intersect_types(c, type1, type2), c.never_type}).flags & TF_Never != 0
}

substitute_indexed_mapped_type :: proc(c: ^Checker, object_type, index: ^Type) -> ^Type {
	md := mapped_data(object_type)
	mapper := create_type_mapper(c, []^Type{get_type_parameter_from_mapped_type(c, object_type)}, []^Type{index})
	template_mapper := combine_type_mappers(c, md.mapper, mapper)
	instantiated_template_type := instantiate_type(c, get_template_type_from_mapped_type(c, md.target != nil ? md.target : object_type), template_mapper)
	is_optional := get_mapped_type_optionality(object_type) > 0
	if !is_optional {
		if is_generic_type(c, object_type) {
			is_optional = get_combined_mapped_type_optionality(c, get_modifiers_type_from_mapped_type(c, object_type)) > 0
		} else {
			is_optional = could_access_optional_property(c, object_type, index)
		}
	}
	return add_optionality(c, instantiated_template_type, true, is_optional)
}

could_access_optional_property :: proc(c: ^Checker, object_type, index_type: ^Type) -> bool {
	index_constraint := get_base_constraint_of_type(c, index_type)
	if index_constraint == nil { return false }
	for p in get_properties_of_type(c, object_type) {
		if .Optional in p.flags && is_type_assignable_to(c, get_literal_type_from_property(c, p, TF_String_Or_Number_Literal_Or_Unique), index_constraint) {
			return true
		}
	}
	return false
}

get_indexed_access_type :: proc(c: ^Checker, object_type, index_type: ^Type, access_flags := AF_None, access_node: ^Node = nil, alias_symbol: ^Symbol = nil, alias_type_arguments: []^Type = nil) -> ^Type {
	t := get_indexed_access_type_or_undefined(c, object_type, index_type, access_flags, access_node, alias_symbol, alias_type_arguments)
	if t != nil { return t }
	return access_node != nil ? c.error_type : c.unknown_type
}

index_type_less_than :: proc(c: ^Checker, index_type: ^Type, limit: int) -> bool {
	l := limit
	return every_type(c, index_type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
		if t.flags & TF_String_Or_Number_Literal != 0 {
			prop_name := get_property_name_from_type(t)
			if is_numeric_literal_name(prop_name) {
				index := string_to_number(prop_name)
				return index >= 0 && index < f64((cast(^int)data)^)
			}
		}
		return false
	}, &l)
}

get_indexed_access_type_or_undefined :: proc(c: ^Checker, object_type_in, index_type_in: ^Type, access_flags_in := AF_None, access_node: ^Node = nil, alias_symbol: ^Symbol = nil, alias_type_arguments: []^Type = nil) -> ^Type {
	if object_type_in == c.wildcard_type || index_type_in == c.wildcard_type { return c.wildcard_type }
	object_type := get_reduced_type(c, object_type_in)
	index_type := index_type_in
	access_flags := access_flags_in
	if is_string_index_signature_only_type(c, object_type) && index_type.flags & TF_Nullable == 0 && is_type_assignable_to_kind(c, index_type, TF_String | TF_Number) {
		index_type = c.string_type
	}
	if core.is_true(c.options.no_unchecked_indexed_access) && access_flags & AF_Expression_Position != 0 { access_flags |= AF_Include_Undefined }
	deferred := is_generic_index_type(c, index_type)
	if !deferred {
		if access_node != nil && access_node.kind != .Indexed_Access_Type {
			deferred = is_generic_tuple_type(c, object_type) && !index_type_less_than(c, index_type, get_total_fixed_element_count(type_target(object_type)))
		} else {
			deferred = is_generic_object_type(c, object_type) && !(is_tuple_type(object_type) && index_type_less_than(c, index_type, get_total_fixed_element_count(type_target(object_type)))) || is_generic_reducible_type(c, object_type)
		}
	}
	if deferred {
		if object_type.flags & TF_Any_Or_Unknown != 0 { return object_type }
		persistent_access_flags := access_flags & AF_Persistent
		id := fmt.tprintf("%d,%d,%d%s", object_type.id, index_type.id, u32(persistent_access_flags), get_alias_id(alias_symbol, alias_type_arguments))
		type, ok := c.indexed_access_types[id]
		if !ok {
			type = create_indexed_access_type(c, object_type, index_type, persistent_access_flags, alias_symbol, alias_type_arguments)
			c.indexed_access_types[strings.clone(id, c.allocator)] = type
		}
		return type
	}
	apparent_object_type := get_reduced_apparent_type(c, object_type)
	if index_type.flags & TF_Union != 0 && index_type.flags & TF_Boolean == 0 {
		prop_types := make([dynamic]^Type, c.allocator)
		was_missing_prop := false
		for t in union_types(index_type) {
			prop_type := get_property_type_for_index_type(c, object_type, apparent_object_type, t, index_type, access_node, access_flags | (was_missing_prop ? AF_Suppress_No_Implicit_Any_Error : AF_None))
			if prop_type != nil {
				append(&prop_types, prop_type)
			} else if access_node == nil {
				return nil
			} else {
				was_missing_prop = true
			}
		}
		if was_missing_prop { return nil }
		return access_flags & AF_Writing != 0 ? get_intersection_type(c, prop_types[:], {}, alias_symbol, alias_type_arguments) : get_union_type(c, prop_types[:], .Literal, alias_symbol, alias_type_arguments)
	}
	return get_property_type_for_index_type(c, object_type, apparent_object_type, index_type, index_type, access_node, access_flags | AF_Cache_Symbol | AF_Report_Deprecated)
}

get_type_from_indexed_access_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		p := node.data.(ast.Pair)
		object_type := get_type_from_type_node(c, p.first)
		index_type := get_type_from_type_node(c, p.second)
		potential_alias := get_alias_symbol_for_type_node(c, node)
		links.resolved_type = get_indexed_access_type(c, object_type, index_type, AF_None, node, potential_alias, get_type_arguments_for_alias_symbol(c, potential_alias))
	}
	return links.resolved_type
}

get_type_from_mapped_type_node :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	if links.resolved_type == nil {
		type := create_object_type(c, OF_Mapped, node.symbol)
		type.data = Mapped_Data{declaration = node}
		type.alias_symbol = get_alias_symbol_for_type_node(c, node)
		type.alias_type_arguments = get_type_arguments_for_alias_symbol(c, type.alias_symbol)
		links.resolved_type = type
		get_constraint_type_from_mapped_type(c, type)
	}
	return links.resolved_type
}

get_actual_type_variable :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Substitution != 0 {
		return get_actual_type_variable(c, type.data.(Substitution_Data).base_type)
	}
	if type.flags & TF_Indexed_Access != 0 {
		ia := indexed_access_data(type)
		if ia.object_type.flags & TF_Substitution != 0 || ia.index_type.flags & TF_Substitution != 0 {
			return get_indexed_access_type(c, get_actual_type_variable(c, ia.object_type), get_actual_type_variable(c, ia.index_type))
		}
	}
	return type
}

is_string_index_signature_only_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Object != 0 && !is_generic_mapped_type(c, type) && len(get_properties_of_type(c, type)) == 0 && len(get_index_infos_of_type(c, type)) == 1 && get_index_info_of_type(c, type, c.string_type) != nil {
		return true
	}
	if type.flags & TF_Union_Or_Intersection != 0 {
		for t in union_types(type) { if !is_string_index_signature_only_type(c, t) { return false } }
		return true
	}
	return false
}

get_tuple_element_type_out_of_start_count :: proc(c: ^Checker, type: ^Type, index: int, undefined_or_missing_type: ^Type) -> ^Type {
	Ctx :: struct { index: int, uomt: ^Type }
	ctx := Ctx{index, undefined_or_missing_type}
	return map_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
		x := cast(^Ctx)data
		rest_type := get_rest_type_of_tuple_type(c, t)
		if rest_type == nil { return c.undefined_type }
		if x.uomt != nil && x.index >= get_total_fixed_element_count(type_target(t)) {
			return get_union_type(c, {rest_type, x.uomt})
		}
		return rest_type
	}, &ctx)
}

get_rest_array_type_of_tuple_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	rest_type := get_rest_type_of_tuple_type(c, type)
	return rest_type != nil ? create_array_type(c, rest_type) : nil
}

get_element_type_of_slice_of_tuple_type :: proc(c: ^Checker, type: ^Type, index: int, end_skip_count := 0, writing := false, no_reductions := false) -> ^Type {
	length := get_type_reference_arity(type) - end_skip_count
	if index < length {
		type_arguments := get_type_arguments(c, type)
		element_flags := iface(type_target(type)).tuple.element_flags
		element_types := make([]^Type, length - index, c.allocator)
		for i in index ..< length {
			t := type_arguments[i]
			element_types[i - index] = element_flags[i] & EF_Variadic != 0 ? get_indexed_access_type(c, t, c.number_type) : t
		}
		return writing ? get_intersection_type(c, element_types) : get_union_type(c, element_types, no_reductions ? .None : .Literal)
	}
	return nil
}

get_rest_type_of_tuple_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return get_element_type_of_slice_of_tuple_type(c, type, iface(type_target(type)).tuple.fixed_length)
}
