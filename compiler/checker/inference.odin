package checker

// Inference contexts, reverse mapped types, template literal inference and
// inferTypes (checker.ts createInferenceContext .. getInferredTypes).

import "core:fmt"
import "core:strings"

import "../ast"

create_inference_context :: proc(c: ^Checker, type_parameters: []^Type, signature: ^Signature, flags: Inference_Flags, compare_types: Type_Comparer = {}) -> ^Inference_Context {
	inferences := make([dynamic]^Inference_Info, 0, len(type_parameters))
	for tp in type_parameters {
		append(&inferences, create_inference_info(tp))
	}
	return create_inference_context_worker(c, inferences, signature, flags, compare_types.func != nil ? compare_types : compare_types_assignable_comparer)
}

clone_inference_context :: proc(c: ^Checker, ctx: ^Inference_Context, extra_flags := IF_None) -> ^Inference_Context {
	if ctx == nil { return nil }
	inferences := make([dynamic]^Inference_Info, 0, len(ctx.inferences))
	for inf in ctx.inferences {
		append(&inferences, clone_inference_info(inf))
	}
	return create_inference_context_worker(c, inferences, ctx.signature, ctx.flags | extra_flags, ctx.compare_types)
}

create_inference_context_worker :: proc(c: ^Checker, inferences: [dynamic]^Inference_Info, signature: ^Signature, flags: Inference_Flags, compare_types: Type_Comparer) -> ^Inference_Context {
	ctx := new(Inference_Context)
	ctx.inferences = inferences
	ctx.signature = signature
	ctx.flags = flags
	ctx.compare_types = compare_types
	ctx.mapper = make_fixing_mapper_for_context(c, ctx)
	ctx.non_fixing_mapper = make_non_fixing_mapper_for_context(c, ctx)
	return ctx
}

Inference_Target_Data :: struct {
	ctx:   ^Inference_Context,
	index: int,
}

make_fixing_mapper_for_context :: proc(c: ^Checker, ctx: ^Inference_Context) -> ^Type_Mapper {
	sources := make([]^Type, len(ctx.inferences))
	targets := make([]Deferred_Target, len(ctx.inferences))
	for inference, i in ctx.inferences {
		sources[i] = inference.type_parameter
		data := new(Inference_Target_Data)
		data^ = {ctx, i}
		targets[i] = Deferred_Target{
			func = proc(c: ^Checker, data: rawptr) -> ^Type {
				x := cast(^Inference_Target_Data)data
				inference := x.ctx.inferences[x.index]
				if !inference.is_fixed {
					// Before committing to a particular inference, infer from any
					// intra-expression inference sites collected.
					infer_from_intra_expression_sites(c, x.ctx)
					clear_cached_inferences(x.ctx.inferences[:])
					inference.is_fixed = true
				}
				return get_inferred_type(c, x.ctx, x.index)
			},
			data = data,
		}
	}
	return make_deferred_type_mapper(c, sources, targets)
}

make_non_fixing_mapper_for_context :: proc(c: ^Checker, ctx: ^Inference_Context) -> ^Type_Mapper {
	sources := make([]^Type, len(ctx.inferences))
	targets := make([]Deferred_Target, len(ctx.inferences))
	for inference, i in ctx.inferences {
		sources[i] = inference.type_parameter
		data := new(Inference_Target_Data)
		data^ = {ctx, i}
		targets[i] = Deferred_Target{
			func = proc(c: ^Checker, data: rawptr) -> ^Type {
				x := cast(^Inference_Target_Data)data
				return get_inferred_type(c, x.ctx, x.index)
			},
			data = data,
		}
	}
	return make_deferred_type_mapper(c, sources, targets)
}

clear_cached_inferences :: proc(inferences: []^Inference_Info) {
	for inference in inferences {
		if !inference.is_fixed {
			inference.inferred_type = nil
		}
	}
}

add_intra_expression_inference_site :: proc(ctx: ^Inference_Context, node: ^Node, type: ^Type) {
	append(&ctx.intra_expression_inference_sites, Intra_Expression_Inference_Site{node, type})
}

// inferFromIntraExpressionSites: infer from the context sensitive element
// expressions of object and array literals before committing to an inference.
infer_from_intra_expression_sites :: proc(c: ^Checker, ctx: ^Inference_Context) {
	if len(ctx.intra_expression_inference_sites) > 0 {
		sites := ctx.intra_expression_inference_sites
		ctx.intra_expression_inference_sites = nil
		for site in sites {
			contextual_type := site.node.kind == .Method_Declaration ? get_contextual_type_for_object_literal_method(c, site.node, CTX_No_Constraints) : get_contextual_type(c, site.node, CTX_No_Constraints)
			if contextual_type != nil {
				infer_types(c, ctx.inferences[:], site.type, contextual_type)
			}
		}
	}
}

create_inference_info :: proc(type_parameter: ^Type) -> ^Inference_Info {
	info := new(Inference_Info)
	info.type_parameter = type_parameter
	info.top_level = true
	info.implied_arity = -1
	return info
}

clone_inference_info :: proc(inference: ^Inference_Info) -> ^Inference_Info {
	info := new(Inference_Info)
	info^ = inference^
	info.candidates = nil
	info.contra_candidates = nil
	if inference.candidates != nil {
		info.candidates = make([dynamic]^Type, 0, len(inference.candidates))
		append(&info.candidates, ..inference.candidates[:])
	}
	if inference.contra_candidates != nil {
		info.contra_candidates = make([dynamic]^Type, 0, len(inference.contra_candidates))
		append(&info.contra_candidates, ..inference.contra_candidates[:])
	}
	return info
}

has_inference_candidates :: proc(info: ^Inference_Info) -> bool {
	return len(info.candidates) > 0 || len(info.contra_candidates) > 0
}

clone_inferred_part_of_context :: proc(c: ^Checker, ctx: ^Inference_Context) -> ^Inference_Context {
	inferences: [dynamic]^Inference_Info
	for inf in ctx.inferences {
		if has_inference_candidates(inf) {
			append(&inferences, clone_inference_info(inf))
		}
	}
	return len(inferences) > 0 ? create_inference_context_worker(c, inferences, ctx.signature, ctx.flags, ctx.compare_types) : nil
}

get_mapper_from_context :: proc(ctx: ^Inference_Context) -> ^Type_Mapper {
	return ctx != nil ? ctx.mapper : nil
}

is_type_parameter_at_top_level :: proc(c: ^Checker, type: ^Type, tp: ^Type, depth := 0) -> bool {
	if type == tp { return true }
	if type.flags & TF_Union_Or_Intersection != 0 {
		for t in union_types(type) {
			if is_type_parameter_at_top_level(c, t, tp, depth) { return true }
		}
	}
	if depth < 3 && type.flags & TF_Conditional != 0 {
		return is_type_parameter_at_top_level(c, get_true_type_from_conditional_type(c, type), tp, depth + 1) ||
			is_type_parameter_at_top_level(c, get_false_type_from_conditional_type(c, type), tp, depth + 1)
	}
	return false
}

is_type_parameter_at_top_level_in_return_type :: proc(c: ^Checker, signature: ^Signature, type_parameter: ^Type) -> bool {
	type_predicate := get_type_predicate_of_signature(c, signature)
	if type_predicate != nil {
		return type_predicate.type != nil && is_type_parameter_at_top_level(c, type_predicate.type, type_parameter)
	}
	return is_type_parameter_at_top_level(c, get_return_type_of_signature(c, signature), type_parameter)
}

// createEmptyObjectTypeFromStringLiteral: an object with properties named in
// the string literal type, each of type `any`.
create_empty_object_type_from_string_literal :: proc(c: ^Checker, type: ^Type) -> ^Type {
	members := ast.symbol_table_make(c.allocator)
	types := type.flags & TF_Union != 0 ? union_types(type) : []^Type{type}
	for t in types {
		if t.flags & TF_String_Literal == 0 {
			continue
		}
		name := ast.escape_leading_underscores(t.data.(Literal_Data).value.(string))
		literal_prop := create_symbol(c, {.Property}, name)
		get_symbol_links(c, literal_prop).type = c.any_type
		if t.symbol != nil {
			literal_prop.declarations = t.symbol.declarations
			literal_prop.value_declaration = t.symbol.value_declaration
		}
		ast.symbol_table_set(members, name, literal_prop)
	}
	index_infos: []^Index_Info
	if type.flags & TF_String != 0 {
		index_infos = make([]^Index_Info, 1)
		index_infos[0] = create_index_info(c, c.string_type, c.empty_object_type, false)
	}
	return create_anonymous_type(c, nil, members, nil, nil, index_infos)
}

// inferTypeForHomomorphicMappedType: infer a suitable input type for a
// homomorphic mapped type { [P in keyof T]: X }.
infer_type_for_homomorphic_mapped_type :: proc(c: ^Checker, source, target, constraint: ^Type) -> ^Type {
	cache_key := fmt.aprintf("%d,%d,%d", source.id, target.id, constraint.id)
	if t, ok := c.reverse_homomorphic_mapped_cache[cache_key]; ok {
		return t
	}
	type := create_reverse_mapped_type(c, source, target, constraint)
	c.reverse_homomorphic_mapped_cache[cache_key] = type
	return type
}

// isPartiallyInferableType: not marked non-inferable, or an object literal
// type with at least one property of an inferable type.
is_partially_inferable_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if get_object_flags(type) & OF_Non_Inferrable_Type == 0 { return true }
	if is_object_literal_type(type) {
		for prop in get_properties_of_type(c, type) {
			if is_partially_inferable_type(c, get_type_of_symbol(c, prop)) { return true }
		}
	}
	if is_tuple_type(type) {
		for t in get_element_types(c, type) {
			if is_partially_inferable_type(c, t) { return true }
		}
	}
	return false
}

create_reverse_mapped_type :: proc(c: ^Checker, source, target, constraint: ^Type) -> ^Type {
	// A source type is reverse mappable if it has a string index signature or
	// one or more properties and is of a partially inferable type.
	if !(get_index_info_of_type(c, source, c.string_type) != nil || len(get_properties_of_type(c, source)) != 0 && is_partially_inferable_type(c, source)) {
		return nil
	}
	// For arrays and tuples infer new arrays and tuples with the reverse
	// mapping applied to the element type(s).
	if is_array_type(c, source) {
		element_type := infer_reverse_mapped_type(c, get_type_arguments(c, source)[0], target, constraint)
		if element_type == nil {
			return nil
		}
		return create_array_type(c, element_type, is_readonly_array_type(c, source))
	}
	if is_tuple_type(source) {
		source_elements := get_element_types(c, source)
		element_types := make([]^Type, len(source_elements))
		for t, i in source_elements {
			element_types[i] = infer_reverse_mapped_type(c, t, target, constraint)
			if element_types[i] == nil { return nil }
		}
		tuple := iface(type_target(source)).tuple
		element_flags := tuple.element_flags
		if get_mapped_type_modifiers(target) & MTM_Include_Optional != 0 {
			flags := make([]Element_Flags, len(element_flags))
			for f, i in element_flags {
				flags[i] = f & EF_Optional != {} ? EF_Required : f
			}
			element_flags = flags
		}
		return create_tuple_type(c, element_types, element_flags, tuple.readonly, tuple.labeled_element_declarations)
	}
	// For all other object types infer a new object type with the reverse
	// mapping applied to the type of each property.
	reversed := create_object_type(c, OF_Reverse_Mapped | OF_Anonymous, nil)
	reversed.data = Reverse_Mapped_Data{source = source, mapped_type = target, constraint_type = constraint}
	return reversed
}

get_type_of_reverse_mapped_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.type == nil {
		links.type = infer_reverse_mapped_type(c, links.property_type, links.mapped_type, links.constraint_type)
		if links.type == nil { links.type = c.unknown_type }
	}
	return links.type
}

infer_reverse_mapped_type_worker :: proc(c: ^Checker, source_type, target, constraint: ^Type) -> ^Type {
	type_parameter := get_indexed_access_type(c, constraint.data.(Index_Data).type, get_type_parameter_from_mapped_type(c, target))
	template_type := get_template_type_from_mapped_type(c, target)
	inference := create_inference_info(type_parameter)
	infer_types(c, []^Inference_Info{inference}, source_type, template_type)
	t := get_type_from_inference(c, inference)
	return t != nil ? t : c.unknown_type
}

infer_reverse_mapped_type :: proc(c: ^Checker, source, target, constraint: ^Type) -> ^Type {
	cache_key := fmt.aprintf("%d,%d,%d", source.id, target.id, constraint.id)
	if t, ok := c.reverse_mapped_cache[cache_key]; ok {
		return t != nil ? t : c.unknown_type
	}
	append(&c.reverse_mapped_source_stack, source)
	append(&c.reverse_mapped_target_stack, target)
	save_expanding_flags := c.reverse_expanding_flags
	if is_deeply_nested_type(c, source, c.reverse_mapped_source_stack[:], len(c.reverse_mapped_source_stack), 2) { c.reverse_expanding_flags |= u8(XF_Source) }
	if is_deeply_nested_type(c, target, c.reverse_mapped_target_stack[:], len(c.reverse_mapped_target_stack), 2) { c.reverse_expanding_flags |= u8(XF_Target) }
	type: ^Type
	if c.reverse_expanding_flags != u8(XF_Both) {
		type = infer_reverse_mapped_type_worker(c, source, target, constraint)
	}
	pop(&c.reverse_mapped_source_stack)
	pop(&c.reverse_mapped_target_stack)
	c.reverse_expanding_flags = save_expanding_flags
	c.reverse_mapped_cache[cache_key] = type
	return type
}

get_unmatched_properties :: proc(c: ^Checker, source, target: ^Type, require_optional_properties, match_discriminant_properties: bool, first_only := false) -> []^Symbol {
	result: [dynamic]^Symbol
	for target_prop in get_properties_of_type(c, target) {
		// TODO (TS): remove when static private identifier fields are supported.
		if is_static_private_identifier_property(target_prop) {
			continue
		}
		if require_optional_properties || !(.Optional in target_prop.flags || get_check_flags(target_prop) & CF_Partial != 0) {
			source_prop := get_property_of_type(c, source, target_prop.escaped_name)
			if source_prop == nil {
				append(&result, target_prop)
			} else if match_discriminant_properties {
				target_type := get_type_of_symbol(c, target_prop)
				if target_type.flags & TF_Unit != 0 {
					source_type := get_type_of_symbol(c, source_prop)
					if !(source_type.flags & TF_Any != 0 || get_regular_type_of_literal_type(c, source_type) == get_regular_type_of_literal_type(c, target_type)) {
						append(&result, target_prop)
					}
				}
			}
			if first_only && len(result) > 0 { break }
		}
	}
	return result[:]
}

get_unmatched_property :: proc(c: ^Checker, source, target: ^Type, require_optional_properties, match_discriminant_properties: bool) -> ^Symbol {
	props := get_unmatched_properties(c, source, target, require_optional_properties, match_discriminant_properties, true)
	return len(props) > 0 ? props[0] : nil
}

tuple_types_definitely_unrelated :: proc(source, target: ^Type) -> bool {
	s := iface(type_target(source)).tuple
	t := iface(type_target(target)).tuple
	return t.combined_flags & EF_Variadic == {} && t.min_length > s.min_length ||
		t.combined_flags & EF_Variable == {} && (s.combined_flags & EF_Variable != {} || t.fixed_length < s.fixed_length)
}

// typesDefinitelyUnrelated: two tuple types with incompatible arities, or two
// object types that each have a property unmatched in the other.
types_definitely_unrelated :: proc(c: ^Checker, source, target: ^Type) -> bool {
	if is_tuple_type(source) && is_tuple_type(target) { return tuple_types_definitely_unrelated(source, target) }
	return get_unmatched_property(c, source, target, false, true) != nil && get_unmatched_property(c, target, source, false, false) != nil
}

get_type_from_inference :: proc(c: ^Checker, inference: ^Inference_Info) -> ^Type {
	if len(inference.candidates) > 0 { return get_union_type(c, inference.candidates[:], .Subtype) }
	if len(inference.contra_candidates) > 0 { return get_intersection_type(c, inference.contra_candidates[:]) }
	return nil
}

has_skip_direct_inference_flag :: proc(c: ^Checker, node: ^Node) -> bool {
	return get_node_links(c, node).skip_direct_inference
}

is_from_inference_blocked_source :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.symbol == nil { return false }
	for d in type.symbol.declarations {
		if has_skip_direct_inference_flag(c, d) { return true }
	}
	return false
}

// templateLiteralTypesDefinitelyUnrelated: differences in the starting or
// ending text spans.
template_literal_types_definitely_unrelated :: proc(c: ^Checker, source, target: ^Type) -> bool {
	s := source.data.(Template_Literal_Data).texts
	t := target.data.(Template_Literal_Data).texts
	source_start, target_start := s[0], t[0]
	source_end, target_end := s[len(s) - 1], t[len(t) - 1]
	start_len := min(len(source_start), len(target_start))
	end_len := min(len(source_end), len(target_end))
	return source_start[:start_len] != target_start[:start_len] ||
		source_end[len(source_end) - end_len:] != target_end[len(target_end) - end_len:]
}

parse_big_int_literal_type :: proc(c: ^Checker, text: string) -> ^Type {
	return get_big_int_literal_type(c, parse_valid_big_int(text))
}

is_member_of_string_mapping :: proc(c: ^Checker, source, target_in: ^Type) -> bool {
	target := target_in
	if target.flags & TF_Any != 0 {
		return true
	}
	if target.flags & (TF_String | TF_Template_Literal) != 0 {
		return is_type_assignable_to(c, source, target)
	}
	if target.flags & TF_String_Mapping != 0 {
		// Applying the same mappings of the target onto the source must produce
		// an identical type that is compatible with the inner-most
		// non-string-mapped type.
		mapping_stack: [dynamic]^Symbol
		for target.flags & TF_String_Mapping != 0 {
			inject_at(&mapping_stack, 0, target.symbol)
			target = target.data.(String_Mapping_Data).type
		}
		mapped_source := source
		for sym in mapping_stack {
			mapped_source = get_string_mapping_type(c, sym, mapped_source)
		}
		return mapped_source == source && is_member_of_string_mapping(c, source, target)
	}
	return false
}

is_valid_type_for_template_literal_placeholder :: proc(c: ^Checker, source, target: ^Type) -> bool {
	if target.flags & TF_Intersection != 0 {
		for t in union_types(target) {
			if !(t == c.empty_type_literal_type || is_valid_type_for_template_literal_placeholder(c, source, t)) { return false }
		}
		return true
	}
	if target.flags & TF_String != 0 || is_type_assignable_to(c, source, target) {
		return true
	}
	if source.flags & TF_String_Literal != 0 {
		value := source.data.(Literal_Data).value.(string)
		return target.flags & TF_Number != 0 && is_valid_number_string(value, false) ||
			target.flags & TF_BigInt != 0 && is_valid_big_int_string(value, false) ||
			target.flags & (TF_Boolean_Literal | TF_Nullable) != 0 && value == target.data.(Intrinsic_Data).intrinsic_name ||
			target.flags & TF_String_Mapping != 0 && is_member_of_string_mapping(c, source, target) ||
			target.flags & TF_Template_Literal != 0 && is_type_matched_by_template_literal_type(c, source, target)
	}
	if source.flags & TF_Template_Literal != 0 {
		tl := source.data.(Template_Literal_Data)
		return len(tl.texts) == 2 && tl.texts[0] == "" && tl.texts[1] == "" && is_type_assignable_to(c, tl.types[0], target)
	}
	return false
}

infer_types_from_template_literal_type :: proc(c: ^Checker, source, target: ^Type) -> ([]^Type, bool) {
	t := target.data.(Template_Literal_Data)
	if source.flags & TF_String_Literal != 0 {
		return infer_from_literal_parts_to_template_literal(c, []string{source.data.(Literal_Data).value.(string)}, nil, target)
	}
	if source.flags & TF_Template_Literal != 0 {
		s := source.data.(Template_Literal_Data)
		if strings_equal(s.texts, t.texts) {
			result := make([]^Type, len(s.types))
			for st, i in s.types {
				result[i] = is_type_assignable_to(c, get_base_constraint_or_type(c, st), get_base_constraint_or_type(c, t.types[i])) ? st : get_string_like_type_for_type(c, st)
			}
			return result, true
		}
		return infer_from_literal_parts_to_template_literal(c, s.texts, s.types, target)
	}
	return nil, false
}

is_type_matched_by_template_literal_type :: proc(c: ^Checker, source, target: ^Type) -> bool {
	inferences, ok := infer_types_from_template_literal_type(c, source, target)
	if !ok { return false }
	types := target.data.(Template_Literal_Data).types
	for r, i in inferences {
		if !is_valid_type_for_template_literal_placeholder(c, r, types[i]) { return false }
	}
	return true
}

get_string_like_type_for_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & (TF_Any | TF_String_Like) != 0 { return type }
	return get_template_literal_type(c, []string{"", ""}, []^Type{type})
}

Literal_Parts_Matcher :: struct {
	c:                  ^Checker,
	source_texts:       []string,
	source_types:       []^Type,
	last_source_index:  int,
	remaining_end_text: string,
	matches:            [dynamic]^Type,
	seg, pos:           int,
}

@(private="file")
lp_source_text :: proc(m: ^Literal_Parts_Matcher, index: int) -> string {
	return index < m.last_source_index ? m.source_texts[index] : m.remaining_end_text
}

@(private="file")
lp_add_match :: proc(m: ^Literal_Parts_Matcher, s, p: int) {
	match_type: ^Type
	if s == m.seg {
		match_type = get_string_literal_type(m.c, lp_source_text(m, s)[m.pos:p])
	} else {
		texts: [dynamic]string
		append(&texts, m.source_texts[m.seg][m.pos:])
		append(&texts, ..m.source_texts[m.seg + 1:s])
		append(&texts, lp_source_text(m, s)[:p])
		match_type = get_template_literal_type(m.c, texts[:], clone_types(m.source_types[m.seg:s]))
	}
	append(&m.matches, match_type)
	m.seg = s
	m.pos = p
}

// inferFromLiteralPartsToTemplateLiteral: infer from the text and type parts
// of a source literal to a target template literal. Returns the inferred
// string or template literal types for the target's placeholders, or false
// when the source doesn't match the target.
infer_from_literal_parts_to_template_literal :: proc(c: ^Checker, source_texts: []string, source_types: []^Type, target: ^Type) -> ([]^Type, bool) {
	last_source_index := len(source_texts) - 1
	source_start_text := source_texts[0]
	source_end_text := source_texts[last_source_index]
	target_texts := target.data.(Template_Literal_Data).texts
	last_target_index := len(target_texts) - 1
	target_start_text := target_texts[0]
	target_end_text := target_texts[last_target_index]
	if last_source_index == 0 && len(source_start_text) < len(target_start_text) + len(target_end_text) ||
	   !strings.has_prefix(source_start_text, target_start_text) || !strings.has_suffix(source_end_text, target_end_text) {
		return nil, false
	}
	m := Literal_Parts_Matcher{
		c = c,
		source_texts = source_texts,
		source_types = source_types,
		last_source_index = last_source_index,
		remaining_end_text = source_end_text[:len(source_end_text) - len(target_end_text)],
		pos = len(target_start_text),
	}
	for i in 1 ..< last_target_index {
		delim := target_texts[i]
		if len(delim) > 0 {
			s := m.seg
			p := m.pos
			for {
				text := lp_source_text(&m, s)
				idx := p <= len(text) ? strings.index(text[p:], delim) : -1
				if idx >= 0 { p += idx; break }
				s += 1
				if s == len(source_texts) { return nil, false }
				p = 0
			}
			lp_add_match(&m, s, p)
			m.pos += len(delim)
		} else if m.pos < len(lp_source_text(&m, m.seg)) {
			lp_add_match(&m, m.seg, m.pos + 1)
		} else if m.seg < last_source_index {
			lp_add_match(&m, m.seg + 1, 0)
		} else {
			return nil, false
		}
	}
	lp_add_match(&m, last_source_index, len(lp_source_text(&m, last_source_index)))
	return m.matches[:], true
}

// Inferrer: the closure state of TS inferTypes.
Inferrer :: struct {
	c:                  ^Checker,
	inferences:         []^Inference_Info,
	original_target:    ^Type,
	priority:           Inference_Priority,
	contravariant:      bool,
	bivariant:          bool,
	propagation_type:   ^Type,
	inference_priority: Inference_Priority,
	visited:            map[string]Inference_Priority,
	source_stack:       [dynamic]^Type,
	target_stack:       [dynamic]^Type,
	expanding_flags:    Expanding_Flags,
}

infer_types :: proc(c: ^Checker, inferences: []^Inference_Info, original_source, original_target: ^Type, priority := IP_None, contravariant := false) {
	inf := Inferrer{
		c = c,
		inferences = inferences,
		original_target = original_target,
		priority = priority,
		contravariant = contravariant,
		inference_priority = IP_Max_Value,
	}
	inf_infer_from_types(&inf, original_source, original_target)
}

inf_infer_from_types :: proc(inf: ^Inferrer, source_in, target_in: ^Type) {
	c := inf.c
	source, target := source_in, target_in
	if !could_contain_type_variables(c, target) || is_no_infer_type(target) {
		return
	}
	if source == c.wildcard_type || source == c.blocked_string_type {
		// Inferring from an 'any' type: infer it for every type parameter
		// referenced in the target by recording it as the propagation type and
		// inferring from the target to itself.
		save_propagation_type := inf.propagation_type
		inf.propagation_type = source
		inf_infer_from_types(inf, target, target)
		inf.propagation_type = save_propagation_type
		return
	}
	if source.alias_symbol != nil && source.alias_symbol == target.alias_symbol {
		if source.alias_type_arguments != nil {
			// Types originating in the same generic type alias declaration:
			// infer from source type arguments to target type arguments.
			params := get_symbol_links(c, source.alias_symbol).type_parameters
			min_params := get_min_type_argument_count(c, params)
			is_js := ast.is_in_js_file(source.alias_symbol.value_declaration)
			source_types := fill_missing_type_arguments(c, source.alias_type_arguments, params, min_params, is_js)
			target_types := fill_missing_type_arguments(c, target.alias_type_arguments, params, min_params, is_js)
			inf_infer_from_type_arguments(inf, source_types, target_types, get_alias_variances(c, source.alias_symbol))
		}
		// With no type arguments the types must be the same.
		return
	}
	if source == target && source.flags & TF_Union_Or_Intersection != 0 {
		// The same union or intersection type: relate each constituent to itself.
		for t in union_types(source) {
			inf_infer_from_types(inf, t, t)
		}
		return
	}
	if target.flags & TF_Union != 0 {
		// First, infer between identically matching source and target
		// constituents and remove the matching types.
		temp_sources, temp_targets := inf_infer_from_matching_types(inf, source.flags & TF_Union != 0 ? union_types(source) : []^Type{source}, union_types(target), is_type_or_base_identical_to)
		// Next, infer between closely matching source and target constituents.
		sources, targets := inf_infer_from_matching_types(inf, temp_sources, temp_targets, is_type_closely_matched_by)
		if len(targets) == 0 {
			return
		}
		target = get_union_type(c, targets)
		if len(sources) == 0 {
			// All source constituents have been matched: make a lower priority
			// inference from the full source to whatever remains in the target.
			inf_infer_with_priority(inf, source, target, IP_Naked_Type_Variable)
			return
		}
		source = get_union_type(c, sources)
	} else if target.flags & TF_Intersection != 0 && !every_type_in(union_types(target), proc(c: ^Checker, t: ^Type) -> bool { return is_non_generic_object_type(c, t) }, c) {
		// Reduce intersection types unless they're simple combinations of object types.
		if source.flags & TF_Union == 0 {
			sources, targets := inf_infer_from_matching_types(inf, source.flags & TF_Intersection != 0 ? union_types(source) : []^Type{source}, union_types(target), proc(c: ^Checker, s, t: ^Type) -> bool { return is_type_identical_to(c, s, t) })
			if len(sources) == 0 || len(targets) == 0 {
				return
			}
			source = get_intersection_type(c, sources)
			target = get_intersection_type(c, targets)
		}
	}
	if target.flags & (TF_Indexed_Access | TF_Substitution) != 0 {
		if is_no_infer_type(target) {
			return
		}
		target = get_actual_type_variable(c, target)
	}
	if target.flags & TF_Type_Variable != 0 {
		// Skip inference if the source is "blocked".
		if is_from_inference_blocked_source(c, source) {
			return
		}
		inference := inf_get_inference_info_for_type(inf, target)
		if inference != nil {
			// Make an inference unless the source type contains a
			// "non-inferrable" type (markers used to prevent inference).
			if get_object_flags(source) & OF_Non_Inferrable_Type != 0 || source == c.non_inferrable_any_type {
				return
			}
			if !inference.is_fixed {
				candidate := inf.propagation_type != nil ? inf.propagation_type : source
				if candidate == c.blocked_string_type {
					return
				}
				if !inference.priority_set || inf.priority < inference.priority {
					clear(&inference.candidates)
					clear(&inference.contra_candidates)
					inference.candidates = nil
					inference.contra_candidates = nil
					inference.top_level = true
					inference.priority = inf.priority
					inference.priority_set = true
				}
				if inf.priority == inference.priority {
					// Contravariant inferences only in a pure contravariant position.
					if inf.contravariant && !inf.bivariant {
						if !slice_contains(inference.contra_candidates[:], candidate) {
							append(&inference.contra_candidates, candidate)
							clear_cached_inferences(inf.inferences)
						}
					} else if !slice_contains(inference.candidates[:], candidate) {
						append(&inference.candidates, candidate)
						clear_cached_inferences(inf.inferences)
					}
				}
				if inf.priority & IP_Return_Type == 0 && target.flags & TF_Type_Parameter != 0 && inference.top_level && !is_type_parameter_at_top_level(c, inf.original_target, target) {
					inference.top_level = false
					clear_cached_inferences(inf.inferences)
				}
			}
			inf.inference_priority = min(inf.inference_priority, inf.priority)
			return
		}
		// Infer to the simplified version of an indexed access, if possible.
		simplified := get_simplified_type(c, target, false)
		if simplified != target {
			inf_infer_from_types(inf, source, simplified)
		} else if target.flags & TF_Indexed_Access != 0 {
			index_type := get_simplified_type(c, indexed_access_data(target).index_type, false)
			// Consider the key of the access "instantiated" to find the
			// inference goal in any way we can.
			if index_type.flags & TF_Instantiable != 0 {
				distributed := distribute_index_over_object_type(c, get_simplified_type(c, indexed_access_data(target).object_type, false), index_type, false)
				if distributed != nil && distributed != target {
					inf_infer_from_types(inf, source, distributed)
				}
			}
		}
	}
	if get_object_flags(source) & OF_Reference != 0 && get_object_flags(target) & OF_Reference != 0 &&
	   (type_target(source) == type_target(target) || is_array_type(c, source) && is_array_type(c, target)) &&
	   !(type_ref(source).node != nil && type_ref(target).node != nil) {
		// References to the same generic type: infer from type arguments.
		inf_infer_from_type_arguments(inf, get_type_arguments(c, source), get_type_arguments(c, target), get_variances(c, type_target(source)))
	} else if source.flags & TF_Index != 0 && target.flags & TF_Index != 0 {
		inf_infer_from_contravariant_types(inf, source.data.(Index_Data).type, target.data.(Index_Data).type)
	} else if (is_literal_type(source) || source.flags & TF_String != 0) && target.flags & TF_Index != 0 {
		empty := create_empty_object_type_from_string_literal(c, source)
		inf_infer_from_contravariant_types_with_priority(inf, empty, target.data.(Index_Data).type, IP_Literal_Keyof)
	} else if source.flags & TF_Indexed_Access != 0 && target.flags & TF_Indexed_Access != 0 {
		inf_infer_from_types(inf, indexed_access_data(source).object_type, indexed_access_data(target).object_type)
		inf_infer_from_types(inf, indexed_access_data(source).index_type, indexed_access_data(target).index_type)
	} else if source.flags & TF_String_Mapping != 0 && target.flags & TF_String_Mapping != 0 {
		if source.symbol == target.symbol {
			inf_infer_from_types(inf, source.data.(String_Mapping_Data).type, target.data.(String_Mapping_Data).type)
		}
	} else if source.flags & TF_Substitution != 0 {
		inf_infer_from_types(inf, source.data.(Substitution_Data).base_type, target)
		// Make the substitute inference at a lower priority.
		inf_infer_with_priority(inf, get_substitution_intersection(c, source), target, IP_Substitute_Source)
	} else if target.flags & TF_Conditional != 0 {
		inf_invoke_once(inf, source, target, inf_infer_to_conditional_type)
	} else if target.flags & TF_Union_Or_Intersection != 0 {
		inf_infer_to_multiple_types(inf, source, union_types(target), target.flags)
	} else if source.flags & TF_Union != 0 {
		// Infer from each constituent type of the source.
		for source_type in union_types(source) {
			inf_infer_from_types(inf, source_type, target)
		}
	} else if target.flags & TF_Template_Literal != 0 {
		inf_infer_to_template_literal_type(inf, source, target)
	} else {
		source = get_reduced_type(c, source)
		if is_generic_mapped_type(c, source) && is_generic_mapped_type(c, target) {
			inf_invoke_once(inf, source, target, inf_infer_from_generic_mapped_types)
		}
		if !(inf.priority & IP_No_Constraints != 0 && source.flags & (TF_Intersection | TF_Instantiable) != 0) {
			apparent_source := get_apparent_type(c, source)
			// getApparentType can return any type; if it doesn't simplify to an
			// object or intersection, restart with the simplified source.
			if apparent_source != source && apparent_source.flags & (TF_Object | TF_Intersection) == 0 {
				inf_infer_from_types(inf, apparent_source, target)
				return
			}
			source = apparent_source
		}
		if source.flags & (TF_Object | TF_Intersection) != 0 {
			inf_invoke_once(inf, source, target, inf_infer_from_object_types)
		}
	}
}

every_type_in :: proc(types: []^Type, pred: proc(c: ^Checker, t: ^Type) -> bool, c: ^Checker) -> bool {
	for t in types {
		if !pred(c, t) { return false }
	}
	return true
}

inf_infer_with_priority :: proc(inf: ^Inferrer, source, target: ^Type, new_priority: Inference_Priority) {
	save_priority := inf.priority
	inf.priority |= new_priority
	inf_infer_from_types(inf, source, target)
	inf.priority = save_priority
}

inf_infer_from_contravariant_types_with_priority :: proc(inf: ^Inferrer, source, target: ^Type, new_priority: Inference_Priority) {
	save_priority := inf.priority
	inf.priority |= new_priority
	inf_infer_from_contravariant_types(inf, source, target)
	inf.priority = save_priority
}

inf_infer_to_multiple_types_with_priority :: proc(inf: ^Inferrer, source: ^Type, targets: []^Type, target_flags: Type_Flags, new_priority: Inference_Priority) {
	save_priority := inf.priority
	inf.priority |= new_priority
	inf_infer_to_multiple_types(inf, source, targets, target_flags)
	inf.priority = save_priority
}

// invokeOnce: perform an inference action only once for the given source and
// target types, and stop at circularities (duplicate recursion identities on
// both sides).
inf_invoke_once :: proc(inf: ^Inferrer, source, target: ^Type, action: proc(inf: ^Inferrer, source, target: ^Type)) {
	c := inf.c
	key := fmt.aprintf("%d,%d", source.id, target.id)
	if inf.visited != nil {
		if status, ok := inf.visited[key]; ok {
			inf.inference_priority = min(inf.inference_priority, status)
			return
		}
	} else {
		inf.visited = make(map[string]Inference_Priority)
	}
	inf.visited[key] = IP_Circularity
	save_inference_priority := inf.inference_priority
	inf.inference_priority = IP_Max_Value
	save_expanding_flags := inf.expanding_flags
	append(&inf.source_stack, source)
	append(&inf.target_stack, target)
	if is_deeply_nested_type(c, source, inf.source_stack[:], len(inf.source_stack), 2) { inf.expanding_flags |= XF_Source }
	if is_deeply_nested_type(c, target, inf.target_stack[:], len(inf.target_stack), 2) { inf.expanding_flags |= XF_Target }
	if inf.expanding_flags != XF_Both {
		action(inf, source, target)
	} else {
		inf.inference_priority = IP_Circularity
	}
	pop(&inf.target_stack)
	pop(&inf.source_stack)
	inf.expanding_flags = save_expanding_flags
	inf.visited[key] = inf.inference_priority
	inf.inference_priority = min(inf.inference_priority, save_inference_priority)
}

inf_infer_from_matching_types :: proc(inf: ^Inferrer, sources, targets: []^Type, matches: proc(c: ^Checker, s, t: ^Type) -> bool) -> ([]^Type, []^Type) {
	matched_sources: [dynamic]^Type
	matched_targets: [dynamic]^Type
	for t in targets {
		for s in sources {
			if matches(inf.c, s, t) {
				inf_infer_from_types(inf, s, t)
				if !slice_contains(matched_sources[:], s) { append(&matched_sources, s) }
				if !slice_contains(matched_targets[:], t) { append(&matched_targets, t) }
			}
		}
	}
	remaining_sources := sources
	remaining_targets := targets
	if len(matched_sources) > 0 {
		r: [dynamic]^Type
		for t in sources {
			if !slice_contains(matched_sources[:], t) { append(&r, t) }
		}
		remaining_sources = r[:]
	}
	if len(matched_targets) > 0 {
		r: [dynamic]^Type
		for t in targets {
			if !slice_contains(matched_targets[:], t) { append(&r, t) }
		}
		remaining_targets = r[:]
	}
	return remaining_sources, remaining_targets
}

inf_infer_from_type_arguments :: proc(inf: ^Inferrer, source_types, target_types: []^Type, variances: []Variance_Flags) {
	count := min(len(source_types), len(target_types))
	for i in 0 ..< count {
		if i < len(variances) && variances[i] & VF_Variance_Mask == VF_Contravariant {
			inf_infer_from_contravariant_types(inf, source_types[i], target_types[i])
		} else {
			inf_infer_from_types(inf, source_types[i], target_types[i])
		}
	}
}

inf_infer_from_contravariant_types :: proc(inf: ^Inferrer, source, target: ^Type) {
	inf.contravariant = !inf.contravariant
	inf_infer_from_types(inf, source, target)
	inf.contravariant = !inf.contravariant
}

inf_infer_from_contravariant_types_if_strict_function_types :: proc(inf: ^Inferrer, source, target: ^Type) {
	if inf.c.strict_function_types || inf.priority & IP_Always_Strict != 0 {
		inf_infer_from_contravariant_types(inf, source, target)
	} else {
		inf_infer_from_types(inf, source, target)
	}
}

inf_get_inference_info_for_type :: proc(inf: ^Inferrer, type: ^Type) -> ^Inference_Info {
	if type.flags & TF_Type_Variable != 0 {
		for inference in inf.inferences {
			if type == inference.type_parameter {
				return inference
			}
		}
	}
	return nil
}

inf_get_single_type_variable_from_intersection_types :: proc(inf: ^Inferrer, types: []^Type) -> ^Type {
	type_variable: ^Type
	for type in types {
		t: ^Type
		if type.flags & TF_Intersection != 0 {
			for u in union_types(type) {
				if inf_get_inference_info_for_type(inf, u) != nil { t = u; break }
			}
		}
		if t == nil || type_variable != nil && t != type_variable {
			return nil
		}
		type_variable = t
	}
	return type_variable
}

inf_infer_to_multiple_types :: proc(inf: ^Inferrer, source: ^Type, targets: []^Type, target_flags: Type_Flags) {
	c := inf.c
	type_variable_count := 0
	if target_flags & TF_Union != 0 {
		naked_type_variable: ^Type
		sources := source.flags & TF_Union != 0 ? union_types(source) : []^Type{source}
		matched := make([]bool, len(sources))
		inference_circularity := false
		// First infer to types that are not naked type variables, tracking
		// whether inferences of equal priority were made from each source type.
		for t in targets {
			if inf_get_inference_info_for_type(inf, t) != nil {
				naked_type_variable = t
				type_variable_count += 1
			} else {
				for i in 0 ..< len(sources) {
					save_inference_priority := inf.inference_priority
					inf.inference_priority = IP_Max_Value
					inf_infer_from_types(inf, sources[i], t)
					if inf.inference_priority == inf.priority { matched[i] = true }
					inference_circularity = inference_circularity || inf.inference_priority == IP_Circularity
					inf.inference_priority = min(inf.inference_priority, save_inference_priority)
				}
			}
		}
		if type_variable_count == 0 {
			// If every target is an intersection containing a single naked type
			// variable, make a lower priority inference to that type variable.
			intersection_type_variable := inf_get_single_type_variable_from_intersection_types(inf, targets)
			if intersection_type_variable != nil {
				inf_infer_with_priority(inf, source, intersection_type_variable, IP_Naked_Type_Variable)
			}
			return
		}
		// A single naked type variable and no circularities: infer from the
		// union of the unmatched source types to the naked type variable.
		if type_variable_count == 1 && !inference_circularity {
			unmatched: [dynamic]^Type
			for s, i in sources {
				if !matched[i] { append(&unmatched, s) }
			}
			if len(unmatched) > 0 {
				inf_infer_from_types(inf, get_union_type(c, unmatched[:]), naked_type_variable)
				return
			}
		}
	} else {
		// Infer from types that are not naked type variables first.
		for t in targets {
			if inf_get_inference_info_for_type(inf, t) != nil {
				type_variable_count += 1
			} else {
				inf_infer_from_types(inf, source, t)
			}
		}
	}
	// Inferences directly to naked type variables get lower priority. For
	// intersection types we only infer to single naked type variables.
	if target_flags & TF_Intersection != 0 ? type_variable_count == 1 : type_variable_count > 0 {
		for t in targets {
			if inf_get_inference_info_for_type(inf, t) != nil {
				inf_infer_with_priority(inf, source, t, IP_Naked_Type_Variable)
			}
		}
	}
}

inf_infer_to_mapped_type :: proc(inf: ^Inferrer, source, target, constraint_type: ^Type) -> bool {
	c := inf.c
	if constraint_type.flags & TF_Union != 0 || constraint_type.flags & TF_Intersection != 0 {
		result := false
		for type in union_types(constraint_type) {
			result = inf_infer_to_mapped_type(inf, source, target, type) || result
		}
		return result
	}
	if constraint_type.flags & TF_Index != 0 {
		// Inferring from S to a homomorphic mapped type { [P in keyof T]: X }:
		// infer a suitable source type and make a secondary inference to T.
		inference := inf_get_inference_info_for_type(inf, constraint_type.data.(Index_Data).type)
		if inference != nil && !inference.is_fixed && !is_from_inference_blocked_source(c, source) {
			inferred_type := infer_type_for_homomorphic_mapped_type(c, source, target, constraint_type)
			if inferred_type != nil {
				// Lower priority for inferences from types containing
				// non-inferrable types (possibly partial results).
				inf_infer_with_priority(inf, inferred_type, inference.type_parameter, get_object_flags(source) & OF_Non_Inferrable_Type != 0 ? IP_Partial_Homomorphic_Mapped_Type : IP_Homomorphic_Mapped_Type)
			}
		}
		return true
	}
	if constraint_type.flags & TF_Type_Parameter != 0 {
		// Inferring from S to { [P in K]: X } with K a type parameter: first
		// infer from 'keyof S' to K.
		inf_infer_with_priority(inf, get_index_type(c, source, source.pattern != nil ? IXF_No_Index_Signatures : IXF_None), constraint_type, IP_Mapped_Type_Constraint)
		// If K is constrained to a type C, also infer to C.
		extended_constraint := get_constraint_of_type(c, constraint_type)
		if extended_constraint != nil && inf_infer_to_mapped_type(inf, source, target, extended_constraint) {
			return true
		}
		// Otherwise infer from a union of the property types in the source to
		// the template type X.
		types: [dynamic]^Type
		for p in get_properties_of_type(c, source) {
			append(&types, get_type_of_symbol(c, p))
		}
		for info in get_index_infos_of_type(c, source) {
			append(&types, info != c.enum_number_index_info ? info.type : c.never_type)
		}
		inf_infer_from_types(inf, get_union_type(c, types[:]), get_template_type_from_mapped_type(c, target))
		return true
	}
	return false
}

inf_infer_to_conditional_type :: proc(inf: ^Inferrer, source, target: ^Type) {
	c := inf.c
	if source.flags & TF_Conditional != 0 {
		inf_infer_from_types(inf, conditional_data(source).check_type, conditional_data(target).check_type)
		inf_infer_from_types(inf, conditional_data(source).extends_type, conditional_data(target).extends_type)
		inf_infer_from_types(inf, get_true_type_from_conditional_type(c, source), get_true_type_from_conditional_type(c, target))
		inf_infer_from_types(inf, get_false_type_from_conditional_type(c, source), get_false_type_from_conditional_type(c, target))
	} else {
		target_types := []^Type{get_true_type_from_conditional_type(c, target), get_false_type_from_conditional_type(c, target)}
		inf_infer_to_multiple_types_with_priority(inf, source, target_types, target.flags, inf.contravariant ? IP_Contravariant_Conditional : IP_None)
	}
}

inf_infer_to_template_literal_type :: proc(inf: ^Inferrer, source, target: ^Type) {
	c := inf.c
	matches, has_matches := infer_types_from_template_literal_type(c, source, target)
	tl := target.data.(Template_Literal_Data)
	types := tl.types
	// When the target contains only placeholders and inference fails, infer
	// 'never' for each placeholder.
	all_empty := true
	for s in tl.texts {
		if len(s) != 0 { all_empty = false; break }
	}
	if has_matches || all_empty {
		for i in 0 ..< len(types) {
			src := has_matches ? matches[i] : c.never_type
			tgt := types[i]
			// Inferring from a string literal type to a type variable whose
			// constraint includes an allowed placeholder type: infer from a
			// literal type corresponding to the constraint.
			if src.flags & TF_String_Literal != 0 && tgt.flags & TF_Type_Variable != 0 {
				inference_context := inf_get_inference_info_for_type(inf, tgt)
				constraint := inference_context != nil ? get_base_constraint_of_type(c, inference_context.type_parameter) : nil
				if constraint != nil && !is_type_any(constraint) {
					constraint_types := constraint.flags & TF_Union != 0 ? union_types(constraint) : []^Type{constraint}
					all_type_flags: Type_Flags
					for t in constraint_types { all_type_flags |= t.flags }
					// If the constraint contains `string`, no need to look for a more preferred type.
					if all_type_flags & TF_String == 0 {
						str := src.data.(Literal_Data).value.(string)
						// Exclude numbers / bigints when the string isn't a valid one.
						if all_type_flags & TF_Number_Like != 0 && !is_valid_number_string(str, true) {
							all_type_flags &= ~TF_Number_Like
						}
						if all_type_flags & TF_BigInt_Like != 0 && !is_valid_big_int_string(str, true) {
							all_type_flags &= ~TF_BigInt_Like
						}
						// For each type in the constraint, find the highest priority matching type.
						matching_type := c.never_type
						for right in constraint_types {
							matching_type = template_placeholder_preferred_type(c, matching_type, right, src, str, all_type_flags)
						}
						if matching_type.flags & TF_Never == 0 {
							inf_infer_from_types(inf, matching_type, tgt)
							continue
						}
					}
				}
			}
			inf_infer_from_types(inf, src, tgt)
		}
	}
}

@(private="file")
template_placeholder_preferred_type :: proc(c: ^Checker, left, right, source: ^Type, str: string, all_type_flags: Type_Flags) -> ^Type {
	intrinsic_name :: proc(t: ^Type) -> string {
		if d, ok := t.data.(Intrinsic_Data); ok { return d.intrinsic_name }
		return ""
	}
	if right.flags & all_type_flags == {} { return left }
	if left.flags & TF_String != 0 { return left }
	if right.flags & TF_String != 0 { return source }
	if left.flags & TF_Template_Literal != 0 { return left }
	if right.flags & TF_Template_Literal != 0 && is_type_matched_by_template_literal_type(c, source, right) { return source }
	if left.flags & TF_String_Mapping != 0 { return left }
	if right.flags & TF_String_Mapping != 0 && str == apply_string_mapping(c, right.symbol, str) { return source }
	if left.flags & TF_String_Literal != 0 { return left }
	if right.flags & TF_String_Literal != 0 && right.data.(Literal_Data).value.(string) == str { return right }
	if left.flags & TF_Number != 0 { return left }
	if right.flags & TF_Number != 0 { return get_number_literal_type(c, string_to_number(str)) }
	if left.flags & TF_Enum != 0 { return left }
	if right.flags & TF_Enum != 0 { return get_number_literal_type(c, string_to_number(str)) }
	if left.flags & TF_Number_Literal != 0 { return left }
	if right.flags & TF_Number_Literal != 0 && right.data.(Literal_Data).value.(f64) == string_to_number(str) { return right }
	if left.flags & TF_BigInt != 0 { return left }
	if right.flags & TF_BigInt != 0 { return parse_big_int_literal_type(c, str) }
	if left.flags & TF_BigInt_Literal != 0 { return left }
	if right.flags & TF_BigInt_Literal != 0 && pseudo_big_int_to_string(right.data.(Literal_Data).value.(Pseudo_Big_Int)) == str { return right }
	if left.flags & TF_Boolean != 0 { return left }
	if right.flags & TF_Boolean != 0 { return str == "true" ? c.true_type : str == "false" ? c.false_type : c.boolean_type }
	if left.flags & TF_Boolean_Literal != 0 { return left }
	if right.flags & TF_Boolean_Literal != 0 && intrinsic_name(right) == str { return right }
	if left.flags & TF_Undefined != 0 { return left }
	if right.flags & TF_Undefined != 0 && intrinsic_name(right) == str { return right }
	if left.flags & TF_Null != 0 { return left }
	if right.flags & TF_Null != 0 && intrinsic_name(right) == str { return right }
	return left
}

inf_infer_from_generic_mapped_types :: proc(inf: ^Inferrer, source, target: ^Type) {
	c := inf.c
	// { [P in S]: X } and { [P in T]: Y }: infer from S to T and from X to Y.
	inf_infer_from_types(inf, get_constraint_type_from_mapped_type(c, source), get_constraint_type_from_mapped_type(c, target))
	inf_infer_from_types(inf, get_template_type_from_mapped_type(c, source), get_template_type_from_mapped_type(c, target))
	source_name_type := get_name_type_from_mapped_type(c, source)
	target_name_type := get_name_type_from_mapped_type(c, target)
	if source_name_type != nil && target_name_type != nil { inf_infer_from_types(inf, source_name_type, target_name_type) }
}

inf_infer_from_object_types :: proc(inf: ^Inferrer, source, target: ^Type) {
	c := inf.c
	if get_object_flags(source) & OF_Reference != 0 && get_object_flags(target) & OF_Reference != 0 &&
	   (type_target(source) == type_target(target) || is_array_type(c, source) && is_array_type(c, target)) {
		// References to the same generic type: infer from type arguments.
		inf_infer_from_type_arguments(inf, get_type_arguments(c, source), get_type_arguments(c, target), get_variances(c, type_target(source)))
		return
	}
	if is_generic_mapped_type(c, source) && is_generic_mapped_type(c, target) {
		inf_infer_from_generic_mapped_types(inf, source, target)
	}
	if get_object_flags(target) & OF_Mapped != 0 && mapped_name_type_node(target) == nil {
		constraint_type := get_constraint_type_from_mapped_type(c, target)
		if inf_infer_to_mapped_type(inf, source, target, constraint_type) {
			return
		}
	}
	// Infer from the members only if the two types are possibly related.
	if types_definitely_unrelated(c, source, target) {
		return
	}
	if is_array_or_tuple_type(c, source) {
		if is_tuple_type(target) {
			source_arity := get_type_reference_arity(source)
			target_arity := get_type_reference_arity(target)
			element_types := get_type_arguments(c, target)
			target_tuple := iface(type_target(target)).tuple
			element_flags := target_tuple.element_flags
			source_args := get_type_arguments(c, source)
			// Tuples with the same structure: simply infer between the element types.
			if is_tuple_type(source) && is_tuple_type_structure_matching(source, target) {
				for i in 0 ..< target_arity {
					inf_infer_from_types(inf, source_args[i], element_types[i])
				}
				return
			}
			source_tuple: ^Tuple_Info = is_tuple_type(source) ? iface(type_target(source)).tuple : nil
			start_length := source_tuple != nil ? min(source_tuple.fixed_length, target_tuple.fixed_length) : 0
			end_length := min(source_tuple != nil ? get_end_element_count(type_target(source), EF_Fixed) : 0, target_tuple.combined_flags & EF_Variable != {} ? get_end_element_count(type_target(target), EF_Fixed) : 0)
			// Infer between starting fixed elements.
			for i in 0 ..< start_length {
				inf_infer_from_types(inf, source_args[i], element_types[i])
			}
			if source_tuple == nil || source_arity - start_length - end_length == 1 && source_tuple.element_flags[start_length] & EF_Rest != {} {
				// A single rest element remains in source: infer from it to every element in target.
				rest_type := source_args[start_length]
				for i in start_length ..< target_arity - end_length {
					inf_infer_from_types(inf, element_flags[i] & EF_Variadic != {} ? create_array_type(c, rest_type) : rest_type, element_types[i])
				}
			} else {
				middle_length := target_arity - start_length - end_length
				if middle_length == 2 {
					if element_flags[start_length] & element_flags[start_length + 1] & EF_Variadic != {} {
						// Middle of target is [...T, ...U] and source is a tuple type.
						target_info := inf_get_inference_info_for_type(inf, element_types[start_length])
						if target_info != nil && target_info.implied_arity >= 0 {
							// Infer slices from source based on implied arity of T.
							inf_infer_from_types(inf, slice_tuple_type(c, source, start_length, end_length + source_arity - target_info.implied_arity), element_types[start_length])
							inf_infer_from_types(inf, slice_tuple_type(c, source, start_length + target_info.implied_arity, end_length), element_types[start_length + 1])
						}
					} else if element_flags[start_length] & EF_Variadic != {} && element_flags[start_length + 1] & EF_Rest != {} {
						// Middle of target is [...T, ...rest]: use T's fixed-size constraint arity.
						info := inf_get_inference_info_for_type(inf, element_types[start_length])
						param := info != nil ? info.type_parameter : nil
						constraint := param != nil ? get_base_constraint_of_type(c, param) : nil
						if constraint != nil && is_tuple_type(constraint) && iface(type_target(constraint)).tuple.combined_flags & EF_Variable == {} {
							implied_arity := iface(type_target(constraint)).tuple.fixed_length
							inf_infer_from_types(inf, slice_tuple_type(c, source, start_length, source_arity - (start_length + implied_arity)), element_types[start_length])
							inf_infer_from_types(inf, get_element_type_of_slice_of_tuple_type(c, source, start_length + implied_arity, end_length), element_types[start_length + 1])
						}
					} else if element_flags[start_length] & EF_Rest != {} && element_flags[start_length + 1] & EF_Variadic != {} {
						// Middle of target is [...rest, ...T]: use T's fixed-size constraint arity.
						info := inf_get_inference_info_for_type(inf, element_types[start_length + 1])
						param := info != nil ? info.type_parameter : nil
						constraint := param != nil ? get_base_constraint_of_type(c, param) : nil
						if constraint != nil && is_tuple_type(constraint) && iface(type_target(constraint)).tuple.combined_flags & EF_Variable == {} {
							implied_arity := iface(type_target(constraint)).tuple.fixed_length
							end_index := source_arity - get_end_element_count(type_target(target), EF_Fixed)
							start_index := end_index - implied_arity
							labeled := source_tuple.labeled_element_declarations
							trailing_slice := create_tuple_type(c, clone_types(source_args[start_index:end_index]), clone_element_flags(source_tuple.element_flags[start_index:end_index]), false, labeled != nil ? labeled[start_index:end_index] : nil)
							inf_infer_from_types(inf, get_element_type_of_slice_of_tuple_type(c, source, start_length, end_length + implied_arity), element_types[start_length])
							inf_infer_from_types(inf, trailing_slice, element_types[start_length + 1])
						}
					}
				} else if middle_length == 1 && element_flags[start_length] & EF_Variadic != {} {
					// Middle of target is exactly one variadic element: infer the
					// slice between the fixed parts in the source. If the target ends
					// in optional element(s), make a lower priority speculative inference.
					ends_in_optional := element_flags[target_arity - 1] & EF_Optional != {}
					source_slice := slice_tuple_type(c, source, start_length, end_length)
					inf_infer_with_priority(inf, source_slice, element_types[start_length], ends_in_optional ? IP_Speculative_Tuple : IP_None)
				} else if middle_length == 1 && element_flags[start_length] & EF_Rest != {} {
					// Middle of target is exactly one rest element: infer the union of
					// the middle source element types.
					rest_type := get_element_type_of_slice_of_tuple_type(c, source, start_length, end_length)
					if rest_type != nil {
						inf_infer_from_types(inf, rest_type, element_types[start_length])
					}
				}
			}
			// Infer between ending fixed elements.
			for i in 0 ..< end_length {
				inf_infer_from_types(inf, source_args[source_arity - i - 1], element_types[target_arity - i - 1])
			}
			return
		}
		if is_array_type(c, target) {
			inf_infer_from_index_types(inf, source, target)
			return
		}
	}
	inf_infer_from_properties(inf, source, target)
	inf_infer_from_signatures(inf, source, target, .Call)
	inf_infer_from_signatures(inf, source, target, .Construct)
	inf_infer_from_index_types(inf, source, target)
}

clone_element_flags :: proc(flags: []Element_Flags) -> []Element_Flags {
	out := make([]Element_Flags, len(flags))
	copy(out, flags)
	return out
}

inf_infer_from_properties :: proc(inf: ^Inferrer, source, target: ^Type) {
	c := inf.c
	for target_prop in get_properties_of_object_type(c, target) {
		source_prop := get_property_of_type(c, source, target_prop.escaped_name)
		if source_prop == nil { continue }
		skip := false
		for d in source_prop.declarations {
			if has_skip_direct_inference_flag(c, d) { skip = true; break }
		}
		if !skip {
			inf_infer_from_types(inf,
				remove_missing_type(c, get_type_of_symbol(c, source_prop), .Optional in source_prop.flags),
				remove_missing_type(c, get_type_of_symbol(c, target_prop), .Optional in target_prop.flags))
		}
	}
}

inf_infer_from_signatures :: proc(inf: ^Inferrer, source, target: ^Type, kind: Signature_Kind) {
	c := inf.c
	source_signatures := get_signatures_of_type(c, source, kind)
	source_len := len(source_signatures)
	if source_len > 0 {
		// Match source and target signatures from the bottom up; with fewer
		// source signatures, infer from the first source signature to the
		// excess target signatures.
		target_signatures := get_signatures_of_type(c, target, kind)
		target_len := len(target_signatures)
		for i in 0 ..< target_len {
			source_index := max(source_len - target_len + i, 0)
			inf_infer_from_signature(inf, get_base_signature(c, source_signatures[source_index]), get_erased_signature(c, target_signatures[i]))
		}
	}
}

inf_infer_from_signature :: proc(inf: ^Inferrer, source, target: ^Signature) {
	c := inf.c
	if source.flags & SIGF_Is_Non_Inferrable == 0 {
		save_bivariant := inf.bivariant
		kind := target.declaration != nil ? target.declaration.kind : ast.Kind.Unknown
		// Once we descend into a bivariant signature we remain bivariant.
		inf.bivariant = inf.bivariant || kind == .Method_Declaration || kind == .Method_Signature || kind == .Constructor
		apply_to_parameter_types(c, source, target, Type_Pair_Callback{
			func = proc(c: ^Checker, data: rawptr, s, t: ^Type) {
				inf_infer_from_contravariant_types_if_strict_function_types(cast(^Inferrer)data, s, t)
			},
			data = inf,
		})
		inf.bivariant = save_bivariant
	}
	apply_to_return_types(c, source, target, Type_Pair_Callback{
		func = proc(c: ^Checker, data: rawptr, s, t: ^Type) {
			inf_infer_from_types(cast(^Inferrer)data, s, t)
		},
		data = inf,
	})
}

inf_infer_from_index_types :: proc(inf: ^Inferrer, source, target: ^Type) {
	c := inf.c
	// Inferences across mapped type index signatures are much like inferences
	// to homomorphic variables.
	priority := get_object_flags(source) & get_object_flags(target) & OF_Mapped != 0 ? IP_Homomorphic_Mapped_Type : IP_None
	index_infos := get_index_infos_of_type(c, target)
	if is_object_type_with_inferable_index(c, source) {
		for target_info in index_infos {
			prop_types: [dynamic]^Type
			for prop in get_properties_of_type(c, source) {
				if is_applicable_index_type(c, get_literal_type_from_property(c, prop, TF_String_Or_Number_Literal_Or_Unique), target_info.key_type) {
					prop_type := get_type_of_symbol(c, prop)
					append(&prop_types, .Optional in prop.flags ? remove_missing_or_undefined_type(c, prop_type) : prop_type)
				}
			}
			for info in get_index_infos_of_type(c, source) {
				if is_applicable_index_type(c, info.key_type, target_info.key_type) {
					append(&prop_types, info.type)
				}
			}
			if len(prop_types) > 0 {
				inf_infer_with_priority(inf, get_union_type(c, prop_types[:]), target_info.type, priority)
			}
		}
	}
	for target_info in index_infos {
		source_info := get_applicable_index_info(c, source, target_info.key_type)
		if source_info != nil {
			inf_infer_with_priority(inf, source_info.type, target_info.type, priority)
		}
	}
}

is_type_or_base_identical_to :: proc(c: ^Checker, s, t: ^Type) -> bool {
	if t == c.missing_type { return s == t }
	return is_type_identical_to(c, s, t) || t.flags & TF_String != 0 && s.flags & TF_String_Literal != 0 || t.flags & TF_Number != 0 && s.flags & TF_Number_Literal != 0
}

is_type_closely_matched_by :: proc(c: ^Checker, s, t: ^Type) -> bool {
	return s.flags & TF_Object != 0 && t.flags & TF_Object != 0 && s.symbol != nil && s.symbol == t.symbol ||
		s.alias_symbol != nil && s.alias_type_arguments != nil && s.alias_symbol == t.alias_symbol
}

has_primitive_constraint :: proc(c: ^Checker, type: ^Type) -> bool {
	constraint := get_constraint_of_type_parameter(c, type)
	if constraint == nil { return false }
	t := constraint.flags & TF_Conditional != 0 ? get_default_constraint_of_conditional_type(c, constraint) : constraint
	return maybe_type_of_kind(c, t, TF_Primitive | TF_Index | TF_Template_Literal | TF_String_Mapping)
}

is_object_or_array_literal_type :: proc(type: ^Type) -> bool {
	return get_object_flags(type) & (OF_Object_Literal | OF_Array_Literal) != 0
}

union_object_and_array_literal_candidates :: proc(c: ^Checker, candidates: []^Type) -> []^Type {
	if len(candidates) > 1 {
		object_literals: [dynamic]^Type
		for t in candidates {
			if is_object_or_array_literal_type(t) { append(&object_literals, t) }
		}
		if len(object_literals) > 0 {
			literals_type := get_union_type(c, object_literals[:], .Subtype)
			result: [dynamic]^Type
			for t in candidates {
				if !is_object_or_array_literal_type(t) { append(&result, t) }
			}
			append(&result, literals_type)
			return result[:]
		}
	}
	return candidates
}

get_contravariant_inference :: proc(c: ^Checker, inference: ^Inference_Info) -> ^Type {
	return inference.priority & IP_Priority_Implies_Combination != 0 ? get_intersection_type(c, inference.contra_candidates[:]) : get_common_subtype(c, inference.contra_candidates[:])
}

get_covariant_inference :: proc(c: ^Checker, inference: ^Inference_Info, signature: ^Signature) -> ^Type {
	// Replace all object and array literal types with a single widened and
	// normalized type.
	candidates := union_object_and_array_literal_candidates(c, inference.candidates[:])
	// Widen inferred literal types if all inferences were made to top-level
	// occurrences of the type parameter, it has no primitive constraint, and it
	// was fixed or does not occur at top-level in the return type.
	primitive_constraint := has_primitive_constraint(c, inference.type_parameter) || is_const_type_variable(c, inference.type_parameter)
	widen_literal_types := !primitive_constraint && inference.top_level && (inference.is_fixed || !is_type_parameter_at_top_level_in_return_type(c, signature, inference.type_parameter))
	base_candidates := candidates
	if primitive_constraint || widen_literal_types {
		mapped := make([]^Type, len(candidates))
		for t, i in candidates {
			mapped[i] = primitive_constraint ? get_regular_type_of_literal_type(c, t) : get_widened_literal_type(c, t)
		}
		base_candidates = mapped
	}
	// A position that implies a combined result infers a union type;
	// otherwise infer a common supertype.
	unwidened_type := inference.priority & IP_Priority_Implies_Combination != 0 ? get_union_type(c, base_candidates, .Subtype) : get_common_supertype(c, base_candidates)
	return get_widened_type(c, unwidened_type)
}

get_inferred_type :: proc(c: ^Checker, ctx: ^Inference_Context, index: int) -> ^Type {
	inference := ctx.inferences[index]
	if inference.inferred_type == nil {
		inferred_type: ^Type
		fallback_type: ^Type
		if ctx.signature != nil {
			inferred_covariant_type := len(inference.candidates) > 0 ? get_covariant_inference(c, inference, ctx.signature) : nil
			inferred_contravariant_type := len(inference.contra_candidates) > 0 ? get_contravariant_inference(c, inference) : nil
			if inferred_covariant_type != nil || inferred_contravariant_type != nil {
				// With both co- and contra-variant inferences, prefer the covariant
				// one if it is not 'never' or 'any', is assignable to some
				// contravariant inference, and no other type parameter constrained
				// to this one has conflicting inferences.
				prefer_covariant_type := false
				if inferred_covariant_type != nil {
					if inferred_contravariant_type == nil {
						prefer_covariant_type = true
					} else if inferred_covariant_type.flags & (TF_Never | TF_Any) == 0 {
						some_assignable := false
						for t in inference.contra_candidates {
							if is_type_assignable_to(c, inferred_covariant_type, t) { some_assignable = true; break }
						}
						if some_assignable {
							all_ok := true
							outer: for other in ctx.inferences {
								if other != inference && get_constraint_of_type_parameter(c, other.type_parameter) != inference.type_parameter { continue }
								for t in other.candidates {
									if !is_type_assignable_to(c, t, inferred_covariant_type) { all_ok = false; break outer }
								}
							}
							prefer_covariant_type = all_ok
						}
					}
				}
				inferred_type = prefer_covariant_type ? inferred_covariant_type : inferred_contravariant_type
				fallback_type = prefer_covariant_type ? inferred_contravariant_type : inferred_covariant_type
			} else if ctx.flags & IF_No_Default != 0 {
				// silentNeverType signals no inferences.
				inferred_type = c.silent_never_type
			} else {
				// Infer either the default or the empty object type when no
				// inferences were made.
				default_type := get_default_from_type_parameter(c, inference.type_parameter)
				if default_type != nil {
					// Forward references to type parameters are instantiated to the
					// empty object type.
					inferred_type = instantiate_type(c, default_type, merge_type_mappers(c, create_backreference_mapper(c, ctx, index), ctx.non_fixing_mapper))
				}
			}
		} else {
			inferred_type = get_type_from_inference(c, inference)
		}

		inference.inferred_type = inferred_type != nil ? inferred_type : get_default_type_argument_type(c, ctx.flags & IF_Any_Default != 0)

		constraint := get_constraint_of_type_parameter(c, inference.type_parameter)
		if constraint != nil {
			instantiated_constraint := instantiate_type(c, constraint, ctx.non_fixing_mapper)
			if inferred_type == nil || compare(c, ctx.compare_types, inferred_type, get_type_with_this_argument(c, instantiated_constraint, inferred_type)) == T_False {
				// If the fallback type satisfies the constraint, pick it; otherwise pick the constraint.
				if fallback_type != nil && compare(c, ctx.compare_types, fallback_type, get_type_with_this_argument(c, instantiated_constraint, fallback_type)) != T_False {
					inference.inferred_type = fallback_type
				} else {
					inference.inferred_type = instantiated_constraint
				}
			}
		}
		clear_active_mapper_caches(c)
	}
	return inference.inferred_type
}

get_default_type_argument_type :: proc(c: ^Checker, is_in_java_script_file: bool) -> ^Type {
	return is_in_java_script_file ? c.any_type : c.unknown_type
}

get_inferred_types :: proc(c: ^Checker, ctx: ^Inference_Context) -> []^Type {
	result := make([]^Type, len(ctx.inferences))
	for i in 0 ..< len(ctx.inferences) {
		result[i] = get_inferred_type(c, ctx, i)
	}
	return result
}
