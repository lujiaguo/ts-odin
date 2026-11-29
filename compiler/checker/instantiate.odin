package checker

// Type mappers and instantiation (checker.ts instantiateList ..
// getTypeWithoutSignatures, plus couldContainTypeVariables).

import "core:fmt"
import "core:strings"

import "../ast"
import diag "../diagnostics"

instantiate_types :: proc(c: ^Checker, types: []^Type, mapper: ^Type_Mapper) -> []^Type {
	for item, i in types {
		mapped := instantiate_type(c, item, mapper)
		if item != mapped {
			result := make([]^Type, len(types), c.allocator)
			copy(result, types[:i])
			result[i] = mapped
			for j in i + 1 ..< len(types) { result[j] = instantiate_type(c, types[j], mapper) }
			return result
		}
	}
	return types
}

instantiate_signatures :: proc(c: ^Checker, signatures: []^Signature, mapper: ^Type_Mapper) -> []^Signature {
	for item, i in signatures {
		mapped := instantiate_signature(c, item, mapper)
		if item != mapped {
			result := make([]^Signature, len(signatures), c.allocator)
			copy(result, signatures[:i])
			result[i] = mapped
			for j in i + 1 ..< len(signatures) { result[j] = instantiate_signature(c, signatures[j], mapper) }
			return result
		}
	}
	return signatures
}

instantiate_index_infos :: proc(c: ^Checker, index_infos: []^Index_Info, mapper: ^Type_Mapper) -> []^Index_Info {
	for item, i in index_infos {
		mapped := instantiate_index_info(c, item, mapper)
		if item != mapped {
			result := make([]^Index_Info, len(index_infos), c.allocator)
			copy(result, index_infos[:i])
			result[i] = mapped
			for j in i + 1 ..< len(index_infos) { result[j] = instantiate_index_info(c, index_infos[j], mapper) }
			return result
		}
	}
	return index_infos
}

instantiate_symbols :: proc(c: ^Checker, symbols: []^Symbol, mapper: ^Type_Mapper) -> []^Symbol {
	for item, i in symbols {
		mapped := instantiate_symbol(c, item, mapper)
		if item != mapped {
			result := make([]^Symbol, len(symbols), c.allocator)
			copy(result, symbols[:i])
			result[i] = mapped
			for j in i + 1 ..< len(symbols) { result[j] = instantiate_symbol(c, symbols[j], mapper) }
			return result
		}
	}
	return symbols
}

// create_type_mapper: a nil `targets` maps every source to `any`. The
// slices are copied, so callers may pass stack literals.
create_type_mapper :: proc(c: ^Checker, sources: []^Type, targets: []^Type) -> ^Type_Mapper {
	if len(sources) == 1 {
		return make_unary_type_mapper(c, sources[0], targets != nil ? targets[0] : c.any_type)
	}
	return make_array_type_mapper(c, sources, targets)
}

get_mapped_type :: proc(c: ^Checker, type: ^Type, mapper: ^Type_Mapper) -> ^Type {
	switch mapper.kind {
	case .Simple:
		return type == mapper.source ? mapper.target : type
	case .Array:
		for s, i in mapper.sources {
			if type == s { return mapper.targets != nil ? mapper.targets[i] : c.any_type }
		}
		return type
	case .Deferred:
		for s, i in mapper.sources {
			if type == s {
				dt := mapper.deferred_targets[i]
				return dt.func(c, dt.data)
			}
		}
		return type
	case .Function:
		return mapper.func(c, mapper.func_data, type)
	case .Composite, .Merged:
		t1 := get_mapped_type(c, type, mapper.mapper1)
		return t1 != type && mapper.kind == .Composite ? instantiate_type(c, t1, mapper.mapper2) : get_mapped_type(c, t1, mapper.mapper2)
	}
	return type
}

make_unary_type_mapper :: proc(c: ^Checker, source, target: ^Type) -> ^Type_Mapper {
	m := new(Type_Mapper, c.allocator)
	m.kind = .Simple
	m.source = source
	m.target = target
	return m
}

make_array_type_mapper :: proc(c: ^Checker, sources: []^Type, targets: []^Type) -> ^Type_Mapper {
	m := new(Type_Mapper, c.allocator)
	m.kind = .Array
	m.sources = make([]^Type, len(sources), c.allocator)
	copy(m.sources, sources)
	if targets != nil {
		m.targets = make([]^Type, len(targets), c.allocator)
		copy(m.targets, targets)
	}
	return m
}

make_deferred_type_mapper :: proc(c: ^Checker, sources: []^Type, targets: []Deferred_Target) -> ^Type_Mapper {
	m := new(Type_Mapper, c.allocator)
	m.kind = .Deferred
	m.sources = make([]^Type, len(sources), c.allocator)
	copy(m.sources, sources)
	m.deferred_targets = make([]Deferred_Target, len(targets), c.allocator)
	copy(m.deferred_targets, targets)
	return m
}

make_composite_type_mapper :: proc(c: ^Checker, kind: Type_Map_Kind, mapper1, mapper2: ^Type_Mapper) -> ^Type_Mapper {
	m := new(Type_Mapper, c.allocator)
	m.kind = kind
	m.mapper1 = mapper1
	m.mapper2 = mapper2
	return m
}

create_type_eraser :: proc(c: ^Checker, sources: []^Type) -> ^Type_Mapper {
	return create_type_mapper(c, sources, nil)
}

create_backreference_mapper :: proc(c: ^Checker, ctx: ^Inference_Context, index: int) -> ^Type_Mapper {
	forward := ctx.inferences[index:]
	sources := make([]^Type, len(forward), c.allocator)
	targets := make([]^Type, len(forward), c.allocator)
	for inf, i in forward {
		sources[i] = inf.type_parameter
		targets[i] = c.unknown_type
	}
	return create_type_mapper(c, sources, targets)
}

create_outer_return_mapper :: proc(c: ^Checker, ctx: ^Inference_Context) -> ^Type_Mapper {
	if ctx.outer_return_mapper == nil {
		ctx.outer_return_mapper = merge_type_mappers(c, ctx.return_mapper, clone_inference_context(c, ctx).mapper)
	}
	return ctx.outer_return_mapper
}

combine_type_mappers :: proc(c: ^Checker, mapper1, mapper2: ^Type_Mapper) -> ^Type_Mapper {
	return mapper1 != nil ? make_composite_type_mapper(c, .Composite, mapper1, mapper2) : mapper2
}

merge_type_mappers :: proc(c: ^Checker, mapper1, mapper2: ^Type_Mapper) -> ^Type_Mapper {
	return mapper1 != nil ? make_composite_type_mapper(c, .Merged, mapper1, mapper2) : mapper2
}

prepend_type_mapping :: proc(c: ^Checker, source, target: ^Type, mapper: ^Type_Mapper) -> ^Type_Mapper {
	return mapper == nil ? make_unary_type_mapper(c, source, target) : make_composite_type_mapper(c, .Merged, make_unary_type_mapper(c, source, target), mapper)
}

append_type_mapping :: proc(c: ^Checker, mapper: ^Type_Mapper, source, target: ^Type) -> ^Type_Mapper {
	return mapper == nil ? make_unary_type_mapper(c, source, target) : make_composite_type_mapper(c, .Merged, mapper, make_unary_type_mapper(c, source, target))
}

get_restrictive_type_parameter :: proc(c: ^Checker, tp: ^Type) -> ^Type {
	tpd := type_param(tp)
	if tpd.constraint == nil && get_constraint_declaration(tp) == nil || tpd.constraint == c.no_constraint_type { return tp }
	if tp.restrictive_instantiation == nil {
		tp.restrictive_instantiation = create_type_parameter(c, tp.symbol)
		type_param(tp.restrictive_instantiation).constraint = c.no_constraint_type
	}
	return tp.restrictive_instantiation
}

clone_type_parameter :: proc(c: ^Checker, type_parameter: ^Type) -> ^Type {
	result := create_type_parameter(c, type_parameter.symbol)
	type_param(result).target = type_parameter
	return result
}

instantiate_type_predicate :: proc(c: ^Checker, predicate: ^Type_Predicate, mapper: ^Type_Mapper) -> ^Type_Predicate {
	return create_type_predicate(c, predicate.kind, predicate.parameter_name, predicate.parameter_index, instantiate_type(c, predicate.type, mapper))
}

instantiate_signature :: proc(c: ^Checker, signature: ^Signature, mapper_in: ^Type_Mapper, erase_type_parameters := false) -> ^Signature {
	mapper := mapper_in
	fresh_type_parameters: []^Type
	if signature.type_parameters != nil && !erase_type_parameters {
		fresh_type_parameters = make([]^Type, len(signature.type_parameters), c.allocator)
		for tp, i in signature.type_parameters { fresh_type_parameters[i] = clone_type_parameter(c, tp) }
		mapper = combine_type_mappers(c, create_type_mapper(c, signature.type_parameters, fresh_type_parameters), mapper)
		for tp in fresh_type_parameters { type_param(tp).mapper = mapper }
	}
	this_parameter := signature.this_parameter != nil ? instantiate_symbol(c, signature.this_parameter, mapper) : nil
	result := create_signature(c, signature.declaration, fresh_type_parameters, this_parameter, instantiate_symbols(c, signature.parameters, mapper), nil, nil, signature.min_argument_count, signature.flags & SIGF_Propagating_Flags)
	result.target = signature
	result.mapper = mapper
	return result
}

instantiate_symbol :: proc(c: ^Checker, symbol_in: ^Symbol, mapper_in: ^Type_Mapper) -> ^Symbol {
	symbol := symbol_in
	mapper := mapper_in
	links := get_symbol_links(c, symbol)
	if links.type != nil && !could_contain_type_variables(c, links.type) {
		if .Set_Accessor not_in symbol.flags { return symbol }
		if links.write_type != nil && !could_contain_type_variables(c, links.write_type) { return symbol }
	}
	if get_check_flags(symbol) & CF_Instantiated != 0 {
		symbol = links.target
		mapper = combine_type_mappers(c, links.mapper, mapper)
		links = get_symbol_links(c, symbol)
	}
	result := create_symbol(c, symbol.flags, symbol.escaped_name, CF_Instantiated | get_check_flags(symbol) & (CF_Readonly | CF_Late | CF_Optional_Parameter | CF_Rest_Parameter))
	result.declarations = symbol.declarations
	result.parent = symbol.parent
	rl := get_symbol_links(c, result)
	rl.target = symbol
	rl.mapper = mapper
	if symbol.value_declaration != nil { result.value_declaration = symbol.value_declaration }
	if links.name_type != nil { rl.name_type = links.name_type }
	return result
}

@(private = "file")
type_instantiations :: proc(type: ^Type) -> ^^map[string]^Type {
	#partial switch &d in type.data {
	case Reference_Data: return &d.instantiations
	case Interface_Data: return &d.instantiations
	case Anonymous_Data: return &d.instantiations
	case Mapped_Data: return &d.instantiations
	}
	panic("type has no instantiation cache")
}

@(private = "file")
type_mapper_of :: proc(type: ^Type) -> ^Type_Mapper {
	#partial switch d in type.data {
	case Reference_Data: return d.mapper
	case Interface_Data: return d.mapper
	case Anonymous_Data: return d.mapper
	case Mapped_Data: return d.mapper
	}
	return nil
}

@(private = "file")
type_node_of :: proc(type: ^Type) -> ^Node {
	#partial switch d in type.data {
	case Reference_Data: return d.node
	case Interface_Data: return d.node
	case Anonymous_Data: return d.node
	case Mapped_Data: return d.node
	}
	return nil
}

@(private = "file")
anon_target_of :: proc(type: ^Type) -> ^Type {
	#partial switch d in type.data {
	case Anonymous_Data: return d.target
	case Mapped_Data: return d.target
	}
	return nil
}

get_object_type_instantiation :: proc(c: ^Checker, type: ^Type, mapper: ^Type_Mapper, alias_symbol: ^Symbol = nil, alias_type_arguments: []^Type = nil) -> ^Type {
	declaration: ^Node
	if type.object_flags & OF_Reference != 0 {
		declaration = type_node_of(type)
	} else if type.object_flags & OF_Instantiation_Expression_Type != 0 {
		declaration = type_node_of(type)
	} else {
		declaration = type.symbol.declarations[0]
	}
	links := get_node_links(c, declaration)
	target: ^Type
	if type.object_flags & OF_Reference != 0 {
		target = links.resolved_type
	} else if type.object_flags & OF_Instantiated != 0 {
		target = anon_target_of(type)
	} else {
		target = type
	}
	if !links.outer_type_parameters_set {
		outer_type_parameters := get_outer_type_parameters(c, declaration, true)
		if is_js_constructor(c, declaration) {
			template_tag_parameters := get_type_parameters_from_declaration(c, declaration)
			outer_type_parameters = concat(outer_type_parameters, template_tag_parameters)
		}
		type_parameters := outer_type_parameters
		filter_by_reference := (target.object_flags & (OF_Reference | OF_Instantiation_Expression_Type) != 0 || target.symbol.flags & {.Method, .Type_Literal} != {}) && target.alias_type_arguments == nil
		if filter_by_reference && len(type_parameters) > 0 {
			single := [1]^Node{declaration}
			all_declarations: []^Node = type.object_flags & (OF_Reference | OF_Instantiation_Expression_Type) != 0 ? single[:] : type.symbol.declarations[:]
			filtered := make([dynamic]^Type, c.allocator)
			for tp in type_parameters {
				for d in all_declarations {
					if is_type_parameter_possibly_referenced(c, tp, d) { append(&filtered, tp); break }
				}
			}
			type_parameters = filtered[:]
		}
		links.outer_type_parameters = type_parameters
		links.outer_type_parameters_set = true
	}
	type_parameters := links.outer_type_parameters
	if len(type_parameters) > 0 {
		combined_mapper := combine_type_mappers(c, type_mapper_of(type), mapper)
		type_arguments := make([]^Type, len(type_parameters), c.allocator)
		for t, i in type_parameters { type_arguments[i] = get_mapped_type(c, t, combined_mapper) }
		new_alias_symbol := alias_symbol != nil ? alias_symbol : type.alias_symbol
		new_alias_type_arguments := alias_symbol != nil ? alias_type_arguments : instantiate_types(c, type.alias_type_arguments, mapper)
		id := concat(get_type_list_id(type_arguments), get_alias_id(new_alias_symbol, new_alias_type_arguments))
		insts := type_instantiations(target)
		if insts^ == nil {
			insts^ = new(map[string]^Type, c.allocator)
			insts^^[concat(get_type_list_id(type_parameters), get_alias_id(target.alias_symbol, target.alias_type_arguments))] = target
		}
		result, ok := insts^^[id]
		if !ok {
			new_mapper := create_type_mapper(c, type_parameters, type_arguments)
			if target.object_flags & OF_Single_Signature_Type != 0 && mapper != nil {
				new_mapper = combine_type_mappers(c, new_mapper, mapper)
			}
			if target.object_flags & OF_Reference != 0 {
				result = create_deferred_type_reference(c, type_ref(type).target, type_ref(type).node, new_mapper, new_alias_symbol, new_alias_type_arguments)
			} else if target.object_flags & OF_Mapped != 0 {
				result = instantiate_mapped_type(c, target, new_mapper, new_alias_symbol, new_alias_type_arguments)
			} else {
				result = instantiate_anonymous_type(c, target, new_mapper, new_alias_symbol, new_alias_type_arguments)
			}
			insts^^[id] = result
			result_object_flags := get_object_flags(result)
			if result.flags & TF_Object_Flags_Type != 0 && result_object_flags & OF_Could_Contain_Type_Variables_Computed == 0 {
				result_could_contain_type_variables := false
				for t in type_arguments { if could_contain_type_variables(c, t) { result_could_contain_type_variables = true; break } }
				if get_object_flags(result) & OF_Could_Contain_Type_Variables_Computed == 0 {
					if result_object_flags & (OF_Mapped | OF_Anonymous | OF_Reference) != 0 {
						result.object_flags |= OF_Could_Contain_Type_Variables_Computed | (result_could_contain_type_variables ? OF_Could_Contain_Type_Variables : 0)
					} else if !result_could_contain_type_variables {
						result.object_flags |= OF_Could_Contain_Type_Variables_Computed
					}
				}
			}
		}
		return result
	}
	return type
}

maybe_type_parameter_reference :: proc(node: ^Node) -> bool {
	parent := node.parent
	if parent.kind == .Type_Reference {
		tr := parent.data.(ast.Type_Reference)
		if tr.type_arguments != nil && node == tr.name { return false }
	}
	if parent.kind == .Import_Type {
		it := parent.data.(ast.Import_Type)
		if it.type_arguments != nil && node == it.qualifier { return false }
	}
	return true
}

@(private = "file")
Reference_Ctx :: struct {
	c:  ^Checker,
	tp: ^Type,
}

@(private = "file")
contains_reference :: proc(node: ^Node, user: rawptr) -> bool {
	x := cast(^Reference_Ctx)user
	c := x.c
	tp := x.tp
	#partial switch node.kind {
	case .This_Type:
		return type_param(tp).is_this_type
	case .Identifier:
		return !type_param(tp).is_this_type && ast.is_part_of_type_node(node) && maybe_type_parameter_reference(node) && get_type_from_type_node_worker(c, node) == tp
	case .Type_Query:
		tr := node.data.(ast.Type_Reference)
		first_identifier := get_first_identifier(tr.name)
		if !ast.is_this_identifier(first_identifier) {
			first_identifier_symbol := get_resolved_symbol(c, first_identifier)
			tp_declaration := tp.symbol.declarations[0]
			tp_scope: ^Node
			if tp_declaration.kind == .Type_Parameter {
				tp_scope = tp_declaration.parent
			} else if type_param(tp).is_this_type {
				tp_scope = tp_declaration
			}
			if len(first_identifier_symbol.declarations) > 0 && tp_scope != nil {
				for d in first_identifier_symbol.declarations {
					if is_node_descendant_of(d, tp_scope) { return true }
				}
				if tr.type_arguments != nil {
					for a in tr.type_arguments.nodes { if contains_reference(a, user) { return true } }
				}
				return false
			}
		}
		return true
	case .Method_Declaration, .Method_Signature:
		fl := node.data.(ast.Function_Like)
		if fl.type == nil && fl.body != nil { return true }
		if fl.type_parameters != nil {
			for n in fl.type_parameters.nodes { if contains_reference(n, user) { return true } }
		}
		if fl.parameters != nil {
			for n in fl.parameters.nodes { if contains_reference(n, user) { return true } }
		}
		return fl.type != nil && contains_reference(fl.type, user)
	}
	return ast.for_each_child(node, contains_reference, user)
}

is_type_parameter_possibly_referenced :: proc(c: ^Checker, tp: ^Type, node: ^Node) -> bool {
	if tp.symbol != nil && len(tp.symbol.declarations) == 1 {
		container := tp.symbol.declarations[0].parent
		ctx := Reference_Ctx{c, tp}
		for n := node; n != container; n = n.parent {
			if n == nil || n.kind == .Block { return true }
			if n.kind == .Conditional_Type && ast.for_each_child(n.data.(ast.Conditional_Type).extends_type, contains_reference, &ctx) { return true }
		}
		return contains_reference(node, &ctx)
	}
	return true
}

get_homomorphic_type_variable :: proc(c: ^Checker, type: ^Type) -> ^Type {
	constraint_type := get_constraint_type_from_mapped_type(c, type)
	if constraint_type.flags & TF_Index != 0 {
		type_variable := get_actual_type_variable(c, constraint_type.data.(Index_Data).type)
		if type_variable.flags & TF_Type_Parameter != 0 { return type_variable }
	}
	return nil
}

@(private = "file")
Mapped_Inst_Ctx :: struct {
	type:          ^Type,
	type_variable: ^Type,
	mapper:        ^Type_Mapper,
}

@(private = "file")
instantiate_constituent :: proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
	x := cast(^Mapped_Inst_Ctx)data
	if t.flags & (TF_Any_Or_Unknown | TF_Instantiable_Non_Primitive | TF_Object | TF_Intersection) != 0 && t != c.wildcard_type && !is_error_type(c, t) {
		if mapped_data(x.type).declaration.data.(ast.Mapped_Type).name_type == nil {
			use_array := is_array_type(c, t)
			if !use_array && t.flags & TF_Any != 0 && find_resolution_cycle_start_index(c, x.type_variable, .Immediate_Base_Constraint) < 0 {
				constraint := get_constraint_of_type_parameter(c, x.type_variable)
				use_array = constraint != nil && every_type(c, constraint, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_array_or_tuple_type(c, t) })
			}
			if use_array {
				return instantiate_mapped_array_type(c, t, x.type, prepend_type_mapping(c, x.type_variable, t, x.mapper))
			}
			if is_tuple_type(t) {
				return instantiate_mapped_tuple_type(c, t, x.type, x.type_variable, x.mapper)
			}
			if is_array_or_tuple_or_intersection(c, t) {
				ts := union_types(t)
				mapped := make([]^Type, len(ts), c.allocator)
				for m, i in ts { mapped[i] = instantiate_constituent(c, m, data) }
				return get_intersection_type(c, mapped)
			}
		}
		return instantiate_anonymous_type(c, x.type, prepend_type_mapping(c, x.type_variable, t, x.mapper))
	}
	return t
}

instantiate_mapped_type :: proc(c: ^Checker, type: ^Type, mapper: ^Type_Mapper, alias_symbol: ^Symbol = nil, alias_type_arguments: []^Type = nil) -> ^Type {
	type_variable := get_homomorphic_type_variable(c, type)
	if type_variable != nil {
		mapped_type_variable := instantiate_type(c, type_variable, mapper)
		if type_variable != mapped_type_variable {
			ctx := Mapped_Inst_Ctx{type, type_variable, mapper}
			return map_type_with_alias(c, get_reduced_type(c, mapped_type_variable), instantiate_constituent, &ctx, alias_symbol, alias_type_arguments)
		}
	}
	if instantiate_type(c, get_constraint_type_from_mapped_type(c, type), mapper) == c.wildcard_type { return c.wildcard_type }
	return instantiate_anonymous_type(c, type, mapper, alias_symbol, alias_type_arguments)
}

get_modified_readonly_state :: proc(state: bool, modifiers: int) -> bool {
	if modifiers & MTM_Include_Readonly != 0 { return true }
	if modifiers & MTM_Exclude_Readonly != 0 { return false }
	return state
}

instantiate_mapped_tuple_type :: proc(c: ^Checker, tuple_type, mapped_type, type_variable: ^Type, mapper: ^Type_Mapper) -> ^Type {
	tuple := iface(type_target(tuple_type)).tuple
	element_flags := tuple.element_flags
	fixed_length := tuple.fixed_length
	fixed_mapper := fixed_length > 0 ? prepend_type_mapping(c, type_variable, tuple_type, mapper) : mapper
	element_types := get_element_types(c, tuple_type)
	new_element_types := make([]^Type, len(element_types), c.allocator)
	has_error := false
	for type, i in element_types {
		flags := element_flags[i]
		t: ^Type
		if i < fixed_length {
			t = instantiate_mapped_type_template(c, mapped_type, get_string_literal_type(c, fmt.aprintf("%d", i, allocator = c.allocator)), flags & EF_Optional != 0, fixed_mapper)
		} else if flags & EF_Variadic != 0 {
			t = instantiate_type(c, mapped_type, prepend_type_mapping(c, type_variable, type, mapper))
		} else {
			t = get_element_type_of_array_type(c, instantiate_type(c, mapped_type, prepend_type_mapping(c, type_variable, create_array_type(c, type), mapper)))
			if t == nil { t = c.unknown_type }
		}
		if t == c.error_type { has_error = true }
		new_element_types[i] = t
	}
	modifiers := get_mapped_type_modifiers(mapped_type)
	new_element_flags := element_flags
	if modifiers & MTM_Include_Optional != 0 {
		new_element_flags = make([]Element_Flags, len(element_flags), c.allocator)
		for f, i in element_flags { new_element_flags[i] = f & EF_Required != 0 ? EF_Optional : f }
	} else if modifiers & MTM_Exclude_Optional != 0 {
		new_element_flags = make([]Element_Flags, len(element_flags), c.allocator)
		for f, i in element_flags { new_element_flags[i] = f & EF_Optional != 0 ? EF_Required : f }
	}
	new_readonly := get_modified_readonly_state(tuple.readonly, modifiers)
	if has_error { return c.error_type }
	return create_tuple_type(c, new_element_types, new_element_flags, new_readonly, tuple.labeled_element_declarations)
}

instantiate_mapped_array_type :: proc(c: ^Checker, array_type, mapped_type: ^Type, mapper: ^Type_Mapper) -> ^Type {
	element_type := instantiate_mapped_type_template(c, mapped_type, c.number_type, true, mapper)
	if is_error_type(c, element_type) { return c.error_type }
	return create_array_type(c, element_type, get_modified_readonly_state(is_readonly_array_type(c, array_type), get_mapped_type_modifiers(mapped_type)))
}

instantiate_mapped_type_template :: proc(c: ^Checker, type, key: ^Type, is_optional: bool, mapper: ^Type_Mapper) -> ^Type {
	md := mapped_data(type)
	template_mapper := append_type_mapping(c, mapper, get_type_parameter_from_mapped_type(c, type), key)
	prop_type := instantiate_type(c, get_template_type_from_mapped_type(c, md.target != nil ? md.target : type), template_mapper)
	modifiers := get_mapped_type_modifiers(type)
	if c.strict_null_checks && modifiers & MTM_Include_Optional != 0 && !maybe_type_of_kind(c, prop_type, TF_Undefined | TF_Void) {
		return get_optional_type(c, prop_type, true)
	}
	if c.strict_null_checks && modifiers & MTM_Exclude_Optional != 0 && is_optional {
		return get_type_with_facts(c, prop_type, TFA_NE_Undefined)
	}
	return prop_type
}

instantiate_anonymous_type :: proc(c: ^Checker, type: ^Type, mapper_in: ^Type_Mapper, alias_symbol: ^Symbol = nil, alias_type_arguments: []^Type = nil) -> ^Type {
	mapper := mapper_in
	assert(type.symbol != nil, "anonymous type must have symbol to be instantiated")
	result := create_object_type(c, type.object_flags & ~(OF_Could_Contain_Type_Variables_Computed | OF_Could_Contain_Type_Variables) | OF_Instantiated, type.symbol)
	anon: ^Anonymous_Data
	if type.object_flags & OF_Mapped != 0 {
		result.data = Mapped_Data{declaration = mapped_data(type).declaration}
		orig_type_parameter := get_type_parameter_from_mapped_type(c, type)
		fresh_type_parameter := clone_type_parameter(c, orig_type_parameter)
		mapped_data(result).type_parameter = fresh_type_parameter
		mapper = combine_type_mappers(c, make_unary_type_mapper(c, orig_type_parameter, fresh_type_parameter), mapper)
		type_param(fresh_type_parameter).mapper = mapper
		anon = &mapped_data(result).anon
	} else {
		anon = &result.data.(Anonymous_Data)
	}
	if type.object_flags & OF_Instantiation_Expression_Type != 0 {
		anon.node = type.data.(Anonymous_Data).node
	}
	anon.target = type
	anon.mapper = mapper
	result.alias_symbol = alias_symbol != nil ? alias_symbol : type.alias_symbol
	result.alias_type_arguments = alias_symbol != nil ? alias_type_arguments : instantiate_types(c, type.alias_type_arguments, mapper)
	if result.alias_type_arguments != nil { result.object_flags |= get_propagating_flags_of_types(result.alias_type_arguments) }
	return result
}

@(private = "file")
Cond_Dist_Ctx :: struct {
	root:           ^Conditional_Root,
	check_type:     ^Type,
	new_mapper:     ^Type_Mapper,
	for_constraint: bool,
}

get_conditional_type_instantiation :: proc(c: ^Checker, type: ^Type, mapper: ^Type_Mapper, for_constraint: bool, alias_symbol: ^Symbol = nil, alias_type_arguments: []^Type = nil) -> ^Type {
	root := conditional_data(type).root
	if root.outer_type_parameters != nil {
		type_arguments := make([]^Type, len(root.outer_type_parameters), c.allocator)
		for t, i in root.outer_type_parameters { type_arguments[i] = get_mapped_type(c, t, mapper) }
		id := concat(for_constraint ? "C" : "", get_type_list_id(type_arguments), get_alias_id(alias_symbol, alias_type_arguments))
		if root.instantiations == nil { root.instantiations = new(map[string]^Type, c.allocator) }
		result, ok := root.instantiations[id]
		if !ok {
			new_mapper := create_type_mapper(c, root.outer_type_parameters, type_arguments)
			check_type := root.check_type
			distribution_type := root.is_distributive ? get_reduced_type(c, get_mapped_type(c, check_type, new_mapper)) : nil
			if distribution_type != nil && check_type != distribution_type && distribution_type.flags & (TF_Union | TF_Never) != 0 {
				ctx := Cond_Dist_Ctx{root, check_type, new_mapper, for_constraint}
				result = map_type_with_alias(c, distribution_type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
					x := cast(^Cond_Dist_Ctx)data
					return get_conditional_type(c, x.root, prepend_type_mapping(c, x.check_type, t, x.new_mapper), x.for_constraint)
				}, &ctx, alias_symbol, alias_type_arguments)
			} else {
				result = get_conditional_type(c, root, new_mapper, for_constraint, alias_symbol, alias_type_arguments)
			}
			root.instantiations[id] = result
		}
		return result
	}
	return type
}

instantiate_type :: proc(c: ^Checker, type: ^Type, mapper: ^Type_Mapper) -> ^Type {
	return type != nil && mapper != nil ? instantiate_type_with_alias(c, type, mapper, nil, nil) : type
}

find_active_mapper :: proc(c: ^Checker, mapper: ^Type_Mapper) -> int {
	for i := c.active_type_mappers_count - 1; i >= 0; i -= 1 {
		if mapper == c.active_type_mappers[i] { return i }
	}
	return -1
}

push_active_mapper :: proc(c: ^Checker, mapper: ^Type_Mapper) {
	if c.active_type_mappers_count < len(c.active_type_mappers) {
		c.active_type_mappers[c.active_type_mappers_count] = mapper
	} else {
		append(&c.active_type_mappers, mapper)
		append(&c.active_type_mappers_caches, make(map[string]^Type, c.allocator))
	}
	c.active_type_mappers_count += 1
}

pop_active_mapper :: proc(c: ^Checker) {
	c.active_type_mappers_count -= 1
	c.active_type_mappers[c.active_type_mappers_count] = nil
	clear(&c.active_type_mappers_caches[c.active_type_mappers_count])
}

clear_active_mapper_caches :: proc(c: ^Checker) {
	for i := c.active_type_mappers_count - 1; i >= 0; i -= 1 {
		clear(&c.active_type_mappers_caches[i])
	}
}

instantiate_type_with_alias :: proc(c: ^Checker, type: ^Type, mapper: ^Type_Mapper, alias_symbol: ^Symbol, alias_type_arguments: []^Type) -> ^Type {
	if !could_contain_type_variables(c, type) { return type }
	if c.instantiation_depth == 100 || c.instantiation_count >= 5_000_000 {
		error(c, c.current_node, diag.Type_instantiation_is_excessively_deep_and_possibly_infinite)
		return c.error_type
	}
	index := find_active_mapper(c, mapper)
	if index == -1 { push_active_mapper(c, mapper) }
	key := fmt.tprintf("%d%s", type.id, get_alias_id(alias_symbol, alias_type_arguments))
	cache_index := index != -1 ? index : c.active_type_mappers_count - 1
	if cached, ok := c.active_type_mappers_caches[cache_index][key]; ok {
		if index == -1 { pop_active_mapper(c) }
		return cached
	}
	c.total_instantiation_count += 1
	c.instantiation_count += 1
	c.instantiation_depth += 1
	result := instantiate_type_worker(c, type, mapper, alias_symbol, alias_type_arguments)
	if index == -1 {
		pop_active_mapper(c)
	} else {
		c.active_type_mappers_caches[index][strings.clone(key, c.allocator)] = result
	}
	c.instantiation_depth -= 1
	return result
}

instantiate_type_worker :: proc(c: ^Checker, type: ^Type, mapper: ^Type_Mapper, alias_symbol: ^Symbol, alias_type_arguments: []^Type) -> ^Type {
	flags := type.flags
	if flags & TF_Type_Parameter != 0 { return get_mapped_type(c, type, mapper) }
	if flags & TF_Object != 0 {
		object_flags := type.object_flags
		if object_flags & (OF_Reference | OF_Anonymous | OF_Mapped) != 0 {
			if object_flags & OF_Reference != 0 && type_ref(type).node == nil {
				resolved_type_arguments := type_ref(type).resolved_type_arguments
				new_type_arguments := instantiate_types(c, resolved_type_arguments, mapper)
				return raw_data(new_type_arguments) != raw_data(resolved_type_arguments) ? create_normalized_type_reference(c, type_ref(type).target, new_type_arguments) : type
			}
			if object_flags & OF_Reverse_Mapped != 0 {
				return instantiate_reverse_mapped_type(c, type, mapper)
			}
			return get_object_type_instantiation(c, type, mapper, alias_symbol, alias_type_arguments)
		}
		return type
	}
	if flags & TF_Union_Or_Intersection != 0 {
		origin := flags & TF_Union != 0 ? union_data(type).origin : nil
		types := origin != nil && origin.flags & TF_Union_Or_Intersection != 0 ? union_types(origin) : union_types(type)
		new_types := instantiate_types(c, types, mapper)
		if raw_data(new_types) == raw_data(types) && alias_symbol == type.alias_symbol { return type }
		new_alias_symbol := alias_symbol != nil ? alias_symbol : type.alias_symbol
		new_alias_type_arguments := alias_symbol != nil ? alias_type_arguments : instantiate_types(c, type.alias_type_arguments, mapper)
		if flags & TF_Intersection != 0 || origin != nil && origin.flags & TF_Intersection != 0 {
			return get_intersection_type(c, new_types, {}, new_alias_symbol, new_alias_type_arguments)
		}
		return get_union_type(c, new_types, .Literal, new_alias_symbol, new_alias_type_arguments)
	}
	if flags & TF_Index != 0 {
		return get_index_type(c, instantiate_type(c, type.data.(Index_Data).type, mapper))
	}
	if flags & TF_Template_Literal != 0 {
		tl := type.data.(Template_Literal_Data)
		return get_template_literal_type(c, tl.texts, instantiate_types(c, tl.types, mapper))
	}
	if flags & TF_String_Mapping != 0 {
		return get_string_mapping_type(c, type.symbol, instantiate_type(c, type.data.(String_Mapping_Data).type, mapper))
	}
	if flags & TF_Indexed_Access != 0 {
		ia := indexed_access_data(type)
		new_alias_symbol := alias_symbol != nil ? alias_symbol : type.alias_symbol
		new_alias_type_arguments := alias_symbol != nil ? alias_type_arguments : instantiate_types(c, type.alias_type_arguments, mapper)
		return get_indexed_access_type(c, instantiate_type(c, ia.object_type, mapper), instantiate_type(c, ia.index_type, mapper), ia.access_flags, nil, new_alias_symbol, new_alias_type_arguments)
	}
	if flags & TF_Conditional != 0 {
		return get_conditional_type_instantiation(c, type, combine_type_mappers(c, conditional_data(type).mapper, mapper), false, alias_symbol, alias_type_arguments)
	}
	if flags & TF_Substitution != 0 {
		sd := type.data.(Substitution_Data)
		new_base_type := instantiate_type(c, sd.base_type, mapper)
		if is_no_infer_type(type) { return get_no_infer_type(c, new_base_type) }
		new_constraint := instantiate_type(c, sd.constraint, mapper)
		if new_base_type.flags & TF_Type_Variable != 0 && is_generic_type(c, new_constraint) {
			return get_substitution_type(c, new_base_type, new_constraint)
		}
		if new_constraint.flags & TF_Any_Or_Unknown != 0 || is_type_assignable_to(c, get_restrictive_instantiation(c, new_base_type), get_restrictive_instantiation(c, new_constraint)) {
			return new_base_type
		}
		return new_base_type.flags & TF_Type_Variable != 0 ? get_substitution_type(c, new_base_type, new_constraint) : get_intersection_type(c, {new_constraint, new_base_type})
	}
	return type
}

instantiate_reverse_mapped_type :: proc(c: ^Checker, type: ^Type, mapper: ^Type_Mapper) -> ^Type {
	rd := reverse_mapped_data(type)
	inner_mapped_type := instantiate_type(c, rd.mapped_type, mapper)
	if get_object_flags(inner_mapped_type) & OF_Mapped == 0 { return type }
	inner_index_type := instantiate_type(c, rd.constraint_type, mapper)
	if inner_index_type.flags & TF_Index == 0 { return type }
	instantiated := infer_type_for_homomorphic_mapped_type(c, instantiate_type(c, rd.source, mapper), inner_mapped_type, inner_index_type)
	return instantiated != nil ? instantiated : type
}

get_permissive_instantiation :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & (TF_Primitive | TF_Any_Or_Unknown | TF_Never) != 0 { return type }
	if type.permissive_instantiation == nil { type.permissive_instantiation = instantiate_type(c, type, c.permissive_mapper) }
	return type.permissive_instantiation
}

get_restrictive_instantiation :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & (TF_Primitive | TF_Any_Or_Unknown | TF_Never) != 0 { return type }
	if type.restrictive_instantiation != nil { return type.restrictive_instantiation }
	type.restrictive_instantiation = instantiate_type(c, type, c.restrictive_mapper)
	type.restrictive_instantiation.restrictive_instantiation = type.restrictive_instantiation
	return type.restrictive_instantiation
}

instantiate_index_info :: proc(c: ^Checker, info: ^Index_Info, mapper: ^Type_Mapper) -> ^Index_Info {
	return create_index_info(c, info.key_type, instantiate_type(c, info.type, mapper), info.is_readonly, info.declaration, info.components)
}

is_context_sensitive :: proc(c: ^Checker, node: ^Node) -> bool {
	#partial switch node.kind {
	case .Function_Expression, .Arrow_Function, .Method_Declaration, .Function_Declaration:
		return is_context_sensitive_function_like_declaration(c, node)
	case .Object_Literal_Expression, .Array_Literal_Expression:
		list := node.data.(ast.List_Node).list
		if list != nil {
			for e in list.nodes { if is_context_sensitive(c, e) { return true } }
		}
		return false
	case .Conditional_Expression:
		ce := node.data.(ast.Conditional_Expression)
		return is_context_sensitive(c, ce.when_true) || is_context_sensitive(c, ce.when_false)
	case .Binary_Expression:
		b := node.data.(ast.Binary)
		op := b.operator_token.kind
		return (op == .Bar_Bar_Token || op == .Question_Question_Token) && (is_context_sensitive(c, b.left) || is_context_sensitive(c, b.right))
	case .Property_Assignment:
		init := node.data.(ast.Variable_Like).initializer
		return init != nil && is_context_sensitive(c, init)
	case .Parenthesized_Expression:
		return is_context_sensitive(c, node.data.(ast.Single).child)
	case .Jsx_Attributes:
		list := node.data.(ast.List_Node).list
		if list != nil {
			for e in list.nodes { if is_context_sensitive(c, e) { return true } }
		}
		if node.parent.kind == .Jsx_Opening_Element {
			for child in jsx_children_of(node.parent.parent) { if is_context_sensitive(c, child) { return true } }
		}
		return false
	case .Jsx_Attribute:
		init := node.data.(ast.Pair).second
		return init != nil && is_context_sensitive(c, init)
	case .Jsx_Expression:
		e := node.data.(ast.Pair).second
		return e != nil && is_context_sensitive(c, e)
	}
	return false
}

is_context_sensitive_function_like_declaration :: proc(c: ^Checker, node: ^Node) -> bool {
	return ast.has_context_sensitive_parameters(node) || has_context_sensitive_return_expression(c, node)
}

@(private = "file")
Return_Sensitive_Ctx :: struct { c: ^Checker, found: bool }

has_context_sensitive_return_expression :: proc(c: ^Checker, node: ^Node) -> bool {
	fl := node.data.(ast.Function_Like)
	if fl.type_parameters != nil || ast.get_effective_return_type_node(node) != nil || fl.body == nil { return false }
	if fl.body.kind != .Block { return is_context_sensitive(c, fl.body) }
	ctx := Return_Sensitive_Ctx{c = c}
	ast.for_each_return_statement(fl.body, proc(stmt: ^Node, user: rawptr) -> bool {
		x := cast(^Return_Sensitive_Ctx)user
		e := stmt.data.(ast.Single).child
		if e != nil && is_context_sensitive(x.c, e) { x.found = true; return true }
		return false
	}, &ctx)
	return ctx.found
}

is_context_sensitive_function_or_object_literal_method :: proc(c: ^Checker, fn: ^Node) -> bool {
	return (fn.kind == .Function_Expression || fn.kind == .Arrow_Function || ast.is_object_literal_method(fn)) && is_context_sensitive_function_like_declaration(c, fn)
}

get_type_without_signatures :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Object != 0 {
		resolved := resolve_structured_type_members(c, type)
		if len(resolved.construct_signatures) > 0 || len(resolved.call_signatures) > 0 {
			result := create_object_type(c, OF_Anonymous, type.symbol)
			result.resolved = new(Resolved_Members, c.allocator)
			result.resolved.members = resolved.members
			result.resolved.properties = resolved.properties
			return result
		}
	} else if type.flags & TF_Intersection != 0 {
		ts := union_types(type)
		mapped := make([]^Type, len(ts), c.allocator)
		for t, i in ts { mapped[i] = get_type_without_signatures(c, t) }
		return get_intersection_type(c, mapped)
	}
	return type
}

could_contain_type_variables :: proc(c: ^Checker, type: ^Type) -> bool {
	object_flags := get_object_flags(type)
	if object_flags & OF_Could_Contain_Type_Variables_Computed != 0 {
		return object_flags & OF_Could_Contain_Type_Variables != 0
	}
	result := false
	if type.flags & TF_Instantiable != 0 {
		result = true
	} else if type.flags & TF_Object != 0 && !is_non_generic_top_level_type(type) {
		if object_flags & OF_Reference != 0 {
			if type_ref(type).node != nil {
				result = true
			} else {
				for t in get_type_arguments(c, type) { if could_contain_type_variables(c, t) { result = true; break } }
			}
		}
		if !result && object_flags & OF_Anonymous != 0 && type.symbol != nil && type.symbol.flags & {.Function, .Method, .Class, .Type_Literal, .Object_Literal} != {} && len(type.symbol.declarations) > 0 {
			result = true
		}
		if !result && object_flags & (OF_Mapped | OF_Reverse_Mapped | OF_Object_Rest_Type | OF_Instantiation_Expression_Type) != 0 {
			result = true
		}
	} else if type.flags & TF_Union_Or_Intersection != 0 && type.flags & TF_Enum_Literal == 0 && !is_non_generic_top_level_type(type) {
		for t in union_types(type) { if could_contain_type_variables(c, t) { result = true; break } }
	}
	if type.flags & TF_Object_Flags_Type != 0 {
		type.object_flags |= OF_Could_Contain_Type_Variables_Computed | (result ? OF_Could_Contain_Type_Variables : 0)
	}
	return result
}

is_non_generic_top_level_type :: proc(type: ^Type) -> bool {
	if type.alias_symbol != nil && type.alias_type_arguments == nil {
		declaration := get_declaration_of_kind(type.alias_symbol, .Type_Alias_Declaration)
		if declaration == nil { return false }
		for n := declaration.parent; n != nil; n = n.parent {
			if n.kind == .Source_File { return true }
			if n.kind == .Module_Declaration { continue }
			return false
		}
	}
	return false
}
