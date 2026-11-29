package checker

// Signatures of declarations, return types, type predicates, signature
// instantiation, index infos of symbols, type parameter constraints
// (checker.ts getSignatureFromDeclaration .. getConstraintFromTypeParameter).

import "../ast"
import diag "../diagnostics"

get_signature_from_declaration :: proc(c: ^Checker, declaration: ^Node) -> ^Signature {
	links := get_node_links(c, declaration)
	if links.resolved_signature == nil {
		parameters := make([dynamic]^Symbol, c.allocator)
		flags := SIGF_None
		min_argument_count := 0
		this_parameter: ^Symbol
		this_tag: ^Node = ast.is_in_js_file(declaration) ? ast.get_first_jsdoc_tag(declaration, .JSDoc_This_Tag) : nil
		has_this_parameter := false
		iife := ast.get_immediately_invoked_function_expression(declaration)
		is_js_construct_signature := ast.is_jsdoc_construct_signature(declaration)
		fl := declaration.data.(ast.Function_Like)
		params: []^Node = fl.parameters != nil ? fl.parameters.nodes : nil
		is_untyped_signature_in_js_file := iife == nil && ast.is_in_js_file(declaration) && is_value_signature_declaration(declaration) &&
			ast.get_first_jsdoc_tag(declaration, .JSDoc_Parameter_Tag) == nil && !any_parameter_has_jsdoc_type(params) &&
			ast.get_jsdoc_type(declaration) == nil &&
			get_contextual_signature_for_function_like_declaration(c, declaration) == nil
		if is_untyped_signature_in_js_file {
			flags |= SIGF_Is_Untyped_Signature_In_JS_File
		}
		// A JSDoc construct signature's first parameter is its return type.
		for i := is_js_construct_signature ? 1 : 0; i < len(params); i += 1 {
			param := params[i]
			if ast.is_in_js_file(param) && param.kind == .JSDoc_This_Tag {
				this_tag = param
				continue
			}
			param_symbol := param.symbol
			type: ^Node
			name: ^Node
			has_initializer := false
			is_rest := false
			if param.kind == .JSDoc_Parameter_Tag {
				d := param.data.(ast.JSDoc_Tag)
				type = ast.type_of_type_expression(d.type_expression)
				name = d.name
				is_rest = type != nil && type.kind == .JSDoc_Variadic_Type
			} else {
				pv := param.data.(ast.Variable_Like)
				type = pv.type
				name = pv.name
				has_initializer = pv.initializer != nil
				is_rest = is_rest_parameter_node(param)
			}
			if param_symbol != nil && .Property in param_symbol.flags && !ast.is_binding_pattern(name) {
				param_symbol = resolve_name(c, param, param_symbol.escaped_name, ast.SYMBOL_VALUE, nil, false)
			}
			if i == 0 && param_symbol != nil && param_symbol.escaped_name == ast.NAME_THIS {
				has_this_parameter = true
				this_parameter = param.symbol
			} else {
				append(&parameters, param_symbol)
			}
			if type != nil && type.kind == .Literal_Type {
				flags |= SIGF_Has_Literal_Types
			}
			is_optional_parameter := has_effective_question_token(param) || has_initializer || is_rest ||
				iife != nil && len(parameters) > len(iife.data.(ast.Call).arguments.nodes) && type == nil
			if !is_optional_parameter {
				min_argument_count = len(parameters)
			}
		}
		if (declaration.kind == .Get_Accessor || declaration.kind == .Set_Accessor) && has_bindable_name(c, declaration) && (!has_this_parameter || this_parameter == nil) {
			other_kind: ast.Kind = declaration.kind == .Get_Accessor ? .Set_Accessor : .Get_Accessor
			other := get_declaration_of_kind(get_symbol_of_declaration(c, declaration), other_kind)
			if other != nil {
				this_parameter = get_annotated_accessor_this_parameter(other)
			}
		}
		if this_tag != nil {
			if te := this_tag.data.(ast.JSDoc_Tag).type_expression; te != nil {
				this_parameter = create_symbol_with_type(c, create_symbol(c, {.Function_Scoped_Variable}, ast.NAME_THIS), get_type_from_type_node(c, te))
			}
		}
		host_declaration := declaration.kind == .JSDoc_Signature ? ast.get_effective_jsdoc_host(declaration) : declaration
		class_type: ^Type
		if host_declaration != nil && host_declaration.kind == .Constructor {
			class_type = get_declared_type_of_class_or_interface(c, get_merged_symbol(c, host_declaration.parent.symbol))
		}
		type_parameters := class_type != nil ? iface(class_type).local_type_parameters : get_type_parameters_from_declaration(c, declaration)
		if has_rest_parameter(declaration) || ast.is_in_js_file(declaration) && maybe_add_js_synthetic_rest_parameter(c, declaration, &parameters) {
			flags |= SIGF_Has_Rest_Parameter
		}
		if declaration.kind == .Constructor_Type && ast.has_syntactic_modifier(declaration, .Abstract) ||
		   declaration.kind == .Constructor && ast.has_syntactic_modifier(declaration.parent, .Abstract) {
			flags |= SIGF_Abstract
		}
		links.resolved_signature = create_signature(c, declaration, type_parameters, this_parameter, parameters[:], nil, nil, min_argument_count, flags)
	}
	return links.resolved_signature
}

@(private = "file")
any_parameter_has_jsdoc_type :: proc(params: []^Node) -> bool {
	for p in params {
		if p.kind == .Parameter && ast.get_jsdoc_type(p) != nil { return true }
	}
	return false
}

// is_rest_parameter_node: TS isRestParameter (a `...` parameter, or a
// JSDoc parameter whose type is variadic).
is_rest_parameter_node :: proc(node: ^Node) -> bool {
	if node.kind == .JSDoc_Parameter_Tag {
		t := ast.type_of_type_expression(node.data.(ast.JSDoc_Tag).type_expression)
		return t != nil && t.kind == .JSDoc_Variadic_Type
	}
	pv := node.data.(ast.Variable_Like)
	if pv.dot_dot_dot_token != nil { return true }
	return pv.type != nil && pv.type.kind == .JSDoc_Variadic_Type
}

// maybe_add_js_synthetic_rest_parameter: a JS function gets a synthetic
// rest parameter if it references `arguments` and its last @param is variadic
// (or it has no parameters).
maybe_add_js_synthetic_rest_parameter :: proc(c: ^Checker, declaration: ^Node, parameters: ^[dynamic]^Symbol) -> bool {
	if declaration.kind == .JSDoc_Signature || !contains_arguments_reference(c, declaration) { return false }
	params := ast.parameters_of(declaration)
	last_param: ^Node = params != nil && len(params.nodes) > 0 ? params.nodes[len(params.nodes) - 1] : nil
	last_param_tags: []^Node
	if last_param != nil {
		last_param_tags = ast.get_jsdoc_parameter_tags(last_param)
	} else {
		last_param_tags = ast.get_all_jsdoc_tags_of_kind(declaration, .JSDoc_Parameter_Tag)
	}
	variadic: ^Node
	for t in last_param_tags {
		te := ast.type_of_type_expression(t.data.(ast.JSDoc_Tag).type_expression)
		if te != nil && te.kind == .JSDoc_Variadic_Type {
			variadic = te
			break
		}
	}
	args := create_symbol(c, {.Function_Scoped_Variable, .Block_Scoped_Variable}, "args", CF_Rest_Parameter)
	links := get_symbol_links(c, args)
	if variadic != nil {
		links.type = create_array_type(c, get_type_from_type_node(c, variadic.data.(ast.Single).child))
		if len(parameters) > 0 { pop(parameters) }
	} else {
		args.check_flags |= CF_Deferred_Type
		links.deferral_parent = c.never_type
		links.deferral_constituents = make([]^Type, 1, c.allocator)
		links.deferral_constituents[0] = c.any_array_type
		links.deferral_write_constituents = links.deferral_constituents
	}
	append(parameters, args)
	return true
}

is_value_signature_declaration :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Function_Expression, .Arrow_Function, .Method_Declaration, .Get_Accessor, .Set_Accessor, .Function_Declaration, .Constructor:
		return true
	}
	return false
}

has_rest_parameter :: proc(declaration: ^Node) -> bool {
	fl, ok := declaration.data.(ast.Function_Like)
	if !ok || fl.parameters == nil || len(fl.parameters.nodes) == 0 { return false }
	last := fl.parameters.nodes[len(fl.parameters.nodes) - 1]
	return is_rest_parameter_node(last)
}

contains_arguments_reference :: proc(c: ^Checker, declaration: ^Node) -> bool {
	links := get_node_links(c, declaration)
	if v, ok := links.contains_arguments_reference.?; ok { return v }
	result: bool
	if links.flags & NCF_Capture_Arguments != 0 {
		result = true
	} else {
		result = traverse_for_arguments_reference(c, declaration.data.(ast.Function_Like).body)
	}
	links.contains_arguments_reference = result
	return result
}

@(private = "file")
traverse_for_arguments_reference :: proc(c: ^Checker, node: ^Node) -> bool {
	if node == nil { return false }
	#partial switch node.kind {
	case .Identifier:
		return escaped_text_of(node) == c.arguments_symbol.escaped_name && get_referenced_value_symbol(c, node) == c.arguments_symbol
	case .Property_Declaration, .Method_Declaration, .Get_Accessor, .Set_Accessor:
		name := ast.node_name(node)
		return name.kind == .Computed_Property_Name && traverse_for_arguments_reference(c, name)
	case .Property_Access_Expression, .Element_Access_Expression:
		return traverse_for_arguments_reference(c, node.data.(ast.Access).expression)
	case .Property_Assignment:
		return traverse_for_arguments_reference(c, ast.initializer(node))
	}
	if node_starts_new_lexical_environment(node) || ast.is_part_of_type_node(node) { return false }
	Ctx :: struct { c: ^Checker, found: bool }
	ctx := Ctx{c = c}
	ast.for_each_child(node, proc(n: ^Node, data: rawptr) -> bool {
		x := cast(^Ctx)data
		if traverse_for_arguments_reference(x.c, n) { x.found = true; return true }
		return false
	}, &ctx)
	return ctx.found
}

node_starts_new_lexical_environment :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Constructor, .Function_Expression, .Function_Declaration, .Arrow_Function, .Method_Declaration, .Get_Accessor, .Set_Accessor, .Module_Declaration, .Source_File:
		return true
	}
	return false
}

get_signatures_of_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> []^Signature {
	if symbol == nil || len(symbol.declarations) == 0 { return nil }
	result := make([dynamic]^Signature, c.allocator)
	for decl, i in symbol.declarations {
		if !ast.is_function_like(decl) { continue }
		if i > 0 && ast.body_of(decl) != nil {
			previous := symbol.declarations[i - 1]
			if decl.parent == previous.parent && decl.kind == previous.kind && decl.pos == previous.end {
				continue
			}
		}
		if ast.is_in_js_file(decl) && len(decl.jsdoc) > 0 {
			tags := ast.get_all_jsdoc_tags_of_kind(decl, .JSDoc_Overload_Tag)
			if len(tags) > 0 {
				for tag in tags {
					jsdoc_signature := ast.jsdoc_tag(tag).type_expression
					if jsdoc_signature.data.(ast.Function_Like).type == nil && decl.kind != .Constructor {
						report_implicit_any(c, jsdoc_signature, c.any_type)
					}
					append(&result, get_signature_from_declaration(c, jsdoc_signature))
				}
				continue
			}
		}
		sig: ^Signature
		if decl.kind != .Function_Expression && decl.kind != .Arrow_Function && !ast.is_object_literal_method(decl) {
			sig = get_signature_of_type_tag(c, decl)
		}
		append(&result, sig != nil ? sig : get_signature_from_declaration(c, decl))
	}
	return result[:]
}

get_this_type_of_signature :: proc(c: ^Checker, signature: ^Signature) -> ^Type {
	if signature.this_parameter != nil {
		return get_type_of_symbol(c, signature.this_parameter)
	}
	return nil
}

get_type_predicate_of_signature :: proc(c: ^Checker, signature: ^Signature) -> ^Type_Predicate {
	if signature.resolved_type_predicate == nil {
		if signature.target != nil {
			target_type_predicate := get_type_predicate_of_signature(c, signature.target)
			signature.resolved_type_predicate = target_type_predicate != nil ? instantiate_type_predicate(c, target_type_predicate, signature.mapper) : c.no_type_predicate
		} else if signature.composite_signatures != nil {
			p := get_union_or_intersection_type_predicate(c, signature.composite_signatures, signature.composite_kind)
			signature.resolved_type_predicate = p != nil ? p : c.no_type_predicate
		} else {
			type: ^Node
			if signature.declaration != nil { type = get_effective_return_type_node(signature.declaration) }
			jsdoc_predicate: ^Type_Predicate
			if type == nil && signature.declaration != nil {
				jsdoc_signature := get_signature_of_type_tag(c, signature.declaration)
				if jsdoc_signature != nil && signature != jsdoc_signature {
					jsdoc_predicate = get_type_predicate_of_signature(c, jsdoc_signature)
					if jsdoc_predicate == c.no_type_predicate { jsdoc_predicate = nil }
				}
			}
			if type != nil || jsdoc_predicate != nil {
				if type != nil && type.kind == .Type_Predicate {
					signature.resolved_type_predicate = create_type_predicate_from_type_predicate_node(c, type, signature)
				} else {
					signature.resolved_type_predicate = jsdoc_predicate != nil ? jsdoc_predicate : c.no_type_predicate
				}
			} else if signature.declaration != nil && is_function_like_declaration(signature.declaration) &&
			          (signature.resolved_return_type == nil || signature.resolved_return_type.flags & TF_Boolean != 0) && get_parameter_count(c, signature) > 0 {
				signature.resolved_type_predicate = c.no_type_predicate
				p := get_type_predicate_from_body(c, signature.declaration)
				signature.resolved_type_predicate = p != nil ? p : c.no_type_predicate
			} else {
				signature.resolved_type_predicate = c.no_type_predicate
			}
		}
	}
	return signature.resolved_type_predicate == c.no_type_predicate ? nil : signature.resolved_type_predicate
}

create_type_predicate_from_type_predicate_node :: proc(c: ^Checker, node: ^Node, signature: ^Signature) -> ^Type_Predicate {
	tp := node.data.(ast.Triple)
	asserts_modifier, parameter_name, type_node := tp.first, tp.second, tp.third
	type := type_node != nil ? get_type_from_type_node(c, type_node) : nil
	if parameter_name.kind == .This_Type {
		return create_type_predicate(c, asserts_modifier != nil ? .Asserts_This : .This, "", -1, type)
	}
	name := escaped_text_of(parameter_name)
	index := -1
	for p, i in signature.parameters {
		if p.escaped_name == name { index = i; break }
	}
	return create_type_predicate(c, asserts_modifier != nil ? .Asserts_Identifier : .Identifier, name, index, type)
}

get_union_or_intersection_type :: proc(c: ^Checker, types: []^Type, kind: Type_Flags, union_reduction := Union_Reduction.Literal) -> ^Type {
	return kind != TF_Intersection ? get_union_type(c, types, union_reduction) : get_intersection_type(c, types)
}

get_return_type_of_signature :: proc(c: ^Checker, signature: ^Signature) -> ^Type {
	if signature.resolved_return_type == nil {
		if !push_type_resolution(c, signature, .Resolved_Return_Type) {
			return c.error_type
		}
		type: ^Type
		if signature.target != nil {
			type = instantiate_type(c, get_return_type_of_signature(c, signature.target), signature.mapper)
		} else if signature.composite_signatures != nil {
			ts := make([]^Type, len(signature.composite_signatures), c.allocator)
			for s, i in signature.composite_signatures { ts[i] = get_return_type_of_signature(c, s) }
			type = instantiate_type(c, get_union_or_intersection_type(c, ts, signature.composite_kind, .Subtype), signature.mapper)
		} else {
			type = get_return_type_from_annotation(c, signature.declaration)
			if type == nil {
				body := ast.body_of(signature.declaration)
				type = ast.node_is_missing(body) ? c.any_type : get_return_type_from_body(c, signature.declaration)
			}
		}
		if signature.flags & SIGF_Is_Inner_Call_Chain != 0 {
			type = add_optional_type_marker(c, type)
		} else if signature.flags & SIGF_Is_Outer_Call_Chain != 0 {
			type = get_optional_type(c, type)
		}
		if !pop_type_resolution(c) {
			if signature.declaration != nil {
				type_node := get_effective_return_type_node(signature.declaration)
				if type_node != nil {
					error(c, type_node, diag.Return_type_annotation_circularly_references_itself)
				} else if c.no_implicit_any {
					declaration := signature.declaration
					name := ast.get_name_of_declaration(declaration)
					if name != nil {
						error(c, name, diag._0_implicitly_has_return_type_any_because_it_does_not_have_a_return_type_annotation_and_is_referenced_directly_or_indirectly_in_one_of_its_return_expressions, declaration_name_to_string(name))
					} else {
						error(c, declaration, diag.Function_implicitly_has_return_type_any_because_it_does_not_have_a_return_type_annotation_and_is_referenced_directly_or_indirectly_in_one_of_its_return_expressions)
					}
				}
			}
			type = c.any_type
		}
		if signature.resolved_return_type == nil { signature.resolved_return_type = type }
	}
	return signature.resolved_return_type
}

get_return_type_from_annotation :: proc(c: ^Checker, declaration: ^Node) -> ^Type {
	if declaration.kind == .Constructor {
		return get_declared_type_of_class_or_interface(c, get_merged_symbol(c, declaration.parent.symbol))
	}
	type_node := get_effective_return_type_node(declaration)
	if declaration.kind == .JSDoc_Signature {
		root := ast.get_jsdoc_root(declaration)
		if root != nil && root.parent != nil && root.parent.kind == .Constructor && type_node == nil {
			return get_declared_type_of_class_or_interface(c, get_merged_symbol(c, root.parent.parent.symbol))
		}
	}
	if ast.is_jsdoc_construct_signature(declaration) {
		return get_type_from_type_node(c, ast.parameters_of(declaration).nodes[0].data.(ast.Variable_Like).type)
	}
	if type_node != nil {
		return get_type_from_type_node(c, type_node)
	}
	if declaration.kind == .Get_Accessor && has_bindable_name(c, declaration) {
		if ast.is_in_js_file(declaration) {
			if t := get_type_for_declaration_from_jsdoc_comment(c, declaration); t != nil { return t }
		}
		setter := get_declaration_of_kind(get_symbol_of_declaration(c, declaration), .Set_Accessor)
		setter_type := get_annotated_accessor_type(c, setter)
		if setter_type != nil {
			return setter_type
		}
	}
	return get_return_type_of_type_tag(c, declaration)
}

// get_signature_of_type_tag: TS getSignatureOfTypeTag. A JS function
// declaration or expression may take its signature from a @type tag.
get_signature_of_type_tag :: proc(c: ^Checker, node: ^Node) -> ^Signature {
	if node == nil || !(ast.is_in_js_file(node) && is_function_like_declaration(node)) { return nil }
	type_tag := ast.get_jsdoc_type_tag(node)
	if type_tag == nil { return nil }
	te := ast.jsdoc_tag(type_tag).type_expression
	if te == nil { return nil }
	return get_single_call_signature(c, get_type_from_type_node(c, te))
}

get_parameter_type_of_type_tag :: proc(c: ^Checker, func: ^Node, parameter: ^Node) -> ^Type {
	signature := get_signature_of_type_tag(c, func)
	if signature == nil { return nil }
	pos := -1
	for p, i in ast.nodes(ast.parameters_of(func)) { if p == parameter { pos = i; break } }
	if pos < 0 { return nil }
	return parameter.data.(ast.Variable_Like).dot_dot_dot_token != nil ? get_rest_type_at_position(c, signature, pos) : get_type_at_position(c, signature, pos)
}

get_return_type_of_type_tag :: proc(c: ^Checker, node: ^Node) -> ^Type {
	signature := get_signature_of_type_tag(c, node)
	return signature != nil ? get_return_type_of_signature(c, signature) : nil
}

get_type_for_this_expression_from_jsdoc :: proc(c: ^Checker, node: ^Node) -> ^Type {
	if this_tag := ast.get_first_jsdoc_tag(node, .JSDoc_This_Tag); this_tag != nil {
		if te := ast.jsdoc_tag(this_tag).type_expression; te != nil { return get_type_from_type_node(c, te) }
	}
	if signature := get_signature_of_type_tag(c, node); signature != nil {
		return get_this_type_of_signature(c, signature)
	}
	return nil
}

get_rest_type_of_signature :: proc(c: ^Checker, signature: ^Signature) -> ^Type {
	t := try_get_rest_type_of_signature(c, signature)
	return t != nil ? t : c.any_type
}

try_get_rest_type_of_signature :: proc(c: ^Checker, signature: ^Signature) -> ^Type {
	if signature_has_rest_parameter(signature) {
		sig_rest_type := get_type_of_symbol(c, signature.parameters[len(signature.parameters) - 1])
		rest_type := is_tuple_type(sig_rest_type) ? get_rest_type_of_tuple_type(c, sig_rest_type) : sig_rest_type
		return rest_type != nil ? get_index_type_of_type(c, rest_type, c.number_type) : nil
	}
	return nil
}

get_signature_instantiation :: proc(c: ^Checker, signature: ^Signature, type_arguments: []^Type, is_javascript: bool, inferred_type_parameters: []^Type = nil) -> ^Signature {
	instantiated_signature := get_signature_instantiation_without_filling_in_type_arguments(c, signature, fill_missing_type_arguments(c, type_arguments, signature.type_parameters, get_min_type_argument_count(c, signature.type_parameters), is_javascript))
	if inferred_type_parameters != nil {
		return_signature := get_single_call_or_construct_signature(c, get_return_type_of_signature(c, instantiated_signature))
		if return_signature != nil {
			new_return_signature := clone_signature(c, return_signature)
			new_return_signature.type_parameters = inferred_type_parameters
			new_return_type := get_or_create_type_from_signature(c, new_return_signature)
			(&new_return_type.data.(Anonymous_Data)).mapper = instantiated_signature.mapper
			new_instantiated_signature := clone_signature(c, instantiated_signature)
			new_instantiated_signature.resolved_return_type = new_return_type
			return new_instantiated_signature
		}
	}
	return instantiated_signature
}

get_signature_instantiation_without_filling_in_type_arguments :: proc(c: ^Checker, signature: ^Signature, type_arguments: []^Type) -> ^Signature {
	if signature.instantiations == nil {
		signature.instantiations = new(map[string]^Signature, c.allocator)
		signature.instantiations^ = make(map[string]^Signature, c.allocator)
	}
	id := get_type_list_id(type_arguments)
	instantiation, ok := signature.instantiations[id]
	if !ok {
		instantiation = create_signature_instantiation(c, signature, type_arguments)
		signature.instantiations[id] = instantiation
	}
	return instantiation
}

create_signature_instantiation :: proc(c: ^Checker, signature: ^Signature, type_arguments: []^Type) -> ^Signature {
	return instantiate_signature(c, signature, create_signature_type_mapper(c, signature, type_arguments), true)
}

get_type_parameters_for_mapper :: proc(c: ^Checker, signature: ^Signature) -> []^Type {
	result: []^Type
	for tp, i in signature.type_parameters {
		m := type_param(tp).mapper
		nt := m != nil ? instantiate_type(c, tp, m) : tp
		if nt != tp && result == nil {
			result = make([]^Type, len(signature.type_parameters), c.allocator)
			copy(result, signature.type_parameters[:i])
		}
		if result != nil { result[i] = nt }
	}
	return result != nil ? result : signature.type_parameters
}

create_signature_type_mapper :: proc(c: ^Checker, signature: ^Signature, type_arguments: []^Type) -> ^Type_Mapper {
	return create_type_mapper(c, get_type_parameters_for_mapper(c, signature), type_arguments)
}

get_erased_signature :: proc(c: ^Checker, signature: ^Signature) -> ^Signature {
	if signature.type_parameters == nil { return signature }
	if signature.erased_signature_cache == nil {
		signature.erased_signature_cache = instantiate_signature(c, signature, create_type_eraser(c, signature.type_parameters), true)
	}
	return signature.erased_signature_cache
}

get_canonical_signature :: proc(c: ^Checker, signature: ^Signature) -> ^Signature {
	if signature.type_parameters == nil { return signature }
	if signature.canonical_signature_cache == nil {
		args := make([]^Type, len(signature.type_parameters), c.allocator)
		for tp, i in signature.type_parameters {
			target := type_param(tp).target
			args[i] = target != nil && get_constraint_of_type_parameter(c, target) == nil ? target : tp
		}
		signature.canonical_signature_cache = get_signature_instantiation(c, signature, args, signature.declaration != nil && ast.is_in_js_file(signature.declaration))
	}
	return signature.canonical_signature_cache
}

get_base_signature :: proc(c: ^Checker, signature: ^Signature) -> ^Signature {
	type_parameters := signature.type_parameters
	if type_parameters != nil {
		if signature.base_signature_cache != nil {
			return signature.base_signature_cache
		}
		type_eraser := create_type_eraser(c, type_parameters)
		constraints := make([]^Type, len(type_parameters), c.allocator)
		for tp, i in type_parameters {
			ct := get_constraint_of_type_parameter(c, tp)
			constraints[i] = ct != nil ? ct : c.unknown_type
		}
		base_constraint_mapper := create_type_mapper(c, type_parameters, constraints)
		base_constraints := make([]^Type, len(type_parameters), c.allocator)
		for tp, i in type_parameters {
			t := instantiate_type(c, tp, base_constraint_mapper)
			base_constraints[i] = t != nil ? t : c.unknown_type
		}
		for _ in 0 ..< len(type_parameters) - 1 {
			base_constraints = instantiate_types(c, base_constraints, base_constraint_mapper)
		}
		base_constraints = instantiate_types(c, base_constraints, type_eraser)
		signature.base_signature_cache = instantiate_signature(c, signature, create_type_mapper(c, type_parameters, base_constraints), true)
		return signature.base_signature_cache
	}
	return signature
}

get_or_create_type_from_signature :: proc(c: ^Checker, signature: ^Signature) -> ^Type {
	if signature.isolated_signature_type == nil {
		is_constructor := signature.declaration == nil || signature.declaration.kind == .Constructor ||
			signature.declaration.kind == .Construct_Signature || signature.declaration.kind == .Constructor_Type
		type := create_object_type(c, OF_Anonymous | OF_Single_Signature_Type, signature.declaration != nil ? signature.declaration.symbol : nil)
		sigs := make([]^Signature, 1, c.allocator)
		sigs[0] = signature
		r := new(Resolved_Members, c.allocator)
		r.members = c.empty_symbols
		if is_constructor { r.construct_signatures = sigs } else { r.call_signatures = sigs }
		type.resolved = r
		signature.isolated_signature_type = type
	}
	return signature.isolated_signature_type
}

get_index_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol {
	return symbol.members != nil ? get_index_symbol_from_symbol_table(get_members_of_symbol(c, symbol)) : nil
}

get_index_symbol_from_symbol_table :: proc(symbol_table: ^Symbol_Table) -> ^Symbol {
	return ast.symbol_table_get(symbol_table, ast.NAME_INDEX)
}

get_index_infos_of_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> []^Index_Info {
	index_symbol := get_index_symbol(c, symbol)
	return index_symbol != nil ? get_index_infos_of_index_symbol(c, index_symbol, get_members_of_symbol(c, symbol).symbols[:]) : nil
}

get_index_infos_of_index_symbol :: proc(c: ^Checker, index_symbol: ^Symbol, sibling_symbols_in: []^Symbol = nil, has_siblings := true) -> []^Index_Info {
	sibling_symbols := sibling_symbols_in
	if sibling_symbols == nil && index_symbol.parent != nil {
		sibling_symbols = get_members_of_symbol(c, index_symbol.parent).symbols[:]
	}
	if index_symbol.declarations == nil { return nil }
	index_infos := make([dynamic]^Index_Info, c.allocator)
	has_computed_number_property := false
	readonly_computed_number_property := true
	has_computed_symbol_property := false
	readonly_computed_symbol_property := true
	has_computed_string_property := false
	readonly_computed_string_property := true
	computed_property_symbols := make([dynamic]^Symbol, c.allocator)
	for declaration in index_symbol.declarations {
		if declaration.kind == .Index_Signature {
			fl := declaration.data.(ast.Function_Like)
			if fl.parameters != nil && len(fl.parameters.nodes) == 1 {
				parameter := fl.parameters.nodes[0]
				ptype := parameter.data.(ast.Variable_Like).type
				if ptype != nil {
					key := get_type_from_type_node(c, ptype)
					keys: []^Type = key.flags & TF_Union != 0 ? union_types(key) : []^Type{key}
					for key_type in keys {
						if is_valid_index_key_type(c, key_type) && find_index_info(index_infos[:], key_type) == nil {
							append(&index_infos, create_index_info(c, key_type, fl.type != nil ? get_type_from_type_node(c, fl.type) : c.any_type, .Readonly in get_effective_modifier_flags(declaration), declaration))
						}
					}
				}
			}
		} else if has_late_bindable_index_signature(c, declaration) {
			decl_name := declaration.kind == .Binary_Expression ? declaration.data.(ast.Binary).left : ast.node_name(declaration)
			key_type := decl_name.kind == .Element_Access_Expression ? check_expression_cached(c, decl_name.data.(ast.Access).name) : check_computed_property_name(c, decl_name)
			if find_index_info(index_infos[:], key_type) != nil {
				continue
			}
			if is_type_assignable_to(c, key_type, c.string_number_symbol_type) {
				ro := .Readonly in get_effective_modifier_flags(declaration)
				if is_type_assignable_to(c, key_type, c.number_type) {
					has_computed_number_property = true
					if !ro { readonly_computed_number_property = false }
				} else if is_type_assignable_to(c, key_type, c.es_symbol_type) {
					has_computed_symbol_property = true
					if !ro { readonly_computed_symbol_property = false }
				} else {
					has_computed_string_property = true
					if !ro { readonly_computed_string_property = false }
				}
				append(&computed_property_symbols, declaration.symbol)
			}
		}
	}
	all_property_symbols := make([dynamic]^Symbol, c.allocator)
	append(&all_property_symbols, ..computed_property_symbols[:])
	for s in sibling_symbols { if s != index_symbol { append(&all_property_symbols, s) } }
	if has_computed_string_property && find_index_info(index_infos[:], c.string_type) == nil {
		append(&index_infos, get_object_literal_index_info(c, readonly_computed_string_property, 0, all_property_symbols[:], c.string_type))
	}
	if has_computed_number_property && find_index_info(index_infos[:], c.number_type) == nil {
		append(&index_infos, get_object_literal_index_info(c, readonly_computed_number_property, 0, all_property_symbols[:], c.number_type))
	}
	if has_computed_symbol_property && find_index_info(index_infos[:], c.es_symbol_type) == nil {
		append(&index_infos, get_object_literal_index_info(c, readonly_computed_symbol_property, 0, all_property_symbols[:], c.es_symbol_type))
	}
	return index_infos[:]
}

is_valid_index_key_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & (TF_String | TF_Number | TF_ES_Symbol) != 0 || is_pattern_literal_type(c, type) { return true }
	if type.flags & TF_Intersection != 0 && !is_generic_type(c, type) {
		for t in union_types(type) { if is_valid_index_key_type(c, t) { return true } }
	}
	return false
}

get_constraint_declaration :: proc(type: ^Type) -> ^Node {
	if type.symbol == nil { return nil }
	for d in type.symbol.declarations {
		if d.kind == .Type_Parameter {
			if cn := get_effective_constraint_of_type_parameter(d); cn != nil { return cn }
		}
	}
	return nil
}

@(private = "file")
walk_up_parenthesized_types_and_get_parent_and_child :: proc(node_in: ^Node) -> (child: ^Node, parent: ^Node) {
	node := node_in
	for node != nil && node.kind == .Parenthesized_Type {
		child = node
		node = node.parent
	}
	return child, node
}

@(private = "file")
Effective_Type_Argument_Thunk :: struct {
	type_reference: ^Node,
	type_parameters: []^Type,
	index: int,
}

get_inferred_type_parameter_constraint :: proc(c: ^Checker, type_parameter: ^Type, omit_type_references := false) -> ^Type {
	inferences: [dynamic]^Type
	if type_parameter.symbol != nil {
		for declaration in type_parameter.symbol.declarations {
			if declaration.parent.kind != .Infer_Type { continue }
			child_type_parameter, grand_parent := walk_up_parenthesized_types_and_get_parent_and_child(declaration.parent.parent)
			if child_type_parameter == nil { child_type_parameter = declaration.parent }
			if inferences == nil { inferences = make([dynamic]^Type, c.allocator) }
			if grand_parent.kind == .Type_Reference && !omit_type_references {
				type_reference := grand_parent
				type_parameters := get_type_parameters_for_type_reference_or_import(c, type_reference)
				if type_parameters != nil {
					index := index_of(type_arguments_of(type_reference), child_type_parameter)
					if index < len(type_parameters) {
						declared_constraint := get_constraint_of_type_parameter(c, type_parameters[index])
						if declared_constraint != nil {
							targets := make([]Deferred_Target, len(type_parameters), c.allocator)
							for _, i in type_parameters {
								th := new(Effective_Type_Argument_Thunk, c.allocator)
								th^ = {type_reference, type_parameters, i}
								targets[i] = Deferred_Target{
									func = proc(c: ^Checker, data: rawptr) -> ^Type {
										t := cast(^Effective_Type_Argument_Thunk)data
										return get_effective_type_argument_at_index(c, t.type_reference, t.type_parameters, t.index)
									},
									data = th,
								}
							}
							mapper := make_deferred_type_mapper(c, type_parameters, targets)
							constraint := instantiate_type(c, declared_constraint, mapper)
							if constraint != type_parameter {
								append(&inferences, constraint)
							}
						}
					}
				}
			} else if grand_parent.kind == .Parameter && grand_parent.data.(ast.Variable_Like).dot_dot_dot_token != nil ||
			          grand_parent.kind == .Rest_Type ||
			          grand_parent.kind == .Named_Tuple_Member && grand_parent.data.(ast.Variable_Like).dot_dot_dot_token != nil {
				append(&inferences, create_array_type(c, c.unknown_type))
			} else if grand_parent.kind == .Template_Literal_Type_Span {
				append(&inferences, c.string_type)
			} else if grand_parent.kind == .Type_Parameter && grand_parent.parent.kind == .Mapped_Type {
				append(&inferences, c.string_number_symbol_type)
			} else if grand_parent.kind == .Mapped_Type {
				mt := grand_parent.data.(ast.Mapped_Type)
				gp := grand_parent.parent
				if mt.type != nil && ast.skip_parentheses(mt.type) == declaration.parent && gp.kind == .Conditional_Type {
					ct := gp.data.(ast.Conditional_Type)
					if ct.extends_type == grand_parent && ct.check_type.kind == .Mapped_Type && ct.check_type.data.(ast.Mapped_Type).type != nil {
						check_mapped_type := ct.check_type.data.(ast.Mapped_Type)
						node_type := get_type_from_type_node(c, check_mapped_type.type)
						tpd := check_mapped_type.type_parameter.data.(ast.Type_Parameter)
						cons := tpd.constraint != nil ? get_type_from_type_node(c, tpd.constraint) : c.string_number_symbol_type
						append(&inferences, instantiate_type(c, node_type, make_unary_type_mapper(c, get_declared_type_of_type_parameter(c, get_symbol_of_declaration(c, check_mapped_type.type_parameter)), cons)))
					}
				}
			}
		}
	}
	return len(inferences) > 0 ? get_intersection_type(c, inferences[:]) : nil
}

get_constraint_from_type_parameter :: proc(c: ^Checker, type_parameter: ^Type) -> ^Type {
	tp := type_param(type_parameter)
	if tp.constraint == nil {
		if tp.target != nil {
			target_constraint := get_constraint_of_type_parameter(c, tp.target)
			tp.constraint = target_constraint != nil ? instantiate_type(c, target_constraint, tp.mapper) : c.no_constraint_type
		} else {
			constraint_declaration := get_constraint_declaration(type_parameter)
			if constraint_declaration == nil {
				t := get_inferred_type_parameter_constraint(c, type_parameter)
				tp.constraint = t != nil ? t : c.no_constraint_type
			} else {
				type := get_type_from_type_node(c, constraint_declaration)
				if type.flags & TF_Any != 0 && !is_error_type(c, type) {
					type = constraint_declaration.parent.parent.kind == .Mapped_Type ? c.string_number_symbol_type : c.unknown_type
				}
				tp.constraint = type
			}
		}
	}
	return tp.constraint == c.no_constraint_type ? nil : tp.constraint
}

get_parent_symbol_of_type_parameter :: proc(c: ^Checker, type_parameter: ^Type) -> ^Symbol {
	tp := get_declaration_of_kind(type_parameter.symbol, .Type_Parameter)
	host := tp.parent
	return host != nil ? get_symbol_of_node(c, host) : nil
}

get_type_for_declaration_from_jsdoc_comment :: proc(c: ^Checker, declaration: ^Node) -> ^Type {
	jsdoc_type := ast.get_jsdoc_type(declaration)
	if jsdoc_type != nil { return get_type_from_type_node(c, jsdoc_type) }
	return nil
}
