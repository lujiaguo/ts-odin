package checker

// Object-literal regularization, widening and implicit-any reporting
// (checker.ts isObjectTypeWithInferableIndex .. applyToReturnTypes).

import "../ast"

import diag "../diagnostics"

Widening_Kind :: enum u8 { Normal, Function_Return, Generator_Next, Generator_Yield }

Iteration_Type_Kind :: enum u8 { Yield, Return, Next }

is_object_literal_type :: proc(type: ^Type) -> bool {
	return get_object_flags(type) & OF_Object_Literal != 0
}

// isObjectTypeWithInferableIndex: the type was inferred from an object
// literal, written as an object type literal, or is the shape of a module
// with no call or construct signatures.
is_object_type_with_inferable_index :: proc(c: ^Checker, type: ^Type) -> bool {
	object_flags := get_object_flags(type)
	if type.flags & TF_Intersection != 0 {
		for t in union_types(type) {
			if !is_object_type_with_inferable_index(c, t) { return false }
		}
		return true
	}
	if type.symbol != nil && type.symbol.flags & (Symbol_Flags{.Object_Literal, .Type_Literal, .Regular_Enum, .Const_Enum, .Value_Module}) != {} &&
	   .Class not_in type.symbol.flags && !type_has_call_or_construct_signatures(c, type) {
		return true
	}
	if object_flags & OF_Object_Rest_Type != 0 { return true }
	return object_flags & OF_Reverse_Mapped != 0 && is_object_type_with_inferable_index(c, reverse_mapped_data(type).source)
}

create_symbol_with_type :: proc(c: ^Checker, source: ^Symbol, type: ^Type) -> ^Symbol {
	symbol := create_symbol(c, source.flags, source.escaped_name, get_check_flags(source) & CF_Readonly)
	symbol.declarations = source.declarations
	symbol.parent = source.parent
	links := get_symbol_links(c, symbol)
	links.type = type
	links.target = source
	if source.value_declaration != nil {
		symbol.value_declaration = source.value_declaration
	}
	name_type := get_symbol_links(c, source).name_type
	if name_type != nil {
		links.name_type = name_type
	}
	return symbol
}

transform_type_of_members :: proc(c: ^Checker, type: ^Type, f: proc(c: ^Checker, t: ^Type) -> ^Type) -> ^Symbol_Table {
	members := ast.symbol_table_make(c.allocator)
	for property in get_properties_of_object_type(c, type) {
		original := get_type_of_symbol(c, property)
		updated := f(c, original)
		ast.symbol_table_set(members, property.escaped_name, updated == original ? property : create_symbol_with_type(c, property, updated))
	}
	return members
}

// getRegularTypeOfObjectLiteral: if the object literal is subject to the
// excess properties check, create a new type that is exempt (recursively).
get_regular_type_of_object_literal :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if !(is_object_literal_type(type) && get_object_flags(type) & OF_Fresh_Literal != 0) {
		return type
	}
	if type.regular_type != nil {
		return type.regular_type
	}
	resolved := resolve_structured_type_members(c, type)
	members := transform_type_of_members(c, type, get_regular_type_of_object_literal)
	regular_new := create_anonymous_type(c, type.symbol, members, resolved.call_signatures, resolved.construct_signatures, resolved.index_infos)
	regular_new.flags = type.flags
	regular_new.object_flags |= type.object_flags & ~OF_Fresh_Literal
	type.regular_type = regular_new
	return regular_new
}

create_widening_context :: proc(parent: ^Widening_Context, property_name: string, siblings: []^Type) -> ^Widening_Context {
	ctx := new(Widening_Context)
	ctx.parent = parent
	ctx.property_name = property_name
	ctx.siblings = siblings
	return ctx
}

get_siblings_of_context :: proc(c: ^Checker, ctx: ^Widening_Context) -> []^Type {
	if ctx.siblings == nil {
		siblings: [dynamic]^Type
		for type in get_siblings_of_context(c, ctx.parent) {
			if is_object_literal_type(type) {
				prop := get_property_of_object_type(c, type, ctx.property_name)
				if prop != nil {
					prop_type := get_type_of_symbol(c, prop)
					if prop_type.flags & TF_Union != 0 {
						append(&siblings, ..union_types(prop_type))
					} else {
						append(&siblings, prop_type)
					}
				}
			}
		}
		ctx.siblings = siblings[:]
	}
	return ctx.siblings
}

get_properties_of_context :: proc(c: ^Checker, ctx: ^Widening_Context) -> []^Symbol {
	if ctx.resolved_properties == nil {
		names := make(map[string]int)
		props: [dynamic]^Symbol
		for t in get_siblings_of_context(c, ctx) {
			if is_object_literal_type(t) && get_object_flags(t) & OF_Contains_Spread == 0 {
				for prop in get_properties_of_type(c, t) {
					if i, ok := names[prop.escaped_name]; ok {
						props[i] = prop
					} else {
						names[prop.escaped_name] = len(props)
						append(&props, prop)
					}
				}
			}
		}
		ctx.resolved_properties = props[:]
	}
	return ctx.resolved_properties
}

get_widened_property :: proc(c: ^Checker, prop: ^Symbol, ctx: ^Widening_Context) -> ^Symbol {
	if .Property not_in prop.flags {
		// Get accessors already widen their return value.
		return prop
	}
	original := get_type_of_symbol(c, prop)
	prop_context := ctx != nil ? create_widening_context(ctx, prop.escaped_name, nil) : nil
	widened := get_widened_type_with_context(c, original, prop_context)
	return widened == original ? prop : create_symbol_with_type(c, prop, widened)
}

get_undefined_property :: proc(c: ^Checker, prop: ^Symbol) -> ^Symbol {
	if cached := ast.symbol_table_get(c.undefined_properties, prop.escaped_name); cached != nil {
		return cached
	}
	result := create_symbol_with_type(c, prop, c.undefined_or_missing_type)
	result.flags += {.Optional}
	ast.symbol_table_set(c.undefined_properties, prop.escaped_name, result)
	return result
}

get_widened_type_of_object_literal :: proc(c: ^Checker, type: ^Type, ctx: ^Widening_Context) -> ^Type {
	members := ast.symbol_table_make(c.allocator)
	for prop in get_properties_of_object_type(c, type) {
		ast.symbol_table_set(members, prop.escaped_name, get_widened_property(c, prop, ctx))
	}
	if ctx != nil {
		for prop in get_properties_of_context(c, ctx) {
			if !ast.symbol_table_has(members, prop.escaped_name) {
				ast.symbol_table_set(members, prop.escaped_name, get_undefined_property(c, prop))
			}
		}
	}
	infos := get_index_infos_of_type(c, type)
	widened_infos := make([]^Index_Info, len(infos))
	for info, i in infos {
		widened_infos[i] = create_index_info(c, info.key_type, get_widened_type(c, info.type), info.is_readonly, info.declaration, info.components)
	}
	result := create_anonymous_type(c, type.symbol, members, nil, nil, widened_infos)
	result.object_flags |= get_object_flags(type) & (OF_JS_Literal | OF_Non_Inferrable_Type) // Retain js literal flag through widening
	return result
}

get_widened_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return get_widened_type_with_context(c, type, nil)
}

get_widened_type_with_context :: proc(c: ^Checker, type: ^Type, ctx: ^Widening_Context) -> ^Type {
	if get_object_flags(type) & OF_Requires_Widening != 0 {
		if ctx == nil && type.widened != nil {
			return type.widened
		}
		result: ^Type
		if type.flags & (TF_Any | TF_Nullable) != 0 {
			result = c.any_type
		} else if is_object_literal_type(type) {
			result = get_widened_type_of_object_literal(c, type, ctx)
		} else if type.flags & TF_Union != 0 {
			types := union_types(type)
			union_context := ctx != nil ? ctx : create_widening_context(nil, "", types)
			widened_types := make([]^Type, len(types))
			has_empty_object := false
			for t, i in types {
				widened_types[i] = t.flags & TF_Nullable != 0 ? t : get_widened_type_with_context(c, t, union_context)
				if is_empty_object_type(c, widened_types[i]) { has_empty_object = true }
			}
			// Widening an empty object literal transitions from a highly
			// restrictive type to a highly inclusive one, so perform subtype
			// reduction if the union includes empty object types.
			result = get_union_type(c, widened_types, has_empty_object ? .Subtype : .Literal)
		} else if type.flags & TF_Intersection != 0 {
			types := union_types(type)
			widened := make([]^Type, len(types))
			for t, i in types { widened[i] = get_widened_type(c, t) }
			result = get_intersection_type(c, widened)
		} else if is_array_or_tuple_type(c, type) {
			args := get_type_arguments(c, type)
			widened := make([]^Type, len(args))
			for t, i in args { widened[i] = get_widened_type(c, t) }
			result = create_type_reference(c, type_target(type), widened)
		}
		if result != nil && ctx == nil {
			type.widened = result
		}
		return result != nil ? result : type
	}
	return type
}

// reportWideningErrorsInType: report implicit any errors that occur as a
// result of widening 'null' and 'undefined' to 'any'. Returns whether an
// error was reported.
report_widening_errors_in_type :: proc(c: ^Checker, type: ^Type) -> bool {
	error_reported := false
	if get_object_flags(type) & OF_Contains_Widening_Type != 0 {
		if type.flags & TF_Union != 0 {
			has_empty := false
			for t in union_types(type) {
				if is_empty_object_type(c, t) { has_empty = true; break }
			}
			if has_empty {
				error_reported = true
			} else {
				for t in union_types(type) {
					if report_widening_errors_in_type(c, t) { error_reported = true }
				}
			}
		} else if is_array_or_tuple_type(c, type) {
			for t in get_type_arguments(c, type) {
				if report_widening_errors_in_type(c, t) { error_reported = true }
			}
		} else if is_object_literal_type(type) {
			for p in get_properties_of_object_type(c, type) {
				t := get_type_of_symbol(c, p)
				if get_object_flags(t) & OF_Contains_Widening_Type != 0 {
					error_reported = report_widening_errors_in_type(c, t)
					if !error_reported {
						// Account for property types coming from object literal type
						// normalization in unions.
						value_declaration: ^Node
						for d in p.declarations {
							if d.symbol != nil && d.symbol.value_declaration != nil && type.symbol != nil && d.symbol.value_declaration.parent == type.symbol.value_declaration {
								value_declaration = d
								break
							}
						}
						if value_declaration != nil {
							error(c, value_declaration, diag.Object_literal_s_property_0_implicitly_has_an_1_type, symbol_to_string(c, p), type_to_string(c, get_widened_type(c, t)))
							error_reported = true
						}
					}
				}
			}
		}
	}
	return error_reported
}

report_implicit_any :: proc(c: ^Checker, declaration: ^Node, type: ^Type, widening_kind := Widening_Kind.Normal) {
	type_as_string := type_to_string(c, get_widened_type(c, type))
	if ast.is_in_js_file(declaration) && !is_check_js_enabled_for_file(ast.get_source_file_of_node(declaration), c.options) {
		// Only report implicit any errors/suggestions in TS and ts-check JS files.
		return
	}
	diagnostic: Message
	#partial switch declaration.kind {
	case .Binary_Expression, .Property_Declaration, .Property_Signature:
		diagnostic = c.no_implicit_any ? diag.Member_0_implicitly_has_an_1_type : diag.Member_0_implicitly_has_an_1_type_but_a_better_type_may_be_inferred_from_usage
	case .Parameter:
		param := declaration.data.(ast.Variable_Like)
		if param.name != nil && param.name.kind == .Identifier {
			original_keyword_kind := ast.identifier_to_keyword_kind(param.name)
			parent := declaration.parent
			if (parent.kind == .Call_Signature || parent.kind == .Method_Signature || parent.kind == .Function_Type) {
				params := ast.parameters_of(parent).nodes[:]
				index := -1
				for p, i in params {
					if p == declaration { index = i; break }
				}
				if index >= 0 && (resolve_name(c, declaration, escaped_text_of(param.name), ast.SYMBOL_TYPE, nil, true) != nil ||
				   original_keyword_kind != nil && ast.is_type_node_kind(original_keyword_kind.?)) {
					new_name := concat("arg", itoa(index))
					type_name := concat(declaration_name_to_string(param.name), param.dot_dot_dot_token != nil ? "[]" : "")
					error_or_suggestion(c, c.no_implicit_any, declaration, diag.Parameter_has_a_name_but_no_type_Did_you_mean_0_Colon_1, new_name, type_name)
					return
				}
			}
		}
		if param.dot_dot_dot_token != nil {
			diagnostic = c.no_implicit_any ? diag.Rest_parameter_0_implicitly_has_an_any_type : diag.Rest_parameter_0_implicitly_has_an_any_type_but_a_better_type_may_be_inferred_from_usage
		} else {
			diagnostic = c.no_implicit_any ? diag.Parameter_0_implicitly_has_an_1_type : diag.Parameter_0_implicitly_has_an_1_type_but_a_better_type_may_be_inferred_from_usage
		}
	case .Binding_Element:
		diagnostic = diag.Binding_element_0_implicitly_has_an_1_type
		if !c.no_implicit_any {
			// No suggestion for binding elements.
			return
		}
	case .JSDoc_Function_Type:
		error(c, declaration, diag.Function_type_which_lacks_return_type_annotation_implicitly_has_an_0_return_type, type_as_string)
		return
	case .JSDoc_Signature:
		if c.no_implicit_any && declaration.parent != nil && declaration.parent.kind == .JSDoc_Overload_Tag {
			error(c, declaration.parent.data.(ast.JSDoc_Tag).tag_name, diag.This_overload_implicitly_returns_the_type_0_because_it_lacks_a_return_type_annotation, type_as_string)
		}
		return
	case .Function_Declaration, .Method_Declaration, .Method_Signature, .Get_Accessor, .Set_Accessor, .Function_Expression, .Arrow_Function:
		if c.no_implicit_any && ast.node_name(declaration) == nil {
			if widening_kind == .Generator_Yield {
				error(c, declaration, diag.Generator_implicitly_has_yield_type_0_Consider_supplying_a_return_type_annotation, type_as_string)
			} else {
				error(c, declaration, diag.Function_expression_which_lacks_return_type_annotation_implicitly_has_an_0_return_type, type_as_string)
			}
			return
		}
		if !c.no_implicit_any {
			diagnostic = diag._0_implicitly_has_an_1_return_type_but_a_better_type_may_be_inferred_from_usage
		} else if widening_kind == .Generator_Yield {
			diagnostic = diag._0_which_lacks_return_type_annotation_implicitly_has_an_1_yield_type
		} else {
			diagnostic = diag._0_which_lacks_return_type_annotation_implicitly_has_an_1_return_type
		}
	case .Mapped_Type:
		if c.no_implicit_any {
			error(c, declaration, diag.Mapped_object_type_implicitly_has_an_any_template_type)
		}
		return
	case:
		diagnostic = c.no_implicit_any ? diag.Variable_0_implicitly_has_an_1_type : diag.Variable_0_implicitly_has_an_1_type_but_a_better_type_may_be_inferred_from_usage
	}
	error_or_suggestion(c, c.no_implicit_any, declaration, diagnostic, declaration_name_to_string(ast.get_name_of_declaration(declaration)), type_as_string)
}


should_report_errors_from_widening_with_contextual_signature :: proc(c: ^Checker, declaration: ^Node, widening_kind: Widening_Kind) -> bool {
	signature := get_contextual_signature_for_function_like_declaration(c, declaration)
	if signature == nil {
		return true
	}
	return_type := get_return_type_of_signature(c, signature)
	flags := get_function_flags(declaration)
	#partial switch widening_kind {
	case .Function_Return:
		if flags & FF_Generator != 0 {
			if t := get_iteration_type_of_generator_function_return_type(c, Iteration_Type_Kind.Return, return_type, flags & FF_Async != 0); t != nil { return_type = t }
		} else if flags & FF_Async != 0 {
			if t := get_awaited_type_no_alias(c, return_type); t != nil { return_type = t }
		}
		return is_generic_type(c, return_type)
	case .Generator_Yield:
		yield_type := get_iteration_type_of_generator_function_return_type(c, Iteration_Type_Kind.Yield, return_type, flags & FF_Async != 0)
		return yield_type != nil && is_generic_type(c, yield_type)
	case .Generator_Next:
		next_type := get_iteration_type_of_generator_function_return_type(c, Iteration_Type_Kind.Next, return_type, flags & FF_Async != 0)
		return next_type != nil && is_generic_type(c, next_type)
	}
	return false
}

Widening_Report :: struct {
	declaration:   ^Node,
	type:          ^Type,
	widening_kind: Widening_Kind,
}

report_errors_from_widening :: proc(c: ^Checker, declaration: ^Node, type: ^Type, widening_kind := Widening_Kind.Normal) {
	data := new(Widening_Report)
	data^ = {declaration, type, widening_kind}
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		x := cast(^Widening_Report)data
		if c.no_implicit_any && get_object_flags(x.type) & OF_Contains_Widening_Type != 0 {
			if x.widening_kind == .Normal || ast.is_function_like_declaration(x.declaration) && should_report_errors_from_widening_with_contextual_signature(c, x.declaration, x.widening_kind) {
				// Report implicit any error within type if possible, otherwise
				// report error on declaration.
				if !report_widening_errors_in_type(c, x.type) {
					report_implicit_any(c, x.declaration, x.type, x.widening_kind)
				}
			}
		}
	}, data)
}

// Type_Pair_Callback: TS `(s: Type, t: Type) => void`.
Type_Pair_Callback :: struct {
	func: proc(c: ^Checker, data: rawptr, s, t: ^Type),
	data: rawptr,
}

apply_to_parameter_types :: proc(c: ^Checker, source, target: ^Signature, callback: Type_Pair_Callback) {
	source_count := get_parameter_count(c, source)
	target_count := get_parameter_count(c, target)
	source_rest_type := get_effective_rest_type(c, source)
	target_rest_type := get_effective_rest_type(c, target)
	target_non_rest_count := target_rest_type != nil ? target_count - 1 : target_count
	param_count := source_rest_type != nil ? target_non_rest_count : min(source_count, target_non_rest_count)
	source_this_type := get_this_type_of_signature(c, source)
	if source_this_type != nil {
		target_this_type := get_this_type_of_signature(c, target)
		if target_this_type != nil {
			callback.func(c, callback.data, source_this_type, target_this_type)
		}
	}
	for i in 0 ..< param_count {
		callback.func(c, callback.data, get_type_at_position(c, source, i), get_type_at_position(c, target, i))
	}
	if target_rest_type != nil {
		readonly := is_const_type_variable(c, target_rest_type) && !some_type(c, target_rest_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_mutable_array_like_type(c, t) })
		callback.func(c, callback.data, get_rest_type_at_position(c, source, param_count, readonly), target_rest_type)
	}
}

apply_to_return_types :: proc(c: ^Checker, source, target: ^Signature, callback: Type_Pair_Callback) {
	target_type_predicate := get_type_predicate_of_signature(c, target)
	if target_type_predicate != nil {
		source_type_predicate := get_type_predicate_of_signature(c, source)
		if source_type_predicate != nil && type_predicate_kinds_match(source_type_predicate, target_type_predicate) && source_type_predicate.type != nil && target_type_predicate.type != nil {
			callback.func(c, callback.data, source_type_predicate.type, target_type_predicate.type)
			return
		}
	}
	target_return_type := get_return_type_of_signature(c, target)
	if could_contain_type_variables(c, target_return_type) {
		callback.func(c, callback.data, get_return_type_of_signature(c, source), target_return_type)
	}
}
