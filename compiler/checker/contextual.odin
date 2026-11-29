package checker

import "core:fmt"
import "core:strconv"

import "../ast"

// Contextual typing (TS checker.ts getContainingObjectLiteral ..
// getContextualSignature).

get_containing_object_literal :: proc(fn: ^Node) -> ^Node {
	if (fn.kind == .Method_Declaration || fn.kind == .Get_Accessor || fn.kind == .Set_Accessor) && fn.parent.kind == .Object_Literal_Expression {
		return fn.parent
	}
	if fn.kind == .Function_Expression && fn.parent.kind == .Property_Assignment { return fn.parent.parent }
	return nil
}

get_this_type_argument :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if get_object_flags(type) & OF_Reference != 0 && type_target(type) == c.global_this_type {
		args := get_type_arguments(c, type)
		return len(args) > 0 ? args[0] : nil
	}
	return nil
}

get_this_type_from_contextual_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type {
		if t.flags & TF_Intersection != 0 {
			for x in union_types(t) { if r := get_this_type_argument(c, x); r != nil { return r } }
			return nil
		}
		return get_this_type_argument(c, t)
	})
}

get_this_type_of_object_literal_from_contextual_type :: proc(c: ^Checker, containing_literal: ^Node, contextual_type: ^Type) -> ^Type {
	literal := containing_literal
	type := contextual_type
	for type != nil {
		this_type := get_this_type_from_contextual_type(c, type)
		if this_type != nil { return this_type }
		if literal.parent.kind != .Property_Assignment { break }
		literal = literal.parent.parent
		type = get_apparent_type_of_contextual_type(c, literal, CTX_None)
	}
	return nil
}

walk_up_parenthesized_expressions :: proc(node: ^Node) -> ^Node {
	n := node
	for n != nil && n.kind == .Parenthesized_Expression { n = n.parent }
	return n
}

get_contextual_this_parameter_type :: proc(c: ^Checker, fn: ^Node) -> ^Type {
	if fn.kind == .Arrow_Function { return nil }
	if is_context_sensitive_function_or_object_literal_method(c, fn) {
		contextual_signature := get_contextual_signature(c, fn)
		if contextual_signature != nil && contextual_signature.this_parameter != nil {
			return get_type_of_symbol(c, contextual_signature.this_parameter)
		}
	}
	in_js := ast.is_in_js_file(fn)
	if c.no_implicit_this || in_js {
		containing_literal := get_containing_object_literal(fn)
		if containing_literal != nil {
			contextual_type := get_apparent_type_of_contextual_type(c, containing_literal, CTX_None)
			this_type := get_this_type_of_object_literal_from_contextual_type(c, containing_literal, contextual_type)
			if this_type != nil {
				return instantiate_type(c, this_type, get_mapper_from_context(get_inference_context(c, containing_literal)))
			}
			return get_widened_type(c, contextual_type != nil ? get_non_nullable_type(c, contextual_type) : check_expression_cached(c, containing_literal))
		}
		parent := walk_up_parenthesized_expressions(fn.parent)
		if ast.is_assignment_expression(parent) {
			target := parent.data.(ast.Binary).left
			if ast.is_access_expression(target) {
				expression := ast.expression_of(target)
				if in_js && expression.kind == .Identifier {
					sf := ast.get_source_file_of_node(parent)
					if sf.common_js_module_indicator != nil && get_resolved_symbol(c, expression) == sf.root.symbol { return nil }
				}
				return get_widened_type(c, check_expression_cached(c, expression))
			}
		}
	}
	return nil
}

get_contextually_typed_parameter_type :: proc(c: ^Checker, parameter: ^Node) -> ^Type {
	fn := parameter.parent
	if !is_context_sensitive_function_or_object_literal_method(c, fn) { return nil }
	pd := parameter.data.(ast.Variable_Like)
	iife := ast.get_immediately_invoked_function_expression(fn)
	if iife != nil && iife.data.(ast.Call).arguments != nil {
		args := get_effective_call_arguments(c, iife)
		index_of_parameter := index_of_node(ast.parameters_of(fn), parameter)
		if pd.dot_dot_dot_token != nil {
			return get_spread_argument_type(c, args, index_of_parameter, len(args), c.any_type, nil, CM_Normal)
		}
		links := get_node_links(c, iife)
		cached := links.resolved_signature
		links.resolved_signature = c.any_signature
		type: ^Type
		if index_of_parameter < len(args) {
			type = get_widened_literal_type(c, check_expression(c, args[index_of_parameter]))
		} else if pd.initializer == nil {
			type = c.undefined_widening_type
		}
		links.resolved_signature = cached
		return type
	}
	contextual_signature := get_contextual_signature(c, fn)
	if contextual_signature != nil {
		params := ast.parameters_of(fn).nodes
		index := index_of_node(ast.parameters_of(fn), parameter) - (get_this_parameter(fn) != nil ? 1 : 0)
		if pd.dot_dot_dot_token != nil && len(params) > 0 && params[len(params) - 1] == parameter {
			return get_rest_type_at_position(c, contextual_signature, index)
		}
		return try_get_type_at_position(c, contextual_signature, index)
	}
	return nil
}

get_contextual_type_for_variable_like_declaration :: proc(c: ^Checker, declaration: ^Node, context_flags: Context_Flags) -> ^Type {
	type_node := ast.get_effective_type_annotation_node(declaration)
	if type_node == nil && ast.is_in_js_file(declaration) { type_node = get_jsdoc_satisfies_type_node(declaration) }
	if type_node != nil { return get_type_from_type_node(c, type_node) }
	#partial switch declaration.kind {
	case .Parameter:
		return get_contextually_typed_parameter_type(c, declaration)
	case .Binding_Element:
		return get_contextual_type_for_binding_element(c, declaration, context_flags)
	case .Property_Declaration:
		if ast.is_static(declaration) { return get_contextual_type_for_static_property_declaration(c, declaration, context_flags) }
	}
	return nil
}

get_contextual_type_for_binding_element :: proc(c: ^Checker, declaration: ^Node, context_flags: Context_Flags) -> ^Type {
	parent := declaration.parent.parent
	d := declaration.data.(ast.Variable_Like)
	name := d.property_name != nil ? d.property_name : d.name
	parent_type := get_contextual_type_for_variable_like_declaration(c, parent, context_flags)
	if parent_type == nil && parent.kind != .Binding_Element && ast.initializer(parent) != nil {
		parent_type = check_declaration_initializer(c, parent, d.dot_dot_dot_token != nil ? CM_Rest_Binding_Element : CM_Normal)
	}
	if parent_type == nil || ast.is_binding_pattern(name) || is_computed_non_literal_name(name) { return nil }
	if parent.data.(ast.Variable_Like).name.kind == .Array_Binding_Pattern {
		index := index_of_node(ast.list_of(declaration.parent), declaration)
		if index < 0 { return nil }
		return get_contextual_type_for_element_expression(c, parent_type, index)
	}
	name_type := get_literal_type_from_property_name(c, name)
	if is_type_usable_as_property_name(name_type) {
		return get_type_of_property_of_type(c, parent_type, get_property_name_from_type(name_type))
	}
	return nil
}

is_computed_non_literal_name :: proc(name: ^Node) -> bool {
	return name.kind == .Computed_Property_Name && !ast.is_string_or_numeric_literal_like(ast.expression_of(name))
}

get_contextual_type_for_static_property_declaration :: proc(c: ^Checker, declaration: ^Node, context_flags: Context_Flags) -> ^Type {
	if declaration.parent.kind != .Class_Expression { return nil }
	parent_type := get_contextual_type(c, declaration.parent, context_flags)
	if parent_type == nil { return nil }
	return get_type_of_property_of_contextual_type(c, parent_type, get_symbol_of_declaration(c, declaration).escaped_name)
}

get_contextual_type_for_initializer_expression :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type {
	declaration := node.parent
	if ast.initializer(declaration) == node {
		result := get_contextual_type_for_variable_like_declaration(c, declaration, context_flags)
		if result != nil { return result }
		name := declaration.data.(ast.Variable_Like).name
		if context_flags & CTX_Skip_Binding_Patterns == 0 && name != nil && ast.is_binding_pattern(name) && len(ast.list_of(name).nodes) > 0 {
			return get_type_from_binding_pattern(c, name, true, false)
		}
	}
	return nil
}

get_contextual_type_for_return_expression :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type {
	fn := get_containing_function(node)
	if fn == nil { return nil }
	contextual_return_type := get_contextual_return_type(c, fn, context_flags)
	if contextual_return_type == nil { return nil }
	function_flags := get_function_flags(fn)
	if function_flags & FF_Generator != 0 {
		is_async_generator := function_flags & FF_Async != 0
		if contextual_return_type.flags & TF_Union != 0 {
			iag := is_async_generator
			contextual_return_type = filter_type(c, contextual_return_type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
				return get_iteration_type_of_generator_function_return_type(c, .Return, t, (cast(^bool)data)^) != nil
			}, &iag)
		}
		iteration_return_type := get_iteration_type_of_generator_function_return_type(c, .Return, contextual_return_type, is_async_generator)
		if iteration_return_type == nil { return nil }
		contextual_return_type = iteration_return_type
	}
	if function_flags & FF_Async != 0 {
		contextual_awaited_type := map_type(c, contextual_return_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_awaited_type_no_alias(c, t) })
		if contextual_awaited_type == nil { return nil }
		return get_union_type(c, {contextual_awaited_type, create_promise_like_type(c, contextual_awaited_type)})
	}
	return contextual_return_type
}

get_contextual_type_for_await_operand :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type {
	contextual_type := get_contextual_type(c, node, context_flags)
	if contextual_type != nil {
		contextual_awaited_type := get_awaited_type_no_alias(c, contextual_type)
		if contextual_awaited_type == nil { return nil }
		return get_union_type(c, {contextual_awaited_type, create_promise_like_type(c, contextual_awaited_type)})
	}
	return nil
}

get_contextual_type_for_yield_operand :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type {
	fn := get_containing_function(node)
	if fn == nil { return nil }
	function_flags := get_function_flags(fn)
	contextual_return_type := get_contextual_return_type(c, fn, context_flags)
	if contextual_return_type == nil { return nil }
	is_async_generator := function_flags & FF_Async != 0
	asterisk := node.data.(ast.Pair).first != nil
	if !asterisk && contextual_return_type.flags & TF_Union != 0 {
		iag := is_async_generator
		contextual_return_type = filter_type(c, contextual_return_type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
			return get_iteration_type_of_generator_function_return_type(c, .Return, t, (cast(^bool)data)^) != nil
		}, &iag)
	}
	if asterisk {
		iteration_types := get_iteration_types_of_generator_function_return_type(c, contextual_return_type, is_async_generator)
		yield_type := iteration_types != nil && iteration_types.yield_type != nil ? iteration_types.yield_type : c.silent_never_type
		rt := get_contextual_type(c, node, context_flags)
		return_type := rt != nil ? rt : c.silent_never_type
		next_type := iteration_types != nil && iteration_types.next_type != nil ? iteration_types.next_type : c.unknown_type
		generator_type := create_generator_type(c, yield_type, return_type, next_type, false)
		if is_async_generator {
			async_generator_type := create_generator_type(c, yield_type, return_type, next_type, true)
			return get_union_type(c, {generator_type, async_generator_type})
		}
		return generator_type
	}
	return get_iteration_type_of_generator_function_return_type(c, .Yield, contextual_return_type, is_async_generator)
}

get_contextual_iteration_type :: proc(c: ^Checker, kind: Iteration_Type_Kind, function_decl: ^Node) -> ^Type {
	is_async := get_function_flags(function_decl) & FF_Async != 0
	contextual_return_type := get_contextual_return_type(c, function_decl, CTX_None)
	if contextual_return_type != nil {
		return get_iteration_type_of_generator_function_return_type(c, kind, contextual_return_type, is_async)
	}
	return nil
}

Generator_Filter_Ctx :: struct { function_flags: int }

get_contextual_return_type :: proc(c: ^Checker, function_decl: ^Node, context_flags: Context_Flags) -> ^Type {
	return_type := get_return_type_from_annotation(c, function_decl)
	if return_type != nil { return return_type }
	signature := get_contextual_signature_for_function_like_declaration(c, function_decl)
	if signature != nil && !is_resolving_return_type_of_signature(c, signature) {
		rt := get_return_type_of_signature(c, signature)
		function_flags := get_function_flags(function_decl)
		ctx := Generator_Filter_Ctx{function_flags}
		if function_flags & FF_Generator != 0 {
			return filter_type(c, rt, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
				ff := (cast(^Generator_Filter_Ctx)data).function_flags
				return t.flags & (TF_Any_Or_Unknown | TF_Void | TF_Instantiable_Non_Primitive) != 0 || check_generator_instantiation_assignability_to_return_type(c, t, ff, nil)
			}, &ctx)
		}
		if function_flags & FF_Async != 0 {
			return filter_type(c, rt, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool {
				return t.flags & (TF_Any_Or_Unknown | TF_Void | TF_Instantiable_Non_Primitive) != 0 || get_awaited_type_of_promise(c, t) != nil
			})
		}
		return rt
	}
	iife := ast.get_immediately_invoked_function_expression(function_decl)
	if iife != nil { return get_contextual_type(c, iife, context_flags) }
	return nil
}

is_resolving_return_type_of_signature :: proc(c: ^Checker, signature: ^Signature) -> bool {
	return signature.composite_signatures != nil && some_signature_resolving(c, signature.composite_signatures) ||
		signature.resolved_return_type == nil && find_resolution_cycle_start_index(c, signature, .Resolved_Return_Type) >= 0
}

some_signature_resolving :: proc(c: ^Checker, sigs: []^Signature) -> bool {
	for s in sigs { if is_resolving_return_type_of_signature(c, s) { return true } }
	return false
}

get_contextual_type_for_argument :: proc(c: ^Checker, call_target, arg: ^Node) -> ^Type {
	args := get_effective_call_arguments(c, call_target)
	arg_index := -1
	for a, i in args { if a == arg { arg_index = i; break } }
	return arg_index == -1 ? nil : get_contextual_type_for_argument_at_index(c, call_target, arg_index)
}

get_contextual_type_for_argument_at_index :: proc(c: ^Checker, call_target: ^Node, arg_index: int) -> ^Type {
	if ast.is_import_call(call_target) {
		if arg_index == 0 { return c.string_type }
		if arg_index == 1 { return get_global_import_call_options_type(c, false) }
		return c.any_type
	}
	signature := get_node_links(c, call_target).resolved_signature == c.resolving_signature ? c.resolving_signature : get_resolved_signature(c, call_target)
	if ast.is_jsx_opening_like_element(call_target) && arg_index == 0 {
		return get_effective_first_argument_for_jsx_signature(c, signature, call_target)
	}
	rest_index := len(signature.parameters) - 1
	if signature_has_rest_parameter(signature) && arg_index >= rest_index {
		return get_indexed_access_type(c, get_type_of_symbol(c, signature.parameters[rest_index]), get_number_literal_type(c, f64(arg_index - rest_index)), AF_Contextual)
	}
	return get_type_at_position(c, signature, arg_index)
}

get_contextual_type_for_decorator :: proc(c: ^Checker, decorator: ^Node) -> ^Type {
	signature := get_decorator_call_signature(c, decorator)
	return signature != nil ? get_or_create_type_from_signature(c, signature) : nil
}

get_contextual_type_for_substitution_expression :: proc(c: ^Checker, template, substitution_expression: ^Node) -> ^Type {
	if template.parent.kind == .Tagged_Template_Expression {
		return get_contextual_type_for_argument(c, template.parent, substitution_expression)
	}
	return nil
}

get_contextual_type_for_binary_operand :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type {
	binary_expression := node.parent
	b := binary_expression.data.(ast.Binary)
	#partial switch b.operator_token.kind {
	case .Equals_Token, .Ampersand_Ampersand_Equals_Token, .Bar_Bar_Equals_Token, .Question_Question_Equals_Token:
		return node == b.right ? get_contextual_type_for_assignment_declaration(c, binary_expression) : nil
	case .Bar_Bar_Token, .Question_Question_Token:
		type := get_contextual_type(c, binary_expression, context_flags)
		if node == b.right && (type != nil && type.pattern != nil || type == nil && !is_defaulted_expando_initializer(binary_expression)) {
			return get_type_of_expression(c, b.left)
		}
		return type
	case .Ampersand_Ampersand_Token, .Comma_Token:
		return node == b.right ? get_contextual_type(c, binary_expression, context_flags) : nil
	}
	return nil
}

// isDefaultedExpandoInitializer: `a.b = a.b || {}` in JS.
is_defaulted_expando_initializer :: proc(node: ^Node) -> bool {
	name: ^Node
	parent := node.parent
	if parent.kind == .Variable_Declaration {
		name = parent.data.(ast.Variable_Like).name
	} else if parent.kind == .Binary_Expression && parent.data.(ast.Binary).operator_token.kind == .Equals_Token {
		name = parent.data.(ast.Binary).left
	} else {
		return false
	}
	if !ast.is_in_js_file(node) { return false }
	b := node.data.(ast.Binary)
	return b.operator_token.kind == .Bar_Bar_Token && ast.is_entity_name_expression(name) && is_same_entity_name(name, b.left)
}

is_same_entity_name :: proc(name, initializer: ^Node) -> bool {
	if name.kind == .Identifier && initializer.kind == .Identifier { return ast.identifier_text(name) == ast.identifier_text(initializer) }
	if name.kind == .Property_Access_Expression && initializer.kind == .Property_Access_Expression {
		return ast.identifier_text(name.data.(ast.Access).name) == ast.identifier_text(initializer.data.(ast.Access).name) &&
			is_same_entity_name(ast.expression_of(name), ast.expression_of(initializer))
	}
	return false
}

get_symbol_for_expression :: proc(c: ^Checker, e: ^Node) -> ^Symbol {
	if e.symbol != nil { return e.symbol }
	if e.kind == .Identifier { return get_resolved_symbol(c, e) }
	if e.kind == .Property_Access_Expression {
		lhs_type := get_type_of_expression(c, ast.expression_of(e))
		name := e.data.(ast.Access).name
		if name.kind == .Private_Identifier {
			lexically_scoped_symbol := lookup_symbol_for_private_identifier_declaration(c, ast.identifier_text(name), name)
			return lexically_scoped_symbol != nil ? get_private_identifier_property_of_type(c, lhs_type, lexically_scoped_symbol) : nil
		}
		return get_property_of_type(c, lhs_type, escaped_text_of(name))
	}
	if e.kind == .Element_Access_Expression {
		prop_type := check_expression_cached(c, e.data.(ast.Access).name)
		if !is_type_usable_as_property_name(prop_type) { return nil }
		lhs_type := get_type_of_expression(c, ast.expression_of(e))
		return get_property_of_type(c, lhs_type, get_property_name_from_type(prop_type))
	}
	return nil
}

get_contextual_type_for_assignment_declaration :: proc(c: ^Checker, binary_expression: ^Node) -> ^Type {
	kind := ast.get_assignment_declaration_kind(binary_expression)
	b := binary_expression.data.(ast.Binary)
	#partial switch kind {
	case .None, .This_Property:
		lhs_symbol := get_symbol_for_expression(c, b.left)
		decl := lhs_symbol != nil ? lhs_symbol.value_declaration : nil
		if decl != nil && (decl.kind == .Property_Declaration || decl.kind == .Property_Signature) {
			overall_annotation := ast.get_effective_type_annotation_node(decl)
			if overall_annotation != nil {
				return instantiate_type(c, get_type_from_type_node(c, overall_annotation), get_symbol_links(c, lhs_symbol).mapper)
			}
			if decl.kind == .Property_Declaration && decl.data.(ast.Variable_Like).initializer != nil {
				return get_type_of_expression(c, b.left)
			}
			return nil
		}
		if kind == .None { return get_type_of_expression(c, b.left) }
		return get_contextual_type_for_this_property_assignment(c, binary_expression)
	case .Property:
		if is_possibly_aliased_this_property(c, binary_expression, kind) {
			return get_contextual_type_for_this_property_assignment(c, binary_expression)
		}
		if b.left.symbol == nil { return get_type_of_expression(c, b.left) }
		decl := b.left.symbol.value_declaration
		if decl == nil { return nil }
		lhs := b.left
		overall_annotation := ast.get_effective_type_annotation_node(decl)
		if overall_annotation != nil { return get_type_from_type_node(c, overall_annotation) }
		lhs_expr := ast.expression_of(lhs)
		if lhs_expr.kind == .Identifier {
			parent_symbol := resolve_name(c, lhs_expr, escaped_text_of(lhs_expr), ast.SYMBOL_VALUE, nil, true)
			if parent_symbol != nil {
				annotated := parent_symbol.value_declaration != nil ? ast.get_effective_type_annotation_node(parent_symbol.value_declaration) : nil
				if annotated != nil {
					if name_str, ok := ast.get_element_or_property_access_name(lhs, c.allocator); ok {
						return get_type_of_property_of_contextual_type(c, get_type_from_type_node(c, annotated), name_str)
					}
				}
				return nil
			}
		}
		return ast.is_in_js_file(decl) || decl == b.left ? nil : get_type_of_expression(c, b.left)
	case .Exports_Property, .Prototype, .Prototype_Property, .Module_Exports:
		value_declaration: ^Node
		if kind != .Module_Exports && b.left.symbol != nil { value_declaration = b.left.symbol.value_declaration }
		if value_declaration == nil && binary_expression.symbol != nil { value_declaration = binary_expression.symbol.value_declaration }
		annotated := value_declaration != nil ? ast.get_effective_type_annotation_node(value_declaration) : nil
		return annotated != nil ? get_type_from_type_node(c, annotated) : nil
	}
	return nil
}

is_possibly_aliased_this_property :: proc(c: ^Checker, declaration: ^Node, kind: ast.Assignment_Declaration_Kind) -> bool {
	if kind == .This_Property { return true }
	left := declaration.data.(ast.Binary).left
	if !ast.is_in_js_file(declaration) || kind != .Property || ast.expression_of(left).kind != .Identifier { return false }
	name := escaped_text_of(ast.expression_of(left))
	symbol := resolve_name(c, left, name, ast.SYMBOL_VALUE, nil, true, true)
	return symbol != nil && ast.is_this_initialized_declaration(symbol.value_declaration)
}

get_contextual_type_for_this_property_assignment :: proc(c: ^Checker, binary_expression: ^Node) -> ^Type {
	b := binary_expression.data.(ast.Binary)
	if binary_expression.symbol == nil { return get_type_of_expression(c, b.left) }
	if binary_expression.symbol.value_declaration != nil {
		annotated := ast.get_effective_type_annotation_node(binary_expression.symbol.value_declaration)
		if annotated != nil {
			if type := get_type_from_type_node(c, annotated); type != nil { return type }
		}
	}
	this_access := b.left
	if !ast.is_object_literal_method(ast.get_this_container(ast.expression_of(this_access), false, false)) { return nil }
	this_type := check_this_expression(c, ast.expression_of(this_access))
	if name_str, ok := ast.get_element_or_property_access_name(this_access, c.allocator); ok {
		return get_type_of_property_of_contextual_type(c, this_type, name_str)
	}
	return nil
}

is_circular_mapped_property :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	return get_check_flags(symbol) & CF_Mapped != 0 && get_symbol_links(c, symbol).type == nil && find_resolution_cycle_start_index(c, symbol, .Type) >= 0
}

is_excluded_mapped_property_name :: proc(c: ^Checker, constraint, property_name_type: ^Type) -> bool {
	if constraint.flags & TF_Conditional != 0 {
		cd := conditional_data(constraint)
		return get_reduced_type(c, get_true_type_from_conditional_type(c, constraint)).flags & TF_Never != 0 &&
			get_actual_type_variable(c, get_false_type_from_conditional_type(c, constraint)) == get_actual_type_variable(c, cd.check_type) &&
			is_type_assignable_to(c, property_name_type, cd.extends_type)
	}
	if constraint.flags & TF_Intersection != 0 {
		for t in union_types(constraint) { if is_excluded_mapped_property_name(c, t, property_name_type) { return true } }
	}
	return false
}

Contextual_Prop_Ctx :: struct { name: string, name_type: ^Type }

get_type_of_property_of_contextual_type :: proc(c: ^Checker, type: ^Type, name: string, name_type: ^Type = nil) -> ^Type {
	ctx := Contextual_Prop_Ctx{name, name_type}
	return map_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
		x := cast(^Contextual_Prop_Ctx)data
		if t.flags & TF_Intersection != 0 {
			types: [dynamic]^Type
			index_info_candidates: [dynamic]^Type
			ignore_index_infos := false
			for constituent_type in union_types(t) {
				if constituent_type.flags & TF_Object == 0 { continue }
				if is_generic_mapped_type(c, constituent_type) && get_mapped_type_name_type_kind(c, constituent_type) != .Remapping {
					substituted_type := get_indexed_mapped_type_substituted_type_of_contextual_type(c, constituent_type, x.name, x.name_type)
					append_contextual_property_type_constituent(c, &types, substituted_type)
					continue
				}
				property_type := get_type_of_concrete_property_of_contextual_type(c, constituent_type, x.name)
				if property_type == nil {
					if !ignore_index_infos { append(&index_info_candidates, constituent_type) }
					continue
				}
				ignore_index_infos = true
				clear(&index_info_candidates)
				append_contextual_property_type_constituent(c, &types, property_type)
			}
			for candidate in index_info_candidates {
				append_contextual_property_type_constituent(c, &types, get_type_from_index_infos_of_contextual_type(c, candidate, x.name, x.name_type))
			}
			if len(types) == 0 { return nil }
			if len(types) == 1 { return types[0] }
			return get_intersection_type(c, types[:])
		}
		if t.flags & TF_Object == 0 { return nil }
		if is_generic_mapped_type(c, t) && get_mapped_type_name_type_kind(c, t) != .Remapping {
			return get_indexed_mapped_type_substituted_type_of_contextual_type(c, t, x.name, x.name_type)
		}
		if r := get_type_of_concrete_property_of_contextual_type(c, t, x.name); r != nil { return r }
		return get_type_from_index_infos_of_contextual_type(c, t, x.name, x.name_type)
	}, &ctx, true)
}

append_contextual_property_type_constituent :: proc(c: ^Checker, types: ^[dynamic]^Type, type: ^Type) {
	if type == nil { return }
	if types^ == nil { types^ = make([dynamic]^Type, c.allocator) }
	append(types, type.flags & TF_Any != 0 ? c.unknown_type : type)
}

get_indexed_mapped_type_substituted_type_of_contextual_type :: proc(c: ^Checker, type: ^Type, name: string, name_type: ^Type) -> ^Type {
	property_name_type := name_type != nil ? name_type : get_string_literal_type(c, ast.unescape_leading_underscores(name))
	constraint := get_constraint_type_from_mapped_type(c, type)
	nt := mapped_data(type).name_type
	if nt != nil && is_excluded_mapped_property_name(c, nt, property_name_type) || is_excluded_mapped_property_name(c, constraint, property_name_type) { return nil }
	bc := get_base_constraint_of_type(c, constraint)
	constraint_of_constraint := bc != nil ? bc : constraint
	if !is_type_assignable_to(c, property_name_type, constraint_of_constraint) { return nil }
	return substitute_indexed_mapped_type(c, type, property_name_type)
}

get_type_of_concrete_property_of_contextual_type :: proc(c: ^Checker, type: ^Type, name: string) -> ^Type {
	prop := get_property_of_type(c, type, name)
	if prop == nil || is_circular_mapped_property(c, prop) { return nil }
	return remove_missing_type(c, get_type_of_symbol(c, prop), .Optional in prop.flags)
}

get_type_from_index_infos_of_contextual_type :: proc(c: ^Checker, type: ^Type, name: string, name_type: ^Type) -> ^Type {
	if is_tuple_type(type) && is_numeric_literal_name(name) {
		if v, ok := strconv.parse_f64(name); ok && v >= 0 {
			rest_type := get_element_type_of_slice_of_tuple_type(c, type, iface(type_target(type)).tuple.fixed_length, 0, false, true)
			if rest_type != nil { return rest_type }
		}
	}
	info := find_applicable_index_info(c, get_index_infos_of_structured_type(c, type), name_type != nil ? name_type : get_string_literal_type(c, ast.unescape_leading_underscores(name)))
	return info != nil ? info.type : nil
}

get_contextual_type_for_object_literal_method :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type {
	if .In_With_Statement in node.flags { return nil }
	return get_contextual_type_for_object_literal_element(c, node, context_flags)
}

Index_Info_Lookup_Ctx :: struct { name_type: ^Type }

get_contextual_type_for_object_literal_element :: proc(c: ^Checker, element: ^Node, context_flags: Context_Flags) -> ^Type {
	object_literal := element.parent
	if element.kind == .Property_Assignment {
		if t := get_contextual_type_for_variable_like_declaration(c, element, context_flags); t != nil { return t }
	}
	type := get_apparent_type_of_contextual_type(c, object_literal, context_flags)
	if type != nil {
		if has_bindable_name(c, element) {
			symbol := get_symbol_of_declaration(c, element)
			return get_type_of_property_of_contextual_type(c, type, symbol.escaped_name, get_symbol_links(c, symbol).name_type)
		}
		if ast.has_dynamic_name(element) {
			name := ast.get_name_of_declaration(element)
			if name != nil && name.kind == .Computed_Property_Name {
				expr_type := check_expression(c, ast.expression_of(name))
				if is_type_usable_as_property_name(expr_type) {
					if prop_type := get_type_of_property_of_contextual_type(c, type, get_property_name_from_type(expr_type)); prop_type != nil { return prop_type }
				}
			}
		}
		element_name := ast.get_name_of_declaration(element)
		if element_name != nil {
			ctx := Index_Info_Lookup_Ctx{get_literal_type_from_property_name(c, element_name)}
			return map_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
				info := find_applicable_index_info(c, get_index_infos_of_structured_type(c, t), (cast(^Index_Info_Lookup_Ctx)data).name_type)
				return info != nil ? info.type : nil
			}, &ctx, true)
		}
	}
	return nil
}

get_spread_indices :: proc(elements: []^Node) -> (first, last: int) {
	first, last = -1, -1
	for e, i in elements {
		if e.kind == .Spread_Element {
			if first < 0 { first = i }
			last = i
		}
	}
	return
}

Element_Ctx :: struct { index, length, first_spread_index, last_spread_index: int }

// get_contextual_type_for_element_expression: length/spread indices are -1 when unknown.
get_contextual_type_for_element_expression :: proc(c: ^Checker, type: ^Type, index: int, length := -1, first_spread_index := -1, last_spread_index := -1) -> ^Type {
	if type == nil { return nil }
	ctx := Element_Ctx{index, length, first_spread_index, last_spread_index}
	return map_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
		x := cast(^Element_Ctx)data
		if is_tuple_type(t) {
			tuple := iface(type_target(t)).tuple
			if (x.first_spread_index < 0 || x.index < x.first_spread_index) && x.index < tuple.fixed_length {
				return remove_missing_type(c, get_type_arguments(c, t)[x.index], tuple.element_flags[x.index] & EF_Optional != 0)
			}
			offset := x.length >= 0 && (x.last_spread_index < 0 || x.index > x.last_spread_index) ? x.length - x.index : 0
			fixed_end_length := offset > 0 && tuple.combined_flags & EF_Variable != 0 ? get_end_element_count(type_target(t), EF_Fixed) : 0
			if offset > 0 && offset <= fixed_end_length {
				return get_type_arguments(c, t)[get_type_reference_arity(t) - offset]
			}
			start := x.first_spread_index < 0 ? tuple.fixed_length : min(tuple.fixed_length, x.first_spread_index)
			end_skip := x.length < 0 || x.last_spread_index < 0 ? fixed_end_length : min(fixed_end_length, x.length - x.last_spread_index)
			return get_element_type_of_slice_of_tuple_type(c, t, start, end_skip, false, true)
		}
		if x.first_spread_index <= 0 || x.index < x.first_spread_index {
			if r := get_type_of_property_of_contextual_type(c, t, itoa(x.index)); r != nil { return r }
		}
		return get_iterated_type_or_element_type(c, IU_Element, t, c.undefined_type, nil, false)
	}, &ctx, true)
}

get_contextual_type_for_conditional_operand :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type {
	conditional := node.parent
	ce := conditional.data.(ast.Conditional_Expression)
	return node == ce.when_true || node == ce.when_false ? get_contextual_type(c, conditional, context_flags) : nil
}

Discriminator_Data :: struct { node: ^Node }

discriminator_context_free :: proc(c: ^Checker, data: rawptr) -> ^Type {
	return get_context_free_type_of_expression(c, cast(^Node)data)
}

discriminator_undefined :: proc(c: ^Checker, data: rawptr) -> ^Type { return c.undefined_type }
discriminator_true :: proc(c: ^Checker, data: rawptr) -> ^Type { return c.true_type }

type_assignable_predicate :: Type_Relation_Predicate{func = proc(c: ^Checker, _: rawptr, s, t: ^Type) -> bool { return is_type_assignable_to(c, s, t) }}

discriminate_contextual_type_by_object_members :: proc(c: ^Checker, node: ^Node, contextual_type: ^Type) -> ^Type {
	key := fmt.aprintf("D%d,%d", node_id(node), contextual_type.id, allocator = c.allocator)
	if t, ok := c.cached_types[key]; ok { return t }
	result := get_matching_union_constituent_for_object_literal(c, contextual_type, node)
	if result == nil {
		discriminators := make([dynamic]Discriminator, c.allocator)
		for p in ast.list_of(node).nodes {
			if p.symbol == nil { continue }
			if p.kind == .Property_Assignment {
				init := p.data.(ast.Variable_Like).initializer
				if is_possibly_discriminant_value(init) && is_discriminant_property(c, contextual_type, p.symbol.escaped_name) {
					append(&discriminators, Discriminator{discriminator_context_free, init, p.symbol.escaped_name})
				}
			} else if p.kind == .Shorthand_Property_Assignment {
				if is_discriminant_property(c, contextual_type, p.symbol.escaped_name) {
					append(&discriminators, Discriminator{discriminator_context_free, p.data.(ast.Variable_Like).name, p.symbol.escaped_name})
				}
			}
		}
		for s in get_properties_of_type(c, contextual_type) {
			if .Optional in s.flags && node.symbol != nil && node.symbol.members != nil && ast.symbol_table_get(node.symbol.members, s.escaped_name) == nil &&
			   is_discriminant_property(c, contextual_type, s.escaped_name) {
				append(&discriminators, Discriminator{discriminator_undefined, nil, s.escaped_name})
			}
		}
		result = discriminate_type_by_discriminable_items(c, contextual_type, discriminators[:], type_assignable_predicate)
	}
	c.cached_types[key] = result
	return result
}

get_apparent_type_of_contextual_type :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type {
	contextual_type := ast.is_object_literal_method(node) ? get_contextual_type_for_object_literal_method(c, node, context_flags) : get_contextual_type(c, node, context_flags)
	instantiated_type := instantiate_contextual_type(c, contextual_type, node, context_flags)
	if instantiated_type != nil && !(context_flags & CTX_No_Constraints != 0 && instantiated_type.flags & TF_Type_Variable != 0) {
		apparent_type := map_type(c, instantiated_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type {
			return get_object_flags(t) & OF_Mapped != 0 ? t : get_apparent_type(c, t)
		}, nil, true)
		if apparent_type.flags & TF_Union != 0 && node.kind == .Object_Literal_Expression {
			return discriminate_contextual_type_by_object_members(c, node, apparent_type)
		}
		if apparent_type.flags & TF_Union != 0 && node.kind == .Jsx_Attributes {
			return discriminate_contextual_type_by_jsx_attributes(c, node, apparent_type)
		}
		return apparent_type
	}
	return nil
}

instantiate_contextual_type :: proc(c: ^Checker, contextual_type: ^Type, node: ^Node, context_flags: Context_Flags) -> ^Type {
	if contextual_type != nil && maybe_type_of_kind(c, contextual_type, TF_Instantiable) {
		inference_context := get_inference_context(c, node)
		if inference_context != nil && context_flags & CTX_Signature != 0 {
			has := false
			for inf in inference_context.inferences { if has_inference_candidates_or_default(c, inf) { has = true; break } }
			if has { return instantiate_instantiable_types(c, contextual_type, inference_context.non_fixing_mapper) }
		}
		if inference_context != nil && inference_context.return_mapper != nil {
			type := instantiate_instantiable_types(c, contextual_type, inference_context.return_mapper)
			if type.flags & TF_Union != 0 && contains_type(union_types(type), c.regular_false_type) && contains_type(union_types(type), c.regular_true_type) {
				return filter_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return t != c.regular_false_type && t != c.regular_true_type })
			}
			return type
		}
	}
	return contextual_type
}

has_inference_candidates_or_default :: proc(c: ^Checker, info: ^Inference_Info) -> bool {
	return info.candidates != nil || info.contra_candidates != nil || has_type_parameter_default(info.type_parameter)
}

instantiate_instantiable_types :: proc(c: ^Checker, type: ^Type, mapper: ^Type_Mapper) -> ^Type {
	if type.flags & TF_Instantiable != 0 { return instantiate_type(c, type, mapper) }
	if type.flags & TF_Union_Or_Intersection != 0 {
		types := union_types(type)
		mapped := make([]^Type, len(types), c.allocator)
		for t, i in types { mapped[i] = instantiate_instantiable_types(c, t, mapper) }
		return type.flags & TF_Union != 0 ? get_union_type(c, mapped, .None) : get_intersection_type(c, mapped)
	}
	return type
}

get_contextual_type :: proc(c: ^Checker, node: ^Node, context_flags: Context_Flags) -> ^Type {
	if .In_With_Statement in node.flags { return nil }
	index := find_contextual_node(c, node, context_flags == CTX_None)
	if index >= 0 { return c.contextual_types[index] }
	parent := node.parent
	#partial switch parent.kind {
	case .Variable_Declaration, .Parameter, .Property_Declaration, .Property_Signature, .Binding_Element:
		return get_contextual_type_for_initializer_expression(c, node, context_flags)
	case .Arrow_Function, .Return_Statement:
		return get_contextual_type_for_return_expression(c, node, context_flags)
	case .Yield_Expression:
		return get_contextual_type_for_yield_operand(c, parent, context_flags)
	case .Await_Expression:
		return get_contextual_type_for_await_operand(c, parent, context_flags)
	case .Call_Expression, .New_Expression:
		return get_contextual_type_for_argument(c, parent, node)
	case .Decorator:
		return get_contextual_type_for_decorator(c, parent)
	case .Type_Assertion_Expression, .As_Expression:
		type_node := parent.kind == .As_Expression ? parent.data.(ast.Pair).second : parent.data.(ast.Pair).first
		return is_const_type_reference(type_node) ? get_contextual_type(c, parent, context_flags) : get_type_from_type_node(c, type_node)
	case .Binary_Expression:
		return get_contextual_type_for_binary_operand(c, node, context_flags)
	case .Property_Assignment, .Shorthand_Property_Assignment:
		return get_contextual_type_for_object_literal_element(c, parent, context_flags)
	case .Spread_Assignment:
		return get_contextual_type(c, parent.parent, context_flags)
	case .Array_Literal_Expression:
		array_literal := parent
		type := get_apparent_type_of_contextual_type(c, array_literal, context_flags)
		elements := ast.list_of(array_literal).nodes
		element_index := index_of_node(ast.list_of(array_literal), node)
		links := get_node_links(c, array_literal)
		if !links.spread_indices_set {
			links.spread_first, links.spread_last = get_spread_indices(elements)
			links.spread_indices_set = true
		}
		return get_contextual_type_for_element_expression(c, type, element_index, len(elements), links.spread_first, links.spread_last)
	case .Conditional_Expression:
		return get_contextual_type_for_conditional_operand(c, node, context_flags)
	case .Template_Span:
		return get_contextual_type_for_substitution_expression(c, parent.parent, node)
	case .Parenthesized_Expression, .Non_Null_Expression:
		if parent.kind == .Parenthesized_Expression && ast.is_in_js_file(parent) {
			if is_jsdoc_satisfies_expression(parent) {
				return get_type_from_type_node(c, get_jsdoc_satisfies_type_node(parent))
			}
			// Like in check_parenthesized_expression, a `/** @type {xyz} */` comment before a parenthesized expression acts as a type cast.
			if type_tag := ast.get_jsdoc_type_tag(parent); type_tag != nil {
				te := ast.type_of_type_expression(ast.jsdoc_tag(type_tag).type_expression)
				if te != nil && !is_const_type_reference(te) { return get_type_from_type_node(c, te) }
			}
		}
		return get_contextual_type(c, parent, context_flags)
	case .Satisfies_Expression:
		return get_type_from_type_node(c, parent.data.(ast.Pair).second)
	case .Export_Assignment:
		return try_get_type_from_effective_type_node(c, parent)
	case .Jsx_Expression:
		return get_contextual_type_for_jsx_expression(c, parent, context_flags)
	case .Jsx_Attribute, .Jsx_Spread_Attribute:
		return get_contextual_type_for_jsx_attribute(c, parent, context_flags)
	case .Jsx_Opening_Element, .Jsx_Self_Closing_Element:
		return get_contextual_jsx_element_attributes_type(c, parent, context_flags)
	case .Import_Attribute:
		return get_contextual_import_attribute_type(c, parent)
	}
	return nil
}

push_cached_contextual_type :: proc(c: ^Checker, node: ^Node) {
	push_contextual_type(c, node, get_contextual_type(c, node, CTX_None), true)
}

push_contextual_type :: proc(c: ^Checker, node: ^Node, type: ^Type, is_cache: bool) {
	if c.contextual_type_count < len(c.contextual_type_nodes) {
		c.contextual_type_nodes[c.contextual_type_count] = node
		c.contextual_types[c.contextual_type_count] = type
		c.contextual_is_cache[c.contextual_type_count] = is_cache
	} else {
		append(&c.contextual_type_nodes, node)
		append(&c.contextual_types, type)
		append(&c.contextual_is_cache, is_cache)
	}
	c.contextual_type_count += 1
}

pop_contextual_type :: proc(c: ^Checker) {
	c.contextual_type_count -= 1
	c.contextual_type_nodes[c.contextual_type_count] = nil
	c.contextual_types[c.contextual_type_count] = nil
	c.contextual_is_cache[c.contextual_type_count] = false
}

find_contextual_node :: proc(c: ^Checker, node: ^Node, include_caches: bool) -> int {
	for i := c.contextual_type_count - 1; i >= 0; i -= 1 {
		if node == c.contextual_type_nodes[i] && (include_caches || !c.contextual_is_cache[i]) { return i }
	}
	return -1
}

push_inference_context :: proc(c: ^Checker, node: ^Node, inference_context: ^Inference_Context) {
	if c.inference_context_count < len(c.inference_context_nodes) {
		c.inference_context_nodes[c.inference_context_count] = node
		c.inference_contexts[c.inference_context_count] = inference_context
	} else {
		append(&c.inference_context_nodes, node)
		append(&c.inference_contexts, inference_context)
	}
	c.inference_context_count += 1
}

pop_inference_context :: proc(c: ^Checker) {
	c.inference_context_count -= 1
	c.inference_context_nodes[c.inference_context_count] = nil
	c.inference_contexts[c.inference_context_count] = nil
}


get_inference_context :: proc(c: ^Checker, node: ^Node) -> ^Inference_Context {
	for i := c.inference_context_count - 1; i >= 0; i -= 1 {
		if is_node_descendant_of(node, c.inference_context_nodes[i]) { return c.inference_contexts[i] }
	}
	return nil
}

get_contextual_import_attribute_type :: proc(c: ^Checker, node: ^Node) -> ^Type {
	return get_type_of_property_of_contextual_type(c, get_global_import_attributes_type(c, false), get_name_from_import_attribute(node))
}

// ---------------------------------------------------------------------------
// Contextual signatures

get_intersected_signatures :: proc(c: ^Checker, signatures: []^Signature) -> ^Signature {
	if !c.no_implicit_any || len(signatures) == 0 { return nil }
	left := signatures[0]
	for right in signatures[1:] {
		if left == right { continue }
		if left == nil { return nil }
		if compare_type_parameters_identical(c, left.type_parameters, right.type_parameters) {
			left = combine_signatures_of_intersection_members(c, left, right)
		} else {
			return nil
		}
	}
	return left
}

combine_intersection_this_param :: proc(c: ^Checker, left, right: ^Symbol, mapper: ^Type_Mapper) -> ^Symbol {
	if left == nil || right == nil { return left != nil ? left : right }
	this_type := get_union_type(c, {get_type_of_symbol(c, left), instantiate_type(c, get_type_of_symbol(c, right), mapper)})
	return create_symbol_with_type(c, left, this_type)
}

combine_intersection_parameters :: proc(c: ^Checker, left, right: ^Signature, mapper: ^Type_Mapper) -> []^Symbol {
	left_count := get_parameter_count(c, left)
	right_count := get_parameter_count(c, right)
	longest := left_count >= right_count ? left : right
	shorter := longest == left ? right : left
	longest_count := longest == left ? left_count : right_count
	either_has_effective_rest := has_effective_rest_parameter(c, left) || has_effective_rest_parameter(c, right)
	needs_extra_rest_element := either_has_effective_rest && !has_effective_rest_parameter(c, longest)
	params := make([]^Symbol, longest_count + (needs_extra_rest_element ? 1 : 0), c.allocator)
	for i in 0 ..< longest_count {
		longest_param_type := try_get_type_at_position(c, longest, i)
		if longest == right { longest_param_type = instantiate_type(c, longest_param_type, mapper) }
		shorter_param_type := try_get_type_at_position(c, shorter, i)
		if shorter_param_type == nil { shorter_param_type = c.unknown_type }
		if shorter == right { shorter_param_type = instantiate_type(c, shorter_param_type, mapper) }
		union_param_type := get_union_type(c, {longest_param_type, shorter_param_type})
		is_rest_param := either_has_effective_rest && !needs_extra_rest_element && i == longest_count - 1
		is_optional := i >= get_min_argument_count(c, longest) && i >= get_min_argument_count(c, shorter)
		left_name := i >= left_count ? "" : get_parameter_name_at_position(c, left, i)
		right_name := i >= right_count ? "" : get_parameter_name_at_position(c, right, i)
		param_name: string
		if left_name == right_name { param_name = left_name } else if left_name == "" { param_name = right_name } else if right_name == "" { param_name = left_name }
		if param_name == "" { param_name = fmt.aprintf("arg%d", i, allocator = c.allocator) }
		flags := Symbol_Flags{.Function_Scoped_Variable}
		if is_optional && !is_rest_param { flags += {.Optional} }
		param_symbol := create_symbol(c, flags, param_name, is_rest_param ? CF_Rest_Parameter : is_optional ? CF_Optional_Parameter : 0)
		get_symbol_links(c, param_symbol).type = is_rest_param ? create_array_type(c, union_param_type) : union_param_type
		params[i] = param_symbol
	}
	if needs_extra_rest_element {
		rest_param_symbol := create_symbol(c, {.Function_Scoped_Variable}, "args", CF_Rest_Parameter)
		t := create_array_type(c, get_type_at_position(c, shorter, longest_count))
		if shorter == right { t = instantiate_type(c, t, mapper) }
		get_symbol_links(c, rest_param_symbol).type = t
		params[longest_count] = rest_param_symbol
	}
	return params
}

combine_signatures_of_intersection_members :: proc(c: ^Checker, left, right: ^Signature) -> ^Signature {
	type_params := left.type_parameters != nil ? left.type_parameters : right.type_parameters
	param_mapper: ^Type_Mapper
	if left.type_parameters != nil && right.type_parameters != nil {
		param_mapper = create_type_mapper(c, right.type_parameters, left.type_parameters)
	}
	flags := (left.flags | right.flags) & (SIGF_Propagating_Flags & ~SIGF_Has_Rest_Parameter)
	params := combine_intersection_parameters(c, left, right, param_mapper)
	if len(params) > 0 && get_check_flags(params[len(params) - 1]) & CF_Rest_Parameter != 0 {
		flags |= SIGF_Has_Rest_Parameter
	}
	this_param := combine_intersection_this_param(c, left.this_parameter, right.this_parameter, param_mapper)
	min_arg_count := max(left.min_argument_count, right.min_argument_count)
	result := create_signature(c, left.declaration, type_params, this_param, params, nil, nil, min_arg_count, flags)
	result.composite_kind = TF_Intersection
	left_composites := left.composite_kind == TF_Intersection && left.composite_signatures != nil ? left.composite_signatures : []^Signature{left}
	result.composite_signatures = concat(left_composites, []^Signature{right})
	if param_mapper != nil {
		result.mapper = left.composite_kind == TF_Intersection && left.mapper != nil && left.composite_signatures != nil ? combine_type_mappers(c, left.mapper, param_mapper) : param_mapper
	}
	return result
}

get_contextual_call_signature :: proc(c: ^Checker, type: ^Type, node: ^Node) -> ^Signature {
	signatures := get_signatures_of_type(c, type, .Call)
	applicable_by_arity := make([dynamic]^Signature, c.allocator)
	for s in signatures { if !is_arity_smaller(c, s, node) { append(&applicable_by_arity, s) } }
	return len(applicable_by_arity) == 1 ? applicable_by_arity[0] : get_intersected_signatures(c, applicable_by_arity[:])
}

is_arity_smaller :: proc(c: ^Checker, signature: ^Signature, target: ^Node) -> bool {
	params := ast.parameters_of(target).nodes
	target_parameter_count := 0
	for ; target_parameter_count < len(params); target_parameter_count += 1 {
		p := params[target_parameter_count].data.(ast.Variable_Like)
		if p.initializer != nil || p.question_token != nil || p.dot_dot_dot_token != nil { break }
	}
	if len(params) > 0 && ast.parameter_is_this_keyword(params[0]) { target_parameter_count -= 1 }
	return !has_effective_rest_parameter(c, signature) && get_parameter_count(c, signature) < target_parameter_count
}

get_contextual_signature_for_function_like_declaration :: proc(c: ^Checker, node: ^Node) -> ^Signature {
	if node.kind == .Function_Expression || node.kind == .Arrow_Function || ast.is_object_literal_method(node) {
		return get_contextual_signature(c, node)
	}
	return nil
}

get_contextual_signature :: proc(c: ^Checker, node: ^Node) -> ^Signature {
	if type_tag_signature := get_signature_of_type_tag(c, node); type_tag_signature != nil { return type_tag_signature }
	type := get_apparent_type_of_contextual_type(c, node, CTX_Signature)
	if type == nil { return nil }
	if type.flags & TF_Union == 0 { return get_contextual_call_signature(c, type, node) }
	signature_list: [dynamic]^Signature
	for current in union_types(type) {
		signature := get_contextual_call_signature(c, current, node)
		if signature != nil {
			if signature_list == nil {
				signature_list = make([dynamic]^Signature, c.allocator)
				append(&signature_list, signature)
			} else if compare_signatures_identical(c, signature_list[0], signature, false, true, true, compare_types_identical_comparer) == T_False {
				return nil
			} else {
				append(&signature_list, signature)
			}
		}
	}
	if signature_list != nil {
		return len(signature_list) == 1 ? signature_list[0] : create_union_signature(c, signature_list[0], signature_list[:])
	}
	return nil
}
