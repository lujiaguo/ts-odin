package transformers

// Destructuring flattening (TS transformers/destructuring.ts).

import "../ast"
import "../core"
import ef "../emitter"

Flatten_Level :: enum u8 { All, Object_Rest }

Create_Assignment_Callback :: proc(user: rawptr, name, value: ^Node, location: ^Node) -> ^Node

@(private = "file")
Flatten_Mode :: enum u8 { Assignment, Binding }

@(private = "file")
Pending_Declaration :: struct {
	pending_expressions: [dynamic]^Node,
	name:                ^Node,
	value:               ^Node,
	location:            Maybe(ast.Text_Range),
	original:            ^Node,
}

@(private = "file")
Flatten_Context :: struct {
	ctx:                          ^Context,
	level:                        Flatten_Level,
	downlevel_iteration:          bool,
	hoist_temp_variables:         bool,
	has_transformed_prior_element: bool,
	visitor:                      Visitor,
	mode:                         Flatten_Mode,
	// assignment mode
	expressions:                  [dynamic]^Node,
	callback:                     Create_Assignment_Callback,
	callback_user:                rawptr,
	// binding mode
	pending_expressions:          [dynamic]^Node,
	has_pending:                  bool,
	pending_declarations:         [dynamic]Pending_Declaration,
}

@(private = "file")
F :: Flatten_Context

@(private = "file")
text_range_of :: proc(n: ^Node) -> Maybe(ast.Text_Range) {
	if n == nil { return nil }
	return ast.Text_Range{n.pos, n.end}
}

@(private = "file")
apply_range :: proc(n: ^Node, r: Maybe(ast.Text_Range)) -> ^Node {
	if rr, ok := r.?; ok { n.pos, n.end = rr.pos, rr.end }
	return n
}

@(private = "file")
emit_expression :: proc(f: ^F, e: ^Node) {
	if f.mode == .Assignment {
		append(&f.expressions, e)
	} else {
		append(&f.pending_expressions, e)
		f.has_pending = true
	}
}

@(private = "file")
emit_binding_or_assignment :: proc(f: ^F, target: ^Node, value: ^Node, location: Maybe(ast.Text_Range), original: ^Node) {
	if f.mode == .Assignment {
		expression: ^Node
		if f.callback != nil {
			expression = f.callback(f.callback_user, target, value, nil)
			apply_range(expression, location)
		} else {
			expression = apply_range(ef.create_assignment(visit_node(target, f.visitor), value), location)
		}
		expression.original = original
		emit_expression(f, expression)
		return
	}
	value := value
	if f.has_pending {
		append(&f.pending_expressions, value)
		value = ef.inline_expressions(f.pending_expressions[:])
		f.pending_expressions = nil
		f.has_pending = false
	}
	append(&f.pending_declarations, Pending_Declaration{name = target, value = value, location = location, original = original})
}

@(private = "file")
create_array_pattern :: proc(f: ^F, elements: []^Node) -> ^Node {
	if f.mode == .Binding {
		return ef.create_node(.Array_Binding_Pattern, ast.List_Node{list = ef.create_node_array(elements)})
	}
	conv := make([dynamic]^Node)
	for e in elements { append(&conv, convert_to_array_assignment_element(e)) }
	return ef.create_array_literal(ef.list_of(conv))
}

@(private = "file")
create_object_pattern :: proc(f: ^F, elements: []^Node) -> ^Node {
	if f.mode == .Binding {
		return ef.create_node(.Object_Binding_Pattern, ast.List_Node{list = ef.create_node_array(elements)})
	}
	conv := make([dynamic]^Node)
	for e in elements { append(&conv, convert_to_object_assignment_element(e)) }
	return ef.create_object_literal(ef.list_of(conv))
}

@(private = "file")
create_array_element :: proc(f: ^F, name: ^Node) -> ^Node {
	if f.mode == .Binding { return create_binding_element(nil, nil, name) }
	return name
}

create_binding_element :: proc(dot_dot_dot, property_name, name: ^Node, initializer: ^Node = nil) -> ^Node {
	n := ef.create_node(.Binding_Element, ast.Variable_Like{dot_dot_dot_token = dot_dot_dot, property_name = property_name, name = name, initializer = initializer})
	ef.parenthesize_node_children(n)
	return n
}

// ---------------------------------------------------------------------------
// Converters (TS nodeConverters)

convert_to_array_assignment_element :: proc(element: ^Node) -> ^Node {
	if element.kind == .Binding_Element {
		d := element.data.(ast.Variable_Like)
		if d.dot_dot_dot_token != nil {
			return ast.set_original_node(ef.set_text_range(ef.create_spread_element(d.name), element), element)
		}
		expression := convert_to_assignment_element_target(d.name)
		if d.initializer != nil {
			return ast.set_original_node(ef.set_text_range(ef.create_assignment(expression, d.initializer), element), element)
		}
		return expression
	}
	return element
}

convert_to_object_assignment_element :: proc(element: ^Node) -> ^Node {
	if element.kind == .Binding_Element {
		d := element.data.(ast.Variable_Like)
		if d.dot_dot_dot_token != nil {
			return ast.set_original_node(ef.set_text_range(ef.create_spread_assignment(d.name), element), element)
		}
		if d.property_name != nil {
			expression := convert_to_assignment_element_target(d.name)
			init := d.initializer != nil ? ef.create_assignment(expression, d.initializer) : expression
			return ast.set_original_node(ef.set_text_range(ef.create_property_assignment(d.property_name, init), element), element)
		}
		return ast.set_original_node(ef.set_text_range(ef.create_shorthand_property_assignment(d.name, d.initializer), element), element)
	}
	return element
}

convert_to_assignment_element_target :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Array_Binding_Pattern:
		conv := make([dynamic]^Node)
		for e in list_nodes(node.data.(ast.List_Node).list) { append(&conv, convert_to_array_assignment_element(e)) }
		return ast.set_original_node(ef.set_text_range(ef.create_array_literal(ef.list_of(conv)), node), node)
	case .Object_Binding_Pattern:
		conv := make([dynamic]^Node)
		for e in list_nodes(node.data.(ast.List_Node).list) { append(&conv, convert_to_object_assignment_element(e)) }
		return ast.set_original_node(ef.set_text_range(ef.create_object_literal(ef.list_of(conv)), node), node)
	}
	return node
}

// ---------------------------------------------------------------------------
// Binding-or-assignment element accessors (TS factory/utilities.ts)

is_declaration_binding_element :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Variable_Declaration, .Parameter, .Binding_Element:
		return true
	}
	return false
}

is_assignment_expression_no_compound :: proc(n: ^Node) -> bool {
	if n.kind != .Binary_Expression { return false }
	d := n.data.(ast.Binary)
	return d.operator_token.kind == .Equals_Token && ast.is_left_hand_side_expression_kind(d.left.kind)
}

is_destructuring_assignment :: proc(n: ^Node) -> bool {
	if !is_assignment_expression_no_compound(n) { return false }
	k := n.data.(ast.Binary).left.kind
	return k == .Object_Literal_Expression || k == .Array_Literal_Expression
}

get_initializer_of_binding_or_assignment_element :: proc(e: ^Node) -> ^Node {
	if is_declaration_binding_element(e) { return e.data.(ast.Variable_Like).initializer }
	#partial switch e.kind {
	case .Property_Assignment:
		init := e.data.(ast.Variable_Like).initializer
		return is_assignment_expression_no_compound(init) ? init.data.(ast.Binary).right : nil
	case .Shorthand_Property_Assignment:
		return e.data.(ast.Variable_Like).initializer
	case .Spread_Element:
		return get_initializer_of_binding_or_assignment_element(e.data.(ast.Single).child)
	}
	if is_assignment_expression_no_compound(e) { return e.data.(ast.Binary).right }
	return nil
}

get_target_of_binding_or_assignment_element :: proc(e: ^Node) -> ^Node {
	if is_declaration_binding_element(e) { return e.data.(ast.Variable_Like).name }
	#partial switch e.kind {
	case .Property_Assignment:
		return get_target_of_binding_or_assignment_element(e.data.(ast.Variable_Like).initializer)
	case .Shorthand_Property_Assignment:
		return e.data.(ast.Variable_Like).name
	case .Spread_Assignment:
		return get_target_of_binding_or_assignment_element(e.data.(ast.Single).child)
	case .Method_Declaration, .Get_Accessor, .Set_Accessor:
		return nil
	case .Spread_Element:
		return get_target_of_binding_or_assignment_element(e.data.(ast.Single).child)
	}
	if is_assignment_expression_no_compound(e) { return get_target_of_binding_or_assignment_element(e.data.(ast.Binary).left) }
	return e
}

get_rest_indicator_of_binding_or_assignment_element :: proc(e: ^Node) -> ^Node {
	#partial switch e.kind {
	case .Parameter, .Binding_Element: return e.data.(ast.Variable_Like).dot_dot_dot_token
	case .Spread_Element, .Spread_Assignment: return e
	}
	return nil
}

@(private = "file")
literal_property_name_of_computed :: proc(name: ^Node) -> ^Node {
	if name.kind == .Computed_Property_Name {
		e := name.data.(ast.Single).child
		if e.kind == .String_Literal || e.kind == .Numeric_Literal { return e }
	}
	return name
}

try_get_property_name_of_binding_or_assignment_element :: proc(e: ^Node) -> ^Node {
	#partial switch e.kind {
	case .Binding_Element:
		if pn := e.data.(ast.Variable_Like).property_name; pn != nil { return literal_property_name_of_computed(pn) }
	case .Property_Assignment:
		if n := e.data.(ast.Variable_Like).name; n != nil { return literal_property_name_of_computed(n) }
	case .Spread_Assignment:
		return nil
	}
	target := get_target_of_binding_or_assignment_element(e)
	if target != nil && is_property_name(target) { return target }
	return nil
}

is_property_name :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Identifier, .Private_Identifier, .String_Literal, .No_Substitution_Template_Literal, .Numeric_Literal, .Computed_Property_Name, .Big_Int_Literal:
		return true
	}
	return false
}

get_elements_of_binding_or_assignment_pattern :: proc(n: ^Node) -> []^Node {
	#partial switch n.kind {
	case .Object_Binding_Pattern, .Array_Binding_Pattern, .Array_Literal_Expression, .Object_Literal_Expression:
		return list_nodes(n.data.(ast.List_Node).list)
	}
	return nil
}

is_binding_or_assignment_pattern :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Object_Binding_Pattern, .Array_Binding_Pattern, .Array_Literal_Expression, .Object_Literal_Expression:
		return true
	}
	return false
}

@(private = "file")
element_assigns_to_name :: proc(element: ^Node, name: string) -> bool {
	target := get_target_of_binding_or_assignment_element(element)
	if target == nil { return false }
	if is_binding_or_assignment_pattern(target) {
		for e in get_elements_of_binding_or_assignment_pattern(target) {
			if element_assigns_to_name(e, name) { return true }
		}
		return false
	}
	if target.kind == .Identifier { return target.data.(ast.Identifier).text == name }
	return false
}

@(private = "file")
is_literal_expression_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Numeric_Literal, .Big_Int_Literal, .String_Literal, .Jsx_Text, .Regular_Expression_Literal, .No_Substitution_Template_Literal:
		return true
	}
	return false
}

@(private = "file")
element_contains_non_literal_computed_name :: proc(element: ^Node) -> bool {
	pn := try_get_property_name_of_binding_or_assignment_element(element)
	if pn != nil && pn.kind == .Computed_Property_Name && !is_literal_expression_kind(pn.data.(ast.Single).child.kind) { return true }
	target := get_target_of_binding_or_assignment_element(element)
	if target != nil && is_binding_or_assignment_pattern(target) {
		for e in get_elements_of_binding_or_assignment_pattern(target) {
			if element_contains_non_literal_computed_name(e) { return true }
		}
	}
	return false
}

// ---------------------------------------------------------------------------
// Entry points

flatten_destructuring_assignment :: proc(node_in: ^Node, v: Visitor, ctx: ^Context, level: Flatten_Level, needs_value: bool, callback: Create_Assignment_Callback = nil, user: rawptr = nil) -> ^Node {
	node := node_in
	location := text_range_of(node)
	value: ^Node
	if is_destructuring_assignment(node) {
		value = node.data.(ast.Binary).right
		for {
			left := node.data.(ast.Binary).left
			empty := len(list_nodes(left.data.(ast.List_Node).list)) == 0
			if !empty { break }
			if is_destructuring_assignment(value) {
				node = value
				location = text_range_of(node)
				value = node.data.(ast.Binary).right
			} else {
				return visit_node(value, v)
			}
		}
	}
	f := new(F)
	f^ = F{ctx = ctx, level = level, downlevel_iteration = core.is_true(ctx.options.downlevel_iteration), hoist_temp_variables = true,
		visitor = v, mode = .Assignment, callback = callback, callback_user = user}
	if value != nil {
		value = visit_node(value, v)
		if value.kind == .Identifier && element_assigns_to_name(node, value.data.(ast.Identifier).text) || element_contains_non_literal_computed_name(node) {
			value = ensure_identifier(f, value, false, location)
		} else if needs_value {
			value = ensure_identifier(f, value, true, location)
		} else if .Synthesized in node.flags || node.pos < 0 {
			location = text_range_of(value)
		}
	}
	flatten_binding_or_assignment_element(f, node, value, location, is_destructuring_assignment(node))
	if value != nil && needs_value {
		if len(f.expressions) == 0 { return value }
		append(&f.expressions, value)
	}
	r := ef.inline_expressions(f.expressions[:])
	return r != nil ? r : ef.create_omitted_expression()
}

flatten_destructuring_binding :: proc(node_in: ^Node, v: Visitor, ctx: ^Context, level: Flatten_Level, rval: ^Node = nil, hoist_temp_variables := false, skip_initializer := false) -> [dynamic]^Node {
	node := node_in
	f := new(F)
	f^ = F{ctx = ctx, level = level, downlevel_iteration = core.is_true(ctx.options.downlevel_iteration), hoist_temp_variables = hoist_temp_variables,
		visitor = v, mode = .Binding}
	if node.kind == .Variable_Declaration {
		initializer := get_initializer_of_binding_or_assignment_element(node)
		if initializer != nil && (initializer.kind == .Identifier && element_assigns_to_name(node, initializer.data.(ast.Identifier).text) || element_contains_non_literal_computed_name(node)) {
			initializer = ensure_identifier(f, visit_node(initializer, v), false, text_range_of(initializer))
			d := node.data.(ast.Variable_Like)
			nd := d
			nd.exclamation_token = nil
			nd.type = nil
			nd.initializer = initializer
			node = ef.update_node(node, nd)
		}
	}
	flatten_binding_or_assignment_element(f, node, rval, text_range_of(node), skip_initializer)
	if f.has_pending {
		temp := ef.create_temp_variable()
		if hoist_temp_variables {
			value := ef.inline_expressions(f.pending_expressions[:])
			f.pending_expressions = nil
			f.has_pending = false
			emit_binding_or_assignment(f, temp, value, nil, nil)
		} else {
			hoist_variable_declaration(ctx, temp)
			pd := &f.pending_declarations[len(f.pending_declarations) - 1]
			append(&pd.pending_expressions, ef.create_assignment(temp, pd.value))
			append(&pd.pending_expressions, ..f.pending_expressions[:])
			pd.value = temp
		}
	}
	declarations := make([dynamic]^Node)
	for &pd in f.pending_declarations {
		init := pd.value
		if len(pd.pending_expressions) > 0 {
			append(&pd.pending_expressions, pd.value)
			init = ef.inline_expressions(pd.pending_expressions[:])
		}
		variable := ef.create_variable_declaration(pd.name, nil, nil, init)
		variable.original = pd.original
		apply_range(variable, pd.location)
		append(&declarations, variable)
	}
	return declarations
}

// ---------------------------------------------------------------------------

@(private = "file")
flatten_binding_or_assignment_element :: proc(f: ^F, element: ^Node, value_in: ^Node, location: Maybe(ast.Text_Range), skip_initializer := false) {
	value := value_in
	binding_target := get_target_of_binding_or_assignment_element(element)
	if !skip_initializer {
		initializer := visit_node(get_initializer_of_binding_or_assignment_element(element), f.visitor)
		if initializer != nil {
			if value != nil {
				value = create_default_value_check(f, value, initializer, location)
				if !is_simple_inlineable_expression(initializer) && is_binding_or_assignment_pattern(binding_target) {
					value = ensure_identifier(f, value, true, location)
				}
			} else {
				value = initializer
			}
		} else if value == nil {
			value = ef.create_void_zero()
		}
	}
	#partial switch binding_target.kind {
	case .Object_Binding_Pattern, .Object_Literal_Expression:
		flatten_object_pattern(f, element, binding_target, value, location)
	case .Array_Binding_Pattern, .Array_Literal_Expression:
		flatten_array_pattern(f, element, binding_target, value, location)
	case:
		emit_binding_or_assignment(f, binding_target, value, location, element)
	}
}

@(private = "file")
REST_OR_SPREAD :: ast.TF_CONTAINS_REST_OR_SPREAD | ast.TF_CONTAINS_OBJECT_REST_OR_SPREAD

@(private = "file")
flatten_object_pattern :: proc(f: ^F, parent, pattern: ^Node, value_in: ^Node, location: Maybe(ast.Text_Range)) {
	value := value_in
	elements := get_elements_of_binding_or_assignment_pattern(pattern)
	num := len(elements)
	if num != 1 {
		reuse := !is_declaration_binding_element(parent) || num != 0
		value = ensure_identifier(f, value, reuse, location)
	}
	binding_elements: [dynamic]^Node
	has_binding := false
	computed_temps := make([dynamic]^Node)
	for element, i in elements {
		if get_rest_indicator_of_binding_or_assignment_element(element) == nil {
			property_name := try_get_property_name_of_binding_or_assignment_element(element)
			target := get_target_of_binding_or_assignment_element(element)
			if f.level >= .Object_Rest && ast.get_transform_flags(element) & REST_OR_SPREAD == 0 &&
			   ast.get_transform_flags(target) & REST_OR_SPREAD == 0 && property_name.kind != .Computed_Property_Name {
				append(&binding_elements, visit_node(element, f.visitor))
				has_binding = true
			} else {
				if has_binding {
					emit_binding_or_assignment(f, create_object_pattern(f, binding_elements[:]), value, location, pattern)
					binding_elements = nil
					has_binding = false
				}
				rhs := create_destructuring_property_access(f, value, property_name)
				if property_name.kind == .Computed_Property_Name {
					append(&computed_temps, rhs.data.(ast.Access).name)
				}
				flatten_binding_or_assignment_element(f, element, rhs, text_range_of(element))
			}
		} else if i == num - 1 {
			if has_binding {
				emit_binding_or_assignment(f, create_object_pattern(f, binding_elements[:]), value, location, pattern)
				binding_elements = nil
				has_binding = false
			}
			rhs := create_rest_helper(f.ctx, value, elements, computed_temps[:], pattern)
			flatten_binding_or_assignment_element(f, element, rhs, text_range_of(element))
		}
	}
	if has_binding {
		emit_binding_or_assignment(f, create_object_pattern(f, binding_elements[:]), value, location, pattern)
	}
}

@(private = "file")
flatten_array_pattern :: proc(f: ^F, parent, pattern: ^Node, value_in: ^Node, location: Maybe(ast.Text_Range)) {
	value := value_in
	elements := get_elements_of_binding_or_assignment_pattern(pattern)
	num := len(elements)
	all_omitted := true
	for e in elements { if e.kind != .Omitted_Expression { all_omitted = false; break } }
	if f.level < .Object_Rest && f.downlevel_iteration {
		count := num
		if num > 0 && get_rest_indicator_of_binding_or_assignment_element(elements[num - 1]) != nil { count = -1 }
		value = ensure_identifier(f, apply_range(create_read_helper(f.ctx, value, count), location), false, location)
	} else if num != 1 && (f.level < .Object_Rest || num == 0) || all_omitted {
		reuse := !is_declaration_binding_element(parent) || num != 0
		value = ensure_identifier(f, value, reuse, location)
	}
	binding_elements: [dynamic]^Node
	has_binding := false
	Rest_Pair :: struct { id, element: ^Node }
	rest_containing := make([dynamic]Rest_Pair)
	for element, i in elements {
		if f.level >= .Object_Rest {
			if ast.get_transform_flags(element) & ast.TF_CONTAINS_OBJECT_REST_OR_SPREAD != 0 || f.has_transformed_prior_element && !is_simple_binding_or_assignment_element(element) {
				f.has_transformed_prior_element = true
				temp := ef.create_temp_variable()
				if f.hoist_temp_variables { hoist_variable_declaration(f.ctx, temp) }
				append(&rest_containing, Rest_Pair{temp, element})
				append(&binding_elements, create_array_element(f, temp))
			} else {
				append(&binding_elements, element)
			}
			has_binding = true
		} else if element.kind == .Omitted_Expression {
			continue
		} else if get_rest_indicator_of_binding_or_assignment_element(element) == nil {
			rhs := ef.create_element_access(value, ef.create_numeric_literal_f64(f64(i)))
			flatten_binding_or_assignment_element(f, element, rhs, text_range_of(element))
		} else if i == num - 1 {
			rhs := ef.create_call(ef.create_property_access_name(value, "slice"), nil, ef.list1(ef.create_numeric_literal_f64(f64(i))))
			flatten_binding_or_assignment_element(f, element, rhs, text_range_of(element))
		}
	}
	if has_binding {
		emit_binding_or_assignment(f, create_array_pattern(f, binding_elements[:]), value, location, pattern)
	}
	for rp in rest_containing {
		flatten_binding_or_assignment_element(f, rp.element, rp.id, text_range_of(rp.element))
	}
}

@(private = "file")
is_property_name_literal :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Identifier, .String_Literal, .No_Substitution_Template_Literal, .Numeric_Literal:
		return true
	}
	return false
}

@(private = "file")
is_simple_binding_or_assignment_element :: proc(element: ^Node) -> bool {
	target := get_target_of_binding_or_assignment_element(element)
	if target == nil || target.kind == .Omitted_Expression { return true }
	pn := try_get_property_name_of_binding_or_assignment_element(element)
	if pn != nil && !is_property_name_literal(pn) { return false }
	init := get_initializer_of_binding_or_assignment_element(element)
	if init != nil && !is_simple_inlineable_expression(init) { return false }
	if is_binding_or_assignment_pattern(target) {
		for e in get_elements_of_binding_or_assignment_pattern(target) {
			if !is_simple_binding_or_assignment_element(e) { return false }
		}
		return true
	}
	return target.kind == .Identifier
}

@(private = "file")
create_default_value_check :: proc(f: ^F, value: ^Node, default_value: ^Node, location: Maybe(ast.Text_Range)) -> ^Node {
	v := ensure_identifier(f, value, true, location)
	return ef.create_conditional(ef.create_type_check(v, "undefined"), default_value, v)
}

@(private = "file")
create_destructuring_property_access :: proc(f: ^F, value: ^Node, property_name: ^Node) -> ^Node {
	#partial switch property_name.kind {
	case .Computed_Property_Name:
		arg := ensure_identifier(f, visit_node(property_name.data.(ast.Single).child, f.visitor), false, text_range_of(property_name))
		return ef.create_element_access(value, arg)
	case .String_Literal, .Numeric_Literal, .No_Substitution_Template_Literal, .Big_Int_Literal:
		return ef.create_element_access(value, ef.clone_node(property_name))
	}
	return ef.create_property_access(value, ef.create_identifier(property_name.data.(ast.Identifier).text))
}

@(private = "file")
ensure_identifier :: proc(f: ^F, value: ^Node, reuse_identifier_expressions: bool, location: Maybe(ast.Text_Range)) -> ^Node {
	if value.kind == .Identifier && reuse_identifier_expressions { return value }
	temp := ef.create_temp_variable()
	if f.hoist_temp_variables {
		hoist_variable_declaration(f.ctx, temp)
		emit_expression(f, apply_range(ef.create_assignment(temp, value), location))
	} else {
		emit_binding_or_assignment(f, temp, value, location, nil)
	}
	return temp
}
