package checker

import "core:math"
import "core:strings"

import "../ast"
import "../jsnum"
import diag "../diagnostics"

// Constant expression evaluation (TS createEvaluator) and enum member values.

evaluator_result :: proc(value: Evaluated_Value, is_syntactically_string := false, resolved_other_files := false, has_external_references := false) -> Evaluator_Result {
	return Evaluator_Result{value, is_syntactically_string, resolved_other_files, has_external_references}
}

// to_int32: ECMAScript ToInt32.
to_int32 :: proc(v: f64) -> i32 {
	return i32(to_uint32(v))
}

to_uint32 :: proc(v: f64) -> u32 {
	if math.is_nan(v) || math.is_inf(v) { return 0 }
	t := math.trunc(v)
	m := math.mod(t, 4294967296.0)
	if m < 0 { m += 4294967296.0 }
	return u32(m)
}

evaluated_to_string :: proc(c: ^Checker, v: Evaluated_Value) -> string {
	switch x in v {
	case string: return x
	case f64: return jsnum.to_string(x, c.allocator)
	}
	return ""
}

evaluate :: proc(c: ^Checker, expr_in: ^Node, location: ^Node = nil) -> Evaluator_Result {
	is_syntactically_string := false
	resolved_other_files := false
	has_external_references := false
	expr := ast.skip_parentheses(expr_in)
	#partial switch expr.kind {
	case .Prefix_Unary_Expression:
		d := expr.data.(ast.Single)
		result := evaluate(c, d.child, location)
		resolved_other_files = result.resolved_other_files
		has_external_references = result.has_external_references
		if v, ok := result.value.(f64); ok {
			#partial switch d.op {
			case .Plus_Token: return evaluator_result(v, is_syntactically_string, resolved_other_files, has_external_references)
			case .Minus_Token: return evaluator_result(-v, is_syntactically_string, resolved_other_files, has_external_references)
			case .Tilde_Token: return evaluator_result(f64(~to_int32(v)), is_syntactically_string, resolved_other_files, has_external_references)
			}
		}
	case .Binary_Expression:
		d := expr.data.(ast.Binary)
		left := evaluate(c, d.left, location)
		right := evaluate(c, d.right, location)
		op := d.operator_token.kind
		is_syntactically_string = (left.is_syntactically_string || right.is_syntactically_string) && op == .Plus_Token
		resolved_other_files = left.resolved_other_files || right.resolved_other_files
		has_external_references = left.has_external_references || right.has_external_references
		lv, lok := left.value.(f64)
		rv, rok := right.value.(f64)
		if lok && rok {
			r: f64
			ok := true
			#partial switch op {
			case .Bar_Token: r = f64(to_int32(lv) | to_int32(rv))
			case .Ampersand_Token: r = f64(to_int32(lv) & to_int32(rv))
			case .Greater_Than_Greater_Than_Token: r = f64(to_int32(lv) >> (to_uint32(rv) & 31))
			case .Greater_Than_Greater_Than_Greater_Than_Token: r = f64(to_uint32(lv) >> (to_uint32(rv) & 31))
			case .Less_Than_Less_Than_Token: r = f64(i32(u32(to_int32(lv)) << (to_uint32(rv) & 31)))
			case .Caret_Token: r = f64(to_int32(lv) ~ to_int32(rv))
			case .Asterisk_Token: r = lv * rv
			case .Slash_Token: r = lv / rv
			case .Plus_Token: r = lv + rv
			case .Minus_Token: r = lv - rv
			case .Percent_Token:
				if rv == 0 || math.is_inf(lv) || math.is_nan(lv) || math.is_nan(rv) {
					r = math.nan_f64()
				} else if math.is_inf(rv) {
					r = lv
				} else {
					r = math.mod(lv, rv)
				}
			case .Asterisk_Asterisk_Token: r = math.pow(lv, rv)
			case: ok = false
			}
			if ok { return evaluator_result(r, is_syntactically_string, resolved_other_files, has_external_references) }
		} else if left.value != nil && right.value != nil && op == .Plus_Token {
			s := strings.concatenate({evaluated_to_string(c, left.value), evaluated_to_string(c, right.value)}, c.allocator)
			return evaluator_result(s, is_syntactically_string, resolved_other_files, has_external_references)
		}
	case .String_Literal, .No_Substitution_Template_Literal:
		return evaluator_result(expr.data.(ast.Literal).text, true)
	case .Template_Expression:
		return evaluate_template_expression(c, expr, location)
	case .Numeric_Literal:
		return evaluator_result(string_to_number(expr.data.(ast.Literal).text))
	case .Identifier:
		return evaluate_entity_name_expression(c, expr, location)
	case .Property_Access_Expression:
		if ast.is_entity_name_expression(expr) { return evaluate_entity_name_expression(c, expr, location) }
	case .Element_Access_Expression:
		return evaluate_element_access_expression(c, expr, location)
	}
	return evaluator_result(nil, is_syntactically_string, resolved_other_files, has_external_references)
}

evaluate_template_expression :: proc(c: ^Checker, expr: ^Node, location: ^Node) -> Evaluator_Result {
	t := expr.data.(ast.Template)
	b := strings.builder_make(c.allocator)
	strings.write_string(&b, t.head.data.(ast.Literal).text)
	resolved_other_files := false
	has_external_references := false
	for span in ast.nodes(t.spans) {
		sd := span.data.(ast.Pair)
		span_result := evaluate(c, sd.first, location)
		if span_result.value == nil { return evaluator_result(nil, true) }
		strings.write_string(&b, evaluated_to_string(c, span_result.value))
		strings.write_string(&b, sd.second.data.(ast.Literal).text)
		resolved_other_files ||= span_result.resolved_other_files
		has_external_references ||= span_result.has_external_references
	}
	return evaluator_result(strings.to_string(b), true, resolved_other_files, has_external_references)
}

is_infinity_or_nan_string :: proc(s: string) -> bool {
	return s == "Infinity" || s == "-Infinity" || s == "NaN"
}

evaluate_entity_name_expression :: proc(c: ^Checker, expr: ^Node, location: ^Node) -> Evaluator_Result {
	symbol := resolve_entity_name(c, expr, ast.SYMBOL_VALUE, true)
	if symbol == nil { return evaluator_result(nil) }
	if expr.kind == .Identifier {
		text := ast.identifier_text(expr)
		if is_infinity_or_nan_string(text) && symbol == get_global_symbol(c, text, ast.SYMBOL_VALUE, nil) {
			return evaluator_result(string_to_number(text), false)
		}
	}
	if .Enum_Member in symbol.flags {
		return location != nil ? evaluate_enum_member(c, expr, symbol, location) : get_enum_member_value(c, symbol.value_declaration)
	}
	if is_constant_variable(c, symbol) {
		declaration := symbol.value_declaration
		if declaration != nil && declaration.kind == .Variable_Declaration {
			vd := declaration.data.(ast.Variable_Like)
			if vd.type == nil && vd.initializer != nil && (location == nil || declaration != location && is_block_scoped_name_declared_before_use(c, declaration, location)) {
				result := evaluate(c, vd.initializer, declaration)
				if location != nil && ast.get_source_file_of_node(location) != ast.get_source_file_of_node(declaration) {
					return evaluator_result(result.value, false, true, true)
				}
				return evaluator_result(result.value, result.is_syntactically_string, result.resolved_other_files, true)
			}
		}
	}
	return evaluator_result(nil)
}

evaluate_element_access_expression :: proc(c: ^Checker, expr: ^Node, location: ^Node) -> Evaluator_Result {
	d := expr.data.(ast.Access)
	root := d.expression
	arg := d.name
	if ast.is_entity_name_expression(root) && arg != nil && (arg.kind == .String_Literal || arg.kind == .No_Substitution_Template_Literal) {
		root_symbol := resolve_entity_name(c, root, ast.SYMBOL_VALUE, true)
		if root_symbol != nil && root_symbol.flags & ast.SYMBOL_ENUM != {} && root_symbol.exports != nil {
			member := ast.symbol_table_get(root_symbol.exports, ast.escape_leading_underscores(arg.data.(ast.Literal).text))
			if member != nil {
				return location != nil ? evaluate_enum_member(c, expr, member, location) : get_enum_member_value(c, member.value_declaration)
			}
		}
	}
	return evaluator_result(nil)
}

evaluate_enum_member :: proc(c: ^Checker, expr: ^Node, symbol: ^Symbol, location: ^Node) -> Evaluator_Result {
	declaration := symbol.value_declaration
	if declaration == nil || declaration == location {
		error(c, expr, diag.Property_0_is_used_before_being_assigned, symbol_to_string(c, symbol))
		return evaluator_result(nil)
	}
	if !is_block_scoped_name_declared_before_use(c, declaration, location) {
		error(c, expr, diag.A_member_initializer_in_a_enum_declaration_cannot_reference_members_declared_after_it_including_members_defined_in_other_enums)
		return evaluator_result(f64(0))
	}
	value := get_enum_member_value(c, declaration)
	if location.parent != declaration.parent {
		return evaluator_result(value.value, value.is_syntactically_string, value.resolved_other_files, true)
	}
	return value
}

compute_enum_member_values :: proc(c: ^Checker, node: ^Node) {
	node_links := get_node_links(c, node)
	if node_links.flags & NCF_Enum_Values_Computed == 0 {
		node_links.flags |= NCF_Enum_Values_Computed
		auto_value: Maybe(f64) = 0
		previous: ^Node
		for member in ast.nodes(node.data.(ast.Declaration).members) {
			result := compute_enum_member_value(c, member, auto_value, previous)
			get_node_links(c, member).enum_member_value = result
			if v, ok := result.value.(f64); ok { auto_value = v + 1 } else { auto_value = nil }
			previous = member
		}
	}
}

compute_enum_member_value :: proc(c: ^Checker, member: ^Node, auto_value: Maybe(f64), previous: ^Node) -> Evaluator_Result {
	md := member.data.(ast.Variable_Like)
	if is_computed_non_literal_name(md.name) {
		error(c, md.name, diag.Computed_property_names_are_not_allowed_in_enums)
	} else if md.name.kind == .Big_Int_Literal {
		error(c, md.name, diag.An_enum_member_cannot_have_a_numeric_name)
	} else {
		text, _ := get_text_of_property_name(md.name)
		if is_numeric_literal_name(text) && !is_infinity_or_nan_string(text) {
			error(c, md.name, diag.An_enum_member_cannot_have_a_numeric_name)
		}
	}
	if md.initializer != nil { return compute_constant_enum_member_value(c, member) }
	if .Ambient in member.parent.flags && !ast.is_enum_const(member.parent) { return evaluator_result(nil) }
	av, ok := auto_value.?
	if !ok {
		error(c, md.name, diag.Enum_member_must_have_initializer)
		return evaluator_result(nil)
	}
	if get_isolated_modules(c) && previous != nil && previous.data.(ast.Variable_Like).initializer != nil {
		prev_value := get_enum_member_value(c, previous)
		_, is_num := prev_value.value.(f64)
		if !(is_num && !prev_value.resolved_other_files) {
			error(c, md.name, diag.Enum_member_following_a_non_literal_numeric_member_must_have_an_initializer_when_isolatedModules_is_enabled)
		}
	}
	return evaluator_result(av)
}

compute_constant_enum_member_value :: proc(c: ^Checker, member: ^Node) -> Evaluator_Result {
	is_const_enum := ast.is_enum_const(member.parent)
	md := member.data.(ast.Variable_Like)
	initializer := md.initializer
	result := evaluate(c, initializer, member)
	if result.value != nil {
		v, is_num := result.value.(f64)
		_, is_str := result.value.(string)
		if is_const_enum && is_num && (math.is_nan(v) || math.is_inf(v)) {
			error(c, initializer, math.is_nan(v) ? diag.const_enum_member_initializer_was_evaluated_to_disallowed_value_NaN : diag.const_enum_member_initializer_was_evaluated_to_a_non_finite_value)
		} else if get_isolated_modules(c) && is_str && !result.is_syntactically_string {
			name_text, _ := get_text_of_property_name(md.name)
			error(c, initializer, diag._0_has_a_string_type_but_must_have_syntactically_recognizable_string_syntax_when_isolatedModules_is_enabled, strings.concatenate({ast.identifier_text(member.parent.data.(ast.Declaration).name), ".", name_text}, c.allocator))
		}
	} else if is_const_enum {
		error(c, initializer, diag.const_enum_member_initializers_must_be_constant_expressions)
	} else if .Ambient in member.parent.flags {
		error(c, initializer, diag.In_ambient_enum_declarations_member_initializer_must_be_constant_expression)
	} else {
		check_type_assignable_to(c, check_expression(c, initializer), c.number_type, initializer, diag.Type_0_is_not_assignable_to_type_1_as_required_for_computed_enum_member_values)
	}
	return result
}

get_enum_member_value :: proc(c: ^Checker, node: ^Node) -> Evaluator_Result {
	compute_enum_member_values(c, node.parent)
	if v, ok := get_node_links(c, node).enum_member_value.?; ok { return v }
	return evaluator_result(nil)
}
