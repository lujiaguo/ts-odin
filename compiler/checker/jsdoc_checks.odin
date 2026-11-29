package checker

// JSDoc tag checks (checker.ts checkJSDoc*): run from check_source_element
// for the tags of every node in a JS file.

import "../ast"
import diag "../diagnostics"

// check_jsdoc_tags_of_node: the JSDoc prologue of TS checkSourceElementWorker.
check_jsdoc_tags_of_node :: proc(c: ^Checker, node: ^Node) {
	if len(node.jsdoc) == 0 || !ast.can_have_jsdoc(node) { return }
	is_js := ast.is_in_js_file(node)
	for j in node.jsdoc {
		// checkJSDocCommentWorker / checkJSDocLinkLikeTag
		for name in j.data.(ast.JSDoc_Data).links { resolve_jsdoc_member_name(c, name, true) }
		if is_js {
			for tag in ast.jsdoc_tags_of(j) { check_source_element(c, tag) }
		}
	}
}

// resolve_jsdoc_member_name: TS resolveJSDocMemberName.
resolve_jsdoc_member_name :: proc(c: ^Checker, name: ^Node, ignore_errors: bool, container: ^Symbol = nil) -> ^Symbol {
	if name.kind == .Identifier || name.kind == .Qualified_Name {
		// resolve static values first
		meaning := ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE + ast.SYMBOL_VALUE
		symbol := resolve_entity_name(c, name, meaning, ignore_errors, true, ast.get_host_signature_from_jsdoc(name))
		if symbol == nil && name.kind == .Identifier && container != nil {
			symbol = get_merged_symbol(c, get_symbol(c, get_exports_of_symbol(c, container), ast.identifier_text(name), meaning))
		}
		if symbol != nil { return symbol }
	}
	left: ^Symbol
	right: string
	if name.kind == .Identifier {
		left = container
		right = ast.identifier_text(name)
	} else {
		pr := name.data.(ast.Pair)
		left = resolve_jsdoc_member_name(c, pr.first, ignore_errors, container)
		right = ast.identifier_text(pr.second)
	}
	if left != nil {
		proto: ^Symbol
		if left.flags & ast.SYMBOL_VALUE != {} { proto = get_property_of_type(c, get_type_of_symbol(c, left), "prototype") }
		t := proto != nil ? get_type_of_symbol(c, proto) : get_declared_type_of_symbol(c, left)
		return get_property_of_type(c, t, right)
	}
	return nil
}

// check_jsdoc_node: the JSDoc cases of TS checkSourceElementWorker.
// Returns true when the node kind was handled.
check_jsdoc_node :: proc(c: ^Checker, node: ^Node) -> bool {
	#partial switch node.kind {
	case .JSDoc_Augments_Tag: check_jsdoc_augments_tag(c, node)
	case .JSDoc_Implements_Tag: check_jsdoc_implements_tag(c, node)
	case .JSDoc_Typedef_Tag, .JSDoc_Callback_Tag, .JSDoc_Enum_Tag: check_jsdoc_type_alias_tag(c, node)
	case .JSDoc_Template_Tag:
		d := ast.jsdoc_tag(node)
		check_source_element(c, d.constraint)
		for tp in ast.nodes(d.type_parameters) { check_source_element(c, tp) }
	case .JSDoc_Type_Tag, .JSDoc_Parameter_Tag, .JSDoc_Property_Tag:
		check_source_element(c, ast.jsdoc_tag(node).type_expression)
	case .JSDoc_Type_Literal:
		check_jsdoc_type_is_in_js_file(c, node)
		ast.for_each_child(node, proc(n: ^Node, user: rawptr) -> bool {
			check_source_element(cast(^Checker)user, n)
			return false
		}, c)
	case .JSDoc_Type_Expression:
		check_source_element(c, node.data.(ast.Single).child)
	case .JSDoc_Public_Tag, .JSDoc_Protected_Tag, .JSDoc_Private_Tag:
		host := ast.get_jsdoc_host(node)
		if host != nil && ast.is_private_identifier_class_element_declaration(host) {
			error(c, node, diag.An_accessibility_modifier_cannot_be_used_with_a_private_identifier)
		}
	case .JSDoc_Satisfies_Tag: check_jsdoc_satisfies_tag(c, node)
	case .JSDoc_This_Tag:
		host := ast.get_effective_jsdoc_host(node)
		if host != nil && host.kind == .Arrow_Function {
			error(c, ast.jsdoc_tag(node).tag_name, diag.An_arrow_function_cannot_have_a_this_parameter)
		}
	case .JSDoc_Import_Tag: check_import_attributes(c, node)
	case:
		return false
	}
	return true
}

check_jsdoc_type_alias_tag :: proc(c: ^Checker, node: ^Node) {
	d := ast.jsdoc_tag(node)
	if d.type_expression == nil {
		// If the node had `@property` tags, `typeExpression` would have been set to the first property tag.
		error(c, d.name, diag.JSDoc_typedef_tag_should_either_have_a_type_annotation_or_be_followed_by_property_or_member_tags)
	}
	if d.name != nil {
		check_type_name_is_reserved(c, d.name, diag.Type_alias_name_cannot_be_0)
	}
	check_source_element(c, d.type_expression)
	check_type_parameters(c, get_effective_type_parameter_declarations(node))
}

check_jsdoc_satisfies_tag :: proc(c: ^Checker, node: ^Node) {
	check_source_element(c, ast.jsdoc_tag(node).type_expression)
	host := ast.get_effective_jsdoc_host(node)
	if host == nil { return }
	tags := ast.get_all_jsdoc_tags_of_kind(host, .JSDoc_Satisfies_Tag)
	for i in 1 ..< len(tags) {
		tag_name := ast.jsdoc_tag(tags[i]).tag_name
		error(c, tag_name, diag._0_tag_already_specified, ast.identifier_text(tag_name))
	}
}

check_jsdoc_implements_tag :: proc(c: ^Checker, node: ^Node) {
	class_like := ast.get_effective_jsdoc_host(node)
	if class_like == nil || !ast.is_class_like(class_like) {
		error(c, class_like, diag.JSDoc_0_is_not_attached_to_a_class, ast.identifier_text(ast.jsdoc_tag(node).tag_name))
	}
}

check_jsdoc_augments_tag :: proc(c: ^Checker, node: ^Node) {
	d := ast.jsdoc_tag(node)
	class_like := ast.get_effective_jsdoc_host(node)
	if class_like == nil || !ast.is_class_like(class_like) {
		error(c, class_like, diag.JSDoc_0_is_not_attached_to_a_class, ast.identifier_text(d.tag_name))
		return
	}
	augments_tags := ast.get_all_jsdoc_tags_of_kind(class_like, .JSDoc_Augments_Tag)
	if len(augments_tags) > 1 {
		error(c, augments_tags[1], diag.Class_declarations_cannot_have_more_than_one_augments_or_extends_tag)
	}
	if d.class_ == nil { return }
	name := get_identifier_from_entity_name_expression(ast.expression_of(d.class_))
	extend := get_class_extends_heritage_element(class_like)
	if extend != nil && name != nil {
		class_name := get_identifier_from_entity_name_expression(ast.expression_of(extend))
		if class_name != nil && ast.identifier_text(name) != ast.identifier_text(class_name) {
			error(c, name, diag.JSDoc_0_1_does_not_match_the_extends_2_clause, ast.identifier_text(d.tag_name), ast.identifier_text(name), ast.identifier_text(class_name))
		}
	}
}

get_identifier_from_entity_name_expression :: proc(node: ^Node) -> ^Node {
	if node == nil { return nil }
	#partial switch node.kind {
	case .Identifier: return node
	case .Property_Access_Expression: return node.data.(ast.Access).name
	}
	return nil
}

check_jsdoc_function_type :: proc(c: ^Checker, node: ^Node) {
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		node := cast(^Node)data
		if node.data.(ast.Function_Like).type == nil && !ast.is_jsdoc_construct_signature(node) {
			report_implicit_any(c, node, c.any_type)
		}
	}, node)
	check_signature_declaration(c, node)
}

// check_jsdoc_variadic_type: TS checkJSDocVariadicType.
check_jsdoc_variadic_type :: proc(c: ^Checker, node: ^Node) {
	check_jsdoc_type_is_in_js_file(c, node)
	check_source_element(c, node.data.(ast.Single).child)
	parent := node.parent
	if parent.kind == .Parameter && parent.parent != nil && parent.parent.kind == .JSDoc_Function_Type {
		params := ast.nodes(ast.parameters_of(parent.parent))
		if len(params) == 0 || params[len(params) - 1] != parent {
			error(c, node, diag.A_rest_parameter_must_be_last_in_a_parameter_list)
		}
		return
	}
	if parent.kind != .JSDoc_Type_Expression {
		error(c, node, diag.JSDoc_may_only_appear_in_the_last_parameter_of_a_signature)
	}
	param_tag := parent.parent
	if param_tag == nil || param_tag.kind != .JSDoc_Parameter_Tag {
		error(c, node, diag.JSDoc_may_only_appear_in_the_last_parameter_of_a_signature)
		return
	}
	param := get_parameter_symbol_from_jsdoc(c, param_tag)
	if param == nil { return }
	host := ast.get_host_signature_from_jsdoc(param_tag)
	params := host != nil ? ast.nodes(ast.parameters_of(host)) : nil
	if len(params) == 0 || params[len(params) - 1].symbol != param {
		error(c, node, diag.A_rest_parameter_must_be_last_in_a_parameter_list)
	}
}

get_parameter_symbol_from_jsdoc :: proc(c: ^Checker, tag: ^Node) -> ^Symbol {
	if tag.symbol != nil { return tag.symbol }
	p := ast.get_parameter_from_jsdoc(tag)
	return p != nil ? p.symbol : nil
}

// check_unmatched_jsdoc_parameters: TS checkUnmatchedJSDocParameters.
check_unmatched_jsdoc_parameters :: proc(c: ^Checker, node: ^Node) {
	jsdoc_parameters := ast.get_all_jsdoc_tags_of_kind(node, .JSDoc_Parameter_Tag)
	if len(jsdoc_parameters) == 0 { return }
	is_js := ast.is_in_js_file(node)
	parameters := make(map[string]struct{}, context.temp_allocator)
	excluded := make(map[int]struct{}, context.temp_allocator)
	for p, index in ast.nodes(ast.parameters_of(node)) {
		name := p.data.(ast.Variable_Like).name
		if name == nil { continue }
		if name.kind == .Identifier { parameters[ast.identifier_text(name)] = {} }
		if name.kind == .Object_Binding_Pattern || name.kind == .Array_Binding_Pattern { excluded[index] = {} }
	}
	if contains_arguments_reference(c, node) {
		last_index := len(jsdoc_parameters) - 1
		last := jsdoc_parameters[last_index]
		d := ast.jsdoc_tag(last)
		if is_js && d.name != nil && d.name.kind == .Identifier && d.type_expression != nil {
			te := ast.type_of_type_expression(d.type_expression)
			if te != nil && ast.identifier_text(d.name) not_in parameters && last_index not_in excluded &&
			   !is_array_type(c, get_type_from_type_node(c, te)) {
				error(c, d.name, diag.JSDoc_param_tag_has_name_0_but_there_is_no_parameter_with_that_name_It_would_match_arguments_if_it_had_an_array_type, ast.identifier_text(d.name))
			}
		}
		return
	}
	for tag, index in jsdoc_parameters {
		d := ast.jsdoc_tag(tag)
		name := d.name
		if name == nil { continue }
		if index in excluded || name.kind == .Identifier && ast.identifier_text(name) in parameters { continue }
		if name.kind == .Qualified_Name {
			if is_js {
				error(c, name, diag.Qualified_name_0_is_not_allowed_without_a_leading_param_object_1, entity_name_to_string(name), entity_name_to_string(name.data.(ast.Pair).first))
			}
		} else if !d.is_name_first {
			error_or_suggestion(c, is_js, name, diag.JSDoc_param_tag_has_name_0_but_there_is_no_parameter_with_that_name, ast.identifier_text(name))
		}
	}
}
