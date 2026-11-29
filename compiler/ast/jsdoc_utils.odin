package ast

// JSDoc helpers: ports of getJSDocCommentsAndTags, getJSDocTags,
// getJSDocType, getJSDocReturnType, getJSDocHost and friends from
// utilities.ts / utilitiesPublic.ts.

// Tags found for a node (TS caches them on node.jsDoc.jsDocCache).
@(private = "file")
jsdoc_tags_cache: map[^Node][]^Node

jsdoc_clear_cache :: proc() {
	clear(&jsdoc_tags_cache)
}

is_jsdoc_tag_kind :: proc(k: Kind) -> bool {
	return k >= .JSDoc_Unknown_Tag && k <= .JSDoc_Import_Tag
}

is_jsdoc_kind :: proc(k: Kind) -> bool {
	return k >= .JSDoc_All_Type && k <= .JSDoc_Import_Tag
}

// is_jsdoc_type_alias: @typedef, @callback and @enum tags.
is_jsdoc_type_alias :: proc(n: ^Node) -> bool {
	return n != nil && (n.kind == .JSDoc_Typedef_Tag || n.kind == .JSDoc_Callback_Tag || n.kind == .JSDoc_Enum_Tag)
}

jsdoc_tag :: #force_inline proc(n: ^Node) -> ^JSDoc_Tag {
	return &n.data.(JSDoc_Tag)
}

jsdoc_tags_of :: proc(jsdoc: ^Node) -> []^Node {
	d := jsdoc.data.(JSDoc_Data)
	return d.tags != nil ? d.tags.nodes : nil
}

// type_of_type_expression: the type inside a JSDoc_Type_Expression.
type_of_type_expression :: proc(te: ^Node) -> ^Node {
	if te == nil { return nil }
	if te.kind == .JSDoc_Type_Expression { return te.data.(Single).child }
	return nil
}

// can_have_jsdoc: TS canHaveJSDoc (the HasJSDoc union).
can_have_jsdoc :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Arrow_Function, .Binary_Expression, .Block, .Break_Statement, .Call_Signature, .Case_Clause,
	     .Class_Declaration, .Class_Expression, .Class_Static_Block_Declaration, .Constructor,
	     .Constructor_Type, .Construct_Signature, .Continue_Statement, .Debugger_Statement, .Do_Statement,
	     .Element_Access_Expression, .Empty_Statement, .End_Of_File, .Enum_Declaration, .Enum_Member,
	     .Export_Assignment, .Export_Declaration, .Export_Specifier, .Expression_Statement,
	     .For_In_Statement, .For_Of_Statement, .For_Statement, .Function_Declaration,
	     .Function_Expression, .Function_Type, .Get_Accessor, .Identifier, .If_Statement,
	     .Import_Declaration, .Import_Equals_Declaration, .Index_Signature, .Interface_Declaration,
	     .JSDoc_Function_Type, .JSDoc_Signature, .Labeled_Statement, .Method_Declaration,
	     .Method_Signature, .Module_Declaration, .Named_Tuple_Member, .Namespace_Export_Declaration,
	     .Object_Literal_Expression, .Parameter, .Parenthesized_Expression, .Property_Access_Expression,
	     .Property_Assignment, .Property_Declaration, .Property_Signature, .Return_Statement,
	     .Semicolon_Class_Element, .Set_Accessor, .Shorthand_Property_Assignment, .Spread_Assignment,
	     .Switch_Statement, .Throw_Statement, .Try_Statement, .Type_Alias_Declaration, .Type_Parameter,
	     .Variable_Declaration, .Variable_Statement, .While_Statement, .With_Statement:
		return true
	}
	return false
}

@(private = "file")
is_variable_like_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Binding_Element, .Enum_Member, .Parameter, .Property_Assignment, .Property_Declaration,
	     .Property_Signature, .Shorthand_Property_Assignment, .Variable_Declaration:
		return true
	}
	return false
}

get_single_variable_of_variable_statement :: proc(n: ^Node) -> ^Node {
	if n == nil || n.kind != .Variable_Statement { return nil }
	list := n.data.(Statement_Like).child
	if list == nil { return nil }
	decls := list.data.(List_Node).list
	if decls == nil || len(decls.nodes) == 0 { return nil }
	return decls.nodes[0]
}

@(private = "file")
initializer_of :: proc(n: ^Node) -> ^Node {
	if d, ok := n.data.(Variable_Like); ok { return d.initializer }
	return nil
}

get_single_initializer_of_variable_statement_or_property_declaration :: proc(n: ^Node) -> ^Node {
	#partial switch n.kind {
	case .Variable_Statement:
		v := get_single_variable_of_variable_statement(n)
		return v != nil ? initializer_of(v) : nil
	case .Property_Declaration, .Property_Assignment:
		return initializer_of(n)
	}
	return nil
}

get_nested_module_declaration :: proc(n: ^Node) -> ^Node {
	if n.kind == .Module_Declaration {
		body := n.data.(Declaration).body
		if body != nil && body.kind == .Module_Declaration { return body }
	}
	return nil
}

@(private = "file")
expression_of_statement :: proc(n: ^Node) -> ^Node {
	if n.kind != .Expression_Statement { return nil }
	return n.data.(Single).child
}

get_source_of_assignment :: proc(n: ^Node) -> ^Node {
	e := expression_of_statement(n)
	if e != nil && e.kind == .Binary_Expression && e.data.(Binary).operator_token.kind == .Equals_Token {
		return get_right_most_assigned_expression(e)
	}
	return nil
}

get_source_of_defaulted_assignment :: proc(n: ^Node) -> ^Node {
	e := expression_of_statement(n)
	if e == nil || e.kind != .Binary_Expression { return nil }
	if get_assignment_declaration_kind(e) == .None { return nil }
	right := e.data.(Binary).right
	if right != nil && right.kind == .Binary_Expression {
		op := right.data.(Binary).operator_token.kind
		if op == .Bar_Bar_Token || op == .Question_Question_Token { return right.data.(Binary).right }
	}
	return nil
}

// get_next_jsdoc_comment_location: TS getNextJSDocCommentLocation.
get_next_jsdoc_comment_location :: proc(n: ^Node) -> ^Node {
	parent := n.parent
	if parent == nil { return nil }
	if parent.kind == .Property_Assignment || parent.kind == .Export_Assignment || parent.kind == .Property_Declaration ||
	   (parent.kind == .Expression_Statement && n.kind == .Property_Access_Expression) ||
	   parent.kind == .Return_Statement || get_nested_module_declaration(parent) != nil ||
	   is_assignment_expression(n) {
		return parent
	}
	if parent.parent != nil && (get_single_variable_of_variable_statement(parent.parent) == n || is_assignment_expression(parent)) {
		return parent.parent
	}
	if parent.parent != nil && parent.parent.parent != nil {
		ppp := parent.parent.parent
		if get_single_variable_of_variable_statement(ppp) != nil ||
		   get_single_initializer_of_variable_statement_or_property_declaration(ppp) == n ||
		   get_source_of_defaulted_assignment(ppp) != nil {
			return ppp
		}
	}
	return nil
}

// owns_jsdoc_tag: a @type/@satisfies tag on a parenthesized expression
// belongs only to it.
@(private = "file")
owns_jsdoc_tag :: proc(host: ^Node, tag: ^Node) -> bool {
	if tag.kind != .JSDoc_Type_Tag && tag.kind != .JSDoc_Satisfies_Tag { return true }
	if tag.parent == nil || tag.parent.kind != .JSDoc { return true }
	if tag.parent.parent == nil || tag.parent.parent.kind != .Parenthesized_Expression { return true }
	return tag.parent.parent == host
}

// filter_owned_jsdoc_tags appends the tags of `comments` owned by host
// (whole JSDoc nodes are flattened to their tags).
@(private = "file")
filter_owned_jsdoc_tags :: proc(out: ^[dynamic]^Node, host: ^Node, comments: []^Node) {
	for jsdoc, i in comments {
		tags := jsdoc_tags_of(jsdoc)
		if i == len(comments) - 1 {
			for t in tags {
				if owns_jsdoc_tag(host, t) { append(out, t) }
			}
		} else {
			for t in tags {
				if t.kind == .JSDoc_Overload_Tag { append(out, t) }
			}
		}
	}
}

// get_jsdoc_tags: TS getJSDocTags (getJSDocCommentsAndTags flattened).
get_jsdoc_tags :: proc(host: ^Node) -> []^Node {
	if host == nil || !can_have_jsdoc(host) { return nil }
	if cached, ok := jsdoc_tags_cache[host]; ok { return cached }
	result := make([dynamic]^Node)
	if is_variable_like_kind(host.kind) {
		init := initializer_of(host)
		if init != nil && len(init.jsdoc) > 0 {
			filter_owned_jsdoc_tags(&result, host, init.jsdoc)
		}
	}
	node := host
	for node != nil && node.parent != nil {
		if len(node.jsdoc) > 0 {
			filter_owned_jsdoc_tags(&result, host, node.jsdoc)
		}
		if node.kind == .Parameter {
			append(&result, ..get_jsdoc_parameter_tags(node))
			break
		}
		if node.kind == .Type_Parameter {
			append(&result, ..get_jsdoc_type_parameter_tags(node))
			break
		}
		node = get_next_jsdoc_comment_location(node)
	}
	tags := result[:]
	jsdoc_tags_cache[host] = tags
	return tags
}

get_first_jsdoc_tag :: proc(n: ^Node, kind: Kind) -> ^Node {
	for t in get_jsdoc_tags(n) {
		if t.kind == kind { return t }
	}
	return nil
}

get_all_jsdoc_tags_of_kind :: proc(n: ^Node, kind: Kind, allocator := context.temp_allocator) -> []^Node {
	out := make([dynamic]^Node, allocator)
	for t in get_jsdoc_tags(n) {
		if t.kind == kind { append(&out, t) }
	}
	return out[:]
}

get_jsdoc_parameter_tags :: proc(param: ^Node) -> []^Node {
	d := param.data.(Variable_Like)
	if d.name == nil || param.parent == nil { return nil }
	parent_tags := get_jsdoc_tags(param.parent)
	out := make([dynamic]^Node)
	if d.name.kind == .Identifier {
		name := identifier_text(d.name)
		for t in parent_tags {
			if t.kind == .JSDoc_Parameter_Tag {
				tn := jsdoc_tag(t).name
				if tn != nil && tn.kind == .Identifier && identifier_text(tn) == name { append(&out, t) }
			}
		}
	} else {
		params := function_parameters(param.parent)
		index := -1
		for p, i in params {
			if p == param { index = i }
		}
		if index < 0 { return nil }
		j := 0
		for t in parent_tags {
			if t.kind != .JSDoc_Parameter_Tag { continue }
			if j == index {
				append(&out, t)
				break
			}
			j += 1
		}
	}
	return out[:]
}

@(private = "file")
function_parameters :: proc(n: ^Node) -> []^Node {
	if d, ok := n.data.(Function_Like); ok && d.parameters != nil { return d.parameters.nodes }
	return nil
}

get_jsdoc_type_parameter_tags :: proc(param: ^Node) -> []^Node {
	name := identifier_text(param.data.(Type_Parameter).name)
	out := make([dynamic]^Node)
	if param.parent == nil { return nil }
	for t in get_jsdoc_tags(param.parent) {
		if t.kind != .JSDoc_Template_Tag { continue }
		tps := jsdoc_tag(t).type_parameters
		if tps == nil { continue }
		for tp in tps.nodes {
			if identifier_text(tp.data.(Type_Parameter).name) == name {
				append(&out, t)
				break
			}
		}
	}
	return out[:]
}

// get_jsdoc_type_tag: the first @type tag with a type.
get_jsdoc_type_tag :: proc(n: ^Node) -> ^Node {
	tag := get_first_jsdoc_tag(n, .JSDoc_Type_Tag)
	if tag != nil && type_of_type_expression(jsdoc_tag(tag).type_expression) != nil { return tag }
	return nil
}

// get_jsdoc_type: TS getJSDocType.
get_jsdoc_type :: proc(n: ^Node) -> ^Node {
	tag := get_first_jsdoc_tag(n, .JSDoc_Type_Tag)
	if tag == nil && n.kind == .Parameter {
		for t in get_jsdoc_parameter_tags(n) {
			if jsdoc_tag(t).type_expression != nil {
				tag = t
				break
			}
		}
	}
	if tag == nil { return nil }
	return type_of_type_expression(jsdoc_tag(tag).type_expression)
}

// get_jsdoc_return_type: TS getJSDocReturnType.
get_jsdoc_return_type :: proc(n: ^Node) -> ^Node {
	if rt := get_first_jsdoc_tag(n, .JSDoc_Return_Tag); rt != nil && jsdoc_tag(rt).type_expression != nil {
		return type_of_type_expression(jsdoc_tag(rt).type_expression)
	}
	if tt := get_jsdoc_type_tag(n); tt != nil {
		type := type_of_type_expression(jsdoc_tag(tt).type_expression)
		#partial switch type.kind {
		case .Type_Literal:
			members := type.data.(List_Node).list
			if members != nil {
				for m in members.nodes {
					if m.kind == .Call_Signature { return m.data.(Function_Like).type }
				}
			}
			return nil
		case .Function_Type, .JSDoc_Function_Type:
			return type.data.(Function_Like).type
		}
	}
	return nil
}

get_jsdoc_root :: proc(n: ^Node) -> ^Node {
	for p := n.parent; p != nil; p = p.parent {
		if p.kind == .JSDoc { return p }
	}
	return nil
}

// get_jsdoc_host: TS getJSDocHost.
get_jsdoc_host :: proc(n: ^Node) -> ^Node {
	jsdoc := get_jsdoc_root(n)
	if jsdoc == nil { return nil }
	host := jsdoc.parent
	if host != nil && len(host.jsdoc) > 0 && host.jsdoc[len(host.jsdoc) - 1] == jsdoc { return host }
	return nil
}

get_effective_jsdoc_host :: proc(n: ^Node) -> ^Node {
	host := get_jsdoc_host(n)
	if host == nil { return nil }
	if r := get_source_of_defaulted_assignment(host); r != nil { return r }
	if r := get_source_of_assignment(host); r != nil { return r }
	if r := get_single_initializer_of_variable_statement_or_property_declaration(host); r != nil { return r }
	if r := get_single_variable_of_variable_statement(host); r != nil { return r }
	if r := get_nested_module_declaration(host); r != nil { return r }
	return host
}

get_host_signature_from_jsdoc :: proc(n: ^Node) -> ^Node {
	host := get_effective_jsdoc_host(n)
	if host == nil { return nil }
	if host.kind == .Property_Signature {
		t := host.data.(Variable_Like).type
		return t != nil && is_function_like(t) ? t : nil
	}
	return is_function_like(host) ? host : nil
}

// get_effective_container_for_jsdoc_template_tag: TS
// getEffectiveContainerForJSDocTemplateTag.
get_effective_container_for_jsdoc_template_tag :: proc(n: ^Node) -> ^Node {
	if n.parent != nil && n.parent.kind == .JSDoc {
		for t in jsdoc_tags_of(n.parent) {
			if is_jsdoc_type_alias(t) { return t }
		}
	}
	return get_host_signature_from_jsdoc(n)
}

@(private = "file")
is_non_type_alias_template :: proc(tag: ^Node) -> bool {
	if tag.kind != .JSDoc_Template_Tag { return false }
	if tag.parent != nil && tag.parent.kind == .JSDoc {
		for t in jsdoc_tags_of(tag.parent) {
			if is_jsdoc_type_alias(t) || t.kind == .JSDoc_Overload_Tag { return false }
		}
	}
	return true
}

get_jsdoc_type_parameter_declarations :: proc(n: ^Node, allocator := context.allocator) -> []^Node {
	out := make([dynamic]^Node, allocator)
	for t in get_jsdoc_tags(n) {
		if is_non_type_alias_template(t) {
			if tps := jsdoc_tag(t).type_parameters; tps != nil { append(&out, ..tps.nodes) }
		}
	}
	return out[:]
}

// template type parameters of the comment holding `tag`.
jsdoc_template_type_parameters_of_comment :: proc(jsdoc: ^Node, allocator := context.allocator) -> []^Node {
	out := make([dynamic]^Node, allocator)
	for t in jsdoc_tags_of(jsdoc) {
		if t.kind == .JSDoc_Template_Tag {
			if tps := jsdoc_tag(t).type_parameters; tps != nil { append(&out, ..tps.nodes) }
		}
	}
	return out[:]
}

is_jsdoc_type_assertion :: proc(n: ^Node) -> bool {
	return n != nil && n.kind == .Parenthesized_Expression && is_in_js_file(n) && get_jsdoc_type_tag(n) != nil
}

get_jsdoc_type_assertion_type :: proc(n: ^Node) -> ^Node {
	return get_jsdoc_type(n)
}

// get_parameter_symbol_from_jsdoc-like lookup of the parameter a
// @param tag names.
get_parameter_from_jsdoc :: proc(tag: ^Node) -> ^Node {
	name := jsdoc_tag(tag).name
	if name == nil || name.kind != .Identifier { return nil }
	decl := get_host_signature_from_jsdoc(tag)
	if decl == nil { return nil }
	text := identifier_text(name)
	for p in function_parameters(decl) {
		pn := p.data.(Variable_Like).name
		if pn != nil && pn.kind == .Identifier && identifier_text(pn) == text { return p }
	}
	return nil
}

is_jsdoc_construct_signature :: proc(n: ^Node) -> bool {
	if n.kind != .JSDoc_Function_Type { return false }
	params := function_parameters(n)
	if len(params) == 0 { return false }
	name := params[0].data.(Variable_Like).name
	return name != nil && name.kind == .Identifier && identifier_text(name) == "new"
}

// get_effective_jsdoc_type_annotation: the JSDoc part of
// getEffectiveTypeAnnotationNode (JS files, no syntactic type).
get_jsdoc_type_annotation :: proc(n: ^Node) -> ^Node {
	if n.kind == .JSDoc_Parameter_Tag || n.kind == .JSDoc_Property_Tag {
		return type_of_type_expression(jsdoc_tag(n).type_expression)
	}
	return get_jsdoc_type(n)
}
