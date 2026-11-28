package transformers

// Runtime type serialization for emitDecoratorMetadata (TS
// transformers/typeSerializer.ts createRuntimeTypeSerializer).

import "../ast"
import "../checker"
import "../core"
import ef "../emitter"

Type_Serializer :: struct {
	ctx:                   ^Context,
	resolver:              ^checker.Checker,
	language_version:      core.Script_Target,
	strict_null_checks:    bool,
	current_lexical_scope: ^Node,
	current_name_scope:    ^Node,
}

@(private = "file")
TSer :: Type_Serializer

type_serializer_create :: proc(ctx: ^Context) -> ^Type_Serializer {
	s := new(Type_Serializer)
	s.ctx = ctx
	s.resolver = ctx.resolver
	s.language_version = ctx.target
	s.strict_null_checks = core.get_strict_option_value(ctx.options, ctx.options.strict_null_checks)
	return s
}

serialize_type_of_node_ctx :: proc(s: ^TSer, lexical_scope, name_scope: ^Node, node, container: ^Node) -> ^Node {
	sl, sn := s.current_lexical_scope, s.current_name_scope
	s.current_lexical_scope, s.current_name_scope = lexical_scope, name_scope
	r := serialize_type_of_node(s, node, container)
	s.current_lexical_scope, s.current_name_scope = sl, sn
	return r
}

serialize_parameter_types_of_node_ctx :: proc(s: ^TSer, lexical_scope, name_scope: ^Node, node, container: ^Node) -> ^Node {
	sl, sn := s.current_lexical_scope, s.current_name_scope
	s.current_lexical_scope, s.current_name_scope = lexical_scope, name_scope
	r := serialize_parameter_types_of_node(s, node, container)
	s.current_lexical_scope, s.current_name_scope = sl, sn
	return r
}

serialize_return_type_of_node_ctx :: proc(s: ^TSer, lexical_scope, name_scope: ^Node, node: ^Node) -> ^Node {
	sl, sn := s.current_lexical_scope, s.current_name_scope
	s.current_lexical_scope, s.current_name_scope = lexical_scope, name_scope
	r := serialize_return_type_of_node(s, node)
	s.current_lexical_scope, s.current_name_scope = sl, sn
	return r
}

@(private = "file")
get_set_accessor_type_annotation_node :: proc(accessor: ^Node) -> ^Node {
	params := list_nodes(accessor.data.(ast.Function_Like).parameters)
	if len(params) > 0 {
		has_this := len(params) == 2 && ast.parameter_is_this_keyword(params[0])
		p := params[has_this ? 1 : 0]
		return p.data.(ast.Variable_Like).type
	}
	return nil
}

@(private = "file")
get_accessor_type_node :: proc(node, container: ^Node) -> ^Node {
	a := get_all_accessor_declarations_t(list_nodes(container.data.(ast.Class_Like).members), node)
	if a.set != nil {
		if tn := get_set_accessor_type_annotation_node(a.set); tn != nil { return tn }
	}
	if a.get != nil { return a.get.data.(ast.Function_Like).type }
	return nil
}

@(private = "file")
serialize_type_of_node :: proc(s: ^TSer, node, container: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Property_Declaration, .Parameter:
		return serialize_type_node(s, node.data.(ast.Variable_Like).type)
	case .Set_Accessor, .Get_Accessor:
		return serialize_type_node(s, get_accessor_type_node(node, container))
	case .Class_Declaration, .Class_Expression, .Method_Declaration:
		return ef.create_identifier("Function")
	}
	return ef.create_void_zero()
}

@(private = "file")
get_rest_parameter_element_type :: proc(node: ^Node) -> ^Node {
	if node == nil { return nil }
	if node.kind == .Array_Type { return node.data.(ast.Single).child }
	if node.kind == .Type_Reference {
		d := node.data.(ast.Type_Reference)
		args := list_nodes(d.type_arguments)
		if d.name.kind == .Identifier && len(args) == 1 {
			n := ast.identifier_text(d.name)
			if n == "Array" || n == "ReadonlyArray" { return args[0] }
		}
	}
	return nil
}

@(private = "file")
serialize_parameter_types_of_node :: proc(s: ^TSer, node, container: ^Node) -> ^Node {
	value_declaration: ^Node
	if ast.is_class_like(node) {
		value_declaration = checker.get_first_constructor_with_body(node)
	} else if ast.is_function_like(node) && !ast.node_is_missing(node.data.(ast.Function_Like).body) {
		value_declaration = node
	}
	expressions := make([dynamic]^Node)
	if value_declaration != nil {
		parameters := list_nodes(value_declaration.data.(ast.Function_Like).parameters)
		if container != nil && value_declaration.kind == .Get_Accessor {
			a := get_all_accessor_declarations_t(list_nodes(container.data.(ast.Class_Like).members), value_declaration)
			if a.set != nil { parameters = list_nodes(a.set.data.(ast.Function_Like).parameters) }
		}
		for parameter, i in parameters {
			pd := parameter.data.(ast.Variable_Like)
			if i == 0 && pd.name.kind == .Identifier && ast.identifier_text(pd.name) == "this" { continue }
			if pd.dot_dot_dot_token != nil {
				append(&expressions, serialize_type_node(s, get_rest_parameter_element_type(pd.type)))
			} else {
				append(&expressions, serialize_type_of_node(s, parameter, container))
			}
		}
	}
	return ef.create_array_literal(ef.list_of(expressions))
}

@(private = "file")
serialize_return_type_of_node :: proc(s: ^TSer, node: ^Node) -> ^Node {
	if ast.is_function_like(node) && node.data.(ast.Function_Like).type != nil {
		return serialize_type_node(s, node.data.(ast.Function_Like).type)
	} else if ast.is_async_function(node) {
		return ef.create_identifier("Promise")
	}
	return ef.create_void_zero()
}

@(private = "file")
serialize_type_node :: proc(s: ^TSer, node_in: ^Node) -> ^Node {
	if node_in == nil { return ef.create_identifier("Object") }
	node := checker.skip_type_parentheses(node_in)
	#partial switch node.kind {
	case .Void_Keyword, .Undefined_Keyword, .Never_Keyword:
		return ef.create_void_zero()
	case .Function_Type, .Constructor_Type:
		return ef.create_identifier("Function")
	case .Array_Type, .Tuple_Type:
		return ef.create_identifier("Array")
	case .Type_Predicate:
		return node.data.(ast.Triple).first != nil ? ef.create_void_zero() : ef.create_identifier("Boolean")
	case .Boolean_Keyword:
		return ef.create_identifier("Boolean")
	case .Template_Literal_Type, .String_Keyword:
		return ef.create_identifier("String")
	case .Object_Keyword:
		return ef.create_identifier("Object")
	case .Literal_Type:
		return serialize_literal_of_literal_type_node(s, node.data.(ast.Single).child)
	case .Number_Keyword:
		return ef.create_identifier("Number")
	case .Big_Int_Keyword:
		return get_global_constructor(s, "BigInt", .ES2020)
	case .Symbol_Keyword:
		return get_global_constructor(s, "Symbol", .ES2015)
	case .Type_Reference:
		return serialize_type_reference_node(s, node)
	case .Intersection_Type:
		return serialize_union_or_intersection_constituents(s, list_nodes(node.data.(ast.List_Node).list), true)
	case .Union_Type:
		return serialize_union_or_intersection_constituents(s, list_nodes(node.data.(ast.List_Node).list), false)
	case .Conditional_Type:
		d := node.data.(ast.Conditional_Type)
		types := []^Node{d.true_type, d.false_type}
		return serialize_union_or_intersection_constituents(s, types, false)
	case .Type_Operator:
		d := node.data.(ast.Single)
		if d.op == .Readonly_Keyword { return serialize_type_node(s, d.child) }
	case .JSDoc_Nullable_Type, .JSDoc_Non_Nullable_Type, .JSDoc_Optional_Type:
		return serialize_type_node(s, node.data.(ast.Single).child)
	}
	return ef.create_identifier("Object")
}

@(private = "file")
serialize_literal_of_literal_type_node :: proc(s: ^TSer, node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .String_Literal, .No_Substitution_Template_Literal:
		return ef.create_identifier("String")
	case .Prefix_Unary_Expression:
		return serialize_literal_of_literal_type_node(s, node.data.(ast.Single).child)
	case .Numeric_Literal:
		return ef.create_identifier("Number")
	case .Big_Int_Literal:
		return get_global_constructor(s, "BigInt", .ES2020)
	case .True_Keyword, .False_Keyword:
		return ef.create_identifier("Boolean")
	case .Null_Keyword:
		return ef.create_void_zero()
	}
	return ef.create_identifier("Object")
}

@(private = "file")
is_identifier_named :: proc(n: ^Node, name: string) -> bool {
	return n.kind == .Identifier && ast.identifier_text(n) == name
}

@(private = "file")
serialize_union_or_intersection_constituents :: proc(s: ^TSer, types: []^Node, is_intersection: bool) -> ^Node {
	serialized_type: ^Node
	for type_node_in in types {
		type_node := checker.skip_type_parentheses(type_node_in)
		if type_node.kind == .Never_Keyword {
			if is_intersection { return ef.create_void_zero() }
			continue
		}
		if type_node.kind == .Unknown_Keyword {
			if !is_intersection { return ef.create_identifier("Object") }
			continue
		}
		if type_node.kind == .Any_Keyword { return ef.create_identifier("Object") }
		if !s.strict_null_checks && ((type_node.kind == .Literal_Type && type_node.data.(ast.Single).child.kind == .Null_Keyword) || type_node.kind == .Undefined_Keyword) {
			continue
		}
		serialized_constituent := serialize_type_node(s, type_node)
		if is_identifier_named(serialized_constituent, "Object") { return serialized_constituent }
		if serialized_type != nil {
			if !equate_serialized_type_nodes(serialized_type, serialized_constituent) { return ef.create_identifier("Object") }
		} else {
			serialized_type = serialized_constituent
		}
	}
	return serialized_type != nil ? serialized_type : ef.create_void_zero()
}

@(private = "file")
equate_serialized_type_nodes :: proc(left, right: ^Node) -> bool {
	if ast.is_generated_identifier(left) { return ast.is_generated_identifier(right) }
	#partial switch left.kind {
	case .Identifier:
		return right.kind == .Identifier && ast.identifier_text(left) == ast.identifier_text(right)
	case .Property_Access_Expression:
		if right.kind != .Property_Access_Expression { return false }
		l, r := left.data.(ast.Access), right.data.(ast.Access)
		return equate_serialized_type_nodes(l.expression, r.expression) && equate_serialized_type_nodes(l.name, r.name)
	case .Void_Expression:
		if right.kind != .Void_Expression { return false }
		l, r := left.data.(ast.Single).child, right.data.(ast.Single).child
		return l.kind == .Numeric_Literal && l.data.(ast.Literal).text == "0" && r.kind == .Numeric_Literal && r.data.(ast.Literal).text == "0"
	case .String_Literal:
		return right.kind == .String_Literal && left.data.(ast.Literal).text == right.data.(ast.Literal).text
	case .Type_Of_Expression, .Parenthesized_Expression:
		return right.kind == left.kind && equate_serialized_type_nodes(left.data.(ast.Single).child, right.data.(ast.Single).child)
	case .Conditional_Expression:
		if right.kind != .Conditional_Expression { return false }
		l, r := left.data.(ast.Conditional_Expression), right.data.(ast.Conditional_Expression)
		return equate_serialized_type_nodes(l.condition, r.condition) && equate_serialized_type_nodes(l.when_true, r.when_true) && equate_serialized_type_nodes(l.when_false, r.when_false)
	case .Binary_Expression:
		if right.kind != .Binary_Expression { return false }
		l, r := left.data.(ast.Binary), right.data.(ast.Binary)
		return l.operator_token.kind == r.operator_token.kind && equate_serialized_type_nodes(l.left, r.left) && equate_serialized_type_nodes(l.right, r.right)
	}
	return false
}

@(private = "file")
serialize_type_reference_node :: proc(s: ^TSer, node: ^Node) -> ^Node {
	type_name := node.data.(ast.Type_Reference).name
	kind := checker.resolver_get_type_reference_serialization_kind(s.resolver, type_name, s.current_name_scope != nil ? s.current_name_scope : s.current_lexical_scope)
	switch kind {
	case .Unknown:
		for n := node; n != nil; n = n.parent {
			if n.parent != nil && n.parent.kind == .Conditional_Type {
				d := n.parent.data.(ast.Conditional_Type)
				if d.true_type == n || d.false_type == n { return ef.create_identifier("Object") }
			}
		}
		serialized := serialize_entity_name_as_expression_fallback(s, type_name)
		temp := create_temp_variable(s.ctx)
		return ef.create_conditional(ef.create_type_check(ef.create_assignment(temp, serialized), "function"), temp, ef.create_identifier("Object"))
	case .Type_With_Construct_Signature_And_Value:
		return serialize_entity_name_as_expression(s, type_name)
	case .Void_Nullable_Or_Never_Type:
		return ef.create_void_zero()
	case .Big_Int_Like_Type:
		return get_global_constructor(s, "BigInt", .ES2020)
	case .Boolean_Type:
		return ef.create_identifier("Boolean")
	case .Number_Like_Type:
		return ef.create_identifier("Number")
	case .String_Like_Type:
		return ef.create_identifier("String")
	case .Array_Like_Type:
		return ef.create_identifier("Array")
	case .ES_Symbol_Type:
		return get_global_constructor(s, "Symbol", .ES2015)
	case .Type_With_Call_Signature:
		return ef.create_identifier("Function")
	case .Promise:
		return ef.create_identifier("Promise")
	case .Object_Type:
		return ef.create_identifier("Object")
	}
	return ef.create_identifier("Object")
}

@(private = "file")
create_checked_value :: proc(left, right: ^Node) -> ^Node {
	return ef.create_logical_and(ef.create_strict_inequality(ef.create_type_of(left), ef.create_string_literal("undefined")), right)
}

@(private = "file")
serialize_entity_name_as_expression_fallback :: proc(s: ^TSer, node: ^Node) -> ^Node {
	if node.kind == .Identifier {
		copied := serialize_entity_name_as_expression(s, node)
		return create_checked_value(copied, copied)
	}
	d := node.data.(ast.Pair)
	if d.first.kind == .Identifier {
		return create_checked_value(serialize_entity_name_as_expression(s, d.first), serialize_entity_name_as_expression(s, node))
	}
	left := serialize_entity_name_as_expression_fallback(s, d.first)
	lb := left.data.(ast.Binary)
	temp := create_temp_variable(s.ctx)
	return ef.create_logical_and(
		ef.create_logical_and(lb.left, ef.create_strict_inequality(ef.create_assignment(temp, lb.right), ef.create_void_zero())),
		ef.create_property_access(temp, d.second))
}

@(private = "file")
serialize_entity_name_as_expression :: proc(s: ^TSer, node: ^Node) -> ^Node {
	if node.kind == .Identifier {
		name := ef.clone_node(node)
		name.pos, name.end = node.pos, node.end
		name.flags -= {.Synthesized}
		ast.set_original_node(name, nil)
		name.parent = ast.get_parse_tree_node(s.current_lexical_scope)
		return name
	}
	d := node.data.(ast.Pair)
	return ef.create_property_access(serialize_entity_name_as_expression(s, d.first), d.second)
}

@(private = "file")
get_global_constructor :: proc(s: ^TSer, name: string, min_language_version: core.Script_Target) -> ^Node {
	if s.language_version < min_language_version {
		return ef.create_conditional(ef.create_type_check(ef.create_identifier(name), "function"), ef.create_identifier(name), ef.create_identifier("Object"))
	}
	return ef.create_identifier(name)
}
