package checker

// Declared types of classes, interfaces, type aliases, enums and type
// parameters; base types; late binding of members (checker.ts
// isReferenceToSomeType .. getResolvedMembersOrExportsOfSymbol).

import "core:strings"

import "../ast"
import diag "../diagnostics"
import "../binder"

symbol_id :: proc(s: ^Symbol) -> u32 { return binder.get_symbol_id(s) }
node_id :: proc(n: ^Node) -> u32 { return binder.get_node_id(n) }

// ---------------------------------------------------------------------------
// Data accessors

iface :: #force_inline proc(t: ^Type) -> ^Interface_Data {
	return &t.data.(Interface_Data)
}

// this_type_of: `(type as InterfaceType).thisType`, nil when the type is not
// a class or interface (e.g. the error type).
this_type_of :: proc(t: ^Type) -> ^Type {
	if d, ok := &t.data.(Interface_Data); ok { return d.this_type }
	return nil
}

// type_ref: the Reference_Data of a TypeReference, which is either a plain
// reference or a generic class/interface/tuple target (its own reference).
type_ref :: proc(t: ^Type) -> ^Reference_Data {
	#partial switch &d in t.data {
	case Reference_Data: return &d
	case Interface_Data: return &d.ref
	}
	panic("type_ref: not a type reference")
}

type_target :: proc(t: ^Type) -> ^Type {
	return type_ref(t).target
}

union_data :: #force_inline proc(t: ^Type) -> ^Union_Data {
	return &t.data.(Union_Data)
}

union_types :: #force_inline proc(t: ^Type) -> []^Type {
	return t.data.(Union_Data).types
}

get_object_flags :: proc(type: ^Type) -> Object_Flags {
	return type.flags & TF_Object_Flags_Type != 0 ? type.object_flags : 0
}

// ---------------------------------------------------------------------------

is_reference_to_some_type :: proc(type: ^Type, targets: []^Type) -> bool {
	if type == nil || get_object_flags(type) & OF_Reference == 0 { return false }
	for target in targets {
		if type_target(type) == target { return true }
	}
	return false
}

is_reference_to_type :: proc(type: ^Type, target: ^Type) -> bool {
	return type != nil && target != nil && get_object_flags(type) & OF_Reference != 0 && type_target(type) == target
}

get_target_type :: proc(type: ^Type) -> ^Type {
	return get_object_flags(type) & OF_Reference != 0 ? type_target(type) : type
}

has_base_type :: proc(c: ^Checker, type: ^Type, check_base: ^Type) -> bool {
	if get_object_flags(type) & (OF_Class_Or_Interface | OF_Reference) != 0 {
		target := get_target_type(type)
		if target == check_base { return true }
		if _, ok := target.data.(Interface_Data); !ok { return false }
		for b in get_base_types(c, target) {
			if has_base_type(c, b, check_base) { return true }
		}
		return false
	} else if type.flags & TF_Intersection != 0 {
		for t in union_types(type) {
			if has_base_type(c, t, check_base) { return true }
		}
	}
	return false
}

append_type_parameters :: proc(c: ^Checker, type_parameters: ^[dynamic]^Type, declarations: []^Node) {
	for declaration in declarations {
		append_unique(type_parameters, get_declared_type_of_type_parameter(c, get_symbol_of_declaration(c, declaration)))
	}
}

get_effective_type_parameter_declarations :: proc(node: ^Node) -> []^Node {
	if node.kind == .JSDoc_Signature {
		if node.parent != nil && node.parent.kind == .JSDoc_Overload_Tag {
			if root := ast.get_jsdoc_root(node.parent); root != nil {
				return ast.jsdoc_template_type_parameters_of_comment(root)
			}
		}
		return nil
	}
	if ast.is_jsdoc_type_alias(node) {
		return ast.jsdoc_template_type_parameters_of_comment(node.parent)
	}
	list: ^ast.Node_List
	#partial switch d in node.data {
	case ast.Class_Like: list = d.type_parameters
	case ast.Function_Like: list = d.type_parameters
	case ast.Declaration: list = d.type_parameters
	}
	if list != nil && len(list.nodes) > 0 { return list.nodes }
	if ast.is_in_js_file(node) {
		decls := ast.get_jsdoc_type_parameter_declarations(node)
		if len(decls) > 0 { return decls }
		type_tag := ast.get_jsdoc_type(node)
		if type_tag != nil && type_tag.kind == .Function_Type {
			if tps := type_tag.data.(ast.Function_Like).type_parameters; tps != nil { return tps.nodes }
		}
	}
	return list != nil ? list.nodes : nil
}

// get_outer_type_parameters: the outer type parameters of a node, or nil.
get_outer_type_parameters :: proc(c: ^Checker, node_in: ^Node, include_this_types := false) -> []^Type {
	node := node_in
	for {
		node = node.parent
		if node != nil && node.kind == .Binary_Expression {
			assignment_kind := ast.get_assignment_declaration_kind(node)
			if assignment_kind == .Prototype || assignment_kind == .Prototype_Property {
				symbol := get_symbol_of_declaration(c, node.data.(ast.Binary).left)
				if symbol != nil && symbol.parent != nil && symbol.parent.value_declaration != nil {
					found := false
					for d := symbol.parent.value_declaration; d != nil; d = d.parent {
						if d == node { found = true; break }
					}
					if !found { node = symbol.parent.value_declaration }
				}
			}
		}
		if node == nil {
			return nil
		}
		kind := node.kind
		#partial switch kind {
		case .Class_Declaration, .Class_Expression, .Interface_Declaration, .Call_Signature, .Construct_Signature, .Method_Signature,
		     .Function_Type, .Constructor_Type, .JSDoc_Function_Type, .Function_Declaration, .Method_Declaration, .Function_Expression,
		     .Arrow_Function, .Type_Alias_Declaration, .Mapped_Type, .Conditional_Type,
		     .JSDoc_Template_Tag, .JSDoc_Typedef_Tag, .JSDoc_Enum_Tag, .JSDoc_Callback_Tag:
			outer_type_parameters := get_outer_type_parameters(c, node, include_this_types)
			if (kind == .Function_Expression || kind == .Arrow_Function || ast.is_object_literal_method(node)) && is_context_sensitive(c, node) {
				sigs := get_signatures_of_type(c, get_type_of_symbol(c, get_symbol_of_declaration(c, node)), .Call)
				if len(sigs) > 0 && sigs[0].type_parameters != nil {
					return concat(outer_type_parameters, sigs[0].type_parameters)
				}
			}
			if kind == .Mapped_Type {
				result := make([dynamic]^Type, c.allocator)
				append(&result, ..outer_type_parameters)
				append(&result, get_declared_type_of_type_parameter(c, get_symbol_of_declaration(c, node.data.(ast.Mapped_Type).type_parameter)))
				return result[:]
			} else if kind == .Conditional_Type {
				return concat(outer_type_parameters, get_infer_type_parameters(c, node))
			}
			result := make([dynamic]^Type, c.allocator)
			append(&result, ..outer_type_parameters)
			append_type_parameters(c, &result, get_effective_type_parameter_declarations(node))
			this_type: ^Type
			if include_this_types && (kind == .Class_Declaration || kind == .Class_Expression || kind == .Interface_Declaration || is_js_constructor(c, node)) {
				this_type = iface(get_declared_type_of_class_or_interface(c, get_symbol_of_declaration(c, node))).this_type
			}
			if this_type != nil { append(&result, this_type) }
			return len(result) > 0 ? result[:] : nil
		case .JSDoc_Parameter_Tag:
			if param := ast.get_parameter_from_jsdoc(node); param != nil { node = param }
		case .JSDoc:
			outer_type_parameters := get_outer_type_parameters(c, node, include_this_types)
			result := make([dynamic]^Type, c.allocator)
			append(&result, ..outer_type_parameters)
			append_type_parameters(c, &result, ast.jsdoc_template_type_parameters_of_comment(node))
			return len(result) > 0 ? result[:] : nil
		}
	}
}

get_outer_type_parameters_of_class_or_interface :: proc(c: ^Checker, symbol: ^Symbol) -> []^Type {
	declaration: ^Node
	if symbol.flags & {.Class, .Function} != {} {
		declaration = symbol.value_declaration
	} else {
		for decl in symbol.declarations {
			if decl.kind == .Interface_Declaration { declaration = decl; break }
			if decl.kind != .Variable_Declaration { continue }
			init := ast.initializer(decl)
			if init != nil && (init.kind == .Function_Expression || init.kind == .Arrow_Function) { declaration = decl; break }
		}
	}
	assert(declaration != nil, "Class was missing valueDeclaration -OR- non-class had no interface declarations")
	return get_outer_type_parameters(c, declaration)
}

get_local_type_parameters_of_class_or_interface_or_type_alias :: proc(c: ^Checker, symbol: ^Symbol) -> []^Type {
	result := make([dynamic]^Type, c.allocator)
	for node in symbol.declarations {
		if node.kind == .Interface_Declaration || node.kind == .Class_Declaration || node.kind == .Class_Expression ||
		   is_js_constructor(c, node) || ast.is_type_alias(node) {
			append_type_parameters(c, &result, get_effective_type_parameter_declarations(node))
		}
	}
	return len(result) > 0 ? result[:] : nil
}

get_type_parameters_of_class_or_interface :: proc(c: ^Checker, symbol: ^Symbol) -> []^Type {
	return concat(get_outer_type_parameters_of_class_or_interface(c, symbol), get_local_type_parameters_of_class_or_interface_or_type_alias(c, symbol))
}

is_mixin_constructor_type :: proc(c: ^Checker, type: ^Type) -> bool {
	signatures := get_signatures_of_type(c, type, .Construct)
	if len(signatures) == 1 {
		s := signatures[0]
		if s.type_parameters == nil && len(s.parameters) == 1 && signature_has_rest_parameter(s) {
			param_type := get_type_of_parameter(c, s.parameters[0])
			return is_type_any(param_type) || get_element_type_of_array_type(c, param_type) == c.any_type
		}
	}
	return false
}

is_constructor_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if len(get_signatures_of_type(c, type, .Construct)) > 0 {
		return true
	}
	if type.flags & TF_Type_Variable != 0 {
		constraint := get_base_constraint_of_type(c, type)
		return constraint != nil && is_mixin_constructor_type(c, constraint)
	}
	return false
}

get_class_like_declaration_of_symbol :: proc(symbol: ^Symbol) -> ^Node {
	for d in symbol.declarations {
		if ast.is_class_like(d) { return d }
	}
	return nil
}

// get_effective_base_type_node: the Expression_With_Type_Arguments of a
// class's `extends` clause.
get_effective_base_type_node :: proc(node: ^Node) -> ^Node {
	base_type := get_class_extends_heritage_element(node)
	if base_type != nil && ast.is_in_js_file(node) {
		// Prefer an @augments tag because it may have type parameters.
		if tag := ast.get_first_jsdoc_tag(node, .JSDoc_Augments_Tag); tag != nil { return ast.jsdoc_tag(tag).class_ }
	}
	return base_type
}

get_class_extends_heritage_element :: proc(node: ^Node) -> ^Node {
	clause := get_heritage_clause(node, .Extends_Keyword)
	if clause != nil {
		types := clause.data.(ast.List_Node).list
		if types != nil && len(types.nodes) > 0 { return types.nodes[0] }
	}
	return nil
}

get_heritage_clause :: proc(node: ^Node, kind: ast.Kind) -> ^Node {
	cl, ok := node.data.(ast.Class_Like)
	if !ok || cl.heritage_clauses == nil { return nil }
	for clause in cl.heritage_clauses.nodes {
		if clause.data.(ast.List_Node).op == kind { return clause }
	}
	return nil
}

get_effective_implements_type_nodes :: proc(node: ^Node) -> []^Node {
	if ast.is_in_js_file(node) {
		tags := ast.get_all_jsdoc_tags_of_kind(node, .JSDoc_Implements_Tag)
		if len(tags) == 0 { return nil }
		result := make([]^Node, len(tags), context.temp_allocator)
		for t, i in tags { result[i] = ast.jsdoc_tag(t).class_ }
		return result
	}
	clause := get_heritage_clause(node, .Implements_Keyword)
	if clause == nil { return nil }
	l := clause.data.(ast.List_Node).list
	return l != nil ? l.nodes : nil
}

get_interface_base_type_nodes :: proc(node: ^Node) -> []^Node {
	clause := get_heritage_clause(node, .Extends_Keyword)
	if clause == nil { return nil }
	l := clause.data.(ast.List_Node).list
	return l != nil ? l.nodes : nil
}

get_base_type_node_of_class :: proc(type: ^Type) -> ^Node {
	decl := get_class_like_declaration_of_symbol(type.symbol)
	return decl != nil ? get_effective_base_type_node(decl) : nil
}

type_arguments_of :: proc(node: ^Node) -> []^Node {
	#partial switch d in node.data {
	case ast.Type_Reference:
		return d.type_arguments != nil ? d.type_arguments.nodes : nil
	case ast.Call:
		return d.type_arguments != nil ? d.type_arguments.nodes : nil
	case ast.Import_Type:
		return d.type_arguments != nil ? d.type_arguments.nodes : nil
	}
	return nil
}

get_constructors_for_type_arguments :: proc(c: ^Checker, type: ^Type, type_argument_nodes: []^Node, location: ^Node) -> []^Signature {
	type_arg_count := len(type_argument_nodes)
	is_javascript := ast.is_in_js_file(location)
	result := make([dynamic]^Signature, c.allocator)
	for sig in get_signatures_of_type(c, type, .Construct) {
		if (is_javascript || type_arg_count >= get_min_type_argument_count(c, sig.type_parameters)) && type_arg_count <= len(sig.type_parameters) {
			append(&result, sig)
		}
	}
	return result[:]
}

get_instantiated_constructors_for_type_arguments :: proc(c: ^Checker, type: ^Type, type_argument_nodes: []^Node, location: ^Node) -> []^Signature {
	signatures := get_constructors_for_type_arguments(c, type, type_argument_nodes, location)
	type_arguments := make([]^Type, len(type_argument_nodes), c.allocator)
	for n, i in type_argument_nodes { type_arguments[i] = get_type_from_type_node(c, n) }
	result := make([]^Signature, len(signatures), c.allocator)
	for sig, i in signatures {
		result[i] = len(sig.type_parameters) > 0 ? get_signature_instantiation(c, sig, type_arguments, ast.is_in_js_file(location)) : sig
	}
	return result
}

get_base_constructor_type_of_class :: proc(c: ^Checker, type: ^Type) -> ^Type {
	it := iface(type)
	if it.resolved_base_constructor_type == nil {
		decl := get_class_like_declaration_of_symbol(type.symbol)
		base_type_node := decl != nil ? get_effective_base_type_node(decl) : nil
		if base_type_node == nil {
			it.resolved_base_constructor_type = c.undefined_type
			return it.resolved_base_constructor_type
		}
		if !push_type_resolution(c, type, .Resolved_Base_Constructor_Type) {
			return c.error_type
		}
		base_constructor_type := check_expression(c, base_type_node.data.(ast.Type_Reference).name)
		if base_constructor_type.flags & (TF_Object | TF_Intersection) != 0 {
			resolve_structured_type_members(c, base_constructor_type)
		}
		if !pop_type_resolution(c) {
			error(c, type.symbol.value_declaration, diag._0_is_referenced_directly_or_indirectly_in_its_own_base_expression, symbol_to_string(c, type.symbol))
			if it.resolved_base_constructor_type == nil { it.resolved_base_constructor_type = c.error_type }
			return it.resolved_base_constructor_type
		}
		if base_constructor_type.flags & TF_Any == 0 && base_constructor_type != c.null_widening_type && !is_constructor_type(c, base_constructor_type) {
			err := error(c, base_type_node.data.(ast.Type_Reference).name, diag.Type_0_is_not_a_constructor_function_type, type_to_string(c, base_constructor_type))
			if base_constructor_type.flags & TF_Type_Parameter != 0 {
				constraint := get_constraint_from_type_parameter(c, base_constructor_type)
				ctor_return := c.unknown_type
				if constraint != nil {
					ctor_sig := get_signatures_of_type(c, constraint, .Construct)
					if len(ctor_sig) > 0 {
						ctor_return = get_return_type_of_signature(c, ctor_sig[0])
					}
				}
				if len(base_constructor_type.symbol.declarations) > 0 {
					add_related_info(err, create_diagnostic_for_node(c, base_constructor_type.symbol.declarations[0], diag.Did_you_mean_for_0_to_be_constrained_to_type_new_args_Colon_any_1, symbol_to_string(c, base_constructor_type.symbol), type_to_string(c, ctor_return)))
				}
			}
			if it.resolved_base_constructor_type == nil { it.resolved_base_constructor_type = c.error_type }
			return it.resolved_base_constructor_type
		}
		if it.resolved_base_constructor_type == nil { it.resolved_base_constructor_type = base_constructor_type }
	}
	return it.resolved_base_constructor_type
}

get_implements_types :: proc(c: ^Checker, type: ^Type) -> []^Type {
	result := make([dynamic]^Type, c.allocator)
	for declaration in type.symbol.declarations {
		for node in get_effective_implements_type_nodes(declaration) {
			implements_type := get_type_from_type_node(c, node)
			if !is_error_type(c, implements_type) {
				append(&result, implements_type)
			}
		}
	}
	return result[:]
}

report_circular_base_type :: proc(c: ^Checker, node: ^Node, type: ^Type) {
	error(c, node, diag.Type_0_recursively_references_itself_as_a_base_type, type_to_string(c, type, nil, TFF_Write_Array_As_Generic_Type))
}

get_base_types :: proc(c: ^Checker, type: ^Type) -> []^Type {
	if _, ok := type.data.(Interface_Data); !ok {
		// TS may call getBaseTypes on the static side of a class; base types
		// depend only on the symbol, so use its declared type.
		if type.symbol != nil && type.symbol.flags & {.Class, .Interface} != {} {
			declared := get_declared_type_of_symbol(c, type.symbol)
			if _, is_iface := declared.data.(Interface_Data); is_iface { return get_base_types(c, declared) }
		}
		return nil
	}
	it := iface(type)
	if !it.base_types_resolved {
		if push_type_resolution(c, type, .Resolved_Base_Types) {
			if type.object_flags & OF_Tuple != 0 {
				r := make([]^Type, 1, c.allocator)
				r[0] = get_tuple_base_type(c, type)
				it.resolved_base_types = r
			} else if type.symbol.flags & {.Class, .Interface} != {} {
				if .Class in type.symbol.flags {
					resolve_base_types_of_class(c, type)
				}
				if .Interface in type.symbol.flags {
					resolve_base_types_of_interface(c, type)
				}
			} else {
				panic("type must be class or interface")
			}
			if !pop_type_resolution(c) {
				for declaration in type.symbol.declarations {
					if declaration.kind == .Class_Declaration || declaration.kind == .Interface_Declaration {
						report_circular_base_type(c, declaration, type)
					}
				}
			}
		}
		it.base_types_resolved = true
	}
	return it.resolved_base_types
}

get_tuple_base_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	it := iface(type)
	element_types := make([]^Type, len(it.type_parameters), c.allocator)
	for t, i in it.type_parameters {
		element_types[i] = it.tuple.element_flags[i] & EF_Variadic != 0 ? get_indexed_access_type(c, t, c.number_type) : t
	}
	return create_array_type(c, get_union_type(c, element_types), it.tuple.readonly)
}

// resolving_empty_array marks base types under resolution (TS resolvingEmptyArray).
@(private = "file")
resolving_marker: [1]^Type

resolve_base_types_of_class :: proc(c: ^Checker, type: ^Type) {
	it := iface(type)
	it.resolved_base_types = resolving_marker[:0]
	resolving := raw_data(resolving_marker[:])
	base_constructor_type := get_apparent_type(c, get_base_constructor_type_of_class(c, type))
	if base_constructor_type.flags & (TF_Object | TF_Intersection | TF_Any) == 0 {
		it.resolved_base_types = nil
		return
	}
	base_type_node := get_base_type_node_of_class(type)
	base_type: ^Type
	original_base_type := base_constructor_type.symbol != nil ? get_declared_type_of_symbol(c, base_constructor_type.symbol) : nil
	if base_constructor_type.symbol != nil && .Class in base_constructor_type.symbol.flags && are_all_outer_type_parameters_applied(c, original_base_type) {
		base_type = get_type_from_class_or_interface_reference(c, base_type_node, base_constructor_type.symbol)
	} else if base_constructor_type.flags & TF_Any != 0 {
		base_type = base_constructor_type
	} else {
		constructors := get_instantiated_constructors_for_type_arguments(c, base_constructor_type, type_arguments_of(base_type_node), base_type_node)
		if len(constructors) == 0 {
			error(c, base_type_node.data.(ast.Type_Reference).name, diag.No_base_constructor_has_the_specified_number_of_type_arguments)
			it.resolved_base_types = nil
			return
		}
		base_type = get_return_type_of_signature(c, constructors[0])
	}
	if is_error_type(c, base_type) {
		it.resolved_base_types = nil
		return
	}
	reduced_base_type := get_reduced_type(c, base_type)
	if !is_valid_base_type(c, reduced_base_type) {
		elaboration := elaborate_never_intersection(c, nil, base_type)
		chain := chain_diagnostic_messages(c, elaboration, diag.Base_constructor_return_type_0_is_not_an_object_type_or_intersection_of_object_types_with_statically_known_members, type_to_string(c, reduced_base_type))
		expr := base_type_node.data.(ast.Type_Reference).name
		diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node_from_message_chain(c, ast.get_source_file_of_node(expr), expr, chain))
		it.resolved_base_types = nil
		return
	}
	if type == reduced_base_type || has_base_type(c, reduced_base_type, type) {
		error(c, type.symbol.value_declaration, diag.Type_0_recursively_references_itself_as_a_base_type, type_to_string(c, type, nil, TFF_Write_Array_As_Generic_Type))
		it.resolved_base_types = nil
		return
	}
	if raw_data(it.resolved_base_types) == resolving && it.resolved_base_types != nil {
		// Circular reference through instantiation of default type parameters:
		// reset the partially resolved members.
		type.resolved = nil
	}
	r := make([]^Type, 1, c.allocator)
	r[0] = reduced_base_type
	it.resolved_base_types = r
}

are_all_outer_type_parameters_applied :: proc(c: ^Checker, type: ^Type) -> bool {
	it, ok := type.data.(Interface_Data)
	if !ok { return true }
	outer_type_parameters := it.outer_type_parameters
	if len(outer_type_parameters) > 0 {
		last := len(outer_type_parameters) - 1
		type_arguments := get_type_arguments(c, type)
		return outer_type_parameters[last].symbol != type_arguments[last].symbol
	}
	return true
}

is_valid_base_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Type_Parameter != 0 {
		constraint := get_base_constraint_of_type(c, type)
		if constraint != nil {
			return is_valid_base_type(c, constraint)
		}
	}
	if type.flags & (TF_Object | TF_Non_Primitive | TF_Any) != 0 && !is_generic_mapped_type(c, type) { return true }
	if type.flags & TF_Intersection != 0 {
		for t in union_types(type) {
			if !is_valid_base_type(c, t) { return false }
		}
		return true
	}
	return false
}

resolve_base_types_of_interface :: proc(c: ^Checker, type: ^Type) {
	it := iface(type)
	result := make([dynamic]^Type, c.allocator)
	append(&result, ..it.resolved_base_types)
	for declaration in type.symbol.declarations {
		if declaration.kind != .Interface_Declaration { continue }
		for node in get_interface_base_type_nodes(declaration) {
			base_type := get_reduced_type(c, get_type_from_type_node(c, node))
			if !is_error_type(c, base_type) {
				if is_valid_base_type(c, base_type) {
					if type != base_type && !has_base_type(c, base_type, type) {
						append(&result, base_type)
						it.resolved_base_types = result[:]
					} else {
						report_circular_base_type(c, declaration, type)
					}
				} else {
					error(c, node, diag.An_interface_can_only_extend_an_object_type_or_intersection_of_object_types_with_statically_known_members)
				}
			}
		}
	}
	it.resolved_base_types = len(result) > 0 ? result[:] : nil
}

is_thisless_interface :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	for declaration in symbol.declarations {
		if declaration.kind == .Interface_Declaration {
			if .Contains_This in declaration.flags {
				return false
			}
			for node in get_interface_base_type_nodes(declaration) {
				expr := node.data.(ast.Type_Reference).name
				if ast.is_entity_name_expression(expr) {
					base_symbol := resolve_entity_name(c, expr, ast.SYMBOL_TYPE, true)
					if base_symbol == nil || .Interface not_in base_symbol.flags || iface(get_declared_type_of_class_or_interface(c, base_symbol)).this_type != nil {
						return false
					}
				}
			}
		}
	}
	return true
}

get_declared_type_of_class_or_interface :: proc(c: ^Checker, symbol_in: ^Symbol) -> ^Type {
	symbol := symbol_in
	links := get_symbol_links(c, symbol)
	original_links := links
	if links.declared_type == nil {
		kind := .Class in symbol.flags ? OF_Class : OF_Interface
		if symbol.value_declaration != nil {
			if merged := merge_js_symbols(c, symbol, get_assigned_class_symbol(c, symbol.value_declaration)); merged != nil {
				symbol = merged
				links = get_symbol_links(c, merged)
			}
		}
		type := create_object_type(c, kind, symbol)
		type.data = Interface_Data{}
		original_links.declared_type = type
		links.declared_type = type
		outer_type_parameters := get_outer_type_parameters_of_class_or_interface(c, symbol)
		local_type_parameters := get_local_type_parameters_of_class_or_interface_or_type_alias(c, symbol)
		if outer_type_parameters != nil || local_type_parameters != nil || kind == OF_Class || !is_thisless_interface(c, symbol) {
			it := iface(type)
			type.object_flags |= OF_Reference
			it.type_parameters = concat(outer_type_parameters, local_type_parameters)
			it.outer_type_parameters = outer_type_parameters
			it.local_type_parameters = local_type_parameters
			it.generic_instantiations = make(map[string]^Type, c.allocator)
			it.generic_instantiations[get_type_list_id(it.type_parameters)] = type
			it.target = type
			it.resolved_type_arguments = it.type_parameters
			it.resolved_type_arguments_set = true
			it.this_type = create_type_parameter(c, symbol)
			type_param(it.this_type).is_this_type = true
			type_param(it.this_type).constraint = type
		}
	}
	return links.declared_type
}

get_declared_type_of_type_alias :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.declared_type == nil {
		if !push_type_resolution(c, symbol, .Declared_Type) {
			return c.error_type
		}
		declaration: ^Node
		for d in symbol.declarations {
			if ast.is_type_alias(d) { declaration = d; break }
		}
		assert(declaration != nil, "Type alias symbol with no valid declaration found")
		type_node := ast.is_jsdoc_type_alias(declaration) ? declaration.data.(ast.JSDoc_Tag).type_expression : declaration.data.(ast.Declaration).body
		type := type_node != nil ? get_type_from_type_node(c, type_node) : c.error_type
		if pop_type_resolution(c) {
			type_parameters := get_local_type_parameters_of_class_or_interface_or_type_alias(c, symbol)
			if type_parameters != nil {
				links.type_parameters = type_parameters
				links.type_parameters_set = true
				m := new(map[string]^Type, c.allocator)
				m^ = make(map[string]^Type, c.allocator)
				m[get_type_list_id(type_parameters)] = type
				links.instantiations = m
			}
			if type == c.intrinsic_marker_type && symbol.escaped_name == "BuiltinIteratorReturn" {
				type = get_builtin_iterator_return_type(c)
			}
		} else {
			type = c.error_type
			if declaration.kind == .JSDoc_Enum_Tag {
				error(c, ast.type_of_type_expression(ast.jsdoc_tag(declaration).type_expression), diag.Type_alias_0_circularly_references_itself, symbol_to_string(c, symbol))
			} else {
				name := ast.node_name(declaration)
				error(c, name != nil ? name : declaration, diag.Type_alias_0_circularly_references_itself, symbol_to_string(c, symbol))
			}
		}
		if links.declared_type == nil { links.declared_type = type }
	}
	return links.declared_type
}

get_base_type_of_enum_like_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return type.flags & TF_Enum_Like != 0 && .Enum_Member in type.symbol.flags ? get_declared_type_of_symbol(c, get_parent_of_symbol(c, type.symbol)) : type
}

get_declared_type_of_enum :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.declared_type == nil {
		member_type_list := make([dynamic]^Type, c.allocator)
		for declaration in symbol.declarations {
			if declaration.kind != .Enum_Declaration { continue }
			members := declaration.data.(ast.Declaration).members
			if members == nil { continue }
			for member in members.nodes {
				if has_bindable_name(c, member) {
					member_symbol := get_symbol_of_declaration(c, member)
					value := get_enum_member_value(c, member).value
					member_type: ^Type
					if value != nil {
						member_type = get_fresh_type_of_literal_type(c, get_enum_literal_type(c, value, symbol_id(symbol), member_symbol))
					} else {
						member_type = get_fresh_type_of_literal_type(c, create_computed_enum_type(c, member_symbol))
					}
					get_symbol_links(c, member_symbol).declared_type = member_type
					append(&member_type_list, get_regular_type_of_literal_type(c, member_type))
				}
			}
		}
		enum_type := len(member_type_list) > 0 ? get_union_type(c, member_type_list[:], .Literal, symbol, nil) : create_computed_enum_type(c, symbol)
		if enum_type.flags & TF_Union != 0 {
			enum_type.flags |= TF_Enum_Literal
			enum_type.symbol = symbol
		}
		links.declared_type = enum_type
	}
	return links.declared_type
}

create_computed_enum_type :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	regular_type := create_type_with_symbol(c, TF_Enum, symbol)
	fresh_type := create_type_with_symbol(c, TF_Enum, symbol)
	regular_type.regular_type = regular_type
	regular_type.fresh_type = fresh_type
	fresh_type.regular_type = regular_type
	fresh_type.fresh_type = fresh_type
	return regular_type
}

get_declared_type_of_enum_member :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.declared_type == nil {
		enum_type := get_declared_type_of_enum(c, get_parent_of_symbol(c, symbol))
		if links.declared_type == nil {
			links.declared_type = enum_type
		}
	}
	return links.declared_type
}

get_declared_type_of_type_parameter :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.declared_type == nil { links.declared_type = create_type_parameter(c, symbol) }
	return links.declared_type
}

get_declared_type_of_alias :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	links := get_symbol_links(c, symbol)
	if links.declared_type == nil { links.declared_type = get_declared_type_of_symbol(c, resolve_alias(c, symbol)) }
	return links.declared_type
}

get_declared_type_of_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	t := try_get_declared_type_of_symbol(c, symbol)
	return t != nil ? t : c.error_type
}

try_get_declared_type_of_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	if symbol.flags & {.Class, .Interface} != {} {
		return get_declared_type_of_class_or_interface(c, symbol)
	}
	if .Type_Alias in symbol.flags {
		return get_declared_type_of_type_alias(c, symbol)
	}
	if .Type_Parameter in symbol.flags {
		return get_declared_type_of_type_parameter(c, symbol)
	}
	if symbol.flags & ast.SYMBOL_ENUM != {} {
		return get_declared_type_of_enum(c, symbol)
	}
	if .Enum_Member in symbol.flags {
		return get_declared_type_of_enum_member(c, symbol)
	}
	if .Alias in symbol.flags {
		return get_declared_type_of_alias(c, symbol)
	}
	return nil
}

// ---------------------------------------------------------------------------
// "this"-less members

is_thisless_type :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Any_Keyword, .Unknown_Keyword, .String_Keyword, .Number_Keyword, .Big_Int_Keyword, .Boolean_Keyword, .Symbol_Keyword,
	     .Object_Keyword, .Void_Keyword, .Undefined_Keyword, .Never_Keyword, .Literal_Type:
		return true
	case .Array_Type:
		return is_thisless_type(node.data.(ast.Single).child)
	case .Type_Reference:
		for a in type_arguments_of(node) {
			if !is_thisless_type(a) { return false }
		}
		return true
	}
	return false
}

is_thisless_type_parameter :: proc(node: ^Node) -> bool {
	constraint := get_effective_constraint_of_type_parameter(node)
	return constraint == nil || is_thisless_type(constraint)
}

get_effective_constraint_of_type_parameter :: proc(node: ^Node) -> ^Node {
	if cn := node.data.(ast.Type_Parameter).constraint; cn != nil { return cn }
	if node.parent != nil && node.parent.kind == .JSDoc_Template_Tag {
		d := ast.jsdoc_tag(node.parent)
		if tps := ast.nodes(d.type_parameters); len(tps) > 0 && tps[0] == node { return d.constraint }
	}
	return nil
}

is_thisless_variable_like_declaration :: proc(node: ^Node) -> bool {
	type_node := get_effective_type_annotation_node(node)
	return type_node != nil ? is_thisless_type(type_node) : ast.initializer(node) == nil
}

is_thisless_function_like_declaration :: proc(node: ^Node) -> bool {
	return_type := get_effective_return_type_node(node)
	if !(node.kind == .Constructor || return_type != nil && is_thisless_type(return_type)) { return false }
	fl := node.data.(ast.Function_Like)
	if fl.parameters != nil {
		for p in fl.parameters.nodes {
			if !is_thisless_variable_like_declaration(p) { return false }
		}
	}
	for tp in get_effective_type_parameter_declarations(node) {
		if !is_thisless_type_parameter(tp) { return false }
	}
	return true
}

is_thisless :: proc(symbol: ^Symbol) -> bool {
	if len(symbol.declarations) == 1 {
		declaration := symbol.declarations[0]
		#partial switch declaration.kind {
		case .Property_Declaration, .Property_Signature:
			return is_thisless_variable_like_declaration(declaration)
		case .Method_Declaration, .Method_Signature, .Constructor, .Get_Accessor, .Set_Accessor:
			return is_thisless_function_like_declaration(declaration)
		}
	}
	return false
}

create_instantiated_symbol_table :: proc(c: ^Checker, symbols: []^Symbol, mapper: ^Type_Mapper, mapping_this_only: bool) -> ^Symbol_Table {
	result := ast.symbol_table_make(c.allocator)
	for symbol in symbols {
		ast.symbol_table_set(result, symbol.escaped_name, mapping_this_only && is_thisless(symbol) ? symbol : instantiate_symbol(c, symbol, mapper))
	}
	return result
}

add_inherited_members :: proc(c: ^Checker, symbols: ^Symbol_Table, base_symbols: []^Symbol) {
	for base in base_symbols {
		if is_static_private_identifier_property(base) {
			continue
		}
		derived := ast.symbol_table_get(symbols, base.escaped_name)
		if derived == nil ||
		   derived.value_declaration != nil && derived.value_declaration.kind == .Binary_Expression &&
		   !is_constructor_declared_property(c, derived) && get_containing_class_static_block(derived.value_declaration) == nil {
			ast.symbol_table_set(symbols, base.escaped_name, base)
		}
	}
}

get_containing_class_static_block :: proc(node: ^Node) -> ^Node {
	for n := node.parent; n != nil; n = n.parent {
		if ast.is_class_like(n) || ast.is_function_like(n) { return nil }
		if n.kind == .Class_Static_Block_Declaration { return n }
	}
	return nil
}

is_static_private_identifier_property :: proc(s: ^Symbol) -> bool {
	d := s.value_declaration
	return d != nil && is_private_identifier_class_element_declaration(d) && ast.is_static(d)
}

is_private_identifier_class_element_declaration :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Property_Declaration, .Method_Declaration, .Get_Accessor, .Set_Accessor:
		name := ast.node_name(node)
		return name != nil && name.kind == .Private_Identifier
	}
	return false
}

resolve_declared_members :: proc(c: ^Checker, type: ^Type) -> ^Type {
	it := iface(type)
	if !it.declared_members_resolved {
		symbol := type.symbol
		members := get_members_of_symbol(c, symbol)
		// set after the members resolve: a reentrant call made while late
		// binding sees the early members, like TS's declaredProperties check
		it.declared_members_resolved = true
		it.declared_properties = get_named_members(c, members)
		it.declared_call_signatures = nil
		it.declared_construct_signatures = nil
		it.declared_index_infos = nil
		it.declared_call_signatures = get_signatures_of_symbol(c, ast.symbol_table_get(members, ast.NAME_CALL))
		it.declared_construct_signatures = get_signatures_of_symbol(c, ast.symbol_table_get(members, ast.NAME_NEW))
		it.declared_index_infos = get_index_infos_of_symbol(c, symbol)
	}
	return type
}

// ---------------------------------------------------------------------------
// Late binding

is_late_bindable_name :: proc(c: ^Checker, node: ^Node) -> bool {
	if !is_late_bindable_ast(node) { return false }
	t := node.kind == .Computed_Property_Name ? check_computed_property_name(c, node) : check_expression_cached(c, node.data.(ast.Access).name)
	return is_type_usable_as_property_name(t)
}

is_late_bindable_index_signature :: proc(c: ^Checker, node: ^Node) -> bool {
	if !is_late_bindable_ast(node) { return false }
	t := node.kind == .Computed_Property_Name ? check_computed_property_name(c, node) : check_expression_cached(c, node.data.(ast.Access).name)
	return is_type_usable_as_index_signature(c, t)
}

is_late_bindable_ast :: proc(node: ^Node) -> bool {
	if node.kind != .Computed_Property_Name && node.kind != .Element_Access_Expression {
		return false
	}
	expr := node.kind == .Computed_Property_Name ? node.data.(ast.Single).child : node.data.(ast.Access).name
	return ast.is_entity_name_expression(expr)
}

is_type_usable_as_index_signature :: proc(c: ^Checker, type: ^Type) -> bool {
	return is_type_assignable_to(c, type, c.string_number_symbol_type)
}

is_late_bound_name :: proc(name: string) -> bool {
	return len(name) >= 3 && name[0] == '_' && name[1] == '_' && name[2] == '@'
}

has_late_bindable_name :: proc(c: ^Checker, node: ^Node) -> bool {
	name := ast.get_name_of_declaration(node)
	return name != nil && is_late_bindable_name(c, name)
}

has_late_bindable_index_signature :: proc(c: ^Checker, node: ^Node) -> bool {
	name := ast.get_name_of_declaration(node)
	return name != nil && is_late_bindable_index_signature(c, name)
}

has_bindable_name :: proc(c: ^Checker, node: ^Node) -> bool {
	return !ast.has_dynamic_name(node) || has_late_bindable_name(c, node)
}

is_non_bindable_dynamic_name :: proc(c: ^Checker, node: ^Node) -> bool {
	return ast.is_dynamic_name(node) && !is_late_bindable_name(c, node)
}

add_declaration_to_late_bound_symbol :: proc(c: ^Checker, symbol: ^Symbol, member: ^Node, symbol_flags: Symbol_Flags) {
	assert(get_check_flags(symbol) & CF_Late != 0, "Expected a late-bound symbol.")
	symbol.flags += symbol_flags
	get_symbol_links(c, member.symbol).late_symbol = symbol
	if symbol.declarations == nil {
		symbol.declarations = make([dynamic]^Node, c.allocator)
		append(&symbol.declarations, member)
	} else if !member.symbol.is_replaceable_by_method {
		append(&symbol.declarations, member)
	}
	if symbol_flags & ast.SYMBOL_VALUE != {} {
		ast.set_value_declaration(symbol, member)
	}
}

late_bind_member :: proc(c: ^Checker, parent: ^Symbol, early_symbols: ^Symbol_Table, late_symbols: ^Symbol_Table, decl: ^Node) -> ^Symbol {
	assert(decl.symbol != nil, "The member is expected to have a symbol.")
	links := get_node_links(c, decl)
	if links.resolved_symbol == nil {
		links.resolved_symbol = decl.symbol
		decl_name := decl.kind == .Binary_Expression ? decl.data.(ast.Binary).left : ast.node_name(decl)
		type := decl_name.kind == .Element_Access_Expression ? check_expression_cached(c, decl_name.data.(ast.Access).name) : check_computed_property_name(c, decl_name)
		if is_type_usable_as_property_name(type) {
			member_name := get_property_name_from_type(type)
			symbol_flags := decl.symbol.flags
			late_symbol := ast.symbol_table_get(late_symbols, member_name)
			if late_symbol == nil {
				late_symbol = create_symbol(c, {}, member_name, CF_Late)
				ast.symbol_table_set(late_symbols, member_name, late_symbol)
			}
			early_symbol := early_symbols != nil ? ast.symbol_table_get(early_symbols, member_name) : nil
			if .Class not_in parent.flags && late_symbol.flags & get_excluded_symbol_flags(symbol_flags) != {} {
				declarations := make([dynamic]^Node, c.allocator)
				if early_symbol != nil { append(&declarations, ..early_symbol.declarations[:]) }
				append(&declarations, ..late_symbol.declarations[:])
				name := type.flags & TF_Unique_ES_Symbol == 0 ? ast.unescape_leading_underscores(member_name) : ""
				if name == "" { name = declaration_name_to_string(decl_name) }
				for declaration in declarations {
					n := ast.get_name_of_declaration(declaration)
					error(c, n != nil ? n : declaration, diag.Property_0_was_also_declared_here, name)
				}
				error(c, decl_name != nil ? decl_name : decl, diag.Duplicate_property_0, name)
				late_symbol = create_symbol(c, {}, member_name, CF_Late)
			}
			get_symbol_links(c, late_symbol).name_type = type
			add_declaration_to_late_bound_symbol(c, late_symbol, decl, symbol_flags)
			if late_symbol.parent == nil {
				late_symbol.parent = parent
			}
			links.resolved_symbol = late_symbol
			return late_symbol
		}
	}
	return links.resolved_symbol
}

late_bind_index_signature :: proc(c: ^Checker, parent: ^Symbol, early_symbols: ^Symbol_Table, late_symbols: ^Symbol_Table, decl: ^Node) {
	index_symbol := ast.symbol_table_get(late_symbols, ast.NAME_INDEX)
	if index_symbol == nil {
		early := early_symbols != nil ? ast.symbol_table_get(early_symbols, ast.NAME_INDEX) : nil
		if early == nil {
			index_symbol = create_symbol(c, {}, ast.NAME_INDEX, CF_Late)
		} else {
			index_symbol = clone_symbol(c, early)
			index_symbol.check_flags |= CF_Late
		}
		ast.symbol_table_set(late_symbols, ast.NAME_INDEX, index_symbol)
	}
	if index_symbol.declarations == nil {
		index_symbol.declarations = make([dynamic]^Node, c.allocator)
		append(&index_symbol.declarations, decl)
	} else if !decl.symbol.is_replaceable_by_method {
		append(&index_symbol.declarations, decl)
	}
}

_ :: strings

// get_assigned_class_symbol: TS getAssignedClassSymbol.
get_assigned_class_symbol :: proc(c: ^Checker, decl: ^Node) -> ^Symbol {
	assignment_symbol := get_symbol_of_expando(c, decl, true)
	if assignment_symbol == nil || assignment_symbol.exports == nil { return nil }
	prototype := ast.symbol_table_get(assignment_symbol.exports, "prototype")
	if prototype == nil || prototype.value_declaration == nil { return nil }
	init := get_assigned_js_prototype(prototype.value_declaration)
	return init != nil ? get_symbol_of_declaration(c, init) : nil
}

get_assigned_js_prototype :: proc(node: ^Node) -> ^Node {
	if node.parent == nil { return nil }
	parent := node.parent
	for parent != nil && parent.kind == .Property_Access_Expression { parent = parent.parent }
	if parent != nil && parent.kind == .Binary_Expression {
		bd := parent.data.(ast.Binary)
		if ast.is_prototype_access(bd.left) && bd.operator_token.kind == .Equals_Token {
			right := ast.get_initializer_of_binary_expression(parent)
			if right != nil && right.kind == .Object_Literal_Expression { return right }
		}
	}
	return nil
}
