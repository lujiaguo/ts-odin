package checker

import "core:fmt"
import "core:strings"
import "../ast"
import diag "../diagnostics"

// Index constraints, type parameter lists, classes, interfaces, type
// aliases and enums (checker.ts checkIndexConstraints .. checkEnumMember).

check_index_constraints :: proc(c: ^Checker, type: ^Type, symbol: ^Symbol, is_static_index := false) {
	index_infos := get_index_infos_of_type(c, type)
	if len(index_infos) == 0 { return }
	for prop in get_properties_of_object_type(c, type) {
		if !(is_static_index && .Prototype in prop.flags) {
			check_index_constraint_for_property(c, type, prop, get_literal_type_from_property(c, prop, TF_String_Or_Number_Literal_Or_Unique, true), get_non_missing_type_of_symbol(c, prop))
		}
	}
	type_declaration := symbol != nil ? symbol.value_declaration : nil
	if type_declaration != nil && ast.is_class_like(type_declaration) {
		for member in ast.nodes(type_declaration.data.(ast.Class_Like).members) {
			if (!is_static_index && !ast.is_static(member) || is_static_index && ast.is_static(member)) && !has_bindable_name(c, member) {
				s := get_symbol_of_declaration(c, member)
				name := ast.node_name(member)
				if name == nil || name.kind != .Computed_Property_Name { continue }
				check_index_constraint_for_property(c, type, s, get_type_of_expression(c, ast.expression_of(name)), get_non_missing_type_of_symbol(c, s))
			}
		}
	}
	if len(index_infos) > 1 {
		for info in index_infos { check_index_constraint_for_index_signature(c, type, info) }
	}
}

@(private = "file")
is_local_to :: proc(c: ^Checker, decl: ^Node, type: ^Type) -> bool {
	return decl != nil && get_parent_of_symbol(c, get_symbol_of_declaration(c, decl)) == type.symbol
}

check_index_constraint_for_property :: proc(c: ^Checker, type: ^Type, prop: ^Symbol, prop_name_type: ^Type, prop_type: ^Type) {
	declaration := prop.value_declaration
	name := declaration != nil ? ast.get_name_of_declaration(declaration) : nil
	if name != nil && name.kind == .Private_Identifier { return }
	index_infos := get_applicable_index_infos(c, type, prop_name_type)
	interface_declaration := get_object_flags(type) & OF_Interface != 0 ? get_declaration_of_kind(type.symbol, .Interface_Declaration) : nil
	prop_declaration: ^Node
	if declaration != nil && declaration.kind == .Binary_Expression || name != nil && name.kind == .Computed_Property_Name { prop_declaration = declaration }
	local_prop_declaration := get_parent_of_symbol(c, prop) == type.symbol ? declaration : nil
	for info in index_infos {
		local_index_declaration := is_local_to(c, info.declaration, type) ? info.declaration : nil
		error_node := local_prop_declaration
		if error_node == nil { error_node = local_index_declaration }
		if error_node == nil && interface_declaration != nil {
			found := false
			for base in get_base_types(c, type) {
				if get_property_of_object_type(c, base, prop.escaped_name) != nil && get_index_type_of_type(c, base, info.key_type) != nil { found = true; break }
			}
			if !found { error_node = interface_declaration }
		}
		if error_node != nil && !is_type_assignable_to(c, prop_type, info.type) {
			d := create_error(c, error_node, diag.Property_0_of_type_1_is_not_assignable_to_2_index_type_3, symbol_to_string(c, prop), type_to_string(c, prop_type), type_to_string(c, info.key_type), type_to_string(c, info.type))
			if prop_declaration != nil && error_node != prop_declaration {
				add_related_info(d, create_diagnostic_for_node(c, prop_declaration, diag._0_is_declared_here, symbol_to_string(c, prop)))
			}
			diagnostic_collection_add(&c.diagnostics, d)
		}
	}
}

check_index_constraint_for_index_signature :: proc(c: ^Checker, type: ^Type, check_info: ^Index_Info) {
	declaration := check_info.declaration
	index_infos := get_applicable_index_infos(c, type, check_info.key_type)
	interface_declaration := get_object_flags(type) & OF_Interface != 0 ? get_declaration_of_kind(type.symbol, .Interface_Declaration) : nil
	local_check_declaration := is_local_to(c, declaration, type) ? declaration : nil
	for info in index_infos {
		if info == check_info { continue }
		local_index_declaration := is_local_to(c, info.declaration, type) ? info.declaration : nil
		error_node := local_check_declaration
		if error_node == nil { error_node = local_index_declaration }
		if error_node == nil && interface_declaration != nil {
			found := false
			for base in get_base_types(c, type) {
				if get_index_info_of_type(c, base, check_info.key_type) != nil && get_index_type_of_type(c, base, info.key_type) != nil { found = true; break }
			}
			if !found { error_node = interface_declaration }
		}
		if error_node != nil && !is_type_assignable_to(c, check_info.type, info.type) {
			error(c, error_node, diag._0_index_type_1_is_not_assignable_to_2_index_type_3, type_to_string(c, check_info.key_type), type_to_string(c, check_info.type), type_to_string(c, info.key_type), type_to_string(c, info.type))
		}
	}
}

check_type_name_is_reserved :: proc(c: ^Checker, name: ^Node, message: Message) {
	if name == nil || name.kind != .Identifier { return }
	switch ast.identifier_text(name) {
	case "any", "unknown", "never", "number", "bigint", "boolean", "string", "symbol", "void", "object", "undefined":
		error(c, name, message, ast.identifier_text(name))
	}
}

check_class_name_collision_with_object :: proc(c: ^Checker, name: ^Node) {
	if c.language_version >= .ES5 && ast.identifier_text(name) == "Object" && get_emit_module_format_of_file(c, ast.get_source_file_of_node(name)) < .ES2015 {
		error(c, name, diag.Class_name_cannot_be_Object_when_targeting_ES5_and_above_with_module_0, fmt.tprint(c.module_kind))
	}
}

@(private = "file")
Type_Params_Ctx :: struct {
	decls:        []^Node,
	seen_default: bool,
}

@(private = "file")
Type_Param_Item :: struct {
	ctx:   ^Type_Params_Ctx,
	index: int,
}

check_type_parameters :: proc(c: ^Checker, type_parameter_declarations: []^Node) {
	if len(type_parameter_declarations) == 0 { return }
	ctx := new(Type_Params_Ctx, c.allocator)
	ctx.decls = type_parameter_declarations
	for node, i in type_parameter_declarations {
		check_type_parameter(c, node)
		item := new(Type_Param_Item, c.allocator)
		item^ = {ctx, i}
		add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
			item := cast(^Type_Param_Item)data
			decls := item.ctx.decls
			i := item.index
			node := decls[i]
			tp := node.data.(ast.Type_Parameter)
			if tp.default_ != nil {
				item.ctx.seen_default = true
				check_type_parameters_not_referenced(c, tp.default_, decls, i)
			} else if item.ctx.seen_default {
				error(c, node, diag.Required_type_parameters_may_not_follow_optional_type_parameters)
			}
			for j in 0 ..< i {
				if decls[j].symbol == node.symbol {
					error(c, tp.name, diag.Duplicate_identifier_0, declaration_name_to_string(tp.name))
				}
			}
		}, item)
	}
}

@(private = "file")
Not_Referenced_Ctx :: struct {
	c:               ^Checker,
	type_parameters: []^Node,
	index:           int,
}

@(private = "file")
not_referenced_visit :: proc(node: ^Node, user: rawptr) -> bool {
	ctx := cast(^Not_Referenced_Ctx)user
	c := ctx.c
	if node.kind == .Type_Reference {
		type := get_type_from_type_reference(c, node)
		if type.flags & TF_Type_Parameter != 0 {
			for i in ctx.index ..< len(ctx.type_parameters) {
				if type.symbol == get_symbol_of_declaration(c, ctx.type_parameters[i]) {
					error(c, node, diag.Type_parameter_defaults_can_only_reference_previously_declared_type_parameters)
				}
			}
		}
	}
	ast.for_each_child(node, not_referenced_visit, user)
	return false
}

check_type_parameters_not_referenced :: proc(c: ^Checker, root: ^Node, type_parameters: []^Node, index: int) {
	ctx := Not_Referenced_Ctx{c, type_parameters, index}
	not_referenced_visit(root, &ctx)
}

get_class_or_interface_declarations_of_symbol :: proc(symbol: ^Symbol) -> []^Node {
	result := make([dynamic]^Node, context.temp_allocator)
	for d in symbol.declarations {
		if d.kind == .Class_Declaration || d.kind == .Interface_Declaration { append(&result, d) }
	}
	return result[:]
}

check_type_parameter_lists_identical :: proc(c: ^Checker, symbol: ^Symbol) {
	if len(symbol.declarations) == 1 { return }
	links := get_symbol_links(c, symbol)
	if links.type_parameters_checked { return }
	links.type_parameters_checked = true
	declarations := get_class_or_interface_declarations_of_symbol(symbol)
	if len(declarations) <= 1 { return }
	type := get_declared_type_of_symbol(c, symbol)
	if !are_type_parameters_identical(c, declarations, iface(type).local_type_parameters, get_effective_type_parameter_declarations) {
		name := symbol_to_string(c, symbol)
		for declaration in declarations {
			error(c, ast.node_name(declaration), diag.All_declarations_of_0_must_have_identical_type_parameters, name)
		}
	}
}

are_type_parameters_identical :: proc(c: ^Checker, declarations: []^Node, target_parameters: []^Type, get_type_parameter_declarations: proc(node: ^Node) -> []^Node) -> bool {
	max_type_argument_count := len(target_parameters)
	min_type_argument_count := get_min_type_argument_count(c, target_parameters)
	for declaration in declarations {
		source_parameters := get_type_parameter_declarations(declaration)
		num_type_parameters := len(source_parameters)
		if num_type_parameters < min_type_argument_count || num_type_parameters > max_type_argument_count { return false }
		for i in 0 ..< num_type_parameters {
			source := source_parameters[i]
			target := target_parameters[i]
			stp := source.data.(ast.Type_Parameter)
			if escaped_text_of(stp.name) != target.symbol.escaped_name { return false }
			constraint := get_effective_constraint_of_type_parameter(source)
			source_constraint := constraint != nil ? get_type_from_type_node(c, constraint) : nil
			target_constraint := get_constraint_of_type_parameter(c, target)
			if source_constraint != nil && target_constraint != nil && !is_type_identical_to(c, source_constraint, target_constraint) { return false }
			source_default := stp.default_ != nil ? get_type_from_type_node(c, stp.default_) : nil
			target_default := get_default_from_type_parameter(c, target)
			if source_default != nil && target_default != nil && !is_type_identical_to(c, source_default, target_default) { return false }
		}
	}
	return true
}

// ---------------------------------------------------------------------------
// Classes

check_class_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	check_class_like_declaration(c, node)
	check_node_deferred(c, node)
	check_class_expression_external_helpers(c, node)
	return get_type_of_symbol(c, get_symbol_of_declaration(c, node))
}

check_class_expression_deferred :: proc(c: ^Checker, node: ^Node) {
	for m in ast.nodes(node.data.(ast.Class_Like).members) { check_source_element(c, m) }
	register_for_unused_identifiers_check(c, node)
}

check_class_declaration :: proc(c: ^Checker, node: ^Node) {
	cl := node.data.(ast.Class_Like)
	first_decorator: ^Node
	for m in ast.nodes(cl.modifiers) { if m.kind == .Decorator { first_decorator = m; break } }
	if c.legacy_decorators && first_decorator != nil {
		for p in ast.nodes(cl.members) {
			if ast.has_syntactic_modifier(p, .Static) && ast.is_private_identifier_class_element_declaration(p) {
				grammar_error_on_node(c, first_decorator, diag.Class_decorators_can_t_be_used_with_static_private_identifier_Consider_removing_the_experimental_decorator)
				break
			}
		}
	}
	if cl.name == nil && !ast.has_syntactic_modifier(node, .Default) {
		grammar_error_on_first_token(c, node, diag.A_class_declaration_without_the_default_modifier_must_have_a_name)
	}
	check_class_like_declaration(c, node)
	for m in ast.nodes(cl.members) { check_source_element(c, m) }
	register_for_unused_identifiers_check(c, node)
}

@(private = "file")
Class_Base_Ctx :: struct {
	node:           ^Node,
	type:           ^Type,
	type_with_this: ^Type,
	static_type:    ^Type,
	base_type_node: ^Node,
	base_types:     []^Type,
}

@(private = "file")
Implements_Ctx :: struct {
	node:           ^Node,
	type:           ^Type,
	type_with_this: ^Type,
	type_ref_node:  ^Node,
}

check_class_like_declaration :: proc(c: ^Checker, node: ^Node) {
	cl := node.data.(ast.Class_Like)
	check_grammar_class_like_declaration(c, node)
	check_decorators(c, node)
	check_collisions_for_declaration_name(c, node, cl.name)
	check_type_parameters(c, get_effective_type_parameter_declarations(node))
	check_exports_on_merged_declarations(c, node)
	symbol := get_symbol_of_declaration(c, node)
	type := get_declared_type_of_symbol(c, symbol)
	type_with_this := get_type_with_this_argument(c, type)
	static_type := get_type_of_symbol(c, symbol)
	check_type_parameter_lists_identical(c, symbol)
	check_function_or_constructor_symbol(c, symbol)
	check_class_for_duplicate_declarations(c, node)
	if .Ambient not_in node.flags {
		check_class_for_static_property_name_conflicts(c, node)
	}
	base_type_node := get_effective_base_type_node(node)
	if base_type_node != nil {
		bt := base_type_node.data.(ast.Type_Reference)
		for t in ast.nodes(bt.type_arguments) { check_source_element(c, t) }
		if c.language_version < .ES2015 { check_external_emit_helpers(c, base_type_node.parent, EEH_Extends) }
		extends_node := get_class_extends_heritage_element(node)
		if extends_node != nil && extends_node != base_type_node {
			check_expression(c, extends_node.data.(ast.Type_Reference).name)
		}
		base_types := get_base_types(c, type)
		if len(base_types) > 0 {
			ctx := new(Class_Base_Ctx, c.allocator)
			ctx^ = {node, type, type_with_this, static_type, base_type_node, base_types}
			add_lazy_diagnostic(c, check_class_base_diagnostics, ctx)
		}
	}
	check_members_for_override_modifier(c, node, type, type_with_this, static_type)
	for type_ref_node in get_effective_implements_type_nodes(node) {
		expr := type_ref_node.data.(ast.Type_Reference).name
		if !ast.is_entity_name_expression(expr) || ast.is_optional_chain(expr) {
			error(c, expr, diag.A_class_can_only_implement_an_identifier_Slashqualified_name_with_optional_type_arguments)
		}
		check_type_reference_node(c, type_ref_node)
		ictx := new(Implements_Ctx, c.allocator)
		ictx^ = {node, type, type_with_this, type_ref_node}
		add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
			ctx := cast(^Implements_Ctx)data
			t := get_reduced_type(c, get_type_from_type_node(c, ctx.type_ref_node))
			if is_error_type(c, t) { return }
			if is_valid_base_type(c, t) {
				generic_diag := t.symbol != nil && .Class in t.symbol.flags ? diag.Class_0_incorrectly_implements_class_1_Did_you_mean_to_extend_1_and_inherit_its_members_as_a_subclass : diag.Class_0_incorrectly_implements_interface_1
				base_with_this := get_type_with_this_argument(c, t, iface(ctx.type).this_type)
				if !check_type_assignable_to(c, ctx.type_with_this, base_with_this, nil) {
					issue_member_specific_error(c, ctx.node, ctx.type_with_this, base_with_this, generic_diag)
				}
			} else {
				error(c, ctx.type_ref_node, diag.A_class_can_only_implement_an_object_type_or_intersection_of_object_types_with_statically_known_members)
			}
		}, ictx)
	}
	ctx2 := new(Class_Base_Ctx, c.allocator)
	ctx2^ = {node = node, type = type, static_type = static_type}
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		ctx := cast(^Class_Base_Ctx)data
		symbol := get_symbol_of_declaration(c, ctx.node)
		check_index_constraints(c, ctx.type, symbol)
		check_index_constraints(c, ctx.static_type, symbol, true)
		check_type_for_duplicate_index_signatures(c, ctx.node)
		check_property_initialization(c, ctx.node)
	}, ctx2)
}

@(private = "file")
check_class_base_diagnostics :: proc(c: ^Checker, data: rawptr) {
	ctx := cast(^Class_Base_Ctx)data
	node := ctx.node
	type := ctx.type
	base_type_node := ctx.base_type_node
	bt := base_type_node.data.(ast.Type_Reference)
	base_type := ctx.base_types[0]
	base_constructor_type := get_base_constructor_type_of_class(c, type)
	static_base_type := get_apparent_type(c, base_constructor_type)
	check_base_type_accessibility(c, static_base_type, base_type_node)
	check_source_element(c, bt.name)
	type_args := ast.nodes(bt.type_arguments)
	if len(type_args) > 0 {
		for t in type_args { check_source_element(c, t) }
		for constructor in get_constructors_for_type_arguments(c, static_base_type, type_args, base_type_node) {
			if !check_type_argument_constraints(c, base_type_node, constructor.type_parameters) { break }
		}
	}
	name_or_node := node.data.(ast.Class_Like).name
	if name_or_node == nil { name_or_node = node }
	base_with_this := get_type_with_this_argument(c, base_type, iface(type).this_type)
	if !check_type_assignable_to(c, ctx.type_with_this, base_with_this, nil) {
		issue_member_specific_error(c, node, ctx.type_with_this, base_with_this, diag.Class_0_incorrectly_extends_base_class_1)
	} else {
		check_type_assignable_to(c, ctx.static_type, get_type_without_signatures(c, static_base_type), name_or_node, diag.Class_static_side_0_incorrectly_extends_base_class_static_side_1)
	}
	if base_constructor_type.flags & TF_Type_Variable != 0 {
		if !is_mixin_constructor_type(c, ctx.static_type) {
			error(c, name_or_node, diag.A_mixin_class_must_have_a_constructor_with_a_single_rest_parameter_of_type_any)
		} else {
			construct_signatures := get_signatures_of_type(c, base_constructor_type, .Construct)
			for s in construct_signatures {
				if s.flags & SIGF_Abstract != 0 && !ast.has_syntactic_modifier(node, .Abstract) {
					error(c, name_or_node, diag.A_mixin_class_that_extends_from_a_type_variable_containing_an_abstract_construct_signature_must_also_be_declared_abstract)
					break
				}
			}
		}
	}
	if !(static_base_type.symbol != nil && .Class in static_base_type.symbol.flags) && base_constructor_type.flags & TF_Type_Variable == 0 {
		constructors := get_instantiated_constructors_for_type_arguments(c, static_base_type, type_args, base_type_node)
		for sig in constructors {
			if !is_js_constructor(c, sig.declaration) && !is_type_identical_to(c, get_return_type_of_signature(c, sig), base_type) {
				error(c, bt.name, diag.Base_constructors_must_all_have_the_same_return_type)
				break
			}
		}
	}
	check_kinds_of_property_member_overrides(c, type, base_type)
}

has_ambient_modifier :: proc(node: ^Node) -> bool { return ast.has_syntactic_modifier(node, .Ambient) }
has_override_modifier :: proc(node: ^Node) -> bool { return .Override in ast.get_effective_modifier_flags(node) }
has_abstract_modifier :: proc(node: ^Node) -> bool { return ast.has_syntactic_modifier(node, .Abstract) }

Member_Override_Status :: enum u8 { Ok, Needs_Override, Has_Invalid_Override }

check_members_for_override_modifier :: proc(c: ^Checker, node: ^Node, type: ^Type, type_with_this: ^Type, static_type: ^Type) {
	base_type_node := get_effective_base_type_node(node)
	base_types := base_type_node != nil ? get_base_types(c, type) : nil
	base_with_this := len(base_types) > 0 ? get_type_with_this_argument(c, base_types[0], iface(type).this_type) : nil
	base_static_type := get_base_constructor_type_of_class(c, type)
	for member in ast.nodes(node.data.(ast.Class_Like).members) {
		if has_ambient_modifier(member) { continue }
		if member.kind == .Constructor {
			for param in ast.nodes(ast.parameters_of(member)) {
				if ast.is_parameter_property_declaration(param, member) {
					check_existing_member_for_override_modifier(c, node, static_type, base_static_type, base_with_this, type, type_with_this, param, true)
				}
			}
		}
		check_existing_member_for_override_modifier(c, node, static_type, base_static_type, base_with_this, type, type_with_this, member, false)
	}
}

check_existing_member_for_override_modifier :: proc(c: ^Checker, node: ^Node, static_type, base_static_type, base_with_this, type, type_with_this: ^Type, member: ^Node, member_is_parameter_property: bool, report_errors := true) -> Member_Override_Status {
	name := ast.node_name(member)
	declared_prop: ^Symbol
	if name != nil { declared_prop = get_symbol_at_location(c, name) }
	if declared_prop == nil { declared_prop = get_symbol_at_location(c, member) }
	if declared_prop == nil { return .Ok }
	return check_member_for_override_modifier(c, node, static_type, base_static_type, base_with_this, type, type_with_this,
		has_override_modifier(member), has_abstract_modifier(member), ast.is_static(member), member_is_parameter_property, declared_prop, report_errors ? member : nil)
}

check_member_for_override_modifier :: proc(c: ^Checker, node: ^Node, static_type, base_static_type, base_with_this, type, type_with_this: ^Type,
	member_has_override_modifier, member_has_abstract_modifier, member_is_static, member_is_parameter_property: bool, member: ^Symbol, error_node: ^Node) -> Member_Override_Status {
	is_js := ast.is_in_js_file(node)
	node_in_ambient_context := .Ambient in node.flags
	if member_has_override_modifier && member.value_declaration != nil && ast.is_class_element(member.value_declaration) {
		vname := ast.node_name(member.value_declaration)
		if vname != nil && is_non_bindable_dynamic_name(c, vname) {
			error(c, error_node, is_js ? diag.This_member_cannot_have_a_JSDoc_comment_with_an_override_tag_because_its_name_is_dynamic : diag.This_member_cannot_have_an_override_modifier_because_its_name_is_dynamic)
			return .Has_Invalid_Override
		}
	}
	no_implicit_override := c.options.no_implicit_override.? or_else false
	if base_with_this != nil && (member_has_override_modifier || no_implicit_override) {
		this_type := member_is_static ? static_type : type_with_this
		base_type := member_is_static ? base_static_type : base_with_this
		prop := get_property_of_type(c, this_type, member.escaped_name)
		base_prop := get_property_of_type(c, base_type, member.escaped_name)
		base_class_name := type_to_string(c, base_with_this)
		if prop != nil && base_prop == nil && member_has_override_modifier {
			if error_node != nil {
				suggestion := get_suggested_symbol_for_nonexistent_class_member(c, ast.symbol_name(member), base_type)
				if suggestion != nil {
					error(c, error_node, is_js ? diag.This_member_cannot_have_a_JSDoc_comment_with_an_override_tag_because_it_is_not_declared_in_the_base_class_0_Did_you_mean_1 : diag.This_member_cannot_have_an_override_modifier_because_it_is_not_declared_in_the_base_class_0_Did_you_mean_1, base_class_name, symbol_to_string(c, suggestion))
				} else {
					error(c, error_node, is_js ? diag.This_member_cannot_have_a_JSDoc_comment_with_an_override_tag_because_it_is_not_declared_in_the_base_class_0 : diag.This_member_cannot_have_an_override_modifier_because_it_is_not_declared_in_the_base_class_0, base_class_name)
				}
			}
			return .Has_Invalid_Override
		} else if prop != nil && base_prop != nil && len(base_prop.declarations) > 0 && no_implicit_override && !node_in_ambient_context {
			base_has_abstract := false
			for d in base_prop.declarations { if has_abstract_modifier(d) { base_has_abstract = true; break } }
			if member_has_override_modifier { return .Ok }
			if !base_has_abstract {
				if error_node != nil {
					m: Message
					if member_is_parameter_property {
						m = is_js ? diag.This_parameter_property_must_have_a_JSDoc_comment_with_an_override_tag_because_it_overrides_a_member_in_the_base_class_0 : diag.This_parameter_property_must_have_an_override_modifier_because_it_overrides_a_member_in_base_class_0
					} else {
						m = is_js ? diag.This_member_must_have_a_JSDoc_comment_with_an_override_tag_because_it_overrides_a_member_in_the_base_class_0 : diag.This_member_must_have_an_override_modifier_because_it_overrides_a_member_in_the_base_class_0
					}
					error(c, error_node, m, base_class_name)
				}
				return .Needs_Override
			} else if member_has_abstract_modifier && base_has_abstract {
				if error_node != nil {
					error(c, error_node, diag.This_member_must_have_an_override_modifier_because_it_overrides_an_abstract_method_that_is_declared_in_the_base_class_0, base_class_name)
				}
				return .Needs_Override
			}
		}
	} else if member_has_override_modifier {
		if error_node != nil {
			class_name := type_to_string(c, type)
			error(c, error_node, is_js ? diag.This_member_cannot_have_a_JSDoc_comment_with_an_override_tag_because_its_containing_class_0_does_not_extend_another_class : diag.This_member_cannot_have_an_override_modifier_because_its_containing_class_0_does_not_extend_another_class, class_name)
		}
		return .Has_Invalid_Override
	}
	return .Ok
}

@(private = "file")
Root_Chain_Ctx :: struct { c: ^Checker, prop: ^Symbol, type_with_this, base_with_this: ^Type }

issue_member_specific_error :: proc(c: ^Checker, node: ^Node, type_with_this: ^Type, base_with_this: ^Type, broad_diag: Message) {
	issued_member_error := false
	for member in ast.nodes(node.data.(ast.Class_Like).members) {
		if ast.is_static(member) { continue }
		name := ast.node_name(member)
		declared_prop: ^Symbol
		if name != nil { declared_prop = get_symbol_at_location(c, name) }
		if declared_prop == nil { declared_prop = get_symbol_at_location(c, member) }
		if declared_prop == nil { continue }
		prop := get_property_of_type(c, type_with_this, declared_prop.escaped_name)
		base_prop := get_property_of_type(c, base_with_this, declared_prop.escaped_name)
		if prop != nil && base_prop != nil {
			rc := new(Root_Chain_Ctx, context.temp_allocator)
			rc^ = {c, declared_prop, type_with_this, base_with_this}
			thunk := Message_Chain_Thunk{func = proc(c: ^Checker, data: rawptr) -> ^Message_Chain {
				rc := cast(^Root_Chain_Ctx)data
				return chain_diagnostic_messages(c, nil, diag.Property_0_in_type_1_is_not_assignable_to_the_same_property_in_base_type_2, symbol_to_string(c, rc.prop), type_to_string(c, rc.type_with_this), type_to_string(c, rc.base_with_this))
			}, data = rc}
			if !check_type_assignable_to(c, get_type_of_symbol(c, prop), get_type_of_symbol(c, base_prop), name != nil ? name : member, nil, &thunk) {
				issued_member_error = true
			}
		}
	}
	if !issued_member_error {
		n := node.data.(ast.Class_Like).name
		check_type_assignable_to(c, type_with_this, base_with_this, n != nil ? n : node, broad_diag)
	}
}

check_base_type_accessibility :: proc(c: ^Checker, type: ^Type, node: ^Node) {
	signatures := get_signatures_of_type(c, type, .Construct)
	if len(signatures) > 0 {
		declaration := signatures[0].declaration
		if declaration != nil && .Private in ast.get_effective_modifier_flags(declaration) {
			type_class_declaration := get_class_like_declaration_of_symbol(type.symbol)
			if !is_node_within_class(node, type_class_declaration) {
				error(c, node, diag.Cannot_extend_a_class_0_Class_constructor_is_marked_as_private, get_fully_qualified_name(c, type.symbol))
			}
		}
	}
}

@(private = "file")
Member_Info :: struct {
	decl:              ^Node,
	missed_properties: [dynamic]string,
	base_type_name:    string,
	type_name:         string,
}

check_kinds_of_property_member_overrides :: proc(c: ^Checker, type: ^Type, base_type: ^Type) {
	base_properties := get_properties_of_type(c, base_type)
	not_implemented := make([dynamic]Member_Info, context.temp_allocator)
	base_property_check: for base_property in base_properties {
		base := get_target_symbol(c, base_property)
		if .Prototype in base.flags { continue }
		base_symbol := get_property_of_object_type(c, type, base.escaped_name)
		if base_symbol == nil { continue }
		derived := get_target_symbol(c, base_symbol)
		base_declaration_flags := get_declaration_modifier_flags_from_symbol(c, base)
		if derived == base {
			derived_class_decl := get_class_like_declaration_of_symbol(type.symbol)
			if .Abstract in base_declaration_flags && (derived_class_decl == nil || !ast.has_syntactic_modifier(derived_class_decl, .Abstract)) {
				for other_base_type in get_base_types(c, type) {
					if other_base_type == base_type { continue }
					bs := get_property_of_object_type(c, other_base_type, base.escaped_name)
					derived_elsewhere := bs != nil ? get_target_symbol(c, bs) : nil
					if derived_elsewhere != nil && derived_elsewhere != base { continue base_property_check }
				}
				base_type_name := type_to_string(c, base_type)
				type_name := type_to_string(c, type)
				base_property_name := symbol_to_string(c, base_property)
				found := false
				for &mi in not_implemented {
					if mi.decl == derived_class_decl {
						append(&mi.missed_properties, base_property_name)
						mi.base_type_name = base_type_name
						mi.type_name = type_name
						found = true
						break
					}
				}
				if !found {
					mi := Member_Info{decl = derived_class_decl, base_type_name = base_type_name, type_name = type_name, missed_properties = make([dynamic]string, context.temp_allocator)}
					append(&mi.missed_properties, base_property_name)
					append(&not_implemented, mi)
				}
			}
		} else {
			derived_declaration_flags := get_declaration_modifier_flags_from_symbol(c, derived)
			if .Private in base_declaration_flags || .Private in derived_declaration_flags { continue }
			error_message: Message
			base_property_flags := base.flags & ast.SYMBOL_PROPERTY_OR_ACCESSOR
			derived_property_flags := derived.flags & ast.SYMBOL_PROPERTY_OR_ACCESSOR
			if base_property_flags != {} && derived_property_flags != {} {
				abstract_or_interface: bool
				if get_check_flags(base) & CF_Synthetic != 0 {
					for d in base.declarations { if is_property_abstract_or_interface(d, base_declaration_flags) { abstract_or_interface = true; break } }
				} else {
					abstract_or_interface = true
					for d in base.declarations { if !is_property_abstract_or_interface(d, base_declaration_flags) { abstract_or_interface = false; break } }
				}
				if abstract_or_interface || get_check_flags(base) & CF_Mapped != 0 || derived.value_declaration != nil && derived.value_declaration.kind == .Binary_Expression {
					continue
				}
				overridden_instance_property := base_property_flags != {.Property} && derived_property_flags == {.Property}
				overridden_instance_accessor := base_property_flags == {.Property} && derived_property_flags != {.Property}
				dname := ast.get_name_of_declaration(derived.value_declaration)
				if dname == nil { dname = derived.value_declaration }
				if overridden_instance_property || overridden_instance_accessor {
					m := overridden_instance_property ? diag._0_is_defined_as_an_accessor_in_class_1_but_is_overridden_here_in_2_as_an_instance_property : diag._0_is_defined_as_a_property_in_class_1_but_is_overridden_here_in_2_as_an_accessor
					error(c, dname, m, symbol_to_string(c, base), type_to_string(c, base_type), type_to_string(c, type))
				} else if c.use_define_for_class_fields {
					uninitialized: ^Node
					for d in derived.declarations {
						if d.kind == .Property_Declaration && d.data.(ast.Variable_Like).initializer == nil { uninitialized = d; break }
					}
					any_ambient := false
					for d in derived.declarations { if .Ambient in d.flags { any_ambient = true; break } }
					if uninitialized != nil && .Transient not_in derived.flags && .Abstract not_in base_declaration_flags && .Abstract not_in derived_declaration_flags && !any_ambient {
						constructor := find_constructor_declaration(get_class_like_declaration_of_symbol(type.symbol))
						uv := uninitialized.data.(ast.Variable_Like)
						prop_name := uv.name
						if uv.exclamation_token != nil || constructor == nil || prop_name.kind != .Identifier || !c.strict_null_checks || !is_property_initialized_in_constructor(c, prop_name, type, constructor) {
							error(c, dname, diag.Property_0_will_overwrite_the_base_property_in_1_If_this_is_intentional_add_an_initializer_Otherwise_add_a_declare_modifier_or_remove_the_redundant_declaration, symbol_to_string(c, base), type_to_string(c, base_type))
						}
					}
				}
				continue
			} else if is_prototype_property(c, base) {
				if is_prototype_property(c, derived) || .Property in derived.flags { continue }
				error_message = diag.Class_0_defines_instance_member_function_1_but_extended_class_2_defines_it_as_instance_member_accessor
			} else if base.flags & ast.SYMBOL_ACCESSOR != {} {
				error_message = diag.Class_0_defines_instance_member_accessor_1_but_extended_class_2_defines_it_as_instance_member_function
			} else {
				error_message = diag.Class_0_defines_instance_member_property_1_but_extended_class_2_defines_it_as_instance_member_function
			}
			dname := ast.get_name_of_declaration(derived.value_declaration)
			if dname == nil { dname = derived.value_declaration }
			error(c, dname, error_message, type_to_string(c, base_type), symbol_to_string(c, base), type_to_string(c, type))
		}
	}
	for mi in not_implemented {
		error_node := mi.decl
		is_expr := error_node != nil && error_node.kind == .Class_Expression
		n := len(mi.missed_properties)
		if n == 1 {
			if is_expr {
				error(c, error_node, diag.Non_abstract_class_expression_does_not_implement_inherited_abstract_member_0_from_class_1, mi.missed_properties[0], mi.base_type_name)
			} else {
				error(c, error_node, diag.Non_abstract_class_0_does_not_implement_inherited_abstract_member_1_from_class_2, mi.type_name, mi.missed_properties[0], mi.base_type_name)
			}
		} else if n > 5 {
			missed := quote_join(mi.missed_properties[:4])
			remaining := itoa(n - 4)
			if is_expr {
				error(c, error_node, diag.Non_abstract_class_expression_is_missing_implementations_for_the_following_members_of_0_Colon_1_and_2_more, mi.base_type_name, missed, remaining)
			} else {
				error(c, error_node, diag.Non_abstract_class_0_is_missing_implementations_for_the_following_members_of_1_Colon_2_and_3_more, mi.type_name, mi.base_type_name, missed, remaining)
			}
		} else {
			missed := quote_join(mi.missed_properties[:])
			if is_expr {
				error(c, error_node, diag.Non_abstract_class_expression_is_missing_implementations_for_the_following_members_of_0_Colon_1, mi.base_type_name, missed)
			} else {
				error(c, error_node, diag.Non_abstract_class_0_is_missing_implementations_for_the_following_members_of_1_Colon_2, mi.type_name, mi.base_type_name, missed)
			}
		}
	}
}

@(private = "file")
quote_join :: proc(items: []string) -> string {
	b := strings.builder_make(context.temp_allocator)
	for s, i in items {
		if i > 0 { strings.write_string(&b, ", ") }
		strings.write_byte(&b, '\'')
		strings.write_string(&b, s)
		strings.write_byte(&b, '\'')
	}
	return strings.to_string(b)
}

is_property_abstract_or_interface :: proc(declaration: ^Node, base_declaration_flags: ast.Modifier_Flags) -> bool {
	return .Abstract in base_declaration_flags && (declaration.kind != .Property_Declaration || declaration.data.(ast.Variable_Like).initializer == nil) ||
		declaration.parent != nil && declaration.parent.kind == .Interface_Declaration
}

check_inherited_properties_are_identical :: proc(c: ^Checker, type: ^Type, type_node: ^Node) -> bool {
	base_types := get_base_types(c, type)
	if len(base_types) < 2 { return true }
	Info :: struct { prop: ^Symbol, containing_type: ^Type }
	seen := make(map[string]Info, 16, context.temp_allocator)
	for p in iface(resolve_declared_members(c, type)).declared_properties {
		seen[p.escaped_name] = {p, type}
	}
	ok := true
	for base in base_types {
		properties := get_properties_of_type(c, get_type_with_this_argument(c, base, iface(type).this_type))
		for prop in properties {
			existing, found := seen[prop.escaped_name]
			if !found {
				seen[prop.escaped_name] = {prop, base}
			} else {
				is_inherited_property := existing.containing_type != type
				if is_inherited_property && !is_property_identical_to(c, existing.prop, prop) {
					ok = false
					type_name1 := type_to_string(c, existing.containing_type)
					type_name2 := type_to_string(c, base)
					error_info := chain_diagnostic_messages(c, nil, diag.Named_property_0_of_types_1_and_2_are_not_identical, symbol_to_string(c, prop), type_name1, type_name2)
					error_info = chain_diagnostic_messages(c, error_info, diag.Interface_0_cannot_simultaneously_extend_types_1_and_2, type_to_string(c, type), type_name1, type_name2)
					diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node_from_message_chain(c, ast.get_source_file_of_node(type_node), type_node, error_info))
				}
			}
		}
	}
	return ok
}

check_property_initialization :: proc(c: ^Checker, node: ^Node) {
	if !c.strict_null_checks || !c.strict_property_initialization || .Ambient in node.flags { return }
	constructor := find_constructor_declaration(node)
	for member in ast.nodes(node.data.(ast.Class_Like).members) {
		if .Ambient in ast.get_effective_modifier_flags(member) { continue }
		if !ast.is_static(member) && is_property_without_initializer(member) {
			prop_name := member.data.(ast.Variable_Like).name
			if prop_name.kind == .Identifier || prop_name.kind == .Private_Identifier || prop_name.kind == .Computed_Property_Name {
				type := get_type_of_symbol(c, get_symbol_of_declaration(c, member))
				if !(type.flags & TF_Any_Or_Unknown != 0 || contains_undefined_type(type)) {
					if constructor == nil || !is_property_initialized_in_constructor(c, prop_name, type, constructor) {
						error(c, prop_name, diag.Property_0_has_no_initializer_and_is_not_definitely_assigned_in_the_constructor, declaration_name_to_string(prop_name))
					}
				}
			}
		}
	}
}

is_property_initialized_in_constructor :: proc(c: ^Checker, prop_name: ^Node, prop_type: ^Type, constructor: ^Node) -> bool {
	this_node := new_synthetic_node(c, .This_Keyword, ast.Literal{})
	reference: ^Node
	if prop_name.kind == .Computed_Property_Name {
		reference = new_synthetic_node(c, .Element_Access_Expression, ast.Access{expression = this_node, name = ast.expression_of(prop_name)})
	} else {
		reference = new_synthetic_node(c, .Property_Access_Expression, ast.Access{expression = this_node, name = prop_name})
	}
	this_node.parent = reference
	reference.parent = constructor
	flow_node := constructor.data.(ast.Function_Like).return_flow_node
	reference.flow_node = flow_node
	flow_type := get_flow_type_of_reference(c, reference, prop_type, get_optional_type(c, prop_type), nil, flow_node)
	return !contains_undefined_type(flow_type)
}

// ---------------------------------------------------------------------------
// Interfaces and type aliases

check_interface_declaration :: proc(c: ^Checker, node: ^Node) {
	cl := node.data.(ast.Class_Like)
	if !check_grammar_modifiers(c, node) { check_grammar_interface_declaration(c, node) }
	if !allow_block_declarations(node.parent) {
		grammar_error_on_node(c, node, diag._0_declarations_can_only_be_declared_inside_a_block, "interface")
	}
	check_type_parameters(c, ast.nodes(cl.type_parameters))
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		node := cast(^Node)data
		check_type_name_is_reserved(c, node.data.(ast.Class_Like).name, diag.Interface_name_cannot_be_0)
		check_exports_on_merged_declarations(c, node)
		symbol := get_symbol_of_declaration(c, node)
		check_type_parameter_lists_identical(c, symbol)
		first_interface_decl := get_declaration_of_kind(symbol, .Interface_Declaration)
		if node == first_interface_decl {
			type := get_declared_type_of_symbol(c, symbol)
			type_with_this := get_type_with_this_argument(c, type)
			name := node.data.(ast.Class_Like).name
			if check_inherited_properties_are_identical(c, type, name) {
				for base_type in get_base_types(c, type) {
					check_type_assignable_to(c, type_with_this, get_type_with_this_argument(c, base_type, iface(type).this_type), name, diag.Interface_0_incorrectly_extends_interface_1)
				}
				check_index_constraints(c, type, symbol)
			}
		}
		check_object_type_for_duplicate_declarations(c, node, node.data.(ast.Class_Like).members)
	}, node)
	for heritage_element in get_interface_base_type_nodes(node) {
		expr := heritage_element.data.(ast.Type_Reference).name
		if !ast.is_entity_name_expression(expr) || ast.is_optional_chain(expr) {
			error(c, expr, diag.An_interface_can_only_extend_an_identifier_Slashqualified_name_with_optional_type_arguments)
		}
		check_type_reference_node(c, heritage_element)
	}
	for m in ast.nodes(cl.members) { check_source_element(c, m) }
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		node := cast(^Node)data
		check_type_for_duplicate_index_signatures(c, node)
		register_for_unused_identifiers_check(c, node)
	}, node)
}

check_type_alias_declaration :: proc(c: ^Checker, node: ^Node) {
	d := node.data.(ast.Declaration)
	check_grammar_modifiers(c, node)
	check_type_name_is_reserved(c, d.name, diag.Type_alias_name_cannot_be_0)
	if !allow_block_declarations(node.parent) {
		grammar_error_on_node(c, node, diag._0_declarations_can_only_be_declared_inside_a_block, "type")
	}
	check_exports_on_merged_declarations(c, node)
	check_type_parameters(c, ast.nodes(d.type_parameters))
	if d.body.kind == .Intrinsic_Keyword {
		type_parameter_count := len(ast.nodes(d.type_parameters))
		name := ast.identifier_text(d.name)
		valid: bool
		if type_parameter_count == 0 {
			valid = name == "BuiltinIteratorReturn"
		} else if type_parameter_count == 1 {
			_, valid = intrinsic_type_kind(name)
		}
		if !valid {
			error(c, d.body, diag.The_intrinsic_keyword_can_only_be_used_to_declare_compiler_provided_intrinsic_types)
		}
	} else {
		check_source_element(c, d.body)
		register_for_unused_identifiers_check(c, node)
	}
}

// ---------------------------------------------------------------------------
// Enums

check_enum_declaration :: proc(c: ^Checker, node: ^Node) {
	add_lazy_diagnostic(c, proc(c: ^Checker, data: rawptr) {
		check_enum_declaration_worker(c, cast(^Node)data)
	}, node)
}

check_enum_declaration_worker :: proc(c: ^Checker, node: ^Node) {
	d := node.data.(ast.Declaration)
	check_grammar_modifiers(c, node)
	check_collisions_for_declaration_name(c, node, d.name)
	check_exports_on_merged_declarations(c, node)
	for m in ast.nodes(d.members) { check_source_element(c, m) }
	if (c.options.erasable_syntax_only.? or_else false) && .Ambient not_in node.flags {
		error(c, node, diag.This_syntax_is_not_allowed_when_erasableSyntaxOnly_is_enabled)
	}
	compute_enum_member_values(c, node)
	enum_symbol := get_symbol_of_declaration(c, node)
	first_declaration := get_declaration_of_kind(enum_symbol, node.kind)
	if node != first_declaration { return }
	if len(enum_symbol.declarations) > 1 {
		enum_is_const := ast.is_enum_const(node)
		for decl in enum_symbol.declarations {
			if decl.kind == .Enum_Declaration && ast.is_enum_const(decl) != enum_is_const {
				error(c, ast.get_name_of_declaration(decl), diag.Enum_declarations_must_all_be_const_or_non_const)
			}
		}
	}
	seen_enum_missing_initial_initializer := false
	for declaration in enum_symbol.declarations {
		if declaration.kind != .Enum_Declaration { continue }
		members := ast.nodes(declaration.data.(ast.Declaration).members)
		if len(members) == 0 { continue }
		first_enum_member := members[0].data.(ast.Variable_Like)
		if first_enum_member.initializer == nil {
			if seen_enum_missing_initial_initializer {
				error(c, first_enum_member.name, diag.In_an_enum_with_multiple_declarations_only_one_declaration_can_omit_an_initializer_for_its_first_enum_element)
			} else {
				seen_enum_missing_initial_initializer = true
			}
		}
	}
}

check_enum_member :: proc(c: ^Checker, node: ^Node) {
	v := node.data.(ast.Variable_Like)
	if v.name.kind == .Private_Identifier {
		error(c, node, diag.An_enum_member_cannot_be_named_with_a_private_identifier)
	}
	if v.initializer != nil { check_expression(c, v.initializer) }
}

get_first_non_ambient_class_or_function_declaration :: proc(symbol: ^Symbol) -> ^Node {
	for declaration in symbol.declarations {
		if (declaration.kind == .Class_Declaration || declaration.kind == .Function_Declaration && ast.body_of(declaration) != nil) && .Ambient not_in declaration.flags {
			return declaration
		}
	}
	return nil
}

in_same_lexical_scope :: proc(node1, node2: ^Node) -> bool {
	container1 := get_enclosing_block_scope_container(node1)
	container2 := get_enclosing_block_scope_container(node2)
	if is_global_source_file(container1) { return is_global_source_file(container2) }
	if is_global_source_file(container2) { return false }
	return container1 == container2
}
