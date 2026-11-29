package checker

// Name resolution: TypeScript's createNameResolver (utilities.ts) and the
// checker callbacks that report unresolved and misused names
// (checker.ts getSymbol .. checkResolvedBlockScopedVariable).

import "../ast"
import "../core"
import diag "../diagnostics"

// resolve_name: TS resolveName / resolveNameHelper.
resolve_name :: proc(c: ^Checker, location: ^Node, name: string, meaning: Symbol_Flags, name_not_found_message: Maybe(Message), is_use: bool, exclude_globals := false, name_arg: ^Node = nil) -> ^Symbol {
	return resolve_name_helper(c, location, name, meaning, name_not_found_message, is_use, exclude_globals, name_arg, false)
}

// resolve_name_for_symbol_suggestion uses the spelling-suggestion lookup.
resolve_name_for_symbol_suggestion :: proc(c: ^Checker, location: ^Node, name: string, meaning: Symbol_Flags) -> ^Symbol {
	return resolve_name_helper(c, location, name, meaning, nil, false, false, nil, true)
}

@(private = "file")
resolver_lookup :: proc(c: ^Checker, for_suggestion: bool, symbols: ^Symbol_Table, name: string, meaning: Symbol_Flags) -> ^Symbol {
	if for_suggestion { return get_suggestion_for_symbol_name_lookup(c, symbols, name, meaning) }
	return get_symbol(c, symbols, name, meaning)
}

resolve_name_helper :: proc(c: ^Checker, location_in: ^Node, name: string, meaning: Symbol_Flags, name_not_found_message: Maybe(Message), is_use: bool, exclude_globals: bool, name_arg: ^Node, for_suggestion: bool) -> ^Symbol {
	location := location_in
	original_location := location
	result: ^Symbol
	last_location: ^Node
	last_self_reference_location: ^Node
	property_with_invalid_initializer: ^Node
	associated_declaration: ^Node
	within_deferred_context := false
	lookup :: resolver_lookup

	loop: for location != nil {
		if name == "const" && is_const_assertion(location) {
			return nil
		}
		if is_module_or_enum_declaration(location) && last_location != nil && ast.node_name(location) == last_location {
			last_location = location
			location = location.parent
		}
		if location.locals != nil && !is_global_source_file(location) {
			result = lookup(c, for_suggestion, location.locals, name, meaning)
			if result != nil {
				use_result := true
				if ast.is_function_like(location) && last_location != nil && last_location != ast.body_of(location) {
					fd := location.data.(ast.Function_Like)
					if meaning & result.flags & ast.SYMBOL_TYPE != {} && last_location.kind != .JSDoc {
						use_result = .Type_Parameter in result.flags ? (.Synthesized in last_location.flags || last_location == fd.type || last_location.kind == .Parameter ||
							last_location.kind == .JSDoc_Parameter_Tag || last_location.kind == .JSDoc_Return_Tag || last_location.kind == .Type_Parameter) : false
					}
					if meaning & result.flags & ast.SYMBOL_VARIABLE != {} {
						if use_outer_variable_scope_in_parameter(c, result, location, last_location) {
							use_result = false
						} else if .Function_Scoped_Variable in result.flags {
							use_result = last_location.kind == .Parameter || .Synthesized in last_location.flags ||
								(last_location == fd.type && find_ancestor_kind(result.value_declaration, .Parameter) != nil)
						}
					}
				} else if location.kind == .Conditional_Type {
					use_result = last_location == location.data.(ast.Conditional_Type).true_type
				}
				if use_result { break loop }
				result = nil
			}
		}
		within_deferred_context = within_deferred_context || get_is_deferred_context(location, last_location)
		#partial switch location.kind {
		case .Source_File, .Module_Declaration:
			if location.kind == .Source_File && !ast.is_external_or_common_js_module(source_file_of(location)) { break }
			sym := get_symbol_of_declaration(c, location)
			module_exports := sym != nil && sym.exports != nil ? sym.exports : c.empty_symbols
			if location.kind == .Source_File || (location.kind == .Module_Declaration && .Ambient in location.flags && !ast.is_global_scope_augmentation(location)) {
				result = ast.symbol_table_get(module_exports, ast.NAME_DEFAULT)
				if result != nil {
					local_symbol := get_local_symbol_for_export_default(result)
					if local_symbol != nil && result.flags & meaning != {} && local_symbol.escaped_name == name {
						break loop
					}
					result = nil
				}
				module_export := ast.symbol_table_get(module_exports, name)
				if module_export != nil && module_export.flags == {.Alias} &&
				   (get_declaration_of_kind(module_export, .Export_Specifier) != nil || get_declaration_of_kind(module_export, .Namespace_Export) != nil) {
					break
				}
			}
			if name != ast.NAME_DEFAULT {
				result = lookup(c, for_suggestion, module_exports, name, meaning & ast.SYMBOL_MODULE_MEMBER)
				if result != nil {
					if location.kind == .Source_File && source_file_of(location).common_js_module_indicator != nil && !has_jsdoc_type_alias_declaration(result) {
						result = nil
					} else {
						break loop
					}
				}
			}
		case .Enum_Declaration:
			sym := get_symbol_of_declaration(c, location)
			result = lookup(c, for_suggestion, sym != nil && sym.exports != nil ? sym.exports : c.empty_symbols, name, meaning & {.Enum_Member})
			if result != nil {
				if name_not_found_message != nil && core.get_isolated_modules(c.options) && .Ambient not_in location.flags &&
				   ast.get_source_file_of_node(location) != ast.get_source_file_of_node(result.value_declaration) {
					error(c, original_location, diag.Cannot_access_0_from_another_file_without_qualification_when_1_is_enabled_Use_2_instead,
						ast.unescape_leading_underscores(name), c.isolated_modules_like_flag_name,
						concat(ast.unescape_leading_underscores(sym.escaped_name), ".", ast.unescape_leading_underscores(name)))
				}
				break loop
			}
		case .Property_Declaration:
			if !ast.is_static(location) {
				ctor := find_constructor_declaration(location.parent)
				if ctor != nil && ctor.locals != nil {
					if lookup(c, for_suggestion, ctor.locals, name, meaning & ast.SYMBOL_VALUE) != nil {
						property_with_invalid_initializer = location
					}
				}
			}
		case .Class_Declaration, .Class_Expression, .Interface_Declaration:
			sym := get_symbol_of_declaration(c, location)
			result = lookup(c, for_suggestion, sym.members != nil ? sym.members : c.empty_symbols, name, meaning & ast.SYMBOL_TYPE)
			if result != nil {
				if !is_type_parameter_symbol_declared_in_container(result, location) {
					result = nil
					break
				}
				if last_location != nil && ast.is_static(last_location) {
					if name_not_found_message != nil {
						error(c, original_location, diag.Static_members_cannot_reference_class_type_parameters)
					}
					return nil
				}
				break loop
			}
			if location.kind == .Class_Expression && .Class in meaning {
				class_name := ast.node_name(location)
				if class_name != nil && name == escaped_text_of(class_name) {
					result = location.symbol
					break loop
				}
			}
		case .Expression_With_Type_Arguments:
			if last_location == location.data.(ast.Type_Reference).name && location.parent.kind == .Heritage_Clause && location.parent.data.(ast.List_Node).op == .Extends_Keyword {
				container := location.parent.parent
				if ast.is_class_like(container) {
					result = lookup(c, for_suggestion, get_symbol_of_declaration(c, container).members, name, meaning & ast.SYMBOL_TYPE)
					if result != nil {
						if name_not_found_message != nil {
							error(c, original_location, diag.Base_class_expressions_cannot_reference_class_type_parameters)
						}
						return nil
					}
				}
			}
		case .Computed_Property_Name:
			grandparent := location.parent.parent
			if ast.is_class_like(grandparent) || grandparent.kind == .Interface_Declaration {
				result = lookup(c, for_suggestion, get_symbol_of_declaration(c, grandparent).members, name, meaning & ast.SYMBOL_TYPE)
				if result != nil {
					if name_not_found_message != nil {
						error(c, original_location, diag.A_computed_property_name_cannot_reference_a_type_parameter_from_its_containing_type)
					}
					return nil
				}
			}
		case .Arrow_Function, .Method_Declaration, .Constructor, .Get_Accessor, .Set_Accessor, .Function_Declaration:
			if location.kind == .Arrow_Function && c.language_version >= .ES2015 { break }
			if meaning & ast.SYMBOL_VARIABLE != {} && name == "arguments" {
				result = c.arguments_symbol
				break loop
			}
		case .Function_Expression:
			if meaning & ast.SYMBOL_VARIABLE != {} && name == "arguments" {
				result = c.arguments_symbol
				break loop
			}
			if .Function in meaning {
				function_name := ast.node_name(location)
				if function_name != nil && name == escaped_text_of(function_name) {
					result = location.symbol
					break loop
				}
			}
		case .Decorator:
			if location.parent != nil && location.parent.kind == .Parameter {
				location = location.parent
			}
			if location.parent != nil && (ast.is_class_element(location.parent) || location.parent.kind == .Class_Declaration) {
				location = location.parent
			}
		case .Parameter:
			d := location.data.(ast.Variable_Like)
			if last_location != nil && (last_location == d.initializer || last_location == d.name && ast.is_binding_pattern(last_location)) {
				if associated_declaration == nil { associated_declaration = location }
			}
		case .Binding_Element:
			d := location.data.(ast.Variable_Like)
			if last_location != nil && (last_location == d.initializer || last_location == d.name && ast.is_binding_pattern(last_location)) {
				if ast.is_part_of_parameter_declaration(location) && associated_declaration == nil {
					associated_declaration = location
				}
			}
		case .Infer_Type:
			if .Type_Parameter in meaning {
				tp := location.data.(ast.Single).child
				parameter_name := ast.node_name(tp)
				if parameter_name != nil && name == escaped_text_of(parameter_name) {
					result = tp.symbol
					break loop
				}
			}
		case .Export_Specifier:
			d := location.data.(ast.Pair)
			if last_location != nil && last_location == d.first && ast.module_specifier_of(location.parent.parent) != nil {
				location = location.parent.parent.parent
			}
		case .JSDoc_Typedef_Tag, .JSDoc_Callback_Tag, .JSDoc_Enum_Tag, .JSDoc_Import_Tag:
			// js type aliases do not resolve names from their host, so skip past it
			if root := ast.get_jsdoc_root(location); root != nil { location = root.parent }
		}
		if is_self_reference_location(location, last_location) {
			last_self_reference_location = location
		}
		last_location = location
		#partial switch location.kind {
		case .JSDoc_Template_Tag:
			next := ast.get_effective_container_for_jsdoc_template_tag(location)
			location = next != nil ? next : location.parent
		case .JSDoc_Parameter_Tag, .JSDoc_Return_Tag:
			next := ast.get_host_signature_from_jsdoc(location)
			location = next != nil ? next : location.parent
		case:
			location = location.parent
		}
	}

	if is_use && result != nil && (last_self_reference_location == nil || result != last_self_reference_location.symbol) {
		result.is_referenced |= meaning
	}

	if result == nil {
		if last_location != nil {
			assert(last_location.kind == .Source_File)
			f := source_file_of(last_location)
			if f.common_js_module_indicator != nil && name == "exports" && meaning & last_location.symbol.flags != {} {
				return last_location.symbol
			}
		}
		if !exclude_globals {
			result = lookup(c, for_suggestion, c.globals, name, meaning)
		}
	}
	if result == nil {
		if original_location != nil && ast.is_in_js_file(original_location) && original_location.parent != nil {
			if ast.is_require_call(original_location.parent, false) {
				return c.require_symbol
			}
		}
	}

	if msg, ok := name_not_found_message.?; ok {
		if property_with_invalid_initializer != nil && check_and_report_error_for_invalid_initializer(c, original_location, name, property_with_invalid_initializer, result) {
			return nil
		}
		if result == nil {
			on_failed_to_resolve_symbol(c, original_location, name, name_arg, meaning, msg)
		} else {
			on_successfully_resolved_symbol(c, original_location, result, meaning, last_location, associated_declaration, within_deferred_context)
		}
	}
	return result
}

@(private = "file")
use_outer_variable_scope_in_parameter :: proc(c: ^Checker, result: ^Symbol, location, last_location: ^Node) -> bool {
	body := ast.body_of(location)
	if last_location.kind == .Parameter && body != nil && result.value_declaration != nil &&
	   result.value_declaration.pos >= body.pos && result.value_declaration.end <= body.end {
		if c.language_version >= .ES2015 {
			links := get_node_links(c, location)
			requires, ok := links.declaration_requires_scope_change.?
			if !ok {
				requires = false
				for p in ast.nodes(ast.parameters_of(location)) {
					if requires_scope_change(c, p) { requires = true; break }
				}
				links.declaration_requires_scope_change = requires
			}
			return !requires
		}
	}
	return false
}

@(private = "file")
requires_scope_change :: proc(c: ^Checker, node: ^Node) -> bool {
	d := node.data.(ast.Variable_Like)
	return requires_scope_change_worker(c, d.name) || d.initializer != nil && requires_scope_change_worker(c, d.initializer)
}

@(private = "file")
requires_scope_change_worker :: proc(c: ^Checker, node: ^Node) -> bool {
	if node == nil { return false }
	#partial switch node.kind {
	case .Arrow_Function, .Function_Expression, .Function_Declaration, .Constructor:
		return false
	case .Method_Declaration, .Get_Accessor, .Set_Accessor, .Property_Assignment:
		return requires_scope_change_worker(c, ast.node_name(node))
	case .Property_Declaration:
		if ast.has_syntactic_modifier(node, .Static) {
			return !c.emit_standard_class_fields
		}
		return requires_scope_change_worker(c, ast.node_name(node))
	}
	if ast.is_nullish_coalesce(node) || ast.is_optional_chain(node) {
		return c.language_version < .ES2020
	}
	if node.kind == .Binding_Element && node.data.(ast.Variable_Like).dot_dot_dot_token != nil && node.parent.kind == .Object_Binding_Pattern {
		return c.language_version < .ES2017
	}
	if is_type_node(node) { return false }
	visit :: proc(n: ^Node, user: rawptr) -> bool {
		return requires_scope_change_worker(cast(^Checker)user, n)
	}
	return ast.for_each_child(node, visit, c)
}

get_is_deferred_context :: proc(location, last_location: ^Node) -> bool {
	if location.kind != .Arrow_Function && location.kind != .Function_Expression {
		return location.kind == .Type_Query ||
			((is_function_like_declaration(location) || location.kind == .Property_Declaration && !ast.is_static(location)) &&
				(last_location == nil || last_location != ast.node_name(location)))
	}
	if last_location != nil && last_location == ast.node_name(location) {
		return false
	}
	if location.data.(ast.Function_Like).asterisk_token != nil || ast.has_syntactic_modifier(location, .Async) {
		return true
	}
	return ast.get_immediately_invoked_function_expression(location) == nil
}

is_self_reference_location :: proc(node, last_location: ^Node) -> bool {
	#partial switch node.kind {
	case .Parameter:
		return last_location != nil && last_location == ast.node_name(node)
	case .Function_Declaration, .Class_Declaration, .Interface_Declaration, .Enum_Declaration, .Type_Alias_Declaration, .Module_Declaration:
		return true
	}
	return false
}

is_type_parameter_symbol_declared_in_container :: proc(symbol: ^Symbol, container: ^Node) -> bool {
	for decl in symbol.declarations {
		if decl.kind == .Type_Parameter {
			in_template := decl.parent.kind == .JSDoc_Template_Tag
			parent := in_template ? ast.get_jsdoc_host(decl.parent) : decl.parent
			if parent == container {
				if in_template {
					for t in ast.jsdoc_tags_of(decl.parent.parent) { if ast.is_jsdoc_type_alias(t) { return false } }
				}
				return true
			}
		}
	}
	return false
}

get_local_symbol_for_export_default :: proc(symbol: ^Symbol) -> ^Symbol {
	if !is_export_default_symbol(symbol) || len(symbol.declarations) == 0 { return nil }
	for decl in symbol.declarations {
		if decl.local_symbol != nil { return decl.local_symbol }
	}
	return nil
}

is_export_default_symbol :: proc(symbol: ^Symbol) -> bool {
	return symbol != nil && len(symbol.declarations) > 0 && ast.has_syntactic_modifier(symbol.declarations[0], .Default)
}

// ---------------------------------------------------------------------------
// checker.ts getSymbolsOfParameterPropertyDeclaration .. diagnosticName

get_symbols_of_parameter_property_declaration :: proc(c: ^Checker, parameter: ^Node, parameter_name: string) -> (^Symbol, ^Symbol) {
	constructor_declaration := parameter.parent
	class_declaration := parameter.parent.parent
	parameter_symbol := get_symbol(c, constructor_declaration.locals, parameter_name, ast.SYMBOL_VALUE)
	property_symbol := get_symbol(c, get_members_of_symbol(c, class_declaration.symbol), parameter_name, ast.SYMBOL_VALUE)
	if parameter_symbol != nil && property_symbol != nil {
		return parameter_symbol, property_symbol
	}
	panic("There should exist two symbols, one as property declaration and one as parameter declaration")
}

is_block_scoped_name_declared_before_use :: proc(c: ^Checker, declaration, usage: ^Node) -> bool {
	declaration_file := ast.get_source_file_of_node(declaration)
	use_file := ast.get_source_file_of_node(usage)
	decl_container := get_enclosing_block_scope_container(declaration)
	if declaration_file != use_file {
		if (c.module_kind != .None && (declaration_file.external_module_indicator != nil || use_file.external_module_indicator != nil)) ||
		   c.options.out_file == nil || is_in_type_query(usage) || .Ambient in declaration.flags {
			return true
		}
		if is_used_in_function_or_instance_property(c, usage, declaration, decl_container) {
			return true
		}
		files := c.program.files[:]
		return index_of(files, declaration_file) <= index_of(files, use_file)
	}

	if .JSDoc in usage.flags || is_in_type_query(usage) || is_in_ambient_or_type_node(usage) {
		return true
	}

	if declaration.pos <= usage.pos && !(declaration.kind == .Property_Declaration && is_this_property(usage.parent) &&
		   ast.initializer(declaration) == nil && declaration.data.(ast.Variable_Like).exclamation_token == nil) {
		if declaration.kind == .Binding_Element {
			error_binding_element := find_ancestor_kind(usage, .Binding_Element)
			if error_binding_element != nil {
				return find_ancestor_kind(error_binding_element, .Binding_Element) != find_ancestor_kind(declaration, .Binding_Element) ||
					declaration.pos < error_binding_element.pos
			}
			return is_block_scoped_name_declared_before_use(c, find_ancestor_kind(declaration, .Variable_Declaration), usage)
		} else if declaration.kind == .Variable_Declaration {
			return !is_immediately_used_in_initializer_of_block_scoped_variable(declaration, usage, decl_container)
		} else if ast.is_class_like(declaration) {
			container: ^Node
			for n := usage; n != nil; n = n.parent {
				if n == declaration { break }
				hit := false
				if n.kind == .Computed_Property_Name {
					hit = n.parent.parent == declaration
				} else if !c.legacy_decorators && n.kind == .Decorator {
					p := n.parent
					hit = p == declaration ||
						p.kind == .Method_Declaration && p.parent == declaration ||
						(p.kind == .Get_Accessor || p.kind == .Set_Accessor) && p.parent == declaration ||
						p.kind == .Property_Declaration && p.parent == declaration ||
						p.kind == .Parameter && p.parent.parent == declaration
				}
				if hit { container = n; break }
			}
			if container == nil { return true }
			if !c.legacy_decorators && container.kind == .Decorator {
				for n := usage; n != nil; n = n.parent {
					if n == container { return false }
					if ast.is_function_like(n) && ast.get_immediately_invoked_function_expression(n) == nil { return true }
				}
				return false
			}
			return false
		} else if declaration.kind == .Property_Declaration {
			return !is_property_immediately_referenced_within_declaration(declaration, usage, false)
		} else if ast.is_parameter_property_declaration(declaration, declaration.parent) {
			return !(c.emit_standard_class_fields && ast.get_containing_class(declaration) == ast.get_containing_class(usage) &&
				is_used_in_function_or_instance_property(c, usage, declaration, decl_container))
		}
		return true
	}

	if usage.parent.kind == .Export_Specifier || (usage.parent.kind == .Export_Assignment && usage.parent.data.(ast.Statement_Like).is_export_equals) {
		return true
	}
	if usage.kind == .Export_Assignment && usage.data.(ast.Statement_Like).is_export_equals {
		return true
	}
	if is_used_in_function_or_instance_property(c, usage, declaration, decl_container) {
		if c.emit_standard_class_fields && ast.get_containing_class(declaration) != nil &&
		   (declaration.kind == .Property_Declaration || ast.is_parameter_property_declaration(declaration, declaration.parent)) {
			return !is_property_immediately_referenced_within_declaration(declaration, usage, true)
		}
		return true
	}
	return false
}

@(private = "file")
is_immediately_used_in_initializer_of_block_scoped_variable :: proc(declaration, usage, decl_container: ^Node) -> bool {
	#partial switch declaration.parent.parent.kind {
	case .Variable_Statement, .For_Statement, .For_Of_Statement:
		if is_same_scope_descendent_of(usage, declaration, decl_container) {
			return true
		}
	}
	grandparent := declaration.parent.parent
	return (grandparent.kind == .For_In_Statement || grandparent.kind == .For_Of_Statement) &&
		is_same_scope_descendent_of(usage, grandparent.data.(ast.For_Like).condition, decl_container)
}

@(private = "file")
is_used_in_function_or_instance_property :: proc(c: ^Checker, usage, declaration, decl_container: ^Node) -> bool {
	for current := usage; current != nil; current = current.parent {
		if current == decl_container { return false }
		if ast.is_function_like(current) {
			if ast.get_immediately_invoked_function_expression(current) == nil { return true }
			continue
		}
		if current.kind == .Class_Static_Block_Declaration {
			if declaration.pos < usage.pos { return true }
			continue
		}
		if current.parent != nil && current.parent.kind == .Property_Declaration {
			property_declaration := current.parent
			if ast.initializer(property_declaration) == current {
				if ast.is_static(current.parent) {
					if declaration.kind == .Method_Declaration { return true }
					if declaration.kind == .Property_Declaration && ast.get_containing_class(usage) == ast.get_containing_class(declaration) {
						prop_name := ast.node_name(declaration)
						if prop_name.kind == .Identifier || prop_name.kind == .Private_Identifier {
							type := get_type_of_symbol(c, get_symbol_of_declaration(c, declaration))
							static_blocks := make([dynamic]^Node, context.temp_allocator)
							for m in ast.nodes(declaration.parent.data.(ast.Class_Like).members) {
								if m.kind == .Class_Static_Block_Declaration { append(&static_blocks, m) }
							}
							if is_property_initialized_in_static_blocks(c, prop_name, type, static_blocks[:], declaration.parent.pos, current.pos) {
								return true
							}
						}
					}
				} else {
					is_declaration_instance_property := declaration.kind == .Property_Declaration && !ast.is_static(declaration)
					if !is_declaration_instance_property || ast.get_containing_class(usage) != ast.get_containing_class(declaration) {
						return true
					}
				}
			}
		}
		if current.parent != nil && current.parent.kind == .Decorator && current.parent.data.(ast.Single).child == current {
			decorator := current.parent
			if decorator.parent.kind == .Parameter {
				return is_used_in_function_or_instance_property(c, decorator.parent.parent.parent, declaration, decl_container)
			}
			if decorator.parent.kind == .Method_Declaration {
				return is_used_in_function_or_instance_property(c, decorator.parent.parent, declaration, decl_container)
			}
		}
	}
	return false
}

@(private = "file")
is_property_immediately_referenced_within_declaration :: proc(declaration, usage: ^Node, stop_at_any_property_declaration: bool) -> bool {
	if usage.end > declaration.end { return false }
	for node := usage; node != nil; node = node.parent {
		if node == declaration { return true }
		#partial switch node.kind {
		case .Arrow_Function:
			return false
		case .Property_Declaration:
			same := stop_at_any_property_declaration &&
				(declaration.kind == .Property_Declaration && node.parent == declaration.parent ||
					ast.is_parameter_property_declaration(declaration, declaration.parent) && node.parent == declaration.parent.parent)
			if same { return true }
			return false
		case .Block:
			#partial switch node.parent.kind {
			case .Get_Accessor, .Method_Declaration, .Set_Accessor:
				return false
			}
		}
	}
	return true
}

check_and_report_error_for_invalid_initializer :: proc(c: ^Checker, error_location: ^Node, name: string, property_with_invalid_initializer: ^Node, result: ^Symbol) -> bool {
	if !c.emit_standard_class_fields {
		if error_location != nil && result == nil && check_and_report_error_for_missing_prefix(c, error_location, name, nil) {
			return true
		}
		prop := property_with_invalid_initializer.data.(ast.Variable_Like)
		message := error_location != nil && prop.type != nil && prop.type.pos <= error_location.pos && error_location.pos <= prop.type.end ? diag.Type_of_instance_member_variable_0_cannot_reference_identifier_1_declared_in_the_constructor : diag.Initializer_of_instance_member_variable_0_cannot_reference_identifier_1_declared_in_the_constructor
		error(c, error_location, message, declaration_name_to_string(prop.name), ast.unescape_leading_underscores(name))
		return true
	}
	return false
}

@(private = "file")
Failed_To_Resolve_Data :: struct {
	error_location: ^Node,
	name:           string,
	name_arg:       ^Node,
	meaning:        Symbol_Flags,
	message:        Message,
}

on_failed_to_resolve_symbol :: proc(c: ^Checker, error_location: ^Node, name: string, name_arg: ^Node, meaning: Symbol_Flags, message: Message) {
	data := new(Failed_To_Resolve_Data, c.allocator)
	data^ = {error_location, name, name_arg, meaning, message}
	add_lazy_diagnostic(c, proc(c: ^Checker, p: rawptr) {
		d := cast(^Failed_To_Resolve_Data)p
		el := d.error_location
		name := d.name
		meaning := d.meaning
		if el == nil ||
		   !check_and_report_error_for_missing_prefix(c, el, name, d.name_arg) &&
			   !check_and_report_error_for_extending_interface(c, el) &&
			   !check_and_report_error_for_using_type_as_namespace(c, el, name, meaning) &&
			   !check_and_report_error_for_exporting_primitive_type(c, el, name) &&
			   !check_and_report_error_for_using_namespace_as_type_or_value(c, el, name, meaning) &&
			   !check_and_report_error_for_using_type_as_value(c, el, name, meaning) &&
			   !check_and_report_error_for_using_value_as_type(c, el, name, meaning) {
			suggestion: ^Symbol
			suggested_lib, _ := get_suggested_lib_for_non_existent_name(c, name)
			display := diagnostic_name(name, d.name_arg)
			if suggested_lib != "" {
				error(c, el, d.message, display, suggested_lib)
			}
			if suggested_lib == "" && c.suggestion_count < c.maximum_suggestion_count {
				suggestion = get_suggested_symbol_for_nonexistent_symbol(c, el, name, meaning)
				if suggestion != nil && suggestion.value_declaration != nil && ast.is_ambient_module(suggestion.value_declaration) && ast.is_global_scope_augmentation(suggestion.value_declaration) {
					suggestion = nil
				}
				if suggestion != nil {
					suggestion_name := symbol_to_string(c, suggestion)
					is_unchecked_js := is_unchecked_js_suggestion(c, el, suggestion, false)
					message := meaning == ast.SYMBOL_NAMESPACE || d.name_arg != nil && .Synthesized in d.name_arg.flags ? diag.Cannot_find_namespace_0_Did_you_mean_1 : is_unchecked_js ? diag.Could_not_find_name_0_Did_you_mean_1 : diag.Cannot_find_name_0_Did_you_mean_1
					diagnostic := create_error(c, el, message, display, suggestion_name)
					add_error_or_suggestion(c, !is_unchecked_js, diagnostic)
					if suggestion.value_declaration != nil {
						add_related_info(diagnostic, create_diagnostic_for_node(c, suggestion.value_declaration, diag._0_is_declared_here, suggestion_name))
					}
				}
			}
			if suggestion == nil && suggested_lib == "" {
				error(c, el, d.message, display)
			}
			c.suggestion_count += 1
		}
	}, data)
}

@(private = "file")
Resolved_Data :: struct {
	error_location:  ^Node,
	result:          ^Symbol,
	meaning:         Symbol_Flags,
	last_location:   ^Node,
	associated:      ^Node,
	within_deferred: bool,
}

on_successfully_resolved_symbol :: proc(c: ^Checker, error_location: ^Node, result: ^Symbol, meaning: Symbol_Flags, last_location: ^Node, associated: ^Node, within_deferred: bool) {
	data := new(Resolved_Data, c.allocator)
	data^ = {error_location, result, meaning, last_location, associated, within_deferred}
	add_lazy_diagnostic(c, proc(c: ^Checker, p: rawptr) {
		d := cast(^Resolved_Data)p
		el := d.error_location
		result := d.result
		meaning := d.meaning
		name := result.escaped_name
		is_in_external_module := d.last_location != nil && d.last_location.kind == .Source_File && ast.is_external_or_common_js_module(source_file_of(d.last_location))
		if el != nil && (.Block_Scoped_Variable in meaning || ((.Class in meaning || meaning & ast.SYMBOL_ENUM != {}) && meaning & ast.SYMBOL_VALUE == ast.SYMBOL_VALUE)) {
			export_or_local_symbol := get_export_symbol_of_value_symbol_if_exported(c, result)
			if export_or_local_symbol.flags & (ast.SYMBOL_BLOCK_SCOPED) != {} {
				check_resolved_block_scoped_variable(c, export_or_local_symbol, el)
			}
		}
		if is_in_external_module && meaning & ast.SYMBOL_VALUE == ast.SYMBOL_VALUE && .JSDoc not_in el.flags {
			merged := get_merged_symbol(c, result)
			if len(merged.declarations) > 0 {
				all := true
				for decl in merged.declarations {
					if !(decl.kind == .Namespace_Export_Declaration || decl.kind == .Source_File && decl.symbol.global_exports != nil) { all = false; break }
				}
				if all {
					error_or_suggestion(c, !core.is_true(c.options.allow_umd_global_access), el, diag._0_refers_to_a_UMD_global_but_the_current_file_is_a_module_Consider_adding_an_import_instead, ast.unescape_leading_underscores(name))
				}
			}
		}
		if d.associated != nil && !d.within_deferred && meaning & ast.SYMBOL_VALUE == ast.SYMBOL_VALUE {
			candidate := get_merged_symbol(c, get_late_bound_symbol(c, result))
			root := ast.get_root_declaration(d.associated)
			if candidate == get_symbol_of_declaration(c, d.associated) {
				error(c, el, diag.Parameter_0_cannot_reference_itself, declaration_name_to_string(ast.node_name(d.associated)))
			} else if candidate.value_declaration != nil && candidate.value_declaration.pos > d.associated.pos && root.parent.locals != nil &&
			   get_symbol(c, root.parent.locals, candidate.escaped_name, meaning) == candidate {
				error(c, el, diag.Parameter_0_cannot_reference_identifier_1_declared_after_it, declaration_name_to_string(ast.node_name(d.associated)), declaration_name_to_string(el))
			}
		}
		if el != nil && meaning & ast.SYMBOL_VALUE != {} && .Alias in result.flags && result.flags & ast.SYMBOL_VALUE == {} && !is_valid_type_only_alias_use_site(el) {
			type_only_declaration := get_type_only_alias_declaration(c, result, ast.SYMBOL_VALUE)
			if type_only_declaration != nil {
				k := type_only_declaration.kind
				message := k == .Export_Specifier || k == .Export_Declaration || k == .Namespace_Export ? diag._0_cannot_be_used_as_a_value_because_it_was_exported_using_export_type : diag._0_cannot_be_used_as_a_value_because_it_was_imported_using_import_type
				unescaped := ast.unescape_leading_underscores(name)
				add_type_only_declaration_related_info(c, error(c, el, message, unescaped), type_only_declaration, unescaped)
			}
		}
		if core.is_true(c.options.isolated_modules) && result != nil && is_in_external_module && meaning & ast.SYMBOL_VALUE == ast.SYMBOL_VALUE {
			is_global := get_symbol(c, c.globals, name, meaning) == result
			non_value_symbol: ^Symbol
			if is_global && d.last_location.kind == .Source_File && d.last_location.locals != nil {
				non_value_symbol = get_symbol(c, d.last_location.locals, name, ast.SYMBOL_ALL - ast.SYMBOL_VALUE)
			}
			if non_value_symbol != nil {
				for decl in non_value_symbol.declarations {
					#partial switch decl.kind {
					case .Import_Specifier, .Import_Clause, .Namespace_Import, .Import_Equals_Declaration:
						if !is_type_only_import_declaration(decl) {
							error(c, decl, diag.Import_0_conflicts_with_global_value_used_in_this_file_so_must_be_declared_with_a_type_only_import_when_isolatedModules_is_enabled, ast.unescape_leading_underscores(name))
						}
					case: continue
					}
					break
				}
			}
		}
	}, data)
}

add_type_only_declaration_related_info :: proc(c: ^Checker, diagnostic: ^Diagnostic, type_only_declaration: ^Node, unescaped_name: string) -> ^Diagnostic {
	if type_only_declaration == nil { return diagnostic }
	k := type_only_declaration.kind
	return add_related_info(diagnostic, create_diagnostic_for_node(c, type_only_declaration,
		k == .Export_Specifier || k == .Export_Declaration || k == .Namespace_Export ? diag._0_was_exported_here : diag._0_was_imported_here,
		unescaped_name))
}

// diagnostic_name: TS diagnosticName; `name_arg` is the identifier when the
// lookup came from one (its text keeps the source's escapes).
diagnostic_name :: proc(name: string, name_arg: ^Node) -> string {
	if name_arg != nil { return declaration_name_to_string(name_arg) }
	return ast.unescape_leading_underscores(name)
}

check_and_report_error_for_missing_prefix :: proc(c: ^Checker, error_location: ^Node, name: string, name_arg: ^Node) -> bool {
	if error_location.kind != .Identifier || ast.identifier_text(error_location) != ast.unescape_leading_underscores(name) && ast.escape_leading_underscores(ast.identifier_text(error_location), context.temp_allocator) != name ||
	   is_type_reference_identifier(error_location) || is_in_type_query(error_location) {
		return false
	}
	container := ast.get_this_container(error_location, false, false)
	for location := container; location != nil; location = location.parent {
		if location.parent != nil && ast.is_class_like(location.parent) {
			class_symbol := get_symbol_of_declaration(c, location.parent)
			if class_symbol == nil { break }
			constructor_type := get_type_of_symbol(c, class_symbol)
			if get_property_of_type(c, constructor_type, name) != nil {
				error(c, error_location, diag.Cannot_find_name_0_Did_you_mean_the_static_member_1_0, diagnostic_name(name, name_arg), symbol_to_string(c, class_symbol))
				return true
			}
			if location == container && !ast.is_static(location) {
				instance_type := get_declared_type_of_symbol(c, class_symbol).data.(Interface_Data).this_type
				if get_property_of_type(c, instance_type, name) != nil {
					error(c, error_location, diag.Cannot_find_name_0_Did_you_mean_the_instance_member_this_0, diagnostic_name(name, name_arg))
					return true
				}
			}
		}
	}
	return false
}

check_and_report_error_for_extending_interface :: proc(c: ^Checker, error_location: ^Node) -> bool {
	expression := get_entity_name_for_extending_interface(error_location)
	if expression != nil && resolve_entity_name(c, expression, {.Interface}, true) != nil {
		error(c, error_location, diag.Cannot_extend_an_interface_0_Did_you_mean_implements, text_of_node(expression))
		return true
	}
	return false
}

get_entity_name_for_extending_interface :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Identifier, .Property_Access_Expression:
		return node.parent != nil ? get_entity_name_for_extending_interface(node.parent) : nil
	case .Expression_With_Type_Arguments:
		e := node.data.(ast.Type_Reference).name
		if ast.is_entity_name_expression(e) { return e }
	}
	return nil
}

check_and_report_error_for_using_type_as_namespace :: proc(c: ^Checker, error_location: ^Node, name: string, meaning: Symbol_Flags) -> bool {
	namespace_meaning := ast.SYMBOL_NAMESPACE + (ast.is_in_js_file(error_location) ? ast.SYMBOL_VALUE : {})
	if meaning == namespace_meaning {
		symbol := resolve_symbol(c, resolve_name(c, error_location, name, ast.SYMBOL_TYPE - namespace_meaning, nil, false))
		parent := error_location.parent
		if symbol != nil {
			if parent.kind == .Qualified_Name {
				assert(parent.data.(ast.Pair).first == error_location, "Should only be resolving left side of qualified name as a namespace")
				prop_name := ast.identifier_text(parent.data.(ast.Pair).second)
				prop_type := get_property_of_type(c, get_declared_type_of_symbol(c, symbol), ast.escape_leading_underscores(prop_name, c.allocator))
				if prop_type != nil {
					error(c, parent, diag.Cannot_access_0_1_because_0_is_a_type_but_not_a_namespace_Did_you_mean_to_retrieve_the_type_of_the_property_1_in_0_with_0_1,
						ast.unescape_leading_underscores(name), prop_name)
					return true
				}
			}
			error(c, error_location, diag._0_only_refers_to_a_type_but_is_being_used_as_a_namespace_here, ast.unescape_leading_underscores(name))
			return true
		}
	}
	return false
}

check_and_report_error_for_using_value_as_type :: proc(c: ^Checker, error_location: ^Node, name: string, meaning: Symbol_Flags) -> bool {
	if meaning & (ast.SYMBOL_TYPE - ast.SYMBOL_NAMESPACE) != {} {
		symbol := resolve_symbol(c, resolve_name(c, error_location, name, ast.SYMBOL_VALUE - ast.SYMBOL_TYPE, nil, false))
		if symbol != nil && symbol.flags & ast.SYMBOL_NAMESPACE == {} {
			error(c, error_location, diag._0_refers_to_a_value_but_is_being_used_as_a_type_here_Did_you_mean_typeof_0, ast.unescape_leading_underscores(name))
			return true
		}
	}
	return false
}

is_primitive_type_name :: proc(name: string) -> bool {
	return name == "any" || name == "string" || name == "number" || name == "boolean" || name == "never" || name == "unknown"
}

check_and_report_error_for_exporting_primitive_type :: proc(c: ^Checker, error_location: ^Node, name: string) -> bool {
	if is_primitive_type_name(name) && error_location.parent.kind == .Export_Specifier {
		error(c, error_location, diag.Cannot_export_0_Only_local_declarations_can_be_exported_from_a_module, name)
		return true
	}
	return false
}

check_and_report_error_for_using_type_as_value :: proc(c: ^Checker, error_location: ^Node, name: string, meaning: Symbol_Flags) -> bool {
	if meaning & ast.SYMBOL_VALUE != {} {
		if is_primitive_type_name(name) {
			grandparent := error_location.parent.parent
			if grandparent != nil && grandparent.parent != nil && grandparent.kind == .Heritage_Clause {
				heritage_kind := grandparent.data.(ast.List_Node).op
				container_kind := grandparent.parent.kind
				if container_kind == .Interface_Declaration && heritage_kind == .Extends_Keyword {
					error(c, error_location, diag.An_interface_cannot_extend_a_primitive_type_like_0_It_can_only_extend_other_named_object_types, ast.unescape_leading_underscores(name))
				} else if ast.is_class_like(grandparent.parent) && heritage_kind == .Extends_Keyword {
					error(c, error_location, diag.A_class_cannot_extend_a_primitive_type_like_0_Classes_can_only_extend_constructable_values, ast.unescape_leading_underscores(name))
				} else if ast.is_class_like(grandparent.parent) && heritage_kind == .Implements_Keyword {
					error(c, error_location, diag.A_class_cannot_implement_a_primitive_type_like_0_It_can_only_implement_other_named_object_types, ast.unescape_leading_underscores(name))
				}
			} else {
				error(c, error_location, diag._0_only_refers_to_a_type_but_is_being_used_as_a_value_here, ast.unescape_leading_underscores(name))
			}
			return true
		}
		symbol := resolve_symbol(c, resolve_name(c, error_location, name, ast.SYMBOL_TYPE - ast.SYMBOL_VALUE, nil, false))
		if symbol != nil {
			all_flags := get_symbol_flags(c, symbol)
			if all_flags & ast.SYMBOL_VALUE == {} {
				raw_name := ast.unescape_leading_underscores(name)
				if is_es2015_or_later_constructor_name(name) {
					error(c, error_location, diag._0_only_refers_to_a_type_but_is_being_used_as_a_value_here_Do_you_need_to_change_your_target_library_Try_changing_the_lib_compiler_option_to_es2015_or_later, raw_name)
				} else if maybe_mapped_type(c, error_location, symbol) {
					error(c, error_location, diag._0_only_refers_to_a_type_but_is_being_used_as_a_value_here_Did_you_mean_to_use_1_in_0, raw_name, raw_name == "K" ? "P" : "K")
				} else {
					error(c, error_location, diag._0_only_refers_to_a_type_but_is_being_used_as_a_value_here, raw_name)
				}
				return true
			}
		}
	}
	return false
}

maybe_mapped_type :: proc(c: ^Checker, node: ^Node, symbol: ^Symbol) -> bool {
	container: ^Node
	for n := node.parent; n != nil; n = n.parent {
		if n.kind == .Computed_Property_Name || n.kind == .Property_Signature { continue }
		if n.kind == .Type_Literal { container = n }
		break
	}
	if container != nil && ast.list_len(container.data.(ast.List_Node).list) == 1 {
		type := get_declared_type_of_symbol(c, symbol)
		return type.flags & TF_Union != 0 && all_types_assignable_to_kind(c, type, TF_String_Or_Number_Literal, true)
	}
	return false
}

is_es2015_or_later_constructor_name :: proc(n: string) -> bool {
	switch n {
	case "Promise", "Symbol", "Map", "WeakMap", "Set", "WeakSet":
		return true
	}
	return false
}

check_and_report_error_for_using_namespace_as_type_or_value :: proc(c: ^Checker, error_location: ^Node, name: string, meaning: Symbol_Flags) -> bool {
	if meaning & (ast.SYMBOL_VALUE - ast.SYMBOL_TYPE) != {} {
		symbol := resolve_symbol(c, resolve_name(c, error_location, name, {.Namespace_Module}, nil, false))
		if symbol != nil {
			error(c, error_location, diag.Cannot_use_namespace_0_as_a_value, ast.unescape_leading_underscores(name))
			return true
		}
	} else if meaning & (ast.SYMBOL_TYPE - ast.SYMBOL_VALUE) != {} {
		symbol := resolve_symbol(c, resolve_name(c, error_location, name, ast.SYMBOL_MODULE, nil, false))
		if symbol != nil {
			error(c, error_location, diag.Cannot_use_namespace_0_as_a_type, ast.unescape_leading_underscores(name))
			return true
		}
	}
	return false
}

check_resolved_block_scoped_variable :: proc(c: ^Checker, result: ^Symbol, error_location: ^Node) {
	if result.flags & {.Function, .Function_Scoped_Variable, .Assignment} != {} && .Class in result.flags {
		return
	}
	declaration: ^Node
	for d in result.declarations {
		if ast.is_block_or_catch_scoped(d) || ast.is_class_like(d) || d.kind == .Enum_Declaration { declaration = d; break }
	}
	if declaration == nil { panic("checkResolvedBlockScopedVariable could not find block-scoped declaration") }

	if .Ambient not_in declaration.flags && !is_block_scoped_name_declared_before_use(c, declaration, error_location) {
		diagnostic: ^Diagnostic
		declaration_name := declaration_name_to_string(ast.get_name_of_declaration(declaration))
		if .Block_Scoped_Variable in result.flags {
			diagnostic = error(c, error_location, diag.Block_scoped_variable_0_used_before_its_declaration, declaration_name)
		} else if .Class in result.flags {
			diagnostic = error(c, error_location, diag.Class_0_used_before_its_declaration, declaration_name)
		} else if .Regular_Enum in result.flags {
			diagnostic = error(c, error_location, diag.Enum_0_used_before_its_declaration, declaration_name)
		} else {
			assert(.Const_Enum in result.flags)
			if core.get_isolated_modules(c.options) {
				diagnostic = error(c, error_location, diag.Enum_0_used_before_its_declaration, declaration_name)
			}
		}
		if diagnostic != nil {
			add_related_info(diagnostic, create_diagnostic_for_node(c, declaration, diag._0_is_declared_here, declaration_name))
		}
	}
}

// is_same_scope_descendent_of: walking up from `initial`, reach `parent`
// before `stop_at` or a function (immediately invoked functions don't count).
is_same_scope_descendent_of :: proc(initial, parent, stop_at: ^Node) -> bool {
	if parent == nil { return false }
	for n := initial; n != nil; n = n.parent {
		if n == parent { return true }
		if n == stop_at { return false }
		if ast.is_function_like(n) && (ast.get_immediately_invoked_function_expression(n) == nil || get_function_flags(n) & FF_Async_Generator != 0) {
			return false
		}
	}
	return false
}

has_jsdoc_type_alias_declaration :: proc(symbol: ^Symbol) -> bool {
	for d in symbol.declarations {
		if ast.is_jsdoc_type_alias(d) { return true }
	}
	return false
}
