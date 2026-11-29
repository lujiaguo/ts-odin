package checker

// checkExternalEmitHelpers: with --importHelpers, the helpers that the
// emitted JS of a construct needs must be exported by "tslib".

import "../ast"
import "../core"
import "../program"
import diag "../diagnostics"

External_Emit_Helpers :: distinct u32
EEH_Extends                 :: External_Emit_Helpers(1 << 0)
EEH_Assign                  :: External_Emit_Helpers(1 << 1)
EEH_Rest                    :: External_Emit_Helpers(1 << 2)
EEH_Decorate                :: External_Emit_Helpers(1 << 3)
EEH_ES_Decorate_And_Run_Initializers :: EEH_Decorate
EEH_Metadata                :: External_Emit_Helpers(1 << 4)
EEH_Param                   :: External_Emit_Helpers(1 << 5)
EEH_Awaiter                 :: External_Emit_Helpers(1 << 6)
EEH_Generator               :: External_Emit_Helpers(1 << 7)
EEH_Values                  :: External_Emit_Helpers(1 << 8)
EEH_Read                    :: External_Emit_Helpers(1 << 9)
EEH_Spread_Array            :: External_Emit_Helpers(1 << 10)
EEH_Await                   :: External_Emit_Helpers(1 << 11)
EEH_Async_Generator         :: External_Emit_Helpers(1 << 12)
EEH_Async_Delegator         :: External_Emit_Helpers(1 << 13)
EEH_Async_Values            :: External_Emit_Helpers(1 << 14)
EEH_Export_Star             :: External_Emit_Helpers(1 << 15)
EEH_Import_Star             :: External_Emit_Helpers(1 << 16)
EEH_Import_Default          :: External_Emit_Helpers(1 << 17)
EEH_Make_Template_Object    :: External_Emit_Helpers(1 << 18)
EEH_Class_Private_Field_Get :: External_Emit_Helpers(1 << 19)
EEH_Class_Private_Field_Set :: External_Emit_Helpers(1 << 20)
EEH_Class_Private_Field_In  :: External_Emit_Helpers(1 << 21)
EEH_Set_Function_Name       :: External_Emit_Helpers(1 << 22)
EEH_Prop_Key                :: External_Emit_Helpers(1 << 23)
EEH_Add_Disposable_Resource_And_Dispose_Resources :: External_Emit_Helpers(1 << 24)
EEH_First                   :: EEH_Extends
EEH_Last                    :: EEH_Add_Disposable_Resource_And_Dispose_Resources
EEH_For_Of_Includes         :: EEH_Values
EEH_For_Await_Of_Includes   :: EEH_Async_Values
EEH_Async_Generator_Includes :: EEH_Await | EEH_Async_Generator
EEH_Async_Delegator_Includes :: EEH_Await | EEH_Async_Delegator | EEH_Async_Values
EEH_Spread_Includes         :: EEH_Read | EEH_Spread_Array

EXTERNAL_HELPERS_MODULE_NAME :: "tslib"

// is_effective_external_module: TS isEffectiveExternalModule.
is_effective_external_module :: proc(c: ^Checker, file: ^ast.Source_File) -> bool {
	if ast.is_external_module(file) { return true }
	if (c.options.module_detection.? or_else .Auto) == .Force && !file.is_json && !file.is_declaration_file { return true }
	mk := core.get_emit_module_kind(c.options)
	common_js_containing := mk == .CommonJS || mk >= .Node16 && mk <= .NodeNext
	return common_js_containing && file.common_js_module_indicator != nil
}

check_external_emit_helpers :: proc(c: ^Checker, location: ^Node, helpers: External_Emit_Helpers) {
	if !core.is_true(c.options.import_helpers) { return }
	file := ast.get_source_file_of_node(location)
	if !is_effective_external_module(c, file) || .Ambient in location.flags { return }
	helpers_module := resolve_helpers_module(c, file, location)
	if helpers_module == c.unknown_symbol { return }
	requested := c.requested_external_emit_helpers[helpers_module]
	if requested & helpers != helpers {
		unchecked := helpers &~ requested
		for helper := EEH_First; helper <= EEH_Last; helper <<= 1 {
			if unchecked & helper == 0 { continue }
			for name in get_helper_names(c, helper) {
				symbol := resolve_symbol(c, get_symbol(c, get_exports_of_module(c, helpers_module), ast.escape_leading_underscores(name), ast.SYMBOL_VALUE))
				if symbol == nil {
					error(c, location, diag.This_syntax_requires_an_imported_helper_named_1_which_does_not_exist_in_0_Consider_upgrading_your_version_of_0, EXTERNAL_HELPERS_MODULE_NAME, name)
				} else if helper & EEH_Class_Private_Field_Get != 0 {
					if !some_signature_with_more_parameters_than(c, symbol, 3) {
						error(c, location, diag.This_syntax_requires_an_imported_helper_named_1_with_2_parameters_which_is_not_compatible_with_the_one_in_0_Consider_upgrading_your_version_of_0, EXTERNAL_HELPERS_MODULE_NAME, name, "4")
					}
				} else if helper & EEH_Class_Private_Field_Set != 0 {
					if !some_signature_with_more_parameters_than(c, symbol, 4) {
						error(c, location, diag.This_syntax_requires_an_imported_helper_named_1_with_2_parameters_which_is_not_compatible_with_the_one_in_0_Consider_upgrading_your_version_of_0, EXTERNAL_HELPERS_MODULE_NAME, name, "5")
					}
				} else if helper & EEH_Spread_Array != 0 {
					if !some_signature_with_more_parameters_than(c, symbol, 2) {
						error(c, location, diag.This_syntax_requires_an_imported_helper_named_1_with_2_parameters_which_is_not_compatible_with_the_one_in_0_Consider_upgrading_your_version_of_0, EXTERNAL_HELPERS_MODULE_NAME, name, "3")
					}
				}
			}
		}
	}
	c.requested_external_emit_helpers[helpers_module] = requested | helpers
}

@(private = "file")
some_signature_with_more_parameters_than :: proc(c: ^Checker, symbol: ^Symbol, n: int) -> bool {
	for sig in get_signatures_of_symbol(c, symbol) {
		if get_parameter_count(c, sig) > n { return true }
	}
	return false
}

@(private = "file")
get_helper_names :: proc(c: ^Checker, helper: External_Emit_Helpers) -> []string {
	@(static) decorate_legacy := []string{"__decorate"}
	@(static) decorate_es := []string{"__esDecorate", "__runInitializers"}
	@(static) disposable := []string{"__addDisposableResource", "__disposeResources"}
	@(static) single: [26][1]string = {
		{"__extends"}, {"__assign"}, {"__rest"}, {""}, {"__metadata"}, {"__param"}, {"__awaiter"}, {"__generator"},
		{"__values"}, {"__read"}, {"__spreadArray"}, {"__await"}, {"__asyncGenerator"}, {"__asyncDelegator"},
		{"__asyncValues"}, {"__exportStar"}, {"__importStar"}, {"__importDefault"}, {"__makeTemplateObject"},
		{"__classPrivateFieldGet"}, {"__classPrivateFieldSet"}, {"__classPrivateFieldIn"}, {"__setFunctionName"},
		{"__propKey"}, {""}, {"__rewriteRelativeImportExtension"},
	}
	if helper == EEH_Decorate { return c.legacy_decorators ? decorate_legacy : decorate_es }
	if helper == EEH_Add_Disposable_Resource_And_Dispose_Resources { return disposable }
	for i in 0 ..< 26 {
		if helper == External_Emit_Helpers(1) << uint(i) { return single[i][:] }
	}
	return nil
}

// resolve_helpers_module: TS resolveHelpersModule.
@(private = "file")
resolve_helpers_module :: proc(c: ^Checker, file: ^ast.Source_File, error_node: ^Node) -> ^Symbol {
	if m, ok := c.external_helpers_module[file]; ok { return m }
	specifier := get_import_helpers_import_specifier(c, file)
	m := resolve_external_module(c, specifier, EXTERNAL_HELPERS_MODULE_NAME, diag.This_syntax_requires_an_imported_helper_but_module_0_cannot_be_found, error_node)
	if m == nil { m = c.unknown_symbol }
	c.external_helpers_module[file] = m
	return m
}

// get_import_helpers_import_specifier: the synthesized "tslib" import.
@(private = "file")
get_import_helpers_import_specifier :: proc(c: ^Checker, file: ^ast.Source_File) -> ^Node {
	if c.program != nil {
		if imports, ok := c.program.imports[file]; ok && len(imports) > 0 {
			first := imports[0]
			if first.pos < 0 && ast.identifier_text(first) == EXTERNAL_HELPERS_MODULE_NAME { return first }
		}
	}
	return program.create_synthetic_import(EXTERNAL_HELPERS_MODULE_NAME, file)
}

// get_first_transformable_static_class_element: TS getFirstTransformableStaticClassElement.
get_first_transformable_static_class_element :: proc(c: ^Checker, node: ^Node) -> ^Node {
	will_transform_static_elements_of_decorated_class := !c.legacy_decorators && c.language_version < .ESNext &&
		class_or_constructor_parameter_is_decorated(false, node)
	will_transform_private_elements_or_class_static_blocks := c.language_version < .ESNext
	will_transform_initializers := !c.emit_standard_class_fields
	if will_transform_static_elements_of_decorated_class || will_transform_private_elements_or_class_static_blocks {
		for member in ast.nodes(node.data.(ast.Class_Like).members) {
			if will_transform_static_elements_of_decorated_class && node_is_decorated(false, member, node) {
				for m in ast.nodes(ast.node_modifiers(node)) { if m.kind == .Decorator { return m } }
				return node
			} else if will_transform_private_elements_or_class_static_blocks {
				if member.kind == .Class_Static_Block_Declaration { return member }
				if ast.is_static(member) {
					if ast.is_private_identifier_class_element_declaration(member) ||
					   will_transform_initializers && member.kind == .Property_Declaration && member.data.(ast.Variable_Like).initializer != nil {
						return member
					}
				}
			}
		}
	}
	return nil
}

// check_class_expression_external_helpers: TS checkClassExpressionExternalHelpers.
check_class_expression_external_helpers :: proc(c: ^Checker, node: ^Node) {
	if node.data.(ast.Class_Like).name != nil { return }
	parent := node.parent
	for parent != nil && is_outer_expression(parent) { parent = parent.parent }
	if parent == nil || !is_named_evaluation_source_for_helpers(parent) { return }
	location: ^Node
	if !c.legacy_decorators && c.language_version < .ESNext && class_or_constructor_parameter_is_decorated(false, node) {
		for m in ast.nodes(ast.node_modifiers(node)) { if m.kind == .Decorator { location = m; break } }
		if location == nil { location = node }
	} else {
		location = get_first_transformable_static_class_element(c, node)
	}
	if location != nil {
		check_external_emit_helpers(c, location, EEH_Set_Function_Name)
		if parent.kind == .Property_Assignment || parent.kind == .Property_Declaration || parent.kind == .Binding_Element {
			name := parent.data.(ast.Variable_Like).name
			if name != nil && name.kind == .Computed_Property_Name { check_external_emit_helpers(c, location, EEH_Prop_Key) }
		}
	}
}

@(private = "file")
is_named_evaluation_source_for_helpers :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Property_Assignment:
		name := node.data.(ast.Variable_Like).name
		return !((name.kind == .Identifier || name.kind == .String_Literal) && ast.identifier_text(name) == "__proto__")
	case .Shorthand_Property_Assignment:
		return node.data.(ast.Variable_Like).initializer != nil
	case .Variable_Declaration:
		d := node.data.(ast.Variable_Like)
		return d.name.kind == .Identifier && d.initializer != nil
	case .Parameter, .Binding_Element:
		d := node.data.(ast.Variable_Like)
		return d.name.kind == .Identifier && d.initializer != nil && d.dot_dot_dot_token == nil
	case .Property_Declaration:
		return node.data.(ast.Variable_Like).initializer != nil
	case .Binary_Expression:
		b := node.data.(ast.Binary)
		#partial switch b.operator_token.kind {
		case .Equals_Token, .Ampersand_Ampersand_Equals_Token, .Bar_Bar_Equals_Token, .Question_Question_Equals_Token:
			return b.left.kind == .Identifier
		}
		return false
	case .Export_Assignment:
		return true
	}
	return false
}

// check_decorators_external_helpers: the helper checks of TS checkDecorators.
check_decorators_external_helpers :: proc(c: ^Checker, node: ^Node) {
	first_decorator: ^Node
	for m in ast.nodes(ast.node_modifiers(node)) { if m.kind == .Decorator { first_decorator = m; break } }
	if first_decorator == nil { return }
	if c.legacy_decorators {
		check_external_emit_helpers(c, first_decorator, EEH_Decorate)
		if node.kind == .Parameter { check_external_emit_helpers(c, first_decorator, EEH_Param) }
	} else if c.language_version < .ESNext {
		check_external_emit_helpers(c, first_decorator, EEH_ES_Decorate_And_Run_Initializers)
		if node.kind == .Class_Declaration {
			if node.data.(ast.Class_Like).name == nil {
				check_external_emit_helpers(c, first_decorator, EEH_Set_Function_Name)
			} else if get_first_transformable_static_class_element(c, node) != nil {
				check_external_emit_helpers(c, first_decorator, EEH_Set_Function_Name)
			}
		} else if node.kind != .Class_Expression {
			name := ast.get_name_of_declaration(node)
			if name != nil && name.kind == .Private_Identifier &&
			   (node.kind == .Method_Declaration || node.kind == .Get_Accessor || node.kind == .Set_Accessor ||
			    node.kind == .Property_Declaration && ast.has_syntactic_modifier(node, .Accessor)) {
				check_external_emit_helpers(c, first_decorator, EEH_Set_Function_Name)
			}
			if name != nil && name.kind == .Computed_Property_Name {
				check_external_emit_helpers(c, first_decorator, EEH_Prop_Key)
			}
		}
	}
}
