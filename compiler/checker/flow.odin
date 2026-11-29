package checker

import "core:strings"

import "../ast"
import "../core"
import diag "../diagnostics"
import "../jsnum"
import "../utils"

// Control flow analysis: references, discriminants, type facts and
// narrowing (TS checker.ts getCannotFindNameDiagnosticForName ..
// getFlowTypeOfReference).

// ---------------------------------------------------------------------------
// TypeFacts

Type_Facts :: u32

TFA_None                :: Type_Facts(0)
TFA_Typeof_EQ_String    :: Type_Facts(1 << 0)
TFA_Typeof_EQ_Number    :: Type_Facts(1 << 1)
TFA_Typeof_EQ_BigInt    :: Type_Facts(1 << 2)
TFA_Typeof_EQ_Boolean   :: Type_Facts(1 << 3)
TFA_Typeof_EQ_Symbol    :: Type_Facts(1 << 4)
TFA_Typeof_EQ_Object    :: Type_Facts(1 << 5)
TFA_Typeof_EQ_Function  :: Type_Facts(1 << 6)
TFA_Typeof_EQ_Host_Object :: Type_Facts(1 << 7)
TFA_Typeof_NE_String    :: Type_Facts(1 << 8)
TFA_Typeof_NE_Number    :: Type_Facts(1 << 9)
TFA_Typeof_NE_BigInt    :: Type_Facts(1 << 10)
TFA_Typeof_NE_Boolean   :: Type_Facts(1 << 11)
TFA_Typeof_NE_Symbol    :: Type_Facts(1 << 12)
TFA_Typeof_NE_Object    :: Type_Facts(1 << 13)
TFA_Typeof_NE_Function  :: Type_Facts(1 << 14)
TFA_Typeof_NE_Host_Object :: Type_Facts(1 << 15)
TFA_EQ_Undefined        :: Type_Facts(1 << 16)
TFA_EQ_Null             :: Type_Facts(1 << 17)
TFA_EQ_Undefined_Or_Null :: Type_Facts(1 << 18)
TFA_NE_Undefined        :: Type_Facts(1 << 19)
TFA_NE_Null             :: Type_Facts(1 << 20)
TFA_NE_Undefined_Or_Null :: Type_Facts(1 << 21)
TFA_Truthy              :: Type_Facts(1 << 22)
TFA_Falsy               :: Type_Facts(1 << 23)
TFA_Is_Undefined        :: Type_Facts(1 << 24)
TFA_Is_Null             :: Type_Facts(1 << 25)
TFA_Is_Undefined_Or_Null :: TFA_Is_Undefined | TFA_Is_Null
TFA_All                 :: Type_Facts((1 << 27) - 1)

TFA_Base_String_Strict_Facts :: TFA_Typeof_EQ_String | TFA_Typeof_NE_Number | TFA_Typeof_NE_BigInt | TFA_Typeof_NE_Boolean | TFA_Typeof_NE_Symbol | TFA_Typeof_NE_Object | TFA_Typeof_NE_Function | TFA_Typeof_NE_Host_Object | TFA_NE_Undefined | TFA_NE_Null | TFA_NE_Undefined_Or_Null
TFA_Base_String_Facts :: TFA_Base_String_Strict_Facts | TFA_EQ_Undefined | TFA_EQ_Null | TFA_EQ_Undefined_Or_Null | TFA_Falsy
TFA_String_Strict_Facts :: TFA_Base_String_Strict_Facts | TFA_Truthy | TFA_Falsy
TFA_String_Facts :: TFA_Base_String_Facts | TFA_Truthy
TFA_Empty_String_Strict_Facts :: TFA_Base_String_Strict_Facts | TFA_Falsy
TFA_Empty_String_Facts :: TFA_Base_String_Facts
TFA_Non_Empty_String_Strict_Facts :: TFA_Base_String_Strict_Facts | TFA_Truthy
TFA_Non_Empty_String_Facts :: TFA_Base_String_Facts | TFA_Truthy
TFA_Base_Number_Strict_Facts :: TFA_Typeof_EQ_Number | TFA_Typeof_NE_String | TFA_Typeof_NE_BigInt | TFA_Typeof_NE_Boolean | TFA_Typeof_NE_Symbol | TFA_Typeof_NE_Object | TFA_Typeof_NE_Function | TFA_Typeof_NE_Host_Object | TFA_NE_Undefined | TFA_NE_Null | TFA_NE_Undefined_Or_Null
TFA_Base_Number_Facts :: TFA_Base_Number_Strict_Facts | TFA_EQ_Undefined | TFA_EQ_Null | TFA_EQ_Undefined_Or_Null | TFA_Falsy
TFA_Number_Strict_Facts :: TFA_Base_Number_Strict_Facts | TFA_Truthy | TFA_Falsy
TFA_Number_Facts :: TFA_Base_Number_Facts | TFA_Truthy
TFA_Zero_Number_Strict_Facts :: TFA_Base_Number_Strict_Facts | TFA_Falsy
TFA_Zero_Number_Facts :: TFA_Base_Number_Facts
TFA_Non_Zero_Number_Strict_Facts :: TFA_Base_Number_Strict_Facts | TFA_Truthy
TFA_Non_Zero_Number_Facts :: TFA_Base_Number_Facts | TFA_Truthy
TFA_Base_BigInt_Strict_Facts :: TFA_Typeof_EQ_BigInt | TFA_Typeof_NE_String | TFA_Typeof_NE_Number | TFA_Typeof_NE_Boolean | TFA_Typeof_NE_Symbol | TFA_Typeof_NE_Object | TFA_Typeof_NE_Function | TFA_Typeof_NE_Host_Object | TFA_NE_Undefined | TFA_NE_Null | TFA_NE_Undefined_Or_Null
TFA_Base_BigInt_Facts :: TFA_Base_BigInt_Strict_Facts | TFA_EQ_Undefined | TFA_EQ_Null | TFA_EQ_Undefined_Or_Null | TFA_Falsy
TFA_BigInt_Strict_Facts :: TFA_Base_BigInt_Strict_Facts | TFA_Truthy | TFA_Falsy
TFA_BigInt_Facts :: TFA_Base_BigInt_Facts | TFA_Truthy
TFA_Zero_BigInt_Strict_Facts :: TFA_Base_BigInt_Strict_Facts | TFA_Falsy
TFA_Zero_BigInt_Facts :: TFA_Base_BigInt_Facts
TFA_Non_Zero_BigInt_Strict_Facts :: TFA_Base_BigInt_Strict_Facts | TFA_Truthy
TFA_Non_Zero_BigInt_Facts :: TFA_Base_BigInt_Facts | TFA_Truthy
TFA_Base_Boolean_Strict_Facts :: TFA_Typeof_EQ_Boolean | TFA_Typeof_NE_String | TFA_Typeof_NE_Number | TFA_Typeof_NE_BigInt | TFA_Typeof_NE_Symbol | TFA_Typeof_NE_Object | TFA_Typeof_NE_Function | TFA_Typeof_NE_Host_Object | TFA_NE_Undefined | TFA_NE_Null | TFA_NE_Undefined_Or_Null
TFA_Base_Boolean_Facts :: TFA_Base_Boolean_Strict_Facts | TFA_EQ_Undefined | TFA_EQ_Null | TFA_EQ_Undefined_Or_Null | TFA_Falsy
TFA_Boolean_Strict_Facts :: TFA_Base_Boolean_Strict_Facts | TFA_Truthy | TFA_Falsy
TFA_Boolean_Facts :: TFA_Base_Boolean_Facts | TFA_Truthy
TFA_False_Strict_Facts :: TFA_Base_Boolean_Strict_Facts | TFA_Falsy
TFA_False_Facts :: TFA_Base_Boolean_Facts
TFA_True_Strict_Facts :: TFA_Base_Boolean_Strict_Facts | TFA_Truthy
TFA_True_Facts :: TFA_Base_Boolean_Facts | TFA_Truthy
TFA_Symbol_Strict_Facts :: TFA_Typeof_EQ_Symbol | TFA_Typeof_NE_String | TFA_Typeof_NE_Number | TFA_Typeof_NE_BigInt | TFA_Typeof_NE_Boolean | TFA_Typeof_NE_Object | TFA_Typeof_NE_Function | TFA_Typeof_NE_Host_Object | TFA_NE_Undefined | TFA_NE_Null | TFA_NE_Undefined_Or_Null | TFA_Truthy
TFA_Symbol_Facts :: TFA_Symbol_Strict_Facts | TFA_EQ_Undefined | TFA_EQ_Null | TFA_EQ_Undefined_Or_Null | TFA_Falsy
TFA_Object_Strict_Facts :: TFA_Typeof_EQ_Object | TFA_Typeof_EQ_Host_Object | TFA_Typeof_NE_String | TFA_Typeof_NE_Number | TFA_Typeof_NE_BigInt | TFA_Typeof_NE_Boolean | TFA_Typeof_NE_Symbol | TFA_Typeof_NE_Function | TFA_NE_Undefined | TFA_NE_Null | TFA_NE_Undefined_Or_Null | TFA_Truthy
TFA_Object_Facts :: TFA_Object_Strict_Facts | TFA_EQ_Undefined | TFA_EQ_Null | TFA_EQ_Undefined_Or_Null | TFA_Falsy
TFA_Function_Strict_Facts :: TFA_Typeof_EQ_Function | TFA_Typeof_EQ_Host_Object | TFA_Typeof_NE_String | TFA_Typeof_NE_Number | TFA_Typeof_NE_BigInt | TFA_Typeof_NE_Boolean | TFA_Typeof_NE_Symbol | TFA_Typeof_NE_Object | TFA_NE_Undefined | TFA_NE_Null | TFA_NE_Undefined_Or_Null | TFA_Truthy
TFA_Function_Facts :: TFA_Function_Strict_Facts | TFA_EQ_Undefined | TFA_EQ_Null | TFA_EQ_Undefined_Or_Null | TFA_Falsy
TFA_Void_Facts :: TFA_Typeof_NE_String | TFA_Typeof_NE_Number | TFA_Typeof_NE_BigInt | TFA_Typeof_NE_Boolean | TFA_Typeof_NE_Symbol | TFA_Typeof_NE_Object | TFA_Typeof_NE_Function | TFA_Typeof_NE_Host_Object | TFA_EQ_Undefined | TFA_EQ_Undefined_Or_Null | TFA_NE_Null | TFA_Falsy
TFA_Undefined_Facts :: TFA_Typeof_NE_String | TFA_Typeof_NE_Number | TFA_Typeof_NE_BigInt | TFA_Typeof_NE_Boolean | TFA_Typeof_NE_Symbol | TFA_Typeof_NE_Object | TFA_Typeof_NE_Function | TFA_Typeof_NE_Host_Object | TFA_EQ_Undefined | TFA_EQ_Undefined_Or_Null | TFA_NE_Null | TFA_Falsy | TFA_Is_Undefined
TFA_Null_Facts :: TFA_Typeof_EQ_Object | TFA_Typeof_NE_String | TFA_Typeof_NE_Number | TFA_Typeof_NE_BigInt | TFA_Typeof_NE_Boolean | TFA_Typeof_NE_Symbol | TFA_Typeof_NE_Function | TFA_Typeof_NE_Host_Object | TFA_EQ_Null | TFA_EQ_Undefined_Or_Null | TFA_NE_Undefined | TFA_Falsy | TFA_Is_Null
TFA_Empty_Object_Strict_Facts :: TFA_All & ~(TFA_EQ_Undefined | TFA_EQ_Null | TFA_EQ_Undefined_Or_Null | TFA_Is_Undefined_Or_Null)
TFA_Empty_Object_Facts :: TFA_All & ~TFA_Is_Undefined_Or_Null
TFA_Unknown_Facts :: TFA_All & ~TFA_Is_Undefined_Or_Null
TFA_All_Typeof_NE :: TFA_Typeof_NE_String | TFA_Typeof_NE_Number | TFA_Typeof_NE_BigInt | TFA_Typeof_NE_Boolean | TFA_Typeof_NE_Symbol | TFA_Typeof_NE_Object | TFA_Typeof_NE_Function | TFA_NE_Undefined
TFA_Or_Facts_Mask :: TFA_Typeof_EQ_Function | TFA_Typeof_NE_Object
TFA_And_Facts_Mask :: TFA_All & ~TFA_Or_Facts_Mask

typeof_ne_facts :: proc(name: string) -> (Type_Facts, bool) {
	switch name {
	case "string":    return TFA_Typeof_NE_String, true
	case "number":    return TFA_Typeof_NE_Number, true
	case "bigint":    return TFA_Typeof_NE_BigInt, true
	case "boolean":   return TFA_Typeof_NE_Boolean, true
	case "symbol":    return TFA_Typeof_NE_Symbol, true
	case "undefined": return TFA_NE_Undefined, true
	case "object":    return TFA_Typeof_NE_Object, true
	case "function":  return TFA_Typeof_NE_Function, true
	}
	return 0, false
}

// IterationUse
IU_Allows_Sync_Iterables_Flag  :: 1 << 0
IU_Allows_Async_Iterables_Flag :: 1 << 1
IU_Allows_String_Input_Flag    :: 1 << 2
IU_For_Of_Flag                 :: 1 << 3
IU_Yield_Star_Flag             :: 1 << 4
IU_Spread_Flag                 :: 1 << 5
IU_Destructuring_Flag          :: 1 << 6
IU_Possibly_Out_Of_Bounds      :: 1 << 7
IU_Element                     :: IU_Allows_Sync_Iterables_Flag
IU_Spread                      :: IU_Allows_Sync_Iterables_Flag | IU_Spread_Flag
IU_Destructuring               :: IU_Allows_Sync_Iterables_Flag | IU_Destructuring_Flag
IU_For_Of                      :: IU_Allows_Sync_Iterables_Flag | IU_Allows_String_Input_Flag | IU_For_Of_Flag
IU_For_Await_Of                :: IU_Allows_Sync_Iterables_Flag | IU_Allows_Async_Iterables_Flag | IU_Allows_String_Input_Flag | IU_For_Of_Flag
IU_Yield_Star                  :: IU_Allows_Sync_Iterables_Flag | IU_Yield_Star_Flag
IU_Async_Yield_Star            :: IU_Allows_Sync_Iterables_Flag | IU_Allows_Async_Iterables_Flag | IU_Yield_Star_Flag
IU_Generator_Return_Type       :: IU_Allows_Sync_Iterables_Flag
IU_Async_Generator_Return_Type :: IU_Allows_Async_Iterables_Flag

// ---------------------------------------------------------------------------
// Name resolution of identifiers

get_cannot_find_name_diagnostic_for_name :: proc(c: ^Checker, node: ^Node) -> Message {
	has_types := len(c.options.types) > 0
	switch ast.identifier_text(node) {
	case "document", "console":
		return diag.Cannot_find_name_0_Do_you_need_to_change_your_target_library_Try_changing_the_lib_compiler_option_to_include_dom
	case "$":
		return has_types ? diag.Cannot_find_name_0_Do_you_need_to_install_type_definitions_for_jQuery_Try_npm_i_save_dev_types_Slashjquery_and_then_add_jquery_to_the_types_field_in_your_tsconfig : diag.Cannot_find_name_0_Do_you_need_to_install_type_definitions_for_jQuery_Try_npm_i_save_dev_types_Slashjquery
	case "describe", "suite", "it", "test":
		return has_types ? diag.Cannot_find_name_0_Do_you_need_to_install_type_definitions_for_a_test_runner_Try_npm_i_save_dev_types_Slashjest_or_npm_i_save_dev_types_Slashmocha_and_then_add_jest_or_mocha_to_the_types_field_in_your_tsconfig : diag.Cannot_find_name_0_Do_you_need_to_install_type_definitions_for_a_test_runner_Try_npm_i_save_dev_types_Slashjest_or_npm_i_save_dev_types_Slashmocha
	case "process", "require", "Buffer", "module":
		return has_types ? diag.Cannot_find_name_0_Do_you_need_to_install_type_definitions_for_node_Try_npm_i_save_dev_types_Slashnode_and_then_add_node_to_the_types_field_in_your_tsconfig : diag.Cannot_find_name_0_Do_you_need_to_install_type_definitions_for_node_Try_npm_i_save_dev_types_Slashnode
	case "Bun":
		return has_types ? diag.Cannot_find_name_0_Do_you_need_to_install_type_definitions_for_Bun_Try_npm_i_save_dev_types_Slashbun_and_then_add_bun_to_the_types_field_in_your_tsconfig : diag.Cannot_find_name_0_Do_you_need_to_install_type_definitions_for_Bun_Try_npm_i_save_dev_types_Slashbun
	case "Map", "Set", "Promise", "Symbol", "WeakMap", "WeakSet", "Iterator", "AsyncIterator", "SharedArrayBuffer",
	     "Atomics", "AsyncIterable", "AsyncIterableIterator", "AsyncGenerator", "AsyncGeneratorFunction", "BigInt",
	     "Reflect", "BigInt64Array", "BigUint64Array":
		return diag.Cannot_find_name_0_Do_you_need_to_change_your_target_library_Try_changing_the_lib_compiler_option_to_1_or_later
	case "await":
		if node.parent != nil && node.parent.kind == .Call_Expression {
			return diag.Cannot_find_name_0_Did_you_mean_to_write_this_in_an_async_function
		}
	}
	if node.parent != nil && node.parent.kind == .Shorthand_Property_Assignment {
		return diag.No_value_exists_in_scope_for_the_shorthand_property_0_Either_declare_one_or_provide_an_initializer
	}
	return diag.Cannot_find_name_0
}

get_resolved_symbol :: proc(c: ^Checker, node: ^Node) -> ^Symbol {
	links := get_node_links(c, node)
	if links.resolved_symbol == nil {
		sym: ^Symbol
		if !ast.node_is_missing(node) {
			sym = resolve_name(c, node, escaped_text_of(node), ast.SYMBOL_VALUE | {.Export_Value}, get_cannot_find_name_diagnostic_for_name(c, node), !is_write_only_access(node), false, node)
		}
		links.resolved_symbol = sym != nil ? sym : c.unknown_symbol
	}
	return links.resolved_symbol
}

is_this_in_type_query :: proc(node: ^Node) -> bool {
	if !ast.is_this_identifier(node) { return false }
	n := node
	for n.parent != nil && n.parent.kind == .Qualified_Name && n.parent.data.(ast.Pair).first == n {
		n = n.parent
	}
	return n.parent != nil && n.parent.kind == .Type_Query
}

// ---------------------------------------------------------------------------
// Access kinds (TS utilities isWriteOnlyAccess / isWriteAccess)

Access_Kind :: enum u8 { Read, Write, Read_Write }

access_kind :: proc(node: ^Node) -> Access_Kind {
	parent := node.parent
	if parent == nil { return .Read }
	#partial switch parent.kind {
	case .Parenthesized_Expression:
		return access_kind(parent)
	case .Prefix_Unary_Expression, .Postfix_Unary_Expression:
		op := parent.data.(ast.Single).op
		return op == .Plus_Plus_Token || op == .Minus_Minus_Token ? .Read_Write : .Read
	case .Binary_Expression:
		b := parent.data.(ast.Binary)
		op := b.operator_token.kind
		if b.left == node && ast.is_assignment_operator(op) {
			if op == .Equals_Token { return .Write }
			return .Read_Write
		}
		return .Read
	case .Property_Access_Expression:
		return parent.data.(ast.Access).name != node ? .Read : access_kind(parent)
	case .Property_Assignment:
		parent_access := access_kind(parent.parent)
		return node == parent.data.(ast.Variable_Like).name ? reverse_access_kind(parent_access) : parent_access
	case .Shorthand_Property_Assignment:
		return node == parent.data.(ast.Variable_Like).initializer ? .Read : access_kind(parent.parent)
	case .Array_Literal_Expression:
		return access_kind(parent)
	case .For_In_Statement, .For_Of_Statement:
		return node == parent.data.(ast.For_Like).initializer ? .Write : .Read
	}
	return .Read
}

reverse_access_kind :: proc(a: Access_Kind) -> Access_Kind {
	switch a {
	case .Read:       return .Write
	case .Write:      return .Read
	case .Read_Write: return .Read_Write
	}
	return .Read
}

is_write_only_access :: proc(node: ^Node) -> bool { return access_kind(node) == .Write }
is_write_access :: proc(node: ^Node) -> bool { return access_kind(node) != .Read }

// ---------------------------------------------------------------------------
// References

get_flow_cache_key :: proc(c: ^Checker, node: ^Node, declared_type, initial_type: ^Type, flow_container: ^Node) -> (string, bool) {
	container_id := flow_container != nil ? itoa(int(node_id(flow_container))) : "-1"
	#partial switch node.kind {
	case .Identifier:
		if !is_this_in_type_query(node) {
			symbol := get_resolved_symbol(c, node)
			if symbol == c.unknown_symbol { return "", false }
			return strings.concatenate({container_id, "|", itoa(int(declared_type.id)), "|", itoa(int(initial_type.id)), "|", itoa(int(symbol_id(symbol)))}, c.allocator), true
		}
		return strings.concatenate({"0|", container_id, "|", itoa(int(declared_type.id)), "|", itoa(int(initial_type.id))}, c.allocator), true
	case .This_Keyword:
		return strings.concatenate({"0|", container_id, "|", itoa(int(declared_type.id)), "|", itoa(int(initial_type.id))}, c.allocator), true
	case .Non_Null_Expression, .Parenthesized_Expression:
		return get_flow_cache_key(c, ast.expression_of(node), declared_type, initial_type, flow_container)
	case .Qualified_Name:
		q := node.data.(ast.Pair)
		left, ok := get_flow_cache_key(c, q.first, declared_type, initial_type, flow_container)
		if !ok { return "", false }
		return strings.concatenate({left, ".", ast.identifier_text(q.second)}, c.allocator), true
	case .Property_Access_Expression, .Element_Access_Expression:
		if prop_name, ok := get_accessed_property_name(c, node); ok {
			key, kok := get_flow_cache_key(c, ast.expression_of(node), declared_type, initial_type, flow_container)
			if !kok { return "", false }
			return strings.concatenate({key, ".", prop_name}, c.allocator), true
		}
		if node.kind == .Element_Access_Expression {
			arg := node.data.(ast.Access).name
			if arg != nil && arg.kind == .Identifier {
				symbol := get_resolved_symbol(c, arg)
				if is_constant_variable(c, symbol) || is_parameter_or_mutable_local_variable(c, symbol) && !is_symbol_assigned(c, symbol) {
					key, kok := get_flow_cache_key(c, ast.expression_of(node), declared_type, initial_type, flow_container)
					if !kok { return "", false }
					return strings.concatenate({key, ".@", itoa(int(symbol_id(symbol)))}, c.allocator), true
				}
			}
		}
	case .Object_Binding_Pattern, .Array_Binding_Pattern, .Function_Declaration, .Function_Expression, .Arrow_Function, .Method_Declaration:
		return strings.concatenate({itoa(int(node_id(node))), "#", itoa(int(declared_type.id))}, c.allocator), true
	}
	return "", false
}

is_matching_reference :: proc(c: ^Checker, source, target: ^Node) -> bool {
	#partial switch target.kind {
	case .Parenthesized_Expression, .Non_Null_Expression:
		return is_matching_reference(c, source, ast.expression_of(target))
	case .Binary_Expression:
		b := target.data.(ast.Binary)
		return ast.is_assignment_expression(target) && is_matching_reference(c, source, b.left) ||
			b.operator_token.kind == .Comma_Token && is_matching_reference(c, source, b.right)
	}
	#partial switch source.kind {
	case .Meta_Property:
		return target.kind == .Meta_Property &&
			source.data.(ast.Single).op == target.data.(ast.Single).op &&
			ast.identifier_text(source.data.(ast.Single).child) == ast.identifier_text(target.data.(ast.Single).child)
	case .Identifier, .Private_Identifier:
		if is_this_in_type_query(source) { return target.kind == .This_Keyword }
		if target.kind == .Identifier && get_resolved_symbol(c, source) == get_resolved_symbol(c, target) { return true }
		if target.kind == .Variable_Declaration || target.kind == .Binding_Element {
			return get_export_symbol_of_value_symbol_if_exported(c, get_resolved_symbol(c, source)) == get_symbol_of_declaration(c, target)
		}
		return false
	case .This_Keyword:
		return target.kind == .This_Keyword
	case .Super_Keyword:
		return target.kind == .Super_Keyword
	case .Non_Null_Expression, .Parenthesized_Expression, .Satisfies_Expression:
		return is_matching_reference(c, ast.expression_of(source), target)
	case .Property_Access_Expression, .Element_Access_Expression:
		if source_name, ok := get_accessed_property_name(c, source); ok {
			if ast.is_access_expression(target) {
				if target_name, tok := get_accessed_property_name(c, target); tok {
					return target_name == source_name && is_matching_reference(c, ast.expression_of(source), ast.expression_of(target))
				}
			}
		}
		if source.kind == .Element_Access_Expression && target.kind == .Element_Access_Expression {
			sarg := source.data.(ast.Access).name
			targ := target.data.(ast.Access).name
			if sarg != nil && targ != nil && sarg.kind == .Identifier && targ.kind == .Identifier {
				symbol := get_resolved_symbol(c, sarg)
				if symbol == get_resolved_symbol(c, targ) && (is_constant_variable(c, symbol) || is_parameter_or_mutable_local_variable(c, symbol) && !is_symbol_assigned(c, symbol)) {
					return is_matching_reference(c, ast.expression_of(source), ast.expression_of(target))
				}
			}
		}
	case .Qualified_Name:
		if !ast.is_access_expression(target) { return false }
		q := source.data.(ast.Pair)
		name, ok := get_accessed_property_name(c, target)
		return ok && ast.identifier_text(q.second) == name && is_matching_reference(c, q.first, ast.expression_of(target))
	case .Binary_Expression:
		b := source.data.(ast.Binary)
		return b.operator_token.kind == .Comma_Token && is_matching_reference(c, b.right, target)
	}
	return false
}

index_of_node :: proc(list: ^ast.Node_List, n: ^Node) -> int {
	if list == nil { return -1 }
	for x, i in list.nodes { if x == n { return i } }
	return -1
}

get_accessed_property_name :: proc(c: ^Checker, access: ^Node) -> (string, bool) {
	#partial switch access.kind {
	case .Property_Access_Expression:
		return escaped_text_of(access.data.(ast.Access).name), true
	case .Element_Access_Expression:
		return try_get_element_access_expression_name(c, access)
	case .Binding_Element:
		name, ok := get_destructuring_property_name(c, access)
		if !ok { return "", false }
		return ast.escape_leading_underscores(name), true
	case .Parameter:
		return itoa(index_of_node(ast.parameters_of(access.parent), access)), true
	}
	return "", false
}

try_get_name_from_type :: proc(type: ^Type) -> (string, bool) {
	if type.flags & TF_Unique_ES_Symbol != 0 { return type.data.(Unique_Symbol_Data).escaped_name, true }
	if type.flags & TF_String_Literal != 0 { return ast.escape_leading_underscores(type.data.(Literal_Data).value.(string)), true }
	if type.flags & TF_Number_Literal != 0 { return ast.escape_leading_underscores(jsnum.to_string(type.data.(Literal_Data).value.(f64))), true }
	return "", false
}

try_get_element_access_expression_name :: proc(c: ^Checker, node: ^Node) -> (string, bool) {
	arg := node.data.(ast.Access).name
	if arg == nil { return "", false }
	if ast.is_string_or_numeric_literal_like(arg) { return ast.escape_leading_underscores(ast.identifier_text(arg)), true }
	if ast.is_entity_name_expression(arg) { return try_get_name_from_entity_name_expression(c, arg) }
	return "", false
}

try_get_name_from_entity_name_expression :: proc(c: ^Checker, node: ^Node) -> (string, bool) {
	symbol := resolve_entity_name(c, node, ast.SYMBOL_VALUE, true)
	if symbol == nil || !(is_constant_variable(c, symbol) || .Enum_Member in symbol.flags) { return "", false }
	declaration := symbol.value_declaration
	if declaration == nil { return "", false }
	if type := try_get_type_from_effective_type_node(c, declaration); type != nil {
		if name, ok := try_get_name_from_type(type); ok { return name, true }
	}
	if has_only_expression_initializer(declaration) && is_block_scoped_name_declared_before_use(c, declaration, node) {
		if init := ast.initializer(declaration); init != nil {
			initializer_type := ast.is_binding_pattern(declaration.parent) ? get_type_for_binding_element(c, declaration) : get_type_of_expression(c, init)
			if initializer_type != nil { return try_get_name_from_type(initializer_type) }
			return "", false
		}
		if declaration.kind == .Enum_Member {
			return get_text_of_property_name(declaration.data.(ast.Variable_Like).name)
		}
	}
	return "", false
}

// hasOnlyExpressionInitializer
has_only_expression_initializer :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Variable_Declaration, .Parameter, .Binding_Element, .Property_Declaration, .Property_Assignment, .Enum_Member:
		return true
	}
	return false
}

// getTextOfPropertyName
get_text_of_property_name :: proc(name: ^Node) -> (string, bool) {
	if name == nil { return "", false }
	#partial switch name.kind {
	case .Identifier, .Private_Identifier:
		return escaped_text_of(name), true
	case .String_Literal, .Numeric_Literal, .Big_Int_Literal, .No_Substitution_Template_Literal:
		return ast.escape_leading_underscores(ast.identifier_text(name)), true
	case .Computed_Property_Name:
		expr := ast.expression_of(name)
		if ast.is_string_or_numeric_literal_like(expr) { return ast.escape_leading_underscores(ast.identifier_text(expr)), true }
		if ast.is_signed_numeric_literal(expr) {
			op := expr.data.(ast.Single)
			text := ast.identifier_text(op.child)
			if op.op == .Minus_Token { return strings.concatenate({"-", text}), true }
			return text, true
		}
	}
	return "", false
}

contains_matching_reference :: proc(c: ^Checker, source_in, target: ^Node) -> bool {
	source := source_in
	for ast.is_access_expression(source) {
		source = ast.expression_of(source)
		if is_matching_reference(c, source, target) { return true }
	}
	return false
}

optional_chain_contains_reference :: proc(c: ^Checker, source_in, target: ^Node) -> bool {
	source := source_in
	for ast.is_optional_chain(source) {
		source = ast.expression_of(source)
		if is_matching_reference(c, source, target) { return true }
	}
	return false
}

// ---------------------------------------------------------------------------
// Discriminants

is_discriminant_property :: proc(c: ^Checker, type: ^Type, name: string) -> bool {
	if type != nil && type.flags & TF_Union != 0 {
		prop := get_union_or_intersection_property(c, type, name)
		if prop != nil && get_check_flags(prop) & CF_Synthetic_Property != 0 {
			links := get_symbol_links(c, prop)
			if links.is_discriminant_property == nil {
				links.is_discriminant_property = get_check_flags(prop) & CF_Discriminant == CF_Discriminant && !is_generic_type(c, get_type_of_symbol(c, prop))
			}
			return links.is_discriminant_property.(bool)
		}
	}
	return false
}

find_discriminant_properties :: proc(c: ^Checker, source_properties: []^Symbol, target: ^Type) -> []^Symbol {
	result: [dynamic]^Symbol
	for p in source_properties {
		if is_discriminant_property(c, target, p.escaped_name) {
			if result == nil { result = make([dynamic]^Symbol, c.allocator) }
			append(&result, p)
		}
	}
	return result[:]
}

map_types_by_key_property :: proc(c: ^Checker, types: []^Type, name: string) -> ^map[Type_Id]^Type {
	m := new(map[Type_Id]^Type, c.allocator)
	m^ = make(map[Type_Id]^Type, c.allocator)
	count := 0
	for type in types {
		if type.flags & (TF_Object | TF_Intersection | TF_Instantiable_Non_Primitive) != 0 {
			discriminant := get_type_of_property_of_type(c, type, name)
			if discriminant != nil {
				if !is_literal_type(discriminant) { return nil }
				duplicate := false
				ds := discriminant.flags & TF_Union != 0 ? union_types(discriminant) : []^Type{discriminant}
				for t in ds {
					id := get_regular_type_of_literal_type(c, t).id
					existing, found := m^[id]
					if !found {
						m^[id] = type
					} else if existing != c.unknown_type {
						m^[id] = c.unknown_type
						duplicate = true
					}
				}
				if !duplicate { count += 1 }
			}
		}
	}
	return count >= 10 && count * 2 >= len(types) ? m : nil
}

get_key_property_name :: proc(c: ^Checker, union_type: ^Type) -> (string, bool) {
	types := union_types(union_type)
	if len(types) < 10 || get_object_flags(union_type) & OF_Primitive_Union != 0 { return "", false }
	n := 0
	for t in types { if t.flags & (TF_Object | TF_Instantiable_Non_Primitive) != 0 { n += 1 } }
	if n < 10 { return "", false }
	ud := union_data(union_type)
	if !ud.key_property_name_set {
		ud.key_property_name_set = true
		key_property_name := ""
		found := false
		outer: for t in types {
			if t.flags & (TF_Object | TF_Instantiable_Non_Primitive) != 0 {
				for p in get_properties_of_type(c, t) {
					if is_unit_type(get_type_of_symbol(c, p)) { key_property_name = p.escaped_name; found = true; break outer }
				}
			}
		}
		m: ^map[Type_Id]^Type
		if found { m = map_types_by_key_property(c, types, key_property_name) }
		ud.key_property_name = m != nil ? key_property_name : ""
		ud.constituent_map = m
	}
	return ud.key_property_name, len(ud.key_property_name) > 0
}

get_constituent_type_for_key_type :: proc(c: ^Checker, union_type, key_type: ^Type) -> ^Type {
	m := union_data(union_type).constituent_map
	if m == nil { return nil }
	result, ok := m^[get_regular_type_of_literal_type(c, key_type).id]
	if !ok || result == c.unknown_type { return nil }
	return result
}

get_matching_union_constituent_for_type :: proc(c: ^Checker, union_type, type: ^Type) -> ^Type {
	key_property_name, ok := get_key_property_name(c, union_type)
	if !ok { return nil }
	prop_type := get_type_of_property_of_type(c, type, key_property_name)
	return prop_type != nil ? get_constituent_type_for_key_type(c, union_type, prop_type) : nil
}

get_matching_union_constituent_for_object_literal :: proc(c: ^Checker, union_type: ^Type, node: ^Node) -> ^Type {
	key_property_name, ok := get_key_property_name(c, union_type)
	if !ok { return nil }
	for p in ast.list_of(node).nodes {
		if p.symbol != nil && p.kind == .Property_Assignment && p.symbol.escaped_name == key_property_name {
			init := p.data.(ast.Variable_Like).initializer
			if is_possibly_discriminant_value(init) {
				prop_type := get_context_free_type_of_expression(c, init)
				return prop_type != nil ? get_constituent_type_for_key_type(c, union_type, prop_type) : nil
			}
		}
	}
	return nil
}

is_possibly_discriminant_value :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Identifier, .String_Literal, .No_Substitution_Template_Literal, .Numeric_Literal, .Big_Int_Literal,
	     .Template_Expression, .True_Keyword, .False_Keyword, .Null_Keyword, .Undefined_Keyword:
		return true
	case .Property_Access_Expression, .Parenthesized_Expression:
		return is_possibly_discriminant_value(ast.expression_of(node))
	case .Jsx_Expression:
		e := ast.expression_of(node)
		return e == nil || is_possibly_discriminant_value(e)
	}
	return false
}

is_or_contains_matching_reference :: proc(c: ^Checker, source, target: ^Node) -> bool {
	return is_matching_reference(c, source, target) || contains_matching_reference(c, source, target)
}

has_matching_argument :: proc(c: ^Checker, expression, reference: ^Node) -> bool {
	call := expression.data.(ast.Call)
	if call.arguments != nil {
		for argument in call.arguments.nodes {
			if is_or_contains_matching_reference(c, reference, argument) || optional_chain_contains_reference(c, argument, reference) { return true }
		}
	}
	if call.expression.kind == .Property_Access_Expression && is_or_contains_matching_reference(c, reference, ast.expression_of(call.expression)) {
		return true
	}
	return false
}

get_flow_node_id :: proc(c: ^Checker, flow: ^ast.Flow_Node) -> u32 {
	if flow.id == 0 {
		c.next_flow_id += 1
		flow.id = c.next_flow_id
	}
	return flow.id
}

type_maybe_assignable_to :: proc(c: ^Checker, source, target: ^Type) -> bool {
	if source.flags & TF_Union == 0 { return is_type_assignable_to(c, source, target) }
	for t in union_types(source) { if is_type_assignable_to(c, t, target) { return true } }
	return false
}

get_assignment_reduced_type :: proc(c: ^Checker, declared_type, assigned_type: ^Type) -> ^Type {
	if declared_type == assigned_type { return declared_type }
	if assigned_type.flags & TF_Never != 0 { return assigned_type }
	key := strings.concatenate({"A", itoa(int(declared_type.id)), ",", itoa(int(assigned_type.id))}, c.allocator)
	if t, ok := c.cached_types[key]; ok { return t }
	t := get_assignment_reduced_type_worker(c, declared_type, assigned_type)
	c.cached_types[key] = t
	return t
}

get_assignment_reduced_type_worker :: proc(c: ^Checker, declared_type, assigned_type: ^Type) -> ^Type {
	filtered_type := filter_type(c, declared_type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
		return type_maybe_assignable_to(c, cast(^Type)data, t)
	}, assigned_type)
	reduced_type := filtered_type
	if assigned_type.flags & TF_Boolean_Literal != 0 && is_fresh_literal_type(assigned_type) {
		reduced_type = map_type(c, filtered_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_fresh_type_of_literal_type(c, t) })
	}
	return is_type_assignable_to(c, assigned_type, reduced_type) ? reduced_type : declared_type
}

is_function_object_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if get_object_flags(type) & OF_Evolving_Array != 0 { return false }
	resolved := resolve_structured_type_members(c, type)
	if len(resolved.call_signatures) > 0 || len(resolved.construct_signatures) > 0 { return true }
	if resolved.members != nil && ast.symbol_table_get(resolved.members, "bind") != nil {
		return is_type_subtype_of(c, type, c.global_function_type)
	}
	return false
}

// ---------------------------------------------------------------------------
// Type facts

get_type_facts :: proc(c: ^Checker, type: ^Type, mask: Type_Facts) -> Type_Facts {
	return get_type_facts_worker(c, type, mask) & mask
}

has_type_facts :: proc(c: ^Checker, type: ^Type, mask: Type_Facts) -> bool {
	return get_type_facts(c, type, mask) != 0
}

get_type_facts_worker :: proc(c: ^Checker, type_in: ^Type, caller_only_needs: Type_Facts) -> Type_Facts {
	type := type_in
	if type.flags & (TF_Intersection | TF_Instantiable) != 0 {
		bc := get_base_constraint_of_type(c, type)
		type = bc != nil ? bc : c.unknown_type
	}
	flags := type.flags
	snc := c.strict_null_checks
	if flags & (TF_String | TF_String_Mapping) != 0 {
		return snc ? TFA_String_Strict_Facts : TFA_String_Facts
	}
	if flags & (TF_String_Literal | TF_Template_Literal) != 0 {
		is_empty := false
		if flags & TF_String_Literal != 0 { is_empty = type.data.(Literal_Data).value.(string) == "" }
		if snc { return is_empty ? TFA_Empty_String_Strict_Facts : TFA_Non_Empty_String_Strict_Facts }
		return is_empty ? TFA_Empty_String_Facts : TFA_Non_Empty_String_Facts
	}
	if flags & (TF_Number | TF_Enum) != 0 {
		return snc ? TFA_Number_Strict_Facts : TFA_Number_Facts
	}
	if flags & TF_Number_Literal != 0 {
		is_zero := type.data.(Literal_Data).value.(f64) == 0
		if snc { return is_zero ? TFA_Zero_Number_Strict_Facts : TFA_Non_Zero_Number_Strict_Facts }
		return is_zero ? TFA_Zero_Number_Facts : TFA_Non_Zero_Number_Facts
	}
	if flags & TF_BigInt != 0 {
		return snc ? TFA_BigInt_Strict_Facts : TFA_BigInt_Facts
	}
	if flags & TF_BigInt_Literal != 0 {
		is_zero := is_zero_big_int(type)
		if snc { return is_zero ? TFA_Zero_BigInt_Strict_Facts : TFA_Non_Zero_BigInt_Strict_Facts }
		return is_zero ? TFA_Zero_BigInt_Facts : TFA_Non_Zero_BigInt_Facts
	}
	if flags & TF_Boolean != 0 {
		return snc ? TFA_Boolean_Strict_Facts : TFA_Boolean_Facts
	}
	if flags & TF_Boolean_Like != 0 {
		is_false := type == c.false_type || type == c.regular_false_type
		if snc { return is_false ? TFA_False_Strict_Facts : TFA_True_Strict_Facts }
		return is_false ? TFA_False_Facts : TFA_True_Facts
	}
	if flags & TF_Object != 0 {
		possible_facts := snc ? TFA_Empty_Object_Strict_Facts | TFA_Function_Strict_Facts | TFA_Object_Strict_Facts : TFA_Empty_Object_Facts | TFA_Function_Facts | TFA_Object_Facts
		if caller_only_needs & possible_facts == 0 { return 0 }
		if get_object_flags(type) & OF_Anonymous != 0 && is_empty_object_type(c, type) {
			return snc ? TFA_Empty_Object_Strict_Facts : TFA_Empty_Object_Facts
		}
		if is_function_object_type(c, type) {
			return snc ? TFA_Function_Strict_Facts : TFA_Function_Facts
		}
		return snc ? TFA_Object_Strict_Facts : TFA_Object_Facts
	}
	if flags & TF_Void != 0 { return TFA_Void_Facts }
	if flags & TF_Undefined != 0 { return TFA_Undefined_Facts }
	if flags & TF_Null != 0 { return TFA_Null_Facts }
	if flags & TF_ES_Symbol_Like != 0 { return snc ? TFA_Symbol_Strict_Facts : TFA_Symbol_Facts }
	if flags & TF_Non_Primitive != 0 { return snc ? TFA_Object_Strict_Facts : TFA_Object_Facts }
	if flags & TF_Never != 0 { return TFA_None }
	if flags & TF_Union != 0 {
		facts := TFA_None
		for t in union_types(type) { facts |= get_type_facts_worker(c, t, caller_only_needs) }
		return facts
	}
	if flags & TF_Intersection != 0 { return get_intersection_type_facts(c, type, caller_only_needs) }
	return TFA_Unknown_Facts
}

get_intersection_type_facts :: proc(c: ^Checker, type: ^Type, caller_only_needs: Type_Facts) -> Type_Facts {
	ignore_objects := maybe_type_of_kind(c, type, TF_Primitive)
	ored_facts := TFA_None
	anded_facts := TFA_All
	for t in union_types(type) {
		if !(ignore_objects && t.flags & TF_Object != 0) {
			f := get_type_facts_worker(c, t, caller_only_needs)
			ored_facts |= f
			anded_facts &= f
		}
	}
	return ored_facts & TFA_Or_Facts_Mask | anded_facts & TFA_And_Facts_Mask
}

get_type_with_facts :: proc(c: ^Checker, type: ^Type, include: Type_Facts) -> ^Type {
	inc := include
	return filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool { return has_type_facts(c, t, (cast(^Type_Facts)data)^) }, &inc)
}

get_adjusted_type_with_facts :: proc(c: ^Checker, type: ^Type, facts: Type_Facts) -> ^Type {
	reduced := recombine_unknown_type(c, get_type_with_facts(c, c.strict_null_checks && type.flags & TF_Unknown != 0 ? c.unknown_union_type : type, facts))
	if c.strict_null_checks {
		switch facts {
		case TFA_NE_Undefined:
			return remove_nullable_by_intersection(c, reduced, TFA_EQ_Undefined, TFA_EQ_Null, TFA_Is_Null, c.null_type)
		case TFA_NE_Null:
			return remove_nullable_by_intersection(c, reduced, TFA_EQ_Null, TFA_EQ_Undefined, TFA_Is_Undefined, c.undefined_type)
		case TFA_NE_Undefined_Or_Null, TFA_Truthy:
			return map_type(c, reduced, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type {
				return has_type_facts(c, t, TFA_EQ_Undefined_Or_Null) ? get_global_non_nullable_type_instantiation(c, t) : t
			})
		}
	}
	return reduced
}

Remove_Nullable_Ctx :: struct {
	target_facts, other_facts, other_includes_facts, facts: Type_Facts,
	empty_and_other_union: ^Type,
}

remove_nullable_by_intersection :: proc(c: ^Checker, type: ^Type, target_facts, other_facts, other_includes_facts: Type_Facts, other_type: ^Type) -> ^Type {
	facts := get_type_facts(c, type, TFA_EQ_Undefined | TFA_EQ_Null | TFA_Is_Undefined | TFA_Is_Null)
	if facts & target_facts == 0 { return type }
	ctx := Remove_Nullable_Ctx{target_facts, other_facts, other_includes_facts, facts, get_union_type(c, {c.empty_object_type, other_type})}
	return map_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
		x := cast(^Remove_Nullable_Ctx)data
		if !has_type_facts(c, t, x.target_facts) { return t }
		other := x.facts & x.other_includes_facts == 0 && has_type_facts(c, t, x.other_facts) ? x.empty_and_other_union : c.empty_object_type
		return get_intersection_type(c, {t, other})
	}, &ctx)
}

recombine_unknown_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return type == c.unknown_union_type ? c.unknown_type : type
}

maybe_type_of_kind :: proc(c: ^Checker, type: ^Type, kind: Type_Flags) -> bool {
	if type.flags & kind != 0 { return true }
	if type.flags & TF_Union_Or_Intersection != 0 {
		for t in union_types(type) { if maybe_type_of_kind(c, t, kind) { return true } }
	}
	return false
}

// ---------------------------------------------------------------------------
// Destructured, assigned and initial types

get_type_with_default :: proc(c: ^Checker, type: ^Type, default_expression: ^Node) -> ^Type {
	if default_expression == nil { return type }
	return get_union_type(c, {get_non_undefined_type(c, type), get_type_of_expression(c, default_expression)})
}

get_type_of_destructured_property :: proc(c: ^Checker, type: ^Type, name: ^Node) -> ^Type {
	name_type := get_literal_type_from_property_name(c, name)
	if !is_type_usable_as_property_name(name_type) { return c.error_type }
	text := get_property_name_from_type(name_type)
	if t := get_type_of_property_of_type(c, type, text); t != nil { return t }
	info := get_applicable_index_info_for_name(c, type, text)
	if info != nil {
		if t := include_undefined_in_index_signature(c, info.type); t != nil { return t }
	}
	return c.error_type
}

get_type_of_destructured_array_element :: proc(c: ^Checker, type: ^Type, index: int) -> ^Type {
	if every_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_tuple_like_type(c, t) }) {
		if t := get_tuple_element_type(c, type, index); t != nil { return t }
	}
	if t := include_undefined_in_index_signature(c, check_iterated_type_or_element_type(c, IU_Destructuring, type, c.undefined_type, nil)); t != nil { return t }
	return c.error_type
}

include_undefined_in_index_signature :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type == nil { return nil }
	return c.options.no_unchecked_indexed_access.? or_else false ? get_union_type(c, {type, c.missing_type}) : type
}

get_type_of_destructured_spread_expression :: proc(c: ^Checker, type: ^Type) -> ^Type {
	t := check_iterated_type_or_element_type(c, IU_Destructuring, type, c.undefined_type, nil)
	return create_array_type(c, t != nil ? t : c.error_type)
}

get_assigned_type_of_binary_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	parent := node.parent
	is_destructuring_default_assignment := parent.kind == .Array_Literal_Expression && is_destructuring_assignment_target(parent) ||
		parent.kind == .Property_Assignment && is_destructuring_assignment_target(parent.parent)
	right := node.data.(ast.Binary).right
	return is_destructuring_default_assignment ? get_type_with_default(c, get_assigned_type(c, node), right) : get_type_of_expression(c, right)
}

is_destructuring_assignment_target :: proc(parent: ^Node) -> bool {
	pp := parent.parent
	return pp.kind == .Binary_Expression && pp.data.(ast.Binary).left == parent ||
		pp.kind == .For_Of_Statement && pp.data.(ast.For_Like).initializer == parent
}

get_assigned_type_of_array_literal_element :: proc(c: ^Checker, node, element: ^Node) -> ^Type {
	return get_type_of_destructured_array_element(c, get_assigned_type(c, node), index_of_node(ast.list_of(node), element))
}

get_assigned_type_of_spread_expression :: proc(c: ^Checker, node: ^Node) -> ^Type {
	return get_type_of_destructured_spread_expression(c, get_assigned_type(c, node.parent))
}

get_assigned_type_of_property_assignment :: proc(c: ^Checker, node: ^Node) -> ^Type {
	return get_type_of_destructured_property(c, get_assigned_type(c, node.parent), node.data.(ast.Variable_Like).name)
}

get_assigned_type_of_shorthand_property_assignment :: proc(c: ^Checker, node: ^Node) -> ^Type {
	return get_type_with_default(c, get_assigned_type_of_property_assignment(c, node), node.data.(ast.Variable_Like).initializer)
}

get_assigned_type :: proc(c: ^Checker, node: ^Node) -> ^Type {
	parent := node.parent
	#partial switch parent.kind {
	case .For_In_Statement:
		return c.string_type
	case .For_Of_Statement:
		t := check_right_hand_side_of_for_of(c, parent)
		return t != nil ? t : c.error_type
	case .Binary_Expression:
		return get_assigned_type_of_binary_expression(c, parent)
	case .Delete_Expression:
		return c.undefined_type
	case .Array_Literal_Expression:
		return get_assigned_type_of_array_literal_element(c, parent, node)
	case .Spread_Element:
		return get_assigned_type_of_spread_expression(c, parent)
	case .Property_Assignment:
		return get_assigned_type_of_property_assignment(c, parent)
	case .Shorthand_Property_Assignment:
		return get_assigned_type_of_shorthand_property_assignment(c, parent)
	}
	return c.error_type
}

get_initial_type_of_binding_element :: proc(c: ^Checker, node: ^Node) -> ^Type {
	pattern := node.parent
	parent_type := get_initial_type(c, pattern.parent)
	d := node.data.(ast.Variable_Like)
	type: ^Type
	if pattern.kind == .Object_Binding_Pattern {
		type = get_type_of_destructured_property(c, parent_type, d.property_name != nil ? d.property_name : d.name)
	} else if d.dot_dot_dot_token == nil {
		type = get_type_of_destructured_array_element(c, parent_type, index_of_node(ast.list_of(pattern), node))
	} else {
		type = get_type_of_destructured_spread_expression(c, parent_type)
	}
	return get_type_with_default(c, type, d.initializer)
}

get_type_of_initializer :: proc(c: ^Checker, node: ^Node) -> ^Type {
	links := get_node_links(c, node)
	return links.resolved_type != nil ? links.resolved_type : get_type_of_expression(c, node)
}

get_initial_type_of_variable_declaration :: proc(c: ^Checker, node: ^Node) -> ^Type {
	if init := ast.initializer(node); init != nil { return get_type_of_initializer(c, init) }
	pp := node.parent.parent
	if pp.kind == .For_In_Statement { return c.string_type }
	if pp.kind == .For_Of_Statement {
		t := check_right_hand_side_of_for_of(c, pp)
		return t != nil ? t : c.error_type
	}
	return c.error_type
}

get_initial_type :: proc(c: ^Checker, node: ^Node) -> ^Type {
	return node.kind == .Variable_Declaration ? get_initial_type_of_variable_declaration(c, node) : get_initial_type_of_binding_element(c, node)
}

is_empty_array_assignment :: proc(node: ^Node) -> bool {
	if node.kind == .Variable_Declaration {
		init := ast.initializer(node)
		if init != nil && is_empty_array_literal(init) { return true }
	}
	return node.kind != .Binding_Element && node.parent.kind == .Binary_Expression && is_empty_array_literal(node.parent.data.(ast.Binary).right)
}

get_reference_candidate :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Parenthesized_Expression:
		return get_reference_candidate(ast.expression_of(node))
	case .Binary_Expression:
		b := node.data.(ast.Binary)
		#partial switch b.operator_token.kind {
		case .Equals_Token, .Bar_Bar_Equals_Token, .Ampersand_Ampersand_Equals_Token, .Question_Question_Equals_Token:
			return get_reference_candidate(b.left)
		case .Comma_Token:
			return get_reference_candidate(b.right)
		}
	}
	return node
}

get_reference_root :: proc(node: ^Node) -> ^Node {
	parent := node.parent
	if parent.kind == .Parenthesized_Expression { return get_reference_root(parent) }
	if parent.kind == .Binary_Expression {
		b := parent.data.(ast.Binary)
		if b.operator_token.kind == .Equals_Token && b.left == node || b.operator_token.kind == .Comma_Token && b.right == node {
			return get_reference_root(parent)
		}
	}
	return node
}

case_block_clauses :: proc(switch_statement: ^Node) -> []^Node {
	return ast.list_of(switch_statement.data.(ast.Pair).second).nodes
}

get_type_of_switch_clause :: proc(c: ^Checker, clause: ^Node) -> ^Type {
	if clause.kind == .Case_Clause {
		return get_regular_type_of_literal_type(c, get_type_of_expression(c, clause.data.(ast.Case_Clause).expression))
	}
	return c.never_type
}

get_switch_clause_types :: proc(c: ^Checker, switch_statement: ^Node) -> []^Type {
	links := get_node_links(c, switch_statement)
	if links.switch_types == nil {
		clauses := case_block_clauses(switch_statement)
		types := make([]^Type, len(clauses), c.allocator)
		links.switch_types = types
		for clause, i in clauses { types[i] = get_type_of_switch_clause(c, clause) }
	}
	return links.switch_types
}

// get_switch_clause_type_of_witnesses: "" marks the default clause and duplicates.
get_switch_clause_type_of_witnesses :: proc(c: ^Checker, switch_statement: ^Node) -> ([]string, bool) {
	clauses := case_block_clauses(switch_statement)
	for clause in clauses {
		if clause.kind == .Case_Clause && !ast.is_string_literal_like(clause.data.(ast.Case_Clause).expression) { return nil, false }
	}
	witnesses := make([dynamic]string, 0, len(clauses), c.allocator)
	for clause in clauses {
		text := clause.kind == .Case_Clause ? ast.identifier_text(clause.data.(ast.Case_Clause).expression) : ""
		dup := false
		for w in witnesses { if w == text { dup = true; break } }
		append(&witnesses, text != "" && !dup ? text : "")
	}
	return witnesses[:], true
}

each_type_contained_in :: proc(source: ^Type, types: []^Type) -> bool {
	if source.flags & TF_Union != 0 {
		for t in union_types(source) { if !contains_type_identity(types, t) { return false } }
		return true
	}
	return contains_type_identity(types, source)
}

contains_type_identity :: proc(types: []^Type, t: ^Type) -> bool {
	for x in types { if x == t { return true } }
	return false
}

is_type_subset_of :: proc(c: ^Checker, source, target: ^Type) -> bool {
	return source == target || source.flags & TF_Never != 0 || target.flags & TF_Union != 0 && is_type_subset_of_union(c, source, target)
}

is_type_subset_of_union :: proc(c: ^Checker, source, target: ^Type) -> bool {
	if source.flags & TF_Union != 0 {
		for t in union_types(source) { if !contains_type(union_types(target), t) { return false } }
		return true
	}
	if source.flags & TF_Enum_Like != 0 && get_base_type_of_enum_like_type(c, source) == target { return true }
	return contains_type(union_types(target), source)
}

Replace_Primitives_Ctx :: struct { type_with_literals: ^Type }

replace_primitives_with_literals :: proc(c: ^Checker, type_with_primitives, type_with_literals: ^Type) -> ^Type {
	if maybe_type_of_kind(c, type_with_primitives, TF_String | TF_Template_Literal | TF_Number | TF_BigInt) &&
	   maybe_type_of_kind(c, type_with_literals, TF_String_Literal | TF_Template_Literal | TF_String_Mapping | TF_Number_Literal | TF_BigInt_Literal) {
		ctx := Replace_Primitives_Ctx{type_with_literals}
		return map_type(c, type_with_primitives, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
			lits := (cast(^Replace_Primitives_Ctx)data).type_with_literals
			if t.flags & TF_String != 0 { return extract_types_of_kind(c, lits, TF_String | TF_String_Literal | TF_Template_Literal | TF_String_Mapping) }
			if is_pattern_literal_type(c, t) && !maybe_type_of_kind(c, lits, TF_String | TF_Template_Literal | TF_String_Mapping) { return extract_types_of_kind(c, lits, TF_String_Literal) }
			if t.flags & TF_Number != 0 { return extract_types_of_kind(c, lits, TF_Number | TF_Number_Literal) }
			if t.flags & TF_BigInt != 0 { return extract_types_of_kind(c, lits, TF_BigInt | TF_BigInt_Literal) }
			return t
		}, &ctx)
	}
	return type_with_primitives
}

// ---------------------------------------------------------------------------
// Flow types and evolving arrays

create_flow_type :: proc(c: ^Checker, type: ^Type, incomplete: bool) -> Flow_Type {
	if incomplete { return Flow_Type{type.flags & TF_Never != 0 ? c.silent_never_type : type, true} }
	return Flow_Type{type, false}
}

create_evolving_array_type :: proc(c: ^Checker, element_type: ^Type) -> ^Type {
	result := create_object_type(c, OF_Evolving_Array)
	result.data = Evolving_Array_Data{element_type = element_type}
	return result
}

get_evolving_array_type :: proc(c: ^Checker, element_type: ^Type) -> ^Type {
	if t, ok := c.evolving_array_types[element_type.id]; ok { return t }
	t := create_evolving_array_type(c, element_type)
	c.evolving_array_types[element_type.id] = t
	return t
}

add_evolving_array_element_type :: proc(c: ^Checker, evolving_array_type: ^Type, node: ^Node) -> ^Type {
	element_type := get_regular_type_of_object_literal(c, get_base_type_of_literal_type(c, get_context_free_type_of_expression(c, node)))
	cur := evolving_array_type.data.(Evolving_Array_Data).element_type
	return is_type_subset_of(c, element_type, cur) ? evolving_array_type : get_evolving_array_type(c, get_union_type(c, {cur, element_type}))
}

create_final_array_type :: proc(c: ^Checker, element_type: ^Type) -> ^Type {
	if element_type.flags & TF_Never != 0 { return c.auto_array_type }
	return create_array_type(c, element_type.flags & TF_Union != 0 ? get_union_type(c, union_types(element_type), .Subtype) : element_type)
}

get_final_array_type :: proc(c: ^Checker, evolving_array_type: ^Type) -> ^Type {
	d := &evolving_array_type.data.(Evolving_Array_Data)
	if d.final_array_type == nil { d.final_array_type = create_final_array_type(c, d.element_type) }
	return d.final_array_type
}

finalize_evolving_array_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return get_object_flags(type) & OF_Evolving_Array != 0 ? get_final_array_type(c, type) : type
}

get_element_type_of_evolving_array_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return get_object_flags(type) & OF_Evolving_Array != 0 ? type.data.(Evolving_Array_Data).element_type : c.never_type
}

is_evolving_array_type_list :: proc(types: []^Type) -> bool {
	has_evolving_array_type := false
	for t in types {
		if t.flags & TF_Never == 0 {
			if get_object_flags(t) & OF_Evolving_Array == 0 { return false }
			has_evolving_array_type = true
		}
	}
	return has_evolving_array_type
}

is_evolving_array_operation_target :: proc(c: ^Checker, node: ^Node) -> bool {
	root := get_reference_root(node)
	parent := root.parent
	is_length_push_or_unshift := false
	if parent.kind == .Property_Access_Expression {
		name := parent.data.(ast.Access).name
		is_length_push_or_unshift = ast.identifier_text(name) == "length" ||
			parent.parent.kind == .Call_Expression && name.kind == .Identifier && ast.is_push_or_unshift_identifier(name)
	}
	is_element_assignment := false
	if parent.kind == .Element_Access_Expression && parent.data.(ast.Access).expression == root && parent.parent.kind == .Binary_Expression {
		b := parent.parent.data.(ast.Binary)
		is_element_assignment = b.operator_token.kind == .Equals_Token && b.left == parent && !ast.is_assignment_target(parent.parent) &&
			is_type_assignable_to_kind(c, get_type_of_expression(c, parent.data.(ast.Access).name), TF_Number_Like)
	}
	return is_length_push_or_unshift || is_element_assignment
}

is_declaration_with_explicit_type_annotation :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Variable_Declaration, .Property_Declaration, .Property_Signature, .Parameter:
		if ast.get_effective_type_annotation_node(node) != nil { return true }
		if ast.is_in_js_file(node) {
			init := ast.initializer(node)
			return init != nil && (init.kind == .Function_Expression || init.kind == .Arrow_Function) && ast.get_effective_return_type_node(init) != nil
		}
	}
	return false
}

get_explicit_type_of_symbol :: proc(c: ^Checker, symbol_in: ^Symbol, diagnostic: ^Diagnostic = nil) -> ^Type {
	symbol := resolve_symbol(c, symbol_in)
	if symbol.flags & {.Function, .Method, .Class, .Value_Module} != {} {
		return get_type_of_symbol(c, symbol)
	}
	if symbol.flags & {.Function_Scoped_Variable, .Block_Scoped_Variable, .Property} != {} {
		if get_check_flags(symbol) & CF_Mapped != 0 {
			origin := get_symbol_links(c, symbol).synthetic_origin
			if origin != nil && get_explicit_type_of_symbol(c, origin) != nil {
				return get_type_of_symbol(c, symbol)
			}
		}
		declaration := symbol.value_declaration
		if declaration != nil {
			if is_declaration_with_explicit_type_annotation(declaration) {
				return get_type_of_symbol(c, symbol)
			}
			if declaration.kind == .Variable_Declaration && declaration.parent.parent.kind == .For_Of_Statement {
				statement := declaration.parent.parent
				fl := statement.data.(ast.For_Like)
				expression_type := get_type_of_dotted_name(c, fl.condition, nil)
				if expression_type != nil {
					use := fl.await_modifier != nil ? IU_For_Await_Of : IU_For_Of
					return check_iterated_type_or_element_type(c, use, expression_type, c.undefined_type, nil)
				}
			}
			if diagnostic != nil {
				add_related_info(diagnostic, create_diagnostic_for_node(c, declaration, diag._0_needs_an_explicit_type_annotation, symbol_to_string(c, symbol)))
			}
		}
	}
	return nil
}

get_type_of_dotted_name :: proc(c: ^Checker, node: ^Node, diagnostic: ^Diagnostic) -> ^Type {
	if .In_With_Statement in node.flags { return nil }
	#partial switch node.kind {
	case .Identifier:
		symbol := get_export_symbol_of_value_symbol_if_exported(c, get_resolved_symbol(c, node))
		return get_explicit_type_of_symbol(c, symbol, diagnostic)
	case .This_Keyword:
		return get_explicit_this_type(c, node)
	case .Super_Keyword:
		return check_super_expression(c, node)
	case .Property_Access_Expression:
		type := get_type_of_dotted_name(c, ast.expression_of(node), diagnostic)
		if type != nil {
			name := node.data.(ast.Access).name
			prop: ^Symbol
			if name.kind == .Private_Identifier {
				if type.symbol == nil { return nil }
				prop = get_property_of_type(c, type, get_symbol_name_for_private_identifier(c, type.symbol, ast.identifier_text(name)))
			} else {
				prop = get_property_of_type(c, type, escaped_text_of(name))
			}
			return prop != nil ? get_explicit_type_of_symbol(c, prop, diagnostic) : nil
		}
		return nil
	case .Parenthesized_Expression:
		return get_type_of_dotted_name(c, ast.expression_of(node), diagnostic)
	}
	return nil
}

get_effects_signature :: proc(c: ^Checker, node: ^Node) -> ^Signature {
	links := get_node_links(c, node)
	signature := links.effects_signature
	if signature == nil {
		func_type: ^Type
		if node.kind == .Binary_Expression {
			right_type := check_non_null_expression(c, node.data.(ast.Binary).right)
			func_type = get_symbol_has_instance_method_of_object_type(c, right_type)
		} else {
			expr := node.data.(ast.Call).expression
			if node.parent.kind == .Expression_Statement {
				func_type = get_type_of_dotted_name(c, expr, nil)
			} else if expr.kind != .Super_Keyword {
				if ast.is_optional_chain(node) {
					func_type = check_non_null_type(c, get_optional_expression_type(c, check_expression(c, expr), expr), expr)
				} else {
					func_type = check_non_null_expression(c, expr)
				}
			}
		}
		apparent := func_type != nil ? get_apparent_type(c, func_type) : nil
		signatures := get_signatures_of_type(c, apparent != nil ? apparent : c.unknown_type, .Call)
		candidate: ^Signature
		if len(signatures) == 1 && len(signatures[0].type_parameters) == 0 {
			candidate = signatures[0]
		} else {
			for s in signatures {
				if has_type_predicate_or_never_return_type(c, s) { candidate = get_resolved_signature(c, node); break }
			}
		}
		signature = candidate != nil && has_type_predicate_or_never_return_type(c, candidate) ? candidate : c.unknown_signature
		links.effects_signature = signature
	}
	return signature == c.unknown_signature ? nil : signature
}

has_type_predicate_or_never_return_type :: proc(c: ^Checker, signature: ^Signature) -> bool {
	if get_type_predicate_of_signature(c, signature) != nil { return true }
	if signature.declaration != nil {
		rt := get_return_type_from_annotation(c, signature.declaration)
		return (rt != nil ? rt : c.unknown_type).flags & TF_Never != 0
	}
	return false
}

get_type_predicate_argument :: proc(predicate: ^Type_Predicate, call_expression: ^Node) -> ^Node {
	call := call_expression.data.(ast.Call)
	if predicate.kind == .Identifier || predicate.kind == .Asserts_Identifier {
		if call.arguments == nil || predicate.parameter_index < 0 || predicate.parameter_index >= len(call.arguments.nodes) { return nil }
		return call.arguments.nodes[predicate.parameter_index]
	}
	invoked_expression := ast.skip_parentheses(call.expression)
	return ast.is_access_expression(invoked_expression) ? ast.skip_parentheses(ast.expression_of(invoked_expression)) : nil
}

call_arguments :: proc(call: ^Node) -> []^Node {
	args := call.data.(ast.Call).arguments
	return args != nil ? args.nodes : nil
}

report_flow_control_error :: proc(c: ^Checker, node: ^Node) {
	block := ast.find_ancestor(node, proc(n: ^Node) -> bool {
		return (n.kind == .Block || n.kind == .Module_Block) && n.parent != nil && (ast.is_function_like(n.parent) || n.parent.kind == .Module_Declaration || n.parent.kind == .Class_Static_Block_Declaration) || n.kind == .Source_File
	})
	source_file := ast.get_source_file_of_node(node)
	pos := ast.statements_of(block).pos
	span := utils.get_span_of_token_at_position(source_file, pos)
	diagnostic_collection_add(&c.diagnostics, create_file_diagnostic(c, source_file, span.start, span.length, diag.The_containing_function_or_module_body_is_too_large_for_control_flow_analysis))
}

// ---------------------------------------------------------------------------
// Reachability

is_reachable_flow_node :: proc(c: ^Checker, flow: ^ast.Flow_Node) -> bool {
	result := is_reachable_flow_node_worker(c, flow, false)
	c.last_flow_node = flow
	c.last_flow_node_reachable = result
	return result
}

is_false_expression :: proc(expr: ^Node) -> bool {
	node := ast.skip_parentheses_excluding_jsdoc_assertions(expr)
	if node.kind == .False_Keyword { return true }
	if node.kind == .Binary_Expression {
		b := node.data.(ast.Binary)
		#partial switch b.operator_token.kind {
		case .Ampersand_Ampersand_Token: return is_false_expression(b.left) || is_false_expression(b.right)
		case .Bar_Bar_Token:             return is_false_expression(b.left) && is_false_expression(b.right)
		}
	}
	return false
}

is_reachable_flow_node_worker :: proc(c: ^Checker, flow_in: ^ast.Flow_Node, no_cache_check_in: bool) -> bool {
	flow := flow_in
	no_cache_check := no_cache_check_in
	for {
		if flow == c.last_flow_node { return c.last_flow_node_reachable }
		flags := flow.flags
		if .Shared in flags {
			if !no_cache_check {
				id := get_flow_node_id(c, flow)
				if reachable, ok := c.flow_node_reachable[id]; ok { return reachable }
				r := is_reachable_flow_node_worker(c, flow, true)
				c.flow_node_reachable[id] = r
				return r
			}
			no_cache_check = false
		}
		if flags & {.Assignment, .True_Condition, .False_Condition, .Array_Mutation} != {} {
			flow = flow.antecedent
		} else if .Call in flags {
			signature := get_effects_signature(c, flow.node)
			if signature != nil {
				predicate := get_type_predicate_of_signature(c, signature)
				if predicate != nil && predicate.kind == .Asserts_Identifier && predicate.type == nil {
					args := call_arguments(flow.node)
					if predicate.parameter_index >= 0 && predicate.parameter_index < len(args) && is_false_expression(args[predicate.parameter_index]) {
						return false
					}
				}
				if get_return_type_of_signature(c, signature).flags & TF_Never != 0 { return false }
			}
			flow = flow.antecedent
		} else if .Branch_Label in flags {
			for f in flow.antecedents {
				if is_reachable_flow_node_worker(c, f, false) { return true }
			}
			return false
		} else if .Loop_Label in flags {
			if len(flow.antecedents) == 0 { return false }
			flow = flow.antecedents[0]
		} else if .Switch_Clause in flags {
			if flow.clause_start == flow.clause_end && is_exhaustive_switch_statement(c, flow.switch_statement) { return false }
			flow = flow.antecedent
		} else if .Reduce_Label in flags {
			c.last_flow_node = nil
			target := flow.reduce_target
			save_antecedents := target.antecedents
			target.antecedents = flow.antecedents
			result := is_reachable_flow_node_worker(c, flow.antecedent, false)
			target.antecedents = save_antecedents
			return result
		} else {
			return .Unreachable not_in flags
		}
	}
}

is_post_super_flow_node :: proc(c: ^Checker, flow_in: ^ast.Flow_Node, no_cache_check_in: bool) -> bool {
	flow := flow_in
	no_cache_check := no_cache_check_in
	for {
		flags := flow.flags
		if .Shared in flags {
			if !no_cache_check {
				id := get_flow_node_id(c, flow)
				if r, ok := c.flow_node_post_super[id]; ok { return r }
				r := is_post_super_flow_node(c, flow, true)
				c.flow_node_post_super[id] = r
				return r
			}
			no_cache_check = false
		}
		if flags & {.Assignment, .True_Condition, .False_Condition, .Array_Mutation, .Switch_Clause} != {} {
			flow = flow.antecedent
		} else if .Call in flags {
			if flow.node.data.(ast.Call).expression.kind == .Super_Keyword { return true }
			flow = flow.antecedent
		} else if .Branch_Label in flags {
			for f in flow.antecedents {
				if !is_post_super_flow_node(c, f, false) { return false }
			}
			return true
		} else if .Loop_Label in flags {
			flow = flow.antecedents[0]
		} else if .Reduce_Label in flags {
			target := flow.reduce_target
			save_antecedents := target.antecedents
			target.antecedents = flow.antecedents
			result := is_post_super_flow_node(c, flow.antecedent, false)
			target.antecedents = save_antecedents
			return result
		} else {
			return .Unreachable in flags
		}
	}
}

is_constant_reference :: proc(c: ^Checker, node: ^Node) -> bool {
	#partial switch node.kind {
	case .This_Keyword:
		return true
	case .Identifier:
		if !is_this_in_type_query(node) {
			symbol := get_resolved_symbol(c, node)
			return is_constant_variable(c, symbol) ||
				is_parameter_or_mutable_local_variable(c, symbol) && !is_symbol_assigned(c, symbol) ||
				symbol.value_declaration != nil && symbol.value_declaration.kind == .Function_Expression
		}
	case .Property_Access_Expression, .Element_Access_Expression:
		rs := get_node_links(c, node).resolved_symbol
		return is_constant_reference(c, ast.expression_of(node)) && is_readonly_symbol(c, rs != nil ? rs : c.unknown_symbol)
	case .Object_Binding_Pattern, .Array_Binding_Pattern:
		root_declaration := ast.get_root_declaration(node.parent)
		if root_declaration.kind == .Parameter || is_catch_clause_variable_declaration(root_declaration) {
			return !is_some_symbol_assigned(c, root_declaration)
		}
		return root_declaration.kind == .Variable_Declaration && is_var_const_like(c, root_declaration)
	}
	return false
}

is_catch_clause_variable_declaration :: proc(node: ^Node) -> bool {
	return node.kind == .Variable_Declaration && node.parent != nil && node.parent.kind == .Catch_Clause
}

// ---------------------------------------------------------------------------
// getFlowTypeOfReference
//
// The TS function closes over the reference and its declared/initial types;
// here that state lives in Flow_State and is passed to each inner procedure.

Flow_State :: struct {
	reference:         ^Node,
	declared_type:     ^Type,
	initial_type:      ^Type,
	flow_container:    ^Node,
	key:               string,
	key_ok:            bool,
	is_key_set:        bool,
	flow_depth:        int,
	shared_flow_start: int,
}

get_flow_type_of_reference :: proc(c: ^Checker, reference: ^Node, declared_type: ^Type, initial_type_in: ^Type = nil, flow_container: ^Node = nil, flow_node_in: ^ast.Flow_Node = nil) -> ^Type {
	initial_type := initial_type_in != nil ? initial_type_in : declared_type
	flow_node := flow_node_in
	if flow_node == nil { flow_node = reference.flow_node }
	if c.flow_analysis_disabled { return c.error_type }
	if flow_node == nil { return declared_type }
	c.flow_invocation_count += 1
	fs := Flow_State{reference = reference, declared_type = declared_type, initial_type = initial_type, flow_container = flow_container}
	fs.shared_flow_start = c.shared_flow_count
	evolved_type := get_type_at_flow_node(c, &fs, flow_node).type
	c.shared_flow_count = fs.shared_flow_start
	result_type := get_object_flags(evolved_type) & OF_Evolving_Array != 0 && is_evolving_array_operation_target(c, reference) ? c.auto_array_type : finalize_evolving_array_type(c, evolved_type)
	if result_type == c.unreachable_never_type ||
	   reference.parent != nil && reference.parent.kind == .Non_Null_Expression && result_type.flags & TF_Never == 0 && get_type_with_facts(c, result_type, TFA_NE_Undefined_Or_Null).flags & TF_Never != 0 {
		return declared_type
	}
	return result_type
}

fs_get_or_set_cache_key :: proc(c: ^Checker, fs: ^Flow_State) -> (string, bool) {
	if fs.is_key_set { return fs.key, fs.key_ok }
	fs.is_key_set = true
	fs.key, fs.key_ok = get_flow_cache_key(c, fs.reference, fs.declared_type, fs.initial_type, fs.flow_container)
	return fs.key, fs.key_ok
}

get_type_at_flow_node :: proc(c: ^Checker, fs: ^Flow_State, flow_in: ^ast.Flow_Node) -> Flow_Type {
	flow := flow_in
	if fs.flow_depth == 2000 {
		c.flow_analysis_disabled = true
		report_flow_control_error(c, fs.reference)
		return Flow_Type{c.error_type, false}
	}
	fs.flow_depth += 1
	shared_flow: ^ast.Flow_Node
	for {
		flags := flow.flags
		if .Shared in flags {
			for i := fs.shared_flow_start; i < c.shared_flow_count; i += 1 {
				if c.shared_flow_nodes[i] == flow {
					fs.flow_depth -= 1
					return c.shared_flow_types[i]
				}
			}
			shared_flow = flow
		}
		type: Flow_Type
		if .Assignment in flags {
			t, ok := get_type_at_flow_assignment(c, fs, flow)
			if !ok { flow = flow.antecedent; continue }
			type = t
		} else if .Call in flags {
			t, ok := get_type_at_flow_call(c, fs, flow)
			if !ok { flow = flow.antecedent; continue }
			type = t
		} else if flags & ast.FLOW_CONDITION != {} {
			type = get_type_at_flow_condition(c, fs, flow)
		} else if .Switch_Clause in flags {
			type = get_type_at_switch_clause(c, fs, flow)
		} else if flags & ast.FLOW_LABEL != {} {
			if len(flow.antecedents) == 1 { flow = flow.antecedents[0]; continue }
			type = .Branch_Label in flags ? get_type_at_flow_branch_label(c, fs, flow) : get_type_at_flow_loop_label(c, fs, flow)
		} else if .Array_Mutation in flags {
			t, ok := get_type_at_flow_array_mutation(c, fs, flow)
			if !ok { flow = flow.antecedent; continue }
			type = t
		} else if .Reduce_Label in flags {
			target := flow.reduce_target
			save_antecedents := target.antecedents
			target.antecedents = flow.antecedents
			type = get_type_at_flow_node(c, fs, flow.antecedent)
			target.antecedents = save_antecedents
		} else if .Start in flags {
			container := flow.node
			ref := fs.reference
			if container != nil && container != fs.flow_container &&
			   ref.kind != .Property_Access_Expression && ref.kind != .Element_Access_Expression &&
			   !(ref.kind == .This_Keyword && container.kind != .Arrow_Function) {
				flow = container.flow_node
				continue
			}
			type = Flow_Type{fs.initial_type, false}
		} else {
			type = Flow_Type{convert_auto_to_any(c, fs.declared_type), false}
		}
		if shared_flow != nil {
			if c.shared_flow_count < len(c.shared_flow_nodes) {
				c.shared_flow_nodes[c.shared_flow_count] = shared_flow
				c.shared_flow_types[c.shared_flow_count] = type
			} else {
				append(&c.shared_flow_nodes, shared_flow)
				append(&c.shared_flow_types, type)
			}
			c.shared_flow_count += 1
		}
		fs.flow_depth -= 1
		return type
	}
}

get_initial_or_assigned_type :: proc(c: ^Checker, fs: ^Flow_State, flow: ^ast.Flow_Node) -> ^Type {
	node := flow.node
	t := node.kind == .Variable_Declaration || node.kind == .Binding_Element ? get_initial_type(c, node) : get_assigned_type(c, node)
	return get_narrowable_type_for_reference(c, t, fs.reference)
}

get_type_at_flow_assignment :: proc(c: ^Checker, fs: ^Flow_State, flow: ^ast.Flow_Node) -> (Flow_Type, bool) {
	node := flow.node
	reference := fs.reference
	declared_type := fs.declared_type
	if is_matching_reference(c, reference, node) {
		if !is_reachable_flow_node(c, flow) { return Flow_Type{c.unreachable_never_type, false}, true }
		if ast.get_assignment_target_kind(node) == .Compound {
			flow_type := get_type_at_flow_node(c, fs, flow.antecedent)
			return create_flow_type(c, get_base_type_of_literal_type(c, flow_type.type), flow_type.incomplete), true
		}
		if declared_type == c.auto_type || declared_type == c.auto_array_type {
			if is_empty_array_assignment(node) { return Flow_Type{get_evolving_array_type(c, c.never_type), false}, true }
			assigned_type := get_widened_literal_type(c, get_initial_or_assigned_type(c, fs, flow))
			return Flow_Type{is_type_assignable_to(c, assigned_type, declared_type) ? assigned_type : c.any_array_type, false}, true
		}
		t := is_in_compound_like_assignment(node) ? get_base_type_of_literal_type(c, declared_type) : declared_type
		if t.flags & TF_Union != 0 {
			return Flow_Type{get_assignment_reduced_type(c, t, get_initial_or_assigned_type(c, fs, flow)), false}, true
		}
		return Flow_Type{t, false}, true
	}
	if contains_matching_reference(c, reference, node) {
		if !is_reachable_flow_node(c, flow) { return Flow_Type{c.unreachable_never_type, false}, true }
		if node.kind == .Variable_Declaration && (ast.is_in_js_file(node) || is_var_const_like(c, node)) {
			init := get_declared_expando_initializer(node)
			if init != nil && (init.kind == .Function_Expression || init.kind == .Arrow_Function) {
				return get_type_at_flow_node(c, fs, flow.antecedent), true
			}
		}
		return Flow_Type{declared_type, false}, true
	}
	if node.kind == .Variable_Declaration && node.parent.parent.kind == .For_In_Statement {
		expr := node.parent.parent.data.(ast.For_Like).condition
		if is_matching_reference(c, reference, expr) || optional_chain_contains_reference(c, expr, reference) {
			return Flow_Type{get_non_nullable_type_if_needed(c, finalize_evolving_array_type(c, get_type_at_flow_node(c, fs, flow.antecedent).type)), false}, true
		}
	}
	return {}, false
}

narrow_type_by_assertion :: proc(c: ^Checker, fs: ^Flow_State, type: ^Type, expr: ^Node) -> ^Type {
	node := ast.skip_parentheses_excluding_jsdoc_assertions(expr)
	if node.kind == .False_Keyword { return c.unreachable_never_type }
	if node.kind == .Binary_Expression {
		b := node.data.(ast.Binary)
		if b.operator_token.kind == .Ampersand_Ampersand_Token {
			return narrow_type_by_assertion(c, fs, narrow_type_by_assertion(c, fs, type, b.left), b.right)
		}
		if b.operator_token.kind == .Bar_Bar_Token {
			return get_union_type(c, {narrow_type_by_assertion(c, fs, type, b.left), narrow_type_by_assertion(c, fs, type, b.right)})
		}
	}
	return narrow_type(c, fs, type, node, true)
}

get_type_at_flow_call :: proc(c: ^Checker, fs: ^Flow_State, flow: ^ast.Flow_Node) -> (Flow_Type, bool) {
	signature := get_effects_signature(c, flow.node)
	if signature != nil {
		predicate := get_type_predicate_of_signature(c, signature)
		if predicate != nil && (predicate.kind == .Asserts_This || predicate.kind == .Asserts_Identifier) {
			flow_type := get_type_at_flow_node(c, fs, flow.antecedent)
			type := finalize_evolving_array_type(c, flow_type.type)
			args := call_arguments(flow.node)
			narrowed_type := type
			if predicate.type != nil {
				narrowed_type = narrow_type_by_type_predicate(c, fs, type, predicate, flow.node, true)
			} else if predicate.kind == .Asserts_Identifier && predicate.parameter_index >= 0 && predicate.parameter_index < len(args) {
				narrowed_type = narrow_type_by_assertion(c, fs, type, args[predicate.parameter_index])
			}
			return narrowed_type == type ? flow_type : create_flow_type(c, narrowed_type, flow_type.incomplete), true
		}
		if get_return_type_of_signature(c, signature).flags & TF_Never != 0 {
			return Flow_Type{c.unreachable_never_type, false}, true
		}
	}
	return {}, false
}

get_type_at_flow_array_mutation :: proc(c: ^Checker, fs: ^Flow_State, flow: ^ast.Flow_Node) -> (Flow_Type, bool) {
	if fs.declared_type == c.auto_type || fs.declared_type == c.auto_array_type {
		node := flow.node
		expr := node.kind == .Call_Expression ? ast.expression_of(ast.expression_of(node)) : ast.expression_of(node.data.(ast.Binary).left)
		if is_matching_reference(c, fs.reference, get_reference_candidate(expr)) {
			flow_type := get_type_at_flow_node(c, fs, flow.antecedent)
			type := flow_type.type
			if get_object_flags(type) & OF_Evolving_Array != 0 {
				evolved_type := type
				if node.kind == .Call_Expression {
					for arg in call_arguments(node) { evolved_type = add_evolving_array_element_type(c, evolved_type, arg) }
				} else {
					b := node.data.(ast.Binary)
					index_type := get_context_free_type_of_expression(c, b.left.data.(ast.Access).name)
					if is_type_assignable_to_kind(c, index_type, TF_Number_Like) {
						evolved_type = add_evolving_array_element_type(c, evolved_type, b.right)
					}
				}
				return evolved_type == type ? flow_type : create_flow_type(c, evolved_type, flow_type.incomplete), true
			}
			return flow_type, true
		}
	}
	return {}, false
}

get_type_at_flow_condition :: proc(c: ^Checker, fs: ^Flow_State, flow: ^ast.Flow_Node) -> Flow_Type {
	flow_type := get_type_at_flow_node(c, fs, flow.antecedent)
	type := flow_type.type
	if type.flags & TF_Never != 0 { return flow_type }
	assume_true := .True_Condition in flow.flags
	non_evolving_type := finalize_evolving_array_type(c, type)
	narrowed_type := narrow_type(c, fs, non_evolving_type, flow.node, assume_true)
	if narrowed_type == non_evolving_type { return flow_type }
	return create_flow_type(c, narrowed_type, flow_type.incomplete)
}

get_type_at_switch_clause :: proc(c: ^Checker, fs: ^Flow_State, flow: ^ast.Flow_Node) -> Flow_Type {
	expr := ast.skip_parentheses(ast.expression_of(flow.switch_statement))
	flow_type := get_type_at_flow_node(c, fs, flow.antecedent)
	type := flow_type.type
	reference := fs.reference
	if is_matching_reference(c, reference, expr) {
		type = narrow_type_by_switch_on_discriminant(c, type, flow)
	} else if expr.kind == .Type_Of_Expression && is_matching_reference(c, reference, ast.expression_of(expr)) {
		type = narrow_type_by_switch_on_type_of(c, type, flow)
	} else if expr.kind == .True_Keyword {
		type = narrow_type_by_switch_on_true(c, fs, type, flow)
	} else {
		if c.strict_null_checks {
			if optional_chain_contains_reference(c, expr, reference) {
				type = narrow_type_by_switch_optional_chain_containment(c, type, flow, proc(t: ^Type) -> bool { return t.flags & (TF_Undefined | TF_Never) == 0 })
			} else if expr.kind == .Type_Of_Expression && optional_chain_contains_reference(c, ast.expression_of(expr), reference) {
				type = narrow_type_by_switch_optional_chain_containment(c, type, flow, proc(t: ^Type) -> bool {
					return !(t.flags & TF_Never != 0 || t.flags & TF_String_Literal != 0 && t.data.(Literal_Data).value.(string) == "undefined")
				})
			}
		}
		access := get_discriminant_property_access(c, fs, expr, type)
		if access != nil {
			type = narrow_type_by_switch_on_discriminant_property(c, fs, type, access, flow)
		}
	}
	return create_flow_type(c, type, flow_type.incomplete)
}

push_if_unique_type :: proc(list: ^[dynamic]^Type, t: ^Type) {
	for x in list { if x == t { return } }
	append(list, t)
}

get_type_at_flow_branch_label :: proc(c: ^Checker, fs: ^Flow_State, flow: ^ast.Flow_Node) -> Flow_Type {
	antecedent_types := make([dynamic]^Type, c.allocator)
	subtype_reduction := false
	seen_incomplete := false
	bypass_flow: ^ast.Flow_Node
	for antecedent in flow.antecedents {
		if bypass_flow == nil && .Switch_Clause in antecedent.flags && antecedent.clause_start == antecedent.clause_end {
			bypass_flow = antecedent
			continue
		}
		flow_type := get_type_at_flow_node(c, fs, antecedent)
		type := flow_type.type
		if type == fs.declared_type && fs.declared_type == fs.initial_type { return Flow_Type{type, false} }
		push_if_unique_type(&antecedent_types, type)
		if !is_type_subset_of(c, type, fs.initial_type) { subtype_reduction = true }
		if flow_type.incomplete { seen_incomplete = true }
	}
	if bypass_flow != nil {
		flow_type := get_type_at_flow_node(c, fs, bypass_flow)
		type := flow_type.type
		if type.flags & TF_Never == 0 && !contains_type_identity(antecedent_types[:], type) && !is_exhaustive_switch_statement(c, bypass_flow.switch_statement) {
			if type == fs.declared_type && fs.declared_type == fs.initial_type { return Flow_Type{type, false} }
			append(&antecedent_types, type)
			if !is_type_subset_of(c, type, fs.initial_type) { subtype_reduction = true }
			if flow_type.incomplete { seen_incomplete = true }
		}
	}
	return create_flow_type(c, get_union_or_evolving_array_type(c, fs, antecedent_types[:], subtype_reduction ? .Subtype : .Literal), seen_incomplete)
}

get_type_at_flow_loop_label :: proc(c: ^Checker, fs: ^Flow_State, flow: ^ast.Flow_Node) -> Flow_Type {
	id := get_flow_node_id(c, flow)
	cache := c.flow_loop_caches[id]
	if cache == nil {
		cache = new(map[string]^Type, c.allocator)
		cache^ = make(map[string]^Type, c.allocator)
		c.flow_loop_caches[id] = cache
	}
	key, key_ok := fs_get_or_set_cache_key(c, fs)
	if !key_ok { return Flow_Type{fs.declared_type, false} }
	if cached, ok := cache^[key]; ok { return Flow_Type{cached, false} }
	for i := c.flow_loop_start; i < c.flow_loop_count; i += 1 {
		if c.flow_loop_nodes[i] == flow && c.flow_loop_keys[i] == key && len(c.flow_loop_types[i]) > 0 {
			return create_flow_type(c, get_union_or_evolving_array_type(c, fs, c.flow_loop_types[i][:], .Literal), true)
		}
	}
	antecedent_types := new([dynamic]^Type, c.allocator)
	antecedent_types^ = make([dynamic]^Type, c.allocator)
	subtype_reduction := false
	first_antecedent_type: Flow_Type
	have_first := false
	for antecedent in flow.antecedents {
		flow_type: Flow_Type
		if !have_first {
			flow_type = get_type_at_flow_node(c, fs, antecedent)
			first_antecedent_type = flow_type
			have_first = true
		} else {
			if c.flow_loop_count < len(c.flow_loop_nodes) {
				c.flow_loop_nodes[c.flow_loop_count] = flow
				c.flow_loop_keys[c.flow_loop_count] = key
				c.flow_loop_types[c.flow_loop_count] = antecedent_types
			} else {
				append(&c.flow_loop_nodes, flow)
				append(&c.flow_loop_keys, key)
				append(&c.flow_loop_types, antecedent_types)
			}
			c.flow_loop_count += 1
			save_flow_type_cache := c.flow_type_cache
			c.flow_type_cache = nil
			flow_type = get_type_at_flow_node(c, fs, antecedent)
			c.flow_type_cache = save_flow_type_cache
			c.flow_loop_count -= 1
			if cached, ok := cache^[key]; ok { return Flow_Type{cached, false} }
		}
		type := flow_type.type
		push_if_unique_type(antecedent_types, type)
		if !is_type_subset_of(c, type, fs.initial_type) { subtype_reduction = true }
		if type == fs.declared_type { break }
	}
	result := get_union_or_evolving_array_type(c, fs, antecedent_types[:], subtype_reduction ? .Subtype : .Literal)
	if first_antecedent_type.incomplete { return create_flow_type(c, result, true) }
	cache^[key] = result
	return Flow_Type{result, false}
}

get_union_or_evolving_array_type :: proc(c: ^Checker, fs: ^Flow_State, types: []^Type, subtype_reduction: Union_Reduction) -> ^Type {
	if is_evolving_array_type_list(types) {
		elems := make([]^Type, len(types), c.allocator)
		for t, i in types { elems[i] = get_element_type_of_evolving_array_type(c, t) }
		return get_evolving_array_type(c, get_union_type(c, elems))
	}
	finalized := make([]^Type, len(types), c.allocator)
	for t, i in types { finalized[i] = finalize_evolving_array_type(c, t) }
	result := recombine_unknown_type(c, get_union_type(c, finalized, subtype_reduction))
	declared_type := fs.declared_type
	if result != declared_type && result.flags & declared_type.flags & TF_Union != 0 {
		a := union_types(result)
		b := union_types(declared_type)
		if len(a) == len(b) {
			same := true
			for x, i in a { if x != b[i] { same = false; break } }
			if same { return declared_type }
		}
	}
	return result
}

get_candidate_discriminant_property_access :: proc(c: ^Checker, fs: ^Flow_State, expr: ^Node) -> ^Node {
	reference := fs.reference
	if ast.is_binding_pattern(reference) || reference.kind == .Function_Expression || reference.kind == .Arrow_Function || ast.is_object_literal_method(reference) {
		if expr.kind == .Identifier {
			symbol := get_resolved_symbol(c, expr)
			declaration := get_export_symbol_of_value_symbol_if_exported(c, symbol).value_declaration
			if declaration != nil && (declaration.kind == .Binding_Element || declaration.kind == .Parameter) && reference == declaration.parent {
				d := declaration.data.(ast.Variable_Like)
				if d.initializer == nil && d.dot_dot_dot_token == nil { return declaration }
			}
		}
	} else if ast.is_access_expression(expr) {
		if is_matching_reference(c, reference, ast.expression_of(expr)) { return expr }
	} else if expr.kind == .Identifier {
		symbol := get_resolved_symbol(c, expr)
		if is_constant_variable(c, symbol) {
			declaration := symbol.value_declaration
			if declaration.kind == .Variable_Declaration {
				d := declaration.data.(ast.Variable_Like)
				if d.type == nil && d.initializer != nil && ast.is_access_expression(d.initializer) && is_matching_reference(c, reference, ast.expression_of(d.initializer)) {
					return d.initializer
				}
			}
			if declaration.kind == .Binding_Element && declaration.data.(ast.Variable_Like).initializer == nil {
				parent := declaration.parent.parent
				if parent.kind == .Variable_Declaration {
					pd := parent.data.(ast.Variable_Like)
					if pd.type == nil && pd.initializer != nil && (pd.initializer.kind == .Identifier || ast.is_access_expression(pd.initializer)) && is_matching_reference(c, reference, pd.initializer) {
						return declaration
					}
				}
			}
		}
	}
	return nil
}

get_discriminant_property_access :: proc(c: ^Checker, fs: ^Flow_State, expr: ^Node, computed_type: ^Type) -> ^Node {
	declared_type := fs.declared_type
	if declared_type.flags & TF_Union != 0 || computed_type.flags & TF_Union != 0 {
		access := get_candidate_discriminant_property_access(c, fs, expr)
		if access != nil {
			if name, ok := get_accessed_property_name(c, access); ok && name != "" {
				type := declared_type.flags & TF_Union != 0 && is_type_subset_of(c, computed_type, declared_type) ? declared_type : computed_type
				if is_discriminant_property(c, type, name) { return access }
			}
		}
	}
	return nil
}

// Narrow_Fn: the narrowType callback of narrowTypeByDiscriminant.
Narrow_Fn :: struct {
	func: proc(c: ^Checker, fs: ^Flow_State, t: ^Type, data: rawptr) -> ^Type,
	data: rawptr,
}

Discriminant_Filter_Ctx :: struct {
	prop_name:          string,
	narrowed_prop_type: ^Type,
}

narrow_type_by_discriminant :: proc(c: ^Checker, fs: ^Flow_State, type: ^Type, access: ^Node, narrow: Narrow_Fn) -> ^Type {
	prop_name, ok := get_accessed_property_name(c, access)
	if !ok { return type }
	optional_chain := ast.is_optional_chain(access)
	remove_nullable := c.strict_null_checks && (optional_chain || is_non_null_access(access)) && maybe_type_of_kind(c, type, TF_Nullable)
	prop_type := get_type_of_property_of_type(c, remove_nullable ? get_type_with_facts(c, type, TFA_NE_Undefined_Or_Null) : type, prop_name)
	if prop_type == nil { return type }
	if remove_nullable && optional_chain { prop_type = get_optional_type(c, prop_type) }
	ctx := Discriminant_Filter_Ctx{prop_name, narrow.func(c, fs, prop_type, narrow.data)}
	return filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
		x := cast(^Discriminant_Filter_Ctx)data
		dt := get_type_of_property_or_index_signature_of_type(c, t, x.prop_name)
		discriminant_type := dt != nil ? dt : c.unknown_type
		return discriminant_type.flags & TF_Never == 0 && x.narrowed_prop_type.flags & TF_Never == 0 && are_types_comparable(c, x.narrowed_prop_type, discriminant_type)
	}, &ctx)
}

is_non_null_access :: proc(node: ^Node) -> bool {
	return ast.is_access_expression(node) && ast.expression_of(node).kind == .Non_Null_Expression
}

Equality_Narrow_Ctx :: struct {
	operator:    ast.Kind,
	value:       ^Node,
	assume_true: bool,
}

narrow_type_by_discriminant_property :: proc(c: ^Checker, fs: ^Flow_State, type: ^Type, access: ^Node, operator: ast.Kind, value: ^Node, assume_true: bool) -> ^Type {
	if (operator == .Equals_Equals_Equals_Token || operator == .Exclamation_Equals_Equals_Token) && type.flags & TF_Union != 0 {
		key_property_name, ok := get_key_property_name(c, type)
		if ok {
			if name, nok := get_accessed_property_name(c, access); nok && name == key_property_name {
				candidate := get_constituent_type_for_key_type(c, type, get_type_of_expression(c, value))
				if candidate != nil {
					if operator == (assume_true ? ast.Kind.Equals_Equals_Equals_Token : ast.Kind.Exclamation_Equals_Equals_Token) { return candidate }
					kt := get_type_of_property_of_type(c, candidate, key_property_name)
					return is_unit_type(kt != nil ? kt : c.unknown_type) ? remove_type(c, type, candidate) : type
				}
			}
		}
	}
	ctx := Equality_Narrow_Ctx{operator, value, assume_true}
	return narrow_type_by_discriminant(c, fs, type, access, Narrow_Fn{proc(c: ^Checker, fs: ^Flow_State, t: ^Type, data: rawptr) -> ^Type {
		x := cast(^Equality_Narrow_Ctx)data
		return narrow_type_by_equality(c, t, x.operator, x.value, x.assume_true)
	}, &ctx})
}

narrow_type_by_switch_on_discriminant_property :: proc(c: ^Checker, fs: ^Flow_State, type: ^Type, access: ^Node, flow: ^ast.Flow_Node) -> ^Type {
	if flow.clause_start < flow.clause_end && type.flags & TF_Union != 0 {
		kp, ok := get_key_property_name(c, type)
		ap, aok := get_accessed_property_name(c, access)
		if ok && aok && kp == ap {
			clause_types := get_switch_clause_types(c, flow.switch_statement)[flow.clause_start:flow.clause_end]
			mapped := make([]^Type, len(clause_types), c.allocator)
			for t, i in clause_types {
				ct := get_constituent_type_for_key_type(c, type, t)
				mapped[i] = ct != nil ? ct : c.unknown_type
			}
			candidate := get_union_type(c, mapped)
			if candidate != c.unknown_type { return candidate }
		}
	}
	return narrow_type_by_discriminant(c, fs, type, access, Narrow_Fn{proc(c: ^Checker, fs: ^Flow_State, t: ^Type, data: rawptr) -> ^Type {
		return narrow_type_by_switch_on_discriminant(c, t, cast(^ast.Flow_Node)data)
	}, flow})
}

Facts_Narrow_Ctx :: struct { facts: Type_Facts }

narrow_by_facts_fn :: proc(facts: ^Facts_Narrow_Ctx) -> Narrow_Fn {
	return Narrow_Fn{proc(c: ^Checker, fs: ^Flow_State, t: ^Type, data: rawptr) -> ^Type {
		return get_type_with_facts(c, t, (cast(^Facts_Narrow_Ctx)data).facts)
	}, facts}
}

narrow_type_by_truthiness :: proc(c: ^Checker, fs: ^Flow_State, type_in: ^Type, expr: ^Node, assume_true: bool) -> ^Type {
	type := type_in
	if is_matching_reference(c, fs.reference, expr) {
		return get_adjusted_type_with_facts(c, type, assume_true ? TFA_Truthy : TFA_Falsy)
	}
	if c.strict_null_checks && assume_true && optional_chain_contains_reference(c, expr, fs.reference) {
		type = get_adjusted_type_with_facts(c, type, TFA_NE_Undefined_Or_Null)
	}
	access := get_discriminant_property_access(c, fs, expr, type)
	if access != nil {
		ctx := Facts_Narrow_Ctx{assume_true ? TFA_Truthy : TFA_Falsy}
		return narrow_type_by_discriminant(c, fs, type, access, narrow_by_facts_fn(&ctx))
	}
	return type
}

is_type_presence_possible :: proc(c: ^Checker, type: ^Type, prop_name: string, assume_true: bool) -> bool {
	prop := get_property_of_type(c, type, prop_name)
	if prop != nil {
		return .Optional in prop.flags || get_check_flags(prop) & CF_Partial != 0 || assume_true
	}
	return get_applicable_index_info_for_name(c, type, prop_name) != nil || !assume_true
}

Presence_Ctx :: struct { name: string, assume_true: bool }

narrow_type_by_in_keyword :: proc(c: ^Checker, type, name_type: ^Type, assume_true: bool) -> ^Type {
	name := get_property_name_from_type(name_type)
	ctx := Presence_Ctx{name, true}
	is_known_property := some_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
		x := cast(^Presence_Ctx)data
		return is_type_presence_possible(c, t, x.name, true)
	}, &ctx)
	if is_known_property {
		ctx.assume_true = assume_true
		return filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
			x := cast(^Presence_Ctx)data
			return is_type_presence_possible(c, t, x.name, x.assume_true)
		}, &ctx)
	}
	if assume_true {
		record_symbol := get_global_record_symbol(c)
		if record_symbol != nil {
			return get_intersection_type(c, {type, get_type_alias_instantiation(c, record_symbol, {name_type, c.unknown_type})})
		}
	}
	return type
}

narrow_type_by_boolean_comparison :: proc(c: ^Checker, fs: ^Flow_State, type: ^Type, expr, bool_node: ^Node, operator: ast.Kind, assume_true_in: bool) -> ^Type {
	assume_true := (assume_true_in != (bool_node.kind == .True_Keyword)) != (operator != .Exclamation_Equals_Equals_Token && operator != .Exclamation_Equals_Token)
	return narrow_type(c, fs, type, expr, assume_true)
}

narrow_type_by_binary_expression :: proc(c: ^Checker, fs: ^Flow_State, type_in: ^Type, expr: ^Node, assume_true: bool) -> ^Type {
	type := type_in
	b := expr.data.(ast.Binary)
	reference := fs.reference
	#partial switch b.operator_token.kind {
	case .Equals_Token, .Bar_Bar_Equals_Token, .Ampersand_Ampersand_Equals_Token, .Question_Question_Equals_Token:
		return narrow_type_by_truthiness(c, fs, narrow_type(c, fs, type, b.right, assume_true), b.left, assume_true)
	case .Equals_Equals_Token, .Exclamation_Equals_Token, .Equals_Equals_Equals_Token, .Exclamation_Equals_Equals_Token:
		operator := b.operator_token.kind
		left := get_reference_candidate(b.left)
		right := get_reference_candidate(b.right)
		if left.kind == .Type_Of_Expression && ast.is_string_literal_like(right) {
			return narrow_type_by_typeof(c, fs, type, left, operator, right, assume_true)
		}
		if right.kind == .Type_Of_Expression && ast.is_string_literal_like(left) {
			return narrow_type_by_typeof(c, fs, type, right, operator, left, assume_true)
		}
		if is_matching_reference(c, reference, left) { return narrow_type_by_equality(c, type, operator, right, assume_true) }
		if is_matching_reference(c, reference, right) { return narrow_type_by_equality(c, type, operator, left, assume_true) }
		if c.strict_null_checks {
			if optional_chain_contains_reference(c, left, reference) {
				type = narrow_type_by_optional_chain_containment(c, type, operator, right, assume_true)
			} else if optional_chain_contains_reference(c, right, reference) {
				type = narrow_type_by_optional_chain_containment(c, type, operator, left, assume_true)
			}
		}
		if left_access := get_discriminant_property_access(c, fs, left, type); left_access != nil {
			return narrow_type_by_discriminant_property(c, fs, type, left_access, operator, right, assume_true)
		}
		if right_access := get_discriminant_property_access(c, fs, right, type); right_access != nil {
			return narrow_type_by_discriminant_property(c, fs, type, right_access, operator, left, assume_true)
		}
		if is_matching_constructor_reference(c, fs, left) { return narrow_type_by_constructor(c, type, operator, right, assume_true) }
		if is_matching_constructor_reference(c, fs, right) { return narrow_type_by_constructor(c, type, operator, left, assume_true) }
		if is_boolean_literal_node(right) && !ast.is_access_expression(left) {
			return narrow_type_by_boolean_comparison(c, fs, type, left, right, operator, assume_true)
		}
		if is_boolean_literal_node(left) && !ast.is_access_expression(right) {
			return narrow_type_by_boolean_comparison(c, fs, type, right, left, operator, assume_true)
		}
	case .Instance_Of_Keyword:
		return narrow_type_by_instanceof(c, fs, type, expr, assume_true)
	case .In_Keyword:
		if b.left.kind == .Private_Identifier {
			return narrow_type_by_private_identifier_in_in_expression(c, fs, type, expr, assume_true)
		}
		target := get_reference_candidate(b.right)
		if contains_missing_type(c, type) && ast.is_access_expression(reference) && is_matching_reference(c, ast.expression_of(reference), target) {
			left_type := get_type_of_expression(c, b.left)
			if is_type_usable_as_property_name(left_type) {
				if name, ok := get_accessed_property_name(c, reference); ok && name == get_property_name_from_type(left_type) {
					return get_type_with_facts(c, type, assume_true ? TFA_NE_Undefined : TFA_EQ_Undefined)
				}
			}
		}
		if is_matching_reference(c, reference, target) {
			left_type := get_type_of_expression(c, b.left)
			if is_type_usable_as_property_name(left_type) {
				return narrow_type_by_in_keyword(c, type, left_type, assume_true)
			}
		}
	case .Comma_Token:
		return narrow_type(c, fs, type, b.right, assume_true)
	case .Ampersand_Ampersand_Token:
		if assume_true {
			return narrow_type(c, fs, narrow_type(c, fs, type, b.left, true), b.right, true)
		}
		return get_union_type(c, {narrow_type(c, fs, type, b.left, false), narrow_type(c, fs, type, b.right, false)})
	case .Bar_Bar_Token:
		if assume_true {
			return get_union_type(c, {narrow_type(c, fs, type, b.left, true), narrow_type(c, fs, type, b.right, true)})
		}
		return narrow_type(c, fs, narrow_type(c, fs, type, b.left, false), b.right, false)
	}
	return type
}

is_boolean_literal_node :: proc(n: ^Node) -> bool {
	return n.kind == .True_Keyword || n.kind == .False_Keyword
}

narrow_type_by_private_identifier_in_in_expression :: proc(c: ^Checker, fs: ^Flow_State, type: ^Type, expr: ^Node, assume_true: bool) -> ^Type {
	b := expr.data.(ast.Binary)
	target := get_reference_candidate(b.right)
	if !is_matching_reference(c, fs.reference, target) { return type }
	symbol := get_symbol_for_private_identifier_expression(c, b.left)
	if symbol == nil { return type }
	class_symbol := symbol.parent
	target_type := has_static_modifier(symbol.value_declaration) ? get_type_of_symbol(c, class_symbol) : get_declared_type_of_symbol(c, class_symbol)
	return get_narrowed_type(c, type, target_type, assume_true, true)
}

narrow_type_by_optional_chain_containment :: proc(c: ^Checker, type: ^Type, operator: ast.Kind, value: ^Node, assume_true: bool) -> ^Type {
	equals_operator := operator == .Equals_Equals_Token || operator == .Equals_Equals_Equals_Token
	nullable_flags := operator == .Equals_Equals_Token || operator == .Exclamation_Equals_Token ? TF_Nullable : TF_Undefined
	value_type := get_type_of_expression(c, value)
	nf := nullable_flags
	remove_nullable := equals_operator != assume_true && every_type(c, value_type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool { return t.flags & (cast(^Type_Flags)data)^ != 0 }, &nf) ||
		equals_operator == assume_true && every_type(c, value_type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool { return t.flags & (TF_Any_Or_Unknown | (cast(^Type_Flags)data)^) == 0 }, &nf)
	return remove_nullable ? get_adjusted_type_with_facts(c, type, TFA_NE_Undefined_Or_Null) : type
}

Equality_Filter_Ctx :: struct { value_type: ^Type, double_equals: bool }

narrow_type_by_equality :: proc(c: ^Checker, type: ^Type, operator: ast.Kind, value: ^Node, assume_true_in: bool) -> ^Type {
	if type.flags & TF_Any != 0 { return type }
	assume_true := assume_true_in
	if operator == .Exclamation_Equals_Token || operator == .Exclamation_Equals_Equals_Token { assume_true = !assume_true }
	value_type := get_type_of_expression(c, value)
	double_equals := operator == .Equals_Equals_Token || operator == .Exclamation_Equals_Token
	if value_type.flags & TF_Nullable != 0 {
		if !c.strict_null_checks { return type }
		facts: Type_Facts
		if double_equals {
			facts = assume_true ? TFA_EQ_Undefined_Or_Null : TFA_NE_Undefined_Or_Null
		} else if value_type.flags & TF_Null != 0 {
			facts = assume_true ? TFA_EQ_Null : TFA_NE_Null
		} else {
			facts = assume_true ? TFA_EQ_Undefined : TFA_NE_Undefined
		}
		return get_adjusted_type_with_facts(c, type, facts)
	}
	ctx := Equality_Filter_Ctx{value_type, double_equals}
	if assume_true {
		if !double_equals && (type.flags & TF_Unknown != 0 || some_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_empty_anonymous_object_type(c, t) })) {
			if value_type.flags & (TF_Primitive | TF_Non_Primitive) != 0 || is_empty_anonymous_object_type(c, value_type) { return value_type }
			if value_type.flags & TF_Object != 0 { return c.non_primitive_type }
		}
		filtered_type := filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
			x := cast(^Equality_Filter_Ctx)data
			return are_types_comparable(c, t, x.value_type) || x.double_equals && is_coercible_under_double_equals(t, x.value_type)
		}, &ctx)
		return replace_primitives_with_literals(c, filtered_type, value_type)
	}
	if is_unit_type(value_type) {
		return filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
			x := cast(^Equality_Filter_Ctx)data
			return !(is_unit_like_type(c, t) && are_types_comparable(c, t, x.value_type))
		}, &ctx)
	}
	return type
}

Literal_Narrow_Ctx :: struct { literal: ^Node, assume_true: bool }

narrow_type_by_typeof :: proc(c: ^Checker, fs: ^Flow_State, type_in: ^Type, type_of_expr: ^Node, operator: ast.Kind, literal: ^Node, assume_true_in: bool) -> ^Type {
	type := type_in
	assume_true := assume_true_in
	if operator == .Exclamation_Equals_Token || operator == .Exclamation_Equals_Equals_Token { assume_true = !assume_true }
	target := get_reference_candidate(ast.expression_of(type_of_expr))
	if !is_matching_reference(c, fs.reference, target) {
		if c.strict_null_checks && optional_chain_contains_reference(c, target, fs.reference) && assume_true == (ast.identifier_text(literal) != "undefined") {
			type = get_adjusted_type_with_facts(c, type, TFA_NE_Undefined_Or_Null)
		}
		property_access := get_discriminant_property_access(c, fs, target, type)
		if property_access != nil {
			ctx := Literal_Narrow_Ctx{literal, assume_true}
			return narrow_type_by_discriminant(c, fs, type, property_access, Narrow_Fn{proc(c: ^Checker, fs: ^Flow_State, t: ^Type, data: rawptr) -> ^Type {
				x := cast(^Literal_Narrow_Ctx)data
				return narrow_type_by_literal_expression(c, t, x.literal, x.assume_true)
			}, &ctx})
		}
		return type
	}
	return narrow_type_by_literal_expression(c, type, literal, assume_true)
}

narrow_type_by_literal_expression :: proc(c: ^Checker, type: ^Type, literal: ^Node, assume_true: bool) -> ^Type {
	text := ast.identifier_text(literal)
	if assume_true { return narrow_type_by_type_name(c, type, text) }
	facts, ok := typeof_ne_facts(text)
	return get_adjusted_type_with_facts(c, type, ok ? facts : TFA_Typeof_NE_Host_Object)
}

narrow_type_by_switch_optional_chain_containment :: proc(c: ^Checker, type: ^Type, flow: ^ast.Flow_Node, clause_check: proc(t: ^Type) -> bool) -> ^Type {
	every_clause_checks := false
	if flow.clause_start != flow.clause_end {
		every_clause_checks = true
		for t in get_switch_clause_types(c, flow.switch_statement)[flow.clause_start:flow.clause_end] {
			if !clause_check(t) { every_clause_checks = false; break }
		}
	}
	return every_clause_checks ? get_type_with_facts(c, type, TFA_NE_Undefined_Or_Null) : type
}

Switch_Filter_Ctx :: struct { discriminant_type: ^Type, switch_types: []^Type }

narrow_type_by_switch_on_discriminant :: proc(c: ^Checker, type: ^Type, flow: ^ast.Flow_Node) -> ^Type {
	switch_types := get_switch_clause_types(c, flow.switch_statement)
	if len(switch_types) == 0 { return type }
	clause_types := switch_types[flow.clause_start:flow.clause_end]
	has_default_clause := flow.clause_start == flow.clause_end || contains_type_identity(clause_types, c.never_type)
	if type.flags & TF_Unknown != 0 && !has_default_clause {
		ground_clause_types: [dynamic]^Type
		have_ground := false
		for t, i in clause_types {
			if t.flags & (TF_Primitive | TF_Non_Primitive) != 0 {
				if have_ground { append(&ground_clause_types, t) }
			} else if t.flags & TF_Object != 0 {
				if !have_ground {
					ground_clause_types = make([dynamic]^Type, c.allocator)
					append(&ground_clause_types, ..clause_types[:i])
					have_ground = true
				}
				append(&ground_clause_types, c.non_primitive_type)
			} else {
				return type
			}
		}
		return get_union_type(c, have_ground ? ground_clause_types[:] : clause_types)
	}
	discriminant_type := get_union_type(c, clause_types)
	ctx := Switch_Filter_Ctx{discriminant_type, switch_types}
	case_type := c.never_type
	if discriminant_type.flags & TF_Never == 0 {
		case_type = replace_primitives_with_literals(c, filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
			return are_types_comparable(c, (cast(^Switch_Filter_Ctx)data).discriminant_type, t)
		}, &ctx), discriminant_type)
	}
	if !has_default_clause { return case_type }
	default_type := filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
		x := cast(^Switch_Filter_Ctx)data
		if !is_unit_like_type(c, t) { return true }
		u := t.flags & TF_Undefined != 0 ? c.undefined_type : get_regular_type_of_literal_type(c, extract_unit_type(t))
		return !contains_type_identity(x.switch_types, u)
	}, &ctx)
	return case_type.flags & TF_Never != 0 ? default_type : get_union_type(c, {case_type, default_type})
}

narrow_type_by_type_name :: proc(c: ^Checker, type: ^Type, type_name: string) -> ^Type {
	switch type_name {
	case "string":  return narrow_type_by_type_facts(c, type, c.string_type, TFA_Typeof_EQ_String)
	case "number":  return narrow_type_by_type_facts(c, type, c.number_type, TFA_Typeof_EQ_Number)
	case "bigint":  return narrow_type_by_type_facts(c, type, c.bigint_type, TFA_Typeof_EQ_BigInt)
	case "boolean": return narrow_type_by_type_facts(c, type, c.boolean_type, TFA_Typeof_EQ_Boolean)
	case "symbol":  return narrow_type_by_type_facts(c, type, c.es_symbol_type, TFA_Typeof_EQ_Symbol)
	case "object":
		if type.flags & TF_Any != 0 { return type }
		return get_union_type(c, {narrow_type_by_type_facts(c, type, c.non_primitive_type, TFA_Typeof_EQ_Object), narrow_type_by_type_facts(c, type, c.null_type, TFA_EQ_Null)})
	case "function":
		if type.flags & TF_Any != 0 { return type }
		return narrow_type_by_type_facts(c, type, c.global_function_type, TFA_Typeof_EQ_Function)
	case "undefined":
		return narrow_type_by_type_facts(c, type, c.undefined_type, TFA_EQ_Undefined)
	}
	return narrow_type_by_type_facts(c, type, c.non_primitive_type, TFA_Typeof_EQ_Host_Object)
}

Type_Facts_Narrow_Ctx :: struct { implied_type: ^Type, facts: Type_Facts }

narrow_type_by_type_facts :: proc(c: ^Checker, type, implied_type: ^Type, facts: Type_Facts) -> ^Type {
	ctx := Type_Facts_Narrow_Ctx{implied_type, facts}
	return map_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
		x := cast(^Type_Facts_Narrow_Ctx)data
		if is_type_related_to(c, t, x.implied_type, &c.strict_subtype_relation) { return has_type_facts(c, t, x.facts) ? t : c.never_type }
		if is_type_subtype_of(c, x.implied_type, t) { return x.implied_type }
		if has_type_facts(c, t, x.facts) { return get_intersection_type(c, {t, x.implied_type}) }
		return c.never_type
	}, &ctx)
}

get_not_equal_facts_from_typeof_switch :: proc(start, end: int, witnesses: []string) -> Type_Facts {
	facts := TFA_None
	for w, i in witnesses {
		if (i < start || i >= end) && w != "" {
			f, ok := typeof_ne_facts(w)
			facts |= ok ? f : TFA_Typeof_NE_Host_Object
		}
	}
	return facts
}

narrow_type_by_switch_on_type_of :: proc(c: ^Checker, type: ^Type, flow: ^ast.Flow_Node) -> ^Type {
	witnesses, ok := get_switch_clause_type_of_witnesses(c, flow.switch_statement)
	if !ok { return type }
	clauses := case_block_clauses(flow.switch_statement)
	default_index := -1
	for cl, i in clauses { if cl.kind == .Default_Clause { default_index = i; break } }
	clause_start, clause_end := flow.clause_start, flow.clause_end
	has_default_clause := clause_start == clause_end || default_index >= clause_start && default_index < clause_end
	if has_default_clause {
		not_equal_facts := get_not_equal_facts_from_typeof_switch(clause_start, clause_end, witnesses)
		nf := not_equal_facts
		return filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
			f := (cast(^Type_Facts)data)^
			return get_type_facts(c, t, f) == f
		}, &nf)
	}
	clause_witnesses := witnesses[clause_start:clause_end]
	mapped := make([]^Type, len(clause_witnesses), c.allocator)
	for text, i in clause_witnesses { mapped[i] = text != "" ? narrow_type_by_type_name(c, type, text) : c.never_type }
	return get_union_type(c, mapped)
}

narrow_type_by_switch_on_true :: proc(c: ^Checker, fs: ^Flow_State, type_in: ^Type, flow: ^ast.Flow_Node) -> ^Type {
	type := type_in
	clauses := case_block_clauses(flow.switch_statement)
	clause_start, clause_end := flow.clause_start, flow.clause_end
	default_index := -1
	for cl, i in clauses { if cl.kind == .Default_Clause { default_index = i; break } }
	has_default_clause := clause_start == clause_end || default_index >= clause_start && default_index < clause_end
	for i := 0; i < clause_start; i += 1 {
		clause := clauses[i]
		if clause.kind == .Case_Clause { type = narrow_type(c, fs, type, clause.data.(ast.Case_Clause).expression, false) }
	}
	if has_default_clause {
		for i := clause_end; i < len(clauses); i += 1 {
			clause := clauses[i]
			if clause.kind == .Case_Clause { type = narrow_type(c, fs, type, clause.data.(ast.Case_Clause).expression, false) }
		}
		return type
	}
	sub := clauses[clause_start:clause_end]
	mapped := make([]^Type, len(sub), c.allocator)
	for clause, i in sub {
		mapped[i] = clause.kind == .Case_Clause ? narrow_type(c, fs, type, clause.data.(ast.Case_Clause).expression, true) : c.never_type
	}
	return get_union_type(c, mapped)
}

is_matching_constructor_reference :: proc(c: ^Checker, fs: ^Flow_State, expr: ^Node) -> bool {
	is_ctor := false
	if expr.kind == .Property_Access_Expression {
		is_ctor = ast.identifier_text(expr.data.(ast.Access).name) == "constructor"
	} else if expr.kind == .Element_Access_Expression {
		arg := expr.data.(ast.Access).name
		is_ctor = arg != nil && ast.is_string_literal_like(arg) && ast.identifier_text(arg) == "constructor"
	}
	return is_ctor && is_matching_reference(c, fs.reference, ast.expression_of(expr))
}

narrow_type_by_constructor :: proc(c: ^Checker, type: ^Type, operator: ast.Kind, identifier: ^Node, assume_true: bool) -> ^Type {
	if assume_true ? (operator != .Equals_Equals_Token && operator != .Equals_Equals_Equals_Token) : (operator != .Exclamation_Equals_Token && operator != .Exclamation_Equals_Equals_Token) {
		return type
	}
	identifier_type := get_type_of_expression(c, identifier)
	if !is_function_type(c, identifier_type) && !is_constructor_type(c, identifier_type) { return type }
	prototype_property := get_property_of_type(c, identifier_type, "prototype")
	if prototype_property == nil { return type }
	prototype_type := get_type_of_symbol(c, prototype_property)
	candidate := !is_type_any(prototype_type) ? prototype_type : nil
	if candidate == nil || candidate == c.global_object_type || candidate == c.global_function_type { return type }
	if is_type_any(type) { return candidate }
	return filter_type(c, type, proc(c: ^Checker, source: ^Type, data: rawptr) -> bool {
		target := cast(^Type)data
		if source.flags & TF_Object != 0 && get_object_flags(source) & OF_Class != 0 || target.flags & TF_Object != 0 && get_object_flags(target) & OF_Class != 0 {
			return source.symbol == target.symbol
		}
		return is_type_subtype_of(c, source, target)
	}, candidate)
}

is_function_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return type.flags & TF_Object != 0 && len(get_signatures_of_type(c, type, .Call)) > 0
}

narrow_type_by_instanceof :: proc(c: ^Checker, fs: ^Flow_State, type: ^Type, expr: ^Node, assume_true: bool) -> ^Type {
	b := expr.data.(ast.Binary)
	left := get_reference_candidate(b.left)
	if !is_matching_reference(c, fs.reference, left) {
		if assume_true && c.strict_null_checks && optional_chain_contains_reference(c, left, fs.reference) {
			return get_adjusted_type_with_facts(c, type, TFA_NE_Undefined_Or_Null)
		}
		return type
	}
	right_type := get_type_of_expression(c, b.right)
	if !is_type_derived_from(c, right_type, c.global_object_type) { return type }
	signature := get_effects_signature(c, expr)
	predicate := signature != nil ? get_type_predicate_of_signature(c, signature) : nil
	if predicate != nil && predicate.kind == .Identifier && predicate.parameter_index == 0 {
		return get_narrowed_type(c, type, predicate.type, assume_true, true)
	}
	if !is_type_derived_from(c, right_type, c.global_function_type) { return type }
	instance_type := map_type(c, right_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_instance_type(c, t) })
	if is_type_any(type) && (instance_type == c.global_object_type || instance_type == c.global_function_type) ||
	   !assume_true && !(instance_type.flags & TF_Object != 0 && !is_empty_anonymous_object_type(c, instance_type)) {
		return type
	}
	return get_narrowed_type(c, type, instance_type, assume_true, true)
}

get_instance_type :: proc(c: ^Checker, constructor_type: ^Type) -> ^Type {
	prototype_property_type := get_type_of_property_of_type(c, constructor_type, "prototype")
	if prototype_property_type != nil && !is_type_any(prototype_property_type) { return prototype_property_type }
	construct_signatures := get_signatures_of_type(c, constructor_type, .Construct)
	if len(construct_signatures) > 0 {
		types := make([]^Type, len(construct_signatures), c.allocator)
		for s, i in construct_signatures { types[i] = get_return_type_of_signature(c, get_erased_signature(c, s)) }
		return get_union_type(c, types)
	}
	return c.empty_object_type
}

get_narrowed_type :: proc(c: ^Checker, type, candidate: ^Type, assume_true, check_derived: bool) -> ^Type {
	if type.flags & TF_Union == 0 { return get_narrowed_type_worker(c, type, candidate, assume_true, check_derived) }
	bits := (assume_true ? 1 : 0) | (check_derived ? 2 : 0)
	key := strings.concatenate({"N", itoa(int(type.id)), ",", itoa(int(candidate.id)), ",", itoa(bits)}, c.allocator)
	if t, ok := c.cached_types[key]; ok { return t }
	t := get_narrowed_type_worker(c, type, candidate, assume_true, check_derived)
	c.cached_types[key] = t
	return t
}

Narrowed_Ctx :: struct {
	type:              ^Type,
	candidate:         ^Type,
	c_type:            ^Type, // the current constituent of candidate
	check_derived:     bool,
	key_property_name: string,
	has_key:           bool,
}

get_narrowed_type_worker :: proc(c: ^Checker, type_in, candidate: ^Type, assume_true, check_derived: bool) -> ^Type {
	type := type_in
	if !assume_true {
		if type == candidate { return c.never_type }
		if check_derived {
			return filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool { return !is_type_derived_from(c, t, cast(^Type)data) }, candidate)
		}
		type = type.flags & TF_Unknown != 0 ? c.unknown_union_type : type
		true_type := get_narrowed_type(c, type, candidate, true, false)
		return recombine_unknown_type(c, filter_type(c, type, proc(c: ^Checker, t: ^Type, data: rawptr) -> bool { return !is_type_subset_of(c, t, cast(^Type)data) }, true_type))
	}
	if type.flags & TF_Any_Or_Unknown != 0 { return candidate }
	if type == candidate { return candidate }
	ctx := Narrowed_Ctx{type = type, candidate = candidate, check_derived = check_derived}
	if type.flags & TF_Union != 0 { ctx.key_property_name, ctx.has_key = get_key_property_name(c, type) }
	narrowed_type := map_type(c, candidate, proc(c: ^Checker, ct: ^Type, data: rawptr) -> ^Type {
		x := cast(^Narrowed_Ctx)data
		matching: ^Type
		if x.has_key {
			discriminant := get_type_of_property_of_type(c, ct, x.key_property_name)
			if discriminant != nil { matching = get_constituent_type_for_key_type(c, x.type, discriminant) }
		}
		x.c_type = ct
		directly_related := map_type(c, matching != nil ? matching : x.type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
			x := cast(^Narrowed_Ctx)data
			ct := x.c_type
			if x.check_derived {
				if is_type_derived_from(c, t, ct) { return t }
				if is_type_derived_from(c, ct, t) { return ct }
				return c.never_type
			}
			if is_type_strict_subtype_of(c, t, ct) { return t }
			if is_type_strict_subtype_of(c, ct, t) { return ct }
			if is_type_subtype_of(c, t, ct) { return t }
			if is_type_subtype_of(c, ct, t) { return ct }
			return c.never_type
		}, x)
		if directly_related.flags & TF_Never == 0 { return directly_related }
		return map_type(c, x.type, proc(c: ^Checker, t: ^Type, data: rawptr) -> ^Type {
			x := cast(^Narrowed_Ctx)data
			if maybe_type_of_kind(c, t, TF_Instantiable) {
				bc := get_base_constraint_of_type(c, t)
				constraint := bc != nil ? bc : c.unknown_type
				related := x.check_derived ? is_type_derived_from(c, x.c_type, constraint) : is_type_subtype_of(c, x.c_type, constraint)
				if related { return get_intersection_type(c, {t, x.c_type}) }
			}
			return c.never_type
		}, x)
	}, &ctx)
	if narrowed_type.flags & TF_Never == 0 { return narrowed_type }
	if is_type_subtype_of(c, candidate, type) { return candidate }
	if is_type_assignable_to(c, type, candidate) { return type }
	if is_type_assignable_to(c, candidate, type) { return candidate }
	return get_intersection_type(c, {type, candidate})
}

narrow_type_by_call_expression :: proc(c: ^Checker, fs: ^Flow_State, type: ^Type, call_expression: ^Node, assume_true: bool) -> ^Type {
	reference := fs.reference
	if has_matching_argument(c, call_expression, reference) {
		signature := assume_true || !is_call_chain(call_expression) ? get_effects_signature(c, call_expression) : nil
		predicate := signature != nil ? get_type_predicate_of_signature(c, signature) : nil
		if predicate != nil && (predicate.kind == .This || predicate.kind == .Identifier) {
			return narrow_type_by_type_predicate(c, fs, type, predicate, call_expression, assume_true)
		}
	}
	call := call_expression.data.(ast.Call)
	if contains_missing_type(c, type) && ast.is_access_expression(reference) && call.expression.kind == .Property_Access_Expression {
		call_access := call.expression
		ca := call_access.data.(ast.Access)
		args := call_arguments(call_expression)
		if is_matching_reference(c, ast.expression_of(reference), get_reference_candidate(ca.expression)) &&
		   ca.name.kind == .Identifier && ast.identifier_text(ca.name) == "hasOwnProperty" && len(args) == 1 {
			argument := args[0]
			if ast.is_string_literal_like(argument) {
				if name, ok := get_accessed_property_name(c, reference); ok && name == ast.escape_leading_underscores(ast.identifier_text(argument)) {
					return get_type_with_facts(c, type, assume_true ? TFA_NE_Undefined : TFA_EQ_Undefined)
				}
			}
		}
	}
	return type
}

is_call_chain :: proc(node: ^Node) -> bool {
	return node.kind == .Call_Expression && .Optional_Chain in node.flags
}

Predicate_Narrow_Ctx :: struct { predicate_type: ^Type, assume_true: bool }

narrow_type_by_type_predicate :: proc(c: ^Checker, fs: ^Flow_State, type_in: ^Type, predicate: ^Type_Predicate, call_expression: ^Node, assume_true: bool) -> ^Type {
	type := type_in
	if predicate.type != nil && !(is_type_any(type) && (predicate.type == c.global_object_type || predicate.type == c.global_function_type)) {
		predicate_argument := get_type_predicate_argument(predicate, call_expression)
		if predicate_argument != nil {
			if is_matching_reference(c, fs.reference, predicate_argument) {
				return get_narrowed_type(c, type, predicate.type, assume_true, false)
			}
			if c.strict_null_checks && optional_chain_contains_reference(c, predicate_argument, fs.reference) &&
			   (assume_true && !has_type_facts(c, predicate.type, TFA_EQ_Undefined) ||
			    !assume_true && every_type(c, predicate.type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_nullable_type(c, t) })) {
				type = get_adjusted_type_with_facts(c, type, TFA_NE_Undefined_Or_Null)
			}
			access := get_discriminant_property_access(c, fs, predicate_argument, type)
			if access != nil {
				ctx := Predicate_Narrow_Ctx{predicate.type, assume_true}
				return narrow_type_by_discriminant(c, fs, type, access, Narrow_Fn{proc(c: ^Checker, fs: ^Flow_State, t: ^Type, data: rawptr) -> ^Type {
					x := cast(^Predicate_Narrow_Ctx)data
					return get_narrowed_type(c, t, x.predicate_type, x.assume_true, false)
				}, &ctx})
			}
		}
	}
	return type
}

narrow_type :: proc(c: ^Checker, fs: ^Flow_State, type: ^Type, expr: ^Node, assume_true: bool) -> ^Type {
	if ast.is_expression_of_optional_chain_root(expr) ||
	   expr.parent != nil && expr.parent.kind == .Binary_Expression && expr.parent.data.(ast.Binary).left == expr &&
	   (expr.parent.data.(ast.Binary).operator_token.kind == .Question_Question_Token || expr.parent.data.(ast.Binary).operator_token.kind == .Question_Question_Equals_Token) {
		return narrow_type_by_optionality(c, fs, type, expr, assume_true)
	}
	#partial switch expr.kind {
	case .Identifier:
		if !is_matching_reference(c, fs.reference, expr) && c.inline_level < 5 {
			symbol := get_resolved_symbol(c, expr)
			if is_constant_variable(c, symbol) {
				declaration := symbol.value_declaration
				if declaration != nil && declaration.kind == .Variable_Declaration {
					d := declaration.data.(ast.Variable_Like)
					if d.type == nil && d.initializer != nil && is_constant_reference(c, fs.reference) {
						c.inline_level += 1
						result := narrow_type(c, fs, type, d.initializer, assume_true)
						c.inline_level -= 1
						return result
					}
				}
			}
		}
		return narrow_type_by_truthiness(c, fs, type, expr, assume_true)
	case .This_Keyword, .Super_Keyword, .Property_Access_Expression, .Element_Access_Expression:
		return narrow_type_by_truthiness(c, fs, type, expr, assume_true)
	case .Call_Expression:
		return narrow_type_by_call_expression(c, fs, type, expr, assume_true)
	case .Parenthesized_Expression, .Non_Null_Expression, .Satisfies_Expression:
		return narrow_type(c, fs, type, ast.expression_of(expr), assume_true)
	case .Binary_Expression:
		return narrow_type_by_binary_expression(c, fs, type, expr, assume_true)
	case .Prefix_Unary_Expression:
		u := expr.data.(ast.Single)
		if u.op == .Exclamation_Token { return narrow_type(c, fs, type, u.child, !assume_true) }
	}
	return type
}

narrow_type_by_optionality :: proc(c: ^Checker, fs: ^Flow_State, type: ^Type, expr: ^Node, assume_present: bool) -> ^Type {
	if is_matching_reference(c, fs.reference, expr) {
		return get_adjusted_type_with_facts(c, type, assume_present ? TFA_NE_Undefined_Or_Null : TFA_EQ_Undefined_Or_Null)
	}
	access := get_discriminant_property_access(c, fs, expr, type)
	if access != nil {
		ctx := Facts_Narrow_Ctx{assume_present ? TFA_NE_Undefined_Or_Null : TFA_EQ_Undefined_Or_Null}
		return narrow_type_by_discriminant(c, fs, type, access, narrow_by_facts_fn(&ctx))
	}
	return type
}

// ContextFlags
Context_Flags :: u8
CTX_None                  :: Context_Flags(0)
CTX_Signature             :: Context_Flags(1 << 0)
CTX_No_Constraints        :: Context_Flags(1 << 1)
CTX_Completions           :: Context_Flags(1 << 2)
CTX_Skip_Binding_Patterns :: Context_Flags(1 << 3)

// ---------------------------------------------------------------------------
// Symbols at locations, assignments

get_type_of_symbol_at_location :: proc(c: ^Checker, symbol_in: ^Symbol, location_in: ^Node) -> ^Type {
	symbol := get_export_symbol_of_value_symbol_if_exported(c, symbol_in)
	location := location_in
	if location.kind == .Identifier || location.kind == .Private_Identifier {
		if is_right_side_of_qualified_name_or_property_access(location) { location = location.parent }
		if ast.is_expression_node(location) && (!ast.is_assignment_target(location) || is_write_access(location)) {
			t: ^Type
			if is_write_access(location) && location.kind == .Property_Access_Expression {
				t = check_property_access_expression(c, location, CM_Normal, true)
			} else {
				t = get_type_of_expression(c, location)
			}
			type := remove_optional_type_marker(c, t)
			if get_export_symbol_of_value_symbol_if_exported(c, get_node_links(c, location).resolved_symbol) == symbol {
				return type
			}
		}
	}
	if is_declaration_name(location) && location.parent.kind == .Set_Accessor && get_annotated_accessor_type_node(location.parent) != nil {
		return get_write_type_of_accessors(c, location.parent.symbol)
	}
	if is_right_side_of_access_expression(location) && is_write_access(location.parent) { return get_write_type_of_symbol(c, symbol) }
	return get_non_missing_type_of_symbol(c, symbol)
}

is_right_side_of_access_expression :: proc(node: ^Node) -> bool {
	p := node.parent
	if p == nil { return false }
	if p.kind == .Property_Access_Expression { return p.data.(ast.Access).name == node }
	if p.kind == .Element_Access_Expression { return p.data.(ast.Access).name == node }
	return false
}

get_control_flow_container :: proc(node: ^Node) -> ^Node {
	return ast.find_ancestor(node.parent, proc(n: ^Node) -> bool {
		return ast.is_function_like(n) && ast.get_immediately_invoked_function_expression(n) == nil ||
			n.kind == .Module_Block || n.kind == .Source_File || n.kind == .Property_Declaration
	})
}

ASSIGNMENT_POS_MAX :: max(int)

is_symbol_assigned_definitely :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	if symbol.last_assignment_pos != 0 { return symbol.last_assignment_pos < 0 }
	return is_symbol_assigned(c, symbol) && symbol.last_assignment_pos < 0
}

is_symbol_assigned :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	return !is_past_last_assignment(c, symbol, nil)
}

is_function_or_source_file :: proc(n: ^Node) -> bool {
	return ast.is_function_like_declaration(n) || n.kind == .Source_File
}

is_past_last_assignment :: proc(c: ^Checker, symbol: ^Symbol, location: ^Node) -> bool {
	if symbol.value_declaration == nil { return false }
	parent := ast.find_ancestor(symbol.value_declaration, is_function_or_source_file)
	if parent == nil { return false }
	links := get_node_links(c, parent)
	if links.flags & NCF_Assignments_Marked == 0 {
		links.flags |= NCF_Assignments_Marked
		if !has_parent_with_assignments_marked(c, parent) { mark_node_assignments(c, parent) }
	}
	pos := symbol.last_assignment_pos
	return pos == 0 || location != nil && abs(pos) < location.pos
}

is_some_symbol_assigned :: proc(c: ^Checker, root_declaration: ^Node) -> bool {
	return is_some_symbol_assigned_worker(c, root_declaration.data.(ast.Variable_Like).name)
}

is_some_symbol_assigned_worker :: proc(c: ^Checker, node: ^Node) -> bool {
	if node.kind == .Identifier { return is_symbol_assigned(c, get_symbol_of_declaration(c, node.parent)) }
	for e in ast.list_of(node).nodes {
		if e.kind != .Omitted_Expression && is_some_symbol_assigned_worker(c, e.data.(ast.Variable_Like).name) { return true }
	}
	return false
}

has_parent_with_assignments_marked :: proc(c: ^Checker, node: ^Node) -> bool {
	for n := node.parent; n != nil; n = n.parent {
		if is_function_or_source_file(n) && get_node_links(c, n).flags & NCF_Assignments_Marked != 0 { return true }
	}
	return false
}

mark_node_assignments :: proc(c: ^Checker, node: ^Node) {
	#partial switch node.kind {
	case .Identifier:
		assignment_target := ast.get_assignment_target_kind(node)
		if assignment_target != .None {
			symbol := get_resolved_symbol(c, node)
			has_definite_assignment := assignment_target == .Definite || symbol.last_assignment_pos < 0
			if is_parameter_or_mutable_local_variable(c, symbol) {
				if symbol.last_assignment_pos == 0 || abs(symbol.last_assignment_pos) != ASSIGNMENT_POS_MAX {
					referencing_function := ast.find_ancestor(node, is_function_or_source_file)
					declaring_function := ast.find_ancestor(symbol.value_declaration, is_function_or_source_file)
					symbol.last_assignment_pos = referencing_function == declaring_function ? extend_assignment_position(node, symbol.value_declaration) : ASSIGNMENT_POS_MAX
					// position 0 would read as "no assignment"
					if symbol.last_assignment_pos == 0 { symbol.last_assignment_pos = 1 }
				}
				if has_definite_assignment && symbol.last_assignment_pos > 0 {
					symbol.last_assignment_pos = -symbol.last_assignment_pos
				}
			}
		}
		return
	case .Export_Specifier:
		export_declaration := node.parent.parent
		spec := node.data.(ast.Pair)
		name := spec.first != nil ? spec.first : spec.second
		ed := export_declaration.data.(ast.Module_Import_Export)
		if !spec.is_type_only && !ed.is_type_only && ed.module_specifier == nil && name.kind != .String_Literal {
			symbol := resolve_entity_name(c, name, ast.SYMBOL_VALUE, true, true)
			if symbol != nil && is_parameter_or_mutable_local_variable(c, symbol) {
				sign := symbol.last_assignment_pos < 0 ? -1 : 1
				symbol.last_assignment_pos = sign * ASSIGNMENT_POS_MAX
			}
		}
		return
	case .Interface_Declaration, .Type_Alias_Declaration, .Enum_Declaration:
		return
	}
	if ast.is_type_node_kind(node.kind) { return }
	ast.for_each_child(node, proc(n: ^Node, user: rawptr) -> bool {
		mark_node_assignments(cast(^Checker)user, n)
		return false
	}, c)
}

extend_assignment_position :: proc(node_in: ^Node, declaration: ^Node) -> int {
	node := node_in
	pos := node.pos
	for node != nil && node.pos > declaration.pos {
		#partial switch node.kind {
		case .Variable_Statement, .Expression_Statement, .If_Statement, .Do_Statement, .While_Statement, .For_Statement,
		     .For_In_Statement, .For_Of_Statement, .With_Statement, .Switch_Statement, .Try_Statement, .Class_Declaration:
			pos = node.end
		}
		node = node.parent
	}
	return pos
}

NODE_FLAGS_CONSTANT :: ast.Node_Flags{.Const, .Using}

get_declaration_node_flags_from_symbol :: proc(c: ^Checker, s: ^Symbol) -> ast.Node_Flags {
	return s.value_declaration != nil ? get_combined_node_flags_cached(c, s.value_declaration) : {}
}

is_constant_variable :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	return symbol.flags & {.Function_Scoped_Variable, .Block_Scoped_Variable} != {} && get_declaration_node_flags_from_symbol(c, symbol) & NODE_FLAGS_CONSTANT != {}
}

is_parameter_or_mutable_local_variable :: proc(c: ^Checker, symbol: ^Symbol) -> bool {
	if symbol.value_declaration == nil { return false }
	declaration := ast.get_root_declaration(symbol.value_declaration)
	if declaration == nil { return false }
	if declaration.kind == .Parameter { return true }
	return declaration.kind == .Variable_Declaration && (declaration.parent.kind == .Catch_Clause || is_mutable_local_variable_declaration(declaration))
}

is_mutable_local_variable_declaration :: proc(declaration: ^Node) -> bool {
	if .Let not_in declaration.parent.flags { return false }
	if .Export in ast.get_combined_modifier_flags(declaration) { return false }
	pp := declaration.parent.parent
	return !(pp.kind == .Variable_Statement && is_global_source_file(pp.parent))
}

// isVarConstLike: const, using or await using declarations.
is_var_const_like :: proc(c: ^Checker, node: ^Node) -> bool {
	block_scope_kind := get_combined_node_flags_cached(c, node) & ast.BLOCK_SCOPED_FLAGS
	return block_scope_kind == {.Const} || block_scope_kind == {.Using} || block_scope_kind == ast.AWAIT_USING_FLAGS
}

parameter_initializer_contains_undefined :: proc(c: ^Checker, declaration: ^Node) -> bool {
	links := get_node_links(c, declaration)
	if links.parameter_initializer_contains_undefined == nil {
		if !push_type_resolution(c, declaration, .Parameter_Initializer_Contains_Undefined) {
			report_circularity_error(c, declaration.symbol)
			return true
		}
		contains_undefined := has_type_facts(c, check_declaration_initializer(c, declaration, CM_Normal), TFA_Is_Undefined)
		if !pop_type_resolution(c) {
			report_circularity_error(c, declaration.symbol)
			return true
		}
		if links.parameter_initializer_contains_undefined == nil { links.parameter_initializer_contains_undefined = contains_undefined }
	}
	return links.parameter_initializer_contains_undefined.(bool)
}

remove_optionality_from_declared_type :: proc(c: ^Checker, declared_type: ^Type, declaration: ^Node) -> ^Type {
	remove_undefined := c.strict_null_checks && declaration.kind == .Parameter && ast.initializer(declaration) != nil &&
		has_type_facts(c, declared_type, TFA_Is_Undefined) && !parameter_initializer_contains_undefined(c, declaration)
	return remove_undefined ? get_type_with_facts(c, declared_type, TFA_NE_Undefined) : declared_type
}

is_constraint_position :: proc(c: ^Checker, type: ^Type, node: ^Node) -> bool {
	parent := node.parent
	#partial switch parent.kind {
	case .Property_Access_Expression, .Qualified_Name:
		return true
	case .Call_Expression, .New_Expression:
		return parent.data.(ast.Call).expression == node
	case .Element_Access_Expression:
		a := parent.data.(ast.Access)
		return a.expression == node && !(some_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_generic_type_without_nullable_constraint(c, t) }) &&
			is_generic_index_type(c, get_type_of_expression(c, a.name)))
	}
	return false
}

is_generic_type_with_union_constraint :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Intersection != 0 {
		for t in union_types(type) { if is_generic_type_with_union_constraint(c, t) { return true } }
		return false
	}
	return type.flags & TF_Instantiable != 0 && get_base_constraint_or_type(c, type).flags & (TF_Nullable | TF_Union) != 0
}

is_generic_type_without_nullable_constraint :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Intersection != 0 {
		for t in union_types(type) { if is_generic_type_without_nullable_constraint(c, t) { return true } }
		return false
	}
	return type.flags & TF_Instantiable != 0 && !maybe_type_of_kind(c, get_base_constraint_or_type(c, type), TF_Nullable)
}

has_contextual_type_with_no_generic_types :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> bool {
	if !(node.kind == .Identifier || node.kind == .Property_Access_Expression || node.kind == .Element_Access_Expression) { return false }
	p := node.parent
	if (p.kind == .Jsx_Opening_Element || p.kind == .Jsx_Self_Closing_Element) && p.data.(ast.Jsx_Opening).tag_name == node { return false }
	contextual_type := get_contextual_type(c, node, check_mode & CM_Rest_Binding_Element != 0 ? CTX_Skip_Binding_Patterns : CTX_None)
	return contextual_type != nil && !is_generic_type(c, contextual_type)
}

get_narrowable_type_for_reference :: proc(c: ^Checker, type_in: ^Type, reference: ^Node, check_mode: Check_Mode = CM_Normal) -> ^Type {
	type := type_in
	if is_no_infer_type(type) { type = type.data.(Substitution_Data).base_type }
	substitute_constraints := check_mode & CM_Inferential == 0 &&
		some_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_generic_type_with_union_constraint(c, t) }) &&
		(is_constraint_position(c, type, reference) || has_contextual_type_with_no_generic_types(c, reference, check_mode))
	if substitute_constraints {
		return map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_base_constraint_or_type(c, t) })
	}
	return type
}

is_export_or_export_expression :: proc(location: ^Node) -> bool {
	for n := location; n != nil; n = n.parent {
		parent := n.parent
		if parent == nil { return false }
		if parent.kind == .Export_Assignment {
			if parent.data.(ast.Statement_Like).child == n && ast.is_entity_name_expression(n) { return true }
		} else if parent.kind == .Export_Specifier {
			p := parent.data.(ast.Pair)
			if p.second == n || p.first == n { return true }
		}
	}
	return false
}

// ---------------------------------------------------------------------------
// Alias reference marking (import elision). Only the identifier and property
// hints are needed by the checker itself; the remaining hints are handled by
// mark_linked_references_unspecified.

Reference_Hint :: enum u8 { Unspecified, Identifier, Property, Export_Assignment, Jsx, Async_Function, Export_Import_Equals, Export_Specifier, Decorator }

mark_linked_references :: proc(c: ^Checker, location: ^Node, hint: Reference_Hint, prop_symbol: ^Symbol = nil, parent_type: ^Type = nil) {
	if !c.can_collect_symbol_alias_accessability_data { return }
	if .Ambient in location.flags && location.kind != .Property_Signature && location.kind != .Property_Declaration { return }
	#partial switch hint {
	case .Identifier:
		mark_identifier_alias_referenced(c, location)
	case .Property:
		mark_property_alias_referenced(c, location, prop_symbol, parent_type)
	case .Export_Assignment:
		mark_export_assignment_alias_referenced(c, location)
	case .Export_Import_Equals:
		if ast.has_syntactic_modifier(location, .Export) { mark_export_as_referenced(c, location) }
	case .Export_Specifier:
		mark_export_specifier_alias_referenced(c, location)
	case .Async_Function:
		mark_async_function_alias_referenced(c, location)
	case .Decorator:
		mark_decorator_alias_referenced(c, location)
	case .Unspecified:
		if location.kind == .Identifier && (ast.is_expression_node(location) || location.parent.kind == .Shorthand_Property_Assignment ||
		   location.parent.kind == .Import_Equals_Declaration && location.parent.data.(ast.Declaration).body == location) && should_mark_identifier_alias_referenced(location) {
			p := location.parent
			if p.kind == .Property_Access_Expression || p.kind == .Qualified_Name {
				left := p.kind == .Property_Access_Expression ? p.data.(ast.Access).expression : p.data.(ast.Pair).first
				if left != location { return }
			}
			mark_identifier_alias_referenced(c, location)
			return
		}
		if location.kind == .Property_Access_Expression || location.kind == .Qualified_Name {
			for top := location; top.kind == .Property_Access_Expression || top.kind == .Qualified_Name; top = top.parent {
				if ast.is_part_of_type_node(top) { return }
			}
			mark_property_alias_referenced(c, location, nil, nil)
			return
		}
		if location.kind == .Export_Assignment { mark_export_assignment_alias_referenced(c, location); return }
		if location.kind == .Export_Specifier { mark_export_specifier_alias_referenced(c, location); return }
		if location.kind == .Import_Equals_Declaration {
			if is_internal_module_import_equals_declaration(location) { mark_export_as_referenced(c, location) }
			return
		}
		if ast.is_function_like_declaration(location) || location.kind == .Method_Signature {
			mark_async_function_alias_referenced(c, location)
		}
		if !core.is_true(c.options.emit_decorator_metadata) { return }
		if !has_decorators(location) || location.parent == nil || !node_can_be_decorated(c.legacy_decorators, location, location.parent, location.parent.parent) { return }
		mark_decorator_alias_referenced(c, location)
	}
}

is_internal_module_import_equals_declaration :: proc(node: ^Node) -> bool {
	return node.kind == .Import_Equals_Declaration && node.data.(ast.Declaration).body != nil && node.data.(ast.Declaration).body.kind != .External_Module_Reference
}

mark_identifier_alias_referenced :: proc(c: ^Checker, location: ^Node) {
	symbol := get_resolved_symbol(c, location)
	if symbol != nil && symbol != c.arguments_symbol && symbol != c.unknown_symbol && !is_this_in_type_query(location) {
		mark_alias_referenced(c, symbol, location)
	}
}

mark_property_alias_referenced :: proc(c: ^Checker, location: ^Node, prop_symbol_in: ^Symbol, parent_type_in: ^Type) {
	left := location.kind == .Property_Access_Expression ? location.data.(ast.Access).expression : location.data.(ast.Pair).first
	if ast.is_this_identifier(left) || left.kind != .Identifier { return }
	parent_symbol := get_resolved_symbol(c, left)
	if parent_symbol == nil || parent_symbol == c.unknown_symbol { return }
	if get_isolated_modules(c) || should_preserve_const_enums(c) && is_export_or_export_expression(location) {
		mark_alias_referenced(c, parent_symbol, location)
		return
	}
	prop_symbol := prop_symbol_in
	if prop_symbol == nil {
		parent_type := parent_type_in
		if parent_type == nil { parent_type = check_expression_cached(c, left) }
		if is_type_any(parent_type) || parent_type == c.silent_never_type {
			mark_alias_referenced(c, parent_symbol, location)
			return
		}
		right := location.kind == .Property_Access_Expression ? location.data.(ast.Access).name : location.data.(ast.Pair).second
		prop_symbol = get_property_of_type(c, parent_type, escaped_text_of(right))
	}
	if prop_symbol == nil || !(is_const_enum_or_const_enum_only_module(prop_symbol) || .Enum_Member in prop_symbol.flags && location.parent.kind == .Enum_Member) {
		mark_alias_referenced(c, parent_symbol, location)
	}
}

mark_export_assignment_alias_referenced :: proc(c: ^Checker, location: ^Node) {
	expr := location.data.(ast.Statement_Like).child
	if expr.kind == .Identifier {
		id := expr
		sym := get_export_symbol_of_value_symbol_if_exported(c, resolve_entity_name(c, id, ast.SYMBOL_ALL, true, true, location))
		if sym != nil { mark_alias_referenced(c, sym, id) }
	}
}

mark_export_specifier_alias_referenced :: proc(c: ^Checker, location: ^Node) {
	ed := location.parent.parent.data.(ast.Module_Import_Export)
	spec := location.data.(ast.Pair)
	if ed.module_specifier == nil && !spec.is_type_only && !ed.is_type_only {
		export_name := spec.first != nil ? spec.first : spec.second
		if export_name.kind == .String_Literal { return }
		symbol := resolve_name(c, export_name, escaped_text_of(export_name), ast.SYMBOL_VALUE + ast.SYMBOL_TYPE + ast.SYMBOL_NAMESPACE + {.Alias}, nil, true)
		if symbol != nil && (symbol == c.undefined_symbol || symbol == c.global_this_symbol || symbol.declarations != nil && is_global_source_file(get_declaration_container(symbol.declarations[0]))) {
			// no-op: global exports are always referenced
		} else {
			target := symbol != nil && .Alias in symbol.flags ? resolve_alias(c, symbol) : symbol
			if target == nil || get_symbol_flags(c, target) & ast.SYMBOL_VALUE != {} {
				mark_export_as_referenced(c, location)
				if symbol != nil { mark_identifier_alias_referenced(c, export_name) }
			}
		}
	}
}

mark_alias_referenced :: proc(c: ^Checker, symbol: ^Symbol, location: ^Node) {
	if !c.can_collect_symbol_alias_accessability_data { return }
	if is_non_local_alias(symbol, ast.SYMBOL_VALUE) && !is_in_type_query(location) {
		target := resolve_alias(c, symbol)
		if get_symbol_flags(c, symbol, true) & (ast.SYMBOL_VALUE + {.Export_Value}) != {} {
			if get_isolated_modules(c) || should_preserve_const_enums(c) && is_export_or_export_expression(location) ||
			   !is_const_enum_or_const_enum_only_module(get_export_symbol_of_value_symbol_if_exported(c, target)) {
				mark_alias_symbol_as_referenced(c, symbol)
			}
		}
	}
}

mark_alias_symbol_as_referenced :: proc(c: ^Checker, symbol: ^Symbol) {
	links := get_symbol_links(c, symbol)
	if !links.referenced {
		links.referenced = true
		node := get_declaration_of_alias_symbol(c, symbol)
		if node == nil { return }
		if is_internal_module_import_equals_declaration(node) {
			if get_symbol_flags(c, resolve_symbol(c, symbol)) & ast.SYMBOL_VALUE != {} {
				left := get_first_identifier(node.data.(ast.Declaration).body)
				mark_identifier_alias_referenced(c, left)
			}
		}
	}
}

mark_export_as_referenced :: proc(c: ^Checker, node: ^Node) {
	symbol := get_symbol_of_declaration(c, node)
	target := resolve_alias(c, symbol)
	if target != nil {
		mark_alias := target == c.unknown_symbol || get_symbol_flags(c, symbol, true) & ast.SYMBOL_VALUE != {} && !is_const_enum_or_const_enum_only_module(target)
		if mark_alias { mark_alias_symbol_as_referenced(c, symbol) }
	}
}

is_const_enum_or_const_enum_only_module :: proc(s: ^Symbol) -> bool {
	return .Const_Enum in s.flags || s.const_enum_only_module != nil && s.const_enum_only_module.(bool)
}

should_preserve_const_enums :: proc(c: ^Checker) -> bool {
	return (c.options.preserve_const_enums.? or_else false) || get_isolated_modules(c)
}

get_isolated_modules :: proc(c: ^Checker) -> bool {
	return (c.options.isolated_modules.? or_else false) || (c.options.verbatim_module_syntax.? or_else false)
}

should_mark_identifier_alias_referenced :: proc(node: ^Node) -> bool {
	parent := node.parent
	if parent != nil {
		if parent.kind == .Property_Access_Expression && parent.data.(ast.Access).expression == node { return false }
		if parent.kind == .Export_Specifier && parent.data.(ast.Pair).is_type_only { return false }
		if parent.parent != nil {
			ggp := parent.parent.parent
			if ggp != nil && ggp.kind == .Export_Declaration && ggp.data.(ast.Module_Import_Export).is_type_only { return false }
		}
	}
	return true
}

// ---------------------------------------------------------------------------
// Identifiers

get_narrowed_type_of_symbol :: proc(c: ^Checker, symbol: ^Symbol, location: ^Node) -> ^Type {
	type := get_type_of_symbol(c, symbol)
	declaration := symbol.value_declaration
	if declaration == nil { return type }
	if declaration.kind == .Binding_Element {
		d := declaration.data.(ast.Variable_Like)
		if d.initializer == nil && d.dot_dot_dot_token == nil && len(ast.list_of(declaration.parent).nodes) >= 2 {
			parent := declaration.parent.parent
			root_declaration := ast.get_root_declaration(parent)
			if root_declaration.kind == .Variable_Declaration && get_combined_node_flags_cached(c, root_declaration) & NODE_FLAGS_CONSTANT != {} || root_declaration.kind == .Parameter {
				links := get_node_links(c, parent)
				if links.flags & NCF_In_Check_Identifier == 0 {
					links.flags |= NCF_In_Check_Identifier
					parent_type := get_type_for_binding_element_parent(c, parent, CM_Normal)
					parent_type_constraint: ^Type
					if parent_type != nil {
						parent_type_constraint = map_type(c, parent_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_base_constraint_or_type(c, t) })
					}
					links.flags &~= NCF_In_Check_Identifier
					if parent_type_constraint != nil && parent_type_constraint.flags & TF_Union != 0 && !(root_declaration.kind == .Parameter && is_some_symbol_assigned(c, root_declaration)) {
						pattern := declaration.parent
						narrowed_type := get_flow_type_of_reference(c, pattern, parent_type_constraint, parent_type_constraint, nil, location.flow_node)
						if narrowed_type.flags & TF_Never != 0 { return c.never_type }
						return get_binding_element_type_from_parent_type(c, declaration, narrowed_type, true)
					}
				}
			}
		}
	}
	if declaration.kind == .Parameter {
		d := declaration.data.(ast.Variable_Like)
		if d.type == nil && d.initializer == nil && d.dot_dot_dot_token == nil {
			fn := declaration.parent
			params := ast.parameters_of(fn).nodes
			if len(params) >= 2 && is_context_sensitive_function_or_object_literal_method(c, fn) {
				contextual_signature := get_contextual_signature(c, fn)
				if contextual_signature != nil && len(contextual_signature.parameters) == 1 && signature_has_rest_parameter(contextual_signature) {
					ictx := get_inference_context(c, fn)
					rest_type := get_reduced_apparent_type(c, instantiate_type(c, get_type_of_symbol(c, contextual_signature.parameters[0]), ictx != nil ? ictx.non_fixing_mapper : nil))
					if rest_type.flags & TF_Union != 0 && every_type(c, rest_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_tuple_type(t) }) {
						any_assigned := false
						for p in params { if is_some_symbol_assigned(c, p) { any_assigned = true; break } }
						if !any_assigned {
							narrowed_type := get_flow_type_of_reference(c, fn, rest_type, rest_type, nil, location.flow_node)
							index := index_of_node(ast.parameters_of(fn), declaration) - (get_this_parameter(fn) != nil ? 1 : 0)
							return get_indexed_access_type(c, narrowed_type, get_number_literal_type(c, f64(index)))
						}
					}
				}
			}
		}
	}
	return type
}

get_this_parameter :: proc(signature: ^Node) -> ^Node {
	params := ast.parameters_of(signature)
	if params != nil && len(params.nodes) > 0 {
		p := params.nodes[0]
		if ast.parameter_is_this_keyword(p) { return p }
	}
	return nil
}

signature_has_rest_parameter :: proc(s: ^Signature) -> bool {
	return s.flags & SIGF_Has_Rest_Parameter != 0
}

check_identifier_calculate_node_check_flags :: proc(c: ^Checker, node: ^Node, symbol: ^Symbol) {
	if is_this_in_type_query(node) { return }
	if symbol == c.arguments_symbol {
		if is_in_property_initializer_or_class_static_block(node, true) {
			error(c, node, diag.arguments_cannot_be_referenced_in_property_initializers_or_class_static_initialization_blocks)
			return
		}
		container := get_containing_function(node)
		if container != nil {
			if c.language_version < .ES2015 {
				if container.kind == .Arrow_Function {
					error(c, node, diag.The_arguments_object_cannot_be_referenced_in_an_arrow_function_in_ES5_Consider_using_a_standard_function_expression)
				} else if ast.has_syntactic_modifier(container, .Async) {
					error(c, node, diag.The_arguments_object_cannot_be_referenced_in_an_async_function_or_method_in_ES5_Consider_using_a_standard_function_or_method)
				}
			}
			get_node_links(c, container).flags |= NCF_Capture_Arguments
			for container != nil && container.kind == .Arrow_Function {
				container = get_containing_function(container)
				if container != nil { get_node_links(c, container).flags |= NCF_Capture_Arguments }
			}
		}
		return
	}
	local_or_export_symbol := get_export_symbol_of_value_symbol_if_exported(c, symbol)
	target_symbol := resolve_alias_with_deprecation_check(c, local_or_export_symbol, node)
	if is_deprecated_symbol(target_symbol) && is_uncalled_function_reference(c, node, target_symbol) && target_symbol.declarations != nil {
		add_deprecated_suggestion(c, node, target_symbol.declarations[:], ast.identifier_text(node))
	}
	declaration := local_or_export_symbol.value_declaration
	if declaration != nil && .Class in local_or_export_symbol.flags {
		if ast.is_class_like(declaration) && declaration.data.(ast.Class_Like).name != node {
			container := ast.get_this_container(node, false, false)
			for container.kind != .Source_File && container.parent != declaration {
				container = ast.get_this_container(container, false, false)
			}
			if container.kind != .Source_File {
				get_node_links(c, declaration).flags |= NCF_Contains_Constructor_Reference
				get_node_links(c, container).flags |= NCF_Contains_Constructor_Reference
				get_node_links(c, node).flags |= NCF_Constructor_Reference
			}
		}
	}
	check_nested_block_scoped_binding(c, node, symbol)
}

is_in_property_initializer_or_class_static_block :: proc(node: ^Node, ignore_arrow_functions := false) -> bool {
	for n := node; n != nil; n = n.parent {
		#partial switch n.kind {
		case .Property_Declaration, .Class_Static_Block_Declaration:
			return true
		case .Type_Query, .Jsx_Closing_Element:
			return false
		case .Arrow_Function:
			if !ignore_arrow_functions { return false }
		case .Block:
			if n.parent != nil && ast.is_function_like_declaration(n.parent) && n.parent.kind != .Arrow_Function { return false }
		}
	}
	return false
}

resolve_alias_with_deprecation_check :: proc(c: ^Checker, symbol: ^Symbol, location: ^Node) -> ^Symbol {
	if .Alias not_in symbol.flags || is_deprecated_symbol(symbol) || get_declaration_of_alias_symbol(c, symbol) == nil { return symbol }
	target_symbol := resolve_alias(c, symbol)
	if target_symbol == c.unknown_symbol { return target_symbol }
	s := symbol
	for (.Alias in s.flags) {
		target := get_immediate_aliased_symbol(c, s)
		if target == nil { break }
		if target == target_symbol { break }
		if target.declarations != nil && len(target.declarations) > 0 {
			if is_deprecated_symbol(target) {
				add_deprecated_suggestion(c, location, target.declarations[:], target.escaped_name)
				break
			} else if s == target_symbol {
				break
			}
			s = target
		} else {
			break
		}
	}
	return target_symbol
}

is_deprecated_symbol :: proc(symbol: ^Symbol) -> bool {
	// JSDoc @deprecated is not tracked; declarations flagged Deprecated by the parser are.
	if symbol.declarations == nil || len(symbol.declarations) == 0 { return false }
	for d in symbol.declarations { if .Deprecated not_in d.flags { return false } }
	return true
}

add_deprecated_suggestion :: proc(c: ^Checker, location: ^Node, declarations: []^Node, deprecated_entity: string) {
	d := create_diagnostic_for_node(c, location, diag._0_is_deprecated, deprecated_entity)
	d.reports_deprecated = true
	diagnostic_collection_add(&c.suggestion_diagnostics, d)
}

get_enclosing_iteration_statement :: proc(node: ^Node) -> ^Node {
	for n := node; n != nil; n = n.parent {
		if node_starts_new_lexical_environment(n) { return nil }
		#partial switch n.kind {
		case .For_Statement, .For_In_Statement, .For_Of_Statement, .Do_Statement, .While_Statement:
			return n
		}
	}
	return nil
}

is_inside_function_or_instance_property_initializer :: proc(node, threshold: ^Node) -> bool {
	for n := node; n != nil; n = n.parent {
		if n == threshold { return false }
		if ast.is_function_like(n) { return true }
		if n.parent != nil && n.parent.kind == .Property_Declaration && !has_static_modifier(n.parent) && n.parent.data.(ast.Variable_Like).initializer == n { return true }
	}
	return false
}

get_part_of_for_statement_containing_node :: proc(node, container: ^Node) -> ^Node {
	fl := container.data.(ast.For_Like)
	for n := node; n != nil; n = n.parent {
		if n == container { return nil }
		if n == fl.initializer || n == fl.condition || n == fl.incrementor || n == fl.statement { return n }
	}
	return nil
}

check_nested_block_scoped_binding :: proc(c: ^Checker, node: ^Node, symbol: ^Symbol) {
	if c.language_version >= .ES2015 || symbol.flags & {.Block_Scoped_Variable, .Class} == {} || symbol.value_declaration == nil ||
	   symbol.value_declaration.kind == .Source_File || symbol.value_declaration.parent.kind == .Catch_Clause {
		return
	}
	container := get_enclosing_block_scope_container(symbol.value_declaration)
	is_captured := is_inside_function_or_instance_property_initializer(node, container)
	enclosing_iteration_statement := get_enclosing_iteration_statement(container)
	if enclosing_iteration_statement != nil {
		if is_captured {
			captures_block_scope_binding_in_loop_body := true
			if container.kind == .For_Statement {
				var_decl_list := get_ancestor(symbol.value_declaration, .Variable_Declaration_List)
				if var_decl_list != nil && var_decl_list.parent == container {
					part := get_part_of_for_statement_containing_node(node.parent, container)
					if part != nil {
						links := get_node_links(c, part)
						links.flags |= NCF_Contains_Captured_Block_Scope_Binding
						found := false
						for s in links.captured_block_scope_bindings { if s == symbol { found = true; break } }
						if !found {
							if links.captured_block_scope_bindings == nil { links.captured_block_scope_bindings = make([dynamic]^Symbol, c.allocator) }
							append(&links.captured_block_scope_bindings, symbol)
						}
						if part == container.data.(ast.For_Like).initializer { captures_block_scope_binding_in_loop_body = false }
					}
				}
			}
			if captures_block_scope_binding_in_loop_body {
				get_node_links(c, enclosing_iteration_statement).flags |= NCF_Loop_With_Captured_Block_Scoped_Binding
			}
		}
		if container.kind == .For_Statement {
			var_decl_list := get_ancestor(symbol.value_declaration, .Variable_Declaration_List)
			if var_decl_list != nil && var_decl_list.parent == container && is_assigned_in_body_of_for_statement(node, container) {
				get_node_links(c, symbol.value_declaration).flags |= NCF_Needs_Loop_Out_Parameter
			}
		}
		get_node_links(c, symbol.value_declaration).flags |= NCF_Block_Scoped_Binding_In_Loop
	}
	if is_captured {
		get_node_links(c, symbol.value_declaration).flags |= NCF_Captured_Block_Scoped_Binding
	}
}

get_ancestor :: proc(node: ^Node, kind: ast.Kind) -> ^Node {
	for n := node; n != nil; n = n.parent {
		if n.kind == kind { return n }
	}
	return nil
}

is_binding_captured_by_node :: proc(c: ^Checker, node, decl: ^Node) -> bool {
	links := get_node_links(c, node)
	sym := get_symbol_of_declaration(c, decl)
	for s in links.captured_block_scope_bindings { if s == sym { return true } }
	return false
}

is_assigned_in_body_of_for_statement :: proc(node, container: ^Node) -> bool {
	current := node
	for current.parent.kind == .Parenthesized_Expression { current = current.parent }
	is_assigned := false
	if ast.is_assignment_target(current) {
		is_assigned = true
	} else if current.parent.kind == .Prefix_Unary_Expression || current.parent.kind == .Postfix_Unary_Expression {
		op := current.parent.data.(ast.Single).op
		is_assigned = op == .Plus_Plus_Token || op == .Minus_Minus_Token
	}
	if !is_assigned { return false }
	statement := container.data.(ast.For_Like).statement
	for n := current; n != nil; n = n.parent {
		if n == container { return false }
		if n == statement { return true }
	}
	return false
}

is_same_scoped_binding_element :: proc(node, declaration: ^Node) -> bool {
	if declaration.kind == .Binding_Element {
		binding_element := get_ancestor(node, .Binding_Element)
		return binding_element != nil && ast.get_root_declaration(binding_element) == ast.get_root_declaration(declaration)
	}
	return false
}

check_identifier :: proc(c: ^Checker, node: ^Node, check_mode: Check_Mode) -> ^Type {
	if is_this_in_type_query(node) { return check_this_expression(c, node) }
	symbol := get_resolved_symbol(c, node)
	if symbol == c.unknown_symbol { return c.error_type }
	check_identifier_calculate_node_check_flags(c, node, symbol)
	if symbol == c.arguments_symbol {
		if is_in_property_initializer_or_class_static_block(node) { return c.error_type }
		return get_type_of_symbol(c, symbol)
	}
	if should_mark_identifier_alias_referenced(node) { mark_linked_references(c, node, .Identifier) }
	local_or_export_symbol := get_export_symbol_of_value_symbol_if_exported(c, symbol)
	declaration := local_or_export_symbol.value_declaration
	immediate_declaration := declaration
	if declaration != nil && declaration.kind == .Binding_Element {
		in_patterns := false
		for p in c.contextual_binding_patterns { if p == declaration.parent { in_patterns = true; break } }
		if in_patterns {
			for n := node; n != nil; n = n.parent { if n == declaration.parent { return c.non_inferrable_any_type } }
		}
	}
	type := get_narrowed_type_of_symbol(c, local_or_export_symbol, node)
	assignment_kind := ast.get_assignment_target_kind(node)
	if assignment_kind != .None {
		if local_or_export_symbol.flags & {.Function_Scoped_Variable, .Block_Scoped_Variable} == {} &&
		   !(ast.is_in_js_file(node) && .Value_Module in local_or_export_symbol.flags) {
			assignment_error: Message
			if .Regular_Enum in local_or_export_symbol.flags || .Const_Enum in local_or_export_symbol.flags {
				assignment_error = diag.Cannot_assign_to_0_because_it_is_an_enum
			} else if .Class in local_or_export_symbol.flags {
				assignment_error = diag.Cannot_assign_to_0_because_it_is_a_class
			} else if local_or_export_symbol.flags & {.Value_Module, .Namespace_Module} != {} {
				assignment_error = diag.Cannot_assign_to_0_because_it_is_a_namespace
			} else if .Function in local_or_export_symbol.flags {
				assignment_error = diag.Cannot_assign_to_0_because_it_is_a_function
			} else if .Alias in local_or_export_symbol.flags {
				assignment_error = diag.Cannot_assign_to_0_because_it_is_an_import
			} else {
				assignment_error = diag.Cannot_assign_to_0_because_it_is_not_a_variable
			}
			error(c, node, assignment_error, symbol_to_string(c, symbol))
			return c.error_type
		}
		if is_readonly_symbol(c, local_or_export_symbol) {
			if local_or_export_symbol.flags & {.Function_Scoped_Variable, .Block_Scoped_Variable} != {} {
				error(c, node, diag.Cannot_assign_to_0_because_it_is_a_constant, symbol_to_string(c, symbol))
			} else {
				error(c, node, diag.Cannot_assign_to_0_because_it_is_a_read_only_property, symbol_to_string(c, symbol))
			}
			return c.error_type
		}
	}
	is_alias := .Alias in local_or_export_symbol.flags
	if local_or_export_symbol.flags & {.Function_Scoped_Variable, .Block_Scoped_Variable} != {} {
		if assignment_kind == .Definite {
			return is_in_compound_like_assignment(node) ? get_base_type_of_literal_type(c, type) : type
		}
	} else if is_alias {
		declaration = get_declaration_of_alias_symbol(c, symbol)
	} else {
		return type
	}
	if declaration == nil { return type }
	type = get_narrowable_type_for_reference(c, type, node, check_mode)
	is_parameter := ast.get_root_declaration(declaration).kind == .Parameter
	declaration_container := get_control_flow_container(declaration)
	flow_container := get_control_flow_container(node)
	is_outer_variable := flow_container != declaration_container
	is_spread_destructuring_assignment_target := node.parent != nil && node.parent.parent != nil && node.parent.kind == .Spread_Assignment && is_destructuring_assignment_target(node.parent.parent)
	is_module_exports := .Module_Exports in symbol.flags
	type_is_automatic := type == c.auto_type || type == c.auto_array_type
	is_automatic_type_in_non_null := type_is_automatic && node.parent.kind == .Non_Null_Expression
	for flow_container != declaration_container &&
	    (flow_container.kind == .Function_Expression || flow_container.kind == .Arrow_Function || ast.is_object_literal_or_class_expression_method_or_accessor(flow_container)) &&
	    (is_constant_variable(c, local_or_export_symbol) && type != c.auto_array_type || is_parameter_or_mutable_local_variable(c, local_or_export_symbol) && is_past_last_assignment(c, local_or_export_symbol, node)) {
		flow_container = get_control_flow_container(flow_container)
	}
	is_never_initialized := false
	if immediate_declaration != nil && immediate_declaration.kind == .Variable_Declaration {
		d := immediate_declaration.data.(ast.Variable_Like)
		is_never_initialized = d.initializer == nil && d.exclamation_token == nil && is_mutable_local_variable_declaration(immediate_declaration) && !is_symbol_assigned_definitely(c, symbol)
	}
	assume_initialized := is_parameter || is_alias ||
		is_outer_variable && !is_never_initialized ||
		is_spread_destructuring_assignment_target || is_module_exports || is_same_scoped_binding_element(node, declaration) ||
		type != c.auto_type && type != c.auto_array_type && (!c.strict_null_checks || type.flags & (TF_Any_Or_Unknown | TF_Void) != 0 ||
			is_in_type_query(node) || is_in_ambient_or_type_node(node) || node.parent.kind == .Export_Specifier) ||
		node.parent.kind == .Non_Null_Expression ||
		declaration.kind == .Variable_Declaration && declaration.data.(ast.Variable_Like).exclamation_token != nil ||
		.Ambient in declaration.flags
	initial_type: ^Type
	if is_automatic_type_in_non_null {
		initial_type = c.undefined_type
	} else if assume_initialized {
		initial_type = is_parameter ? remove_optionality_from_declared_type(c, type, declaration) : type
	} else {
		initial_type = type_is_automatic ? c.undefined_type : get_optional_type(c, type)
	}
	flow_type: ^Type
	if is_automatic_type_in_non_null {
		flow_type = get_non_nullable_type(c, get_flow_type_of_reference(c, node, type, initial_type, flow_container))
	} else {
		flow_type = get_flow_type_of_reference(c, node, type, initial_type, flow_container)
	}
	if !is_evolving_array_operation_target(c, node) && (type == c.auto_type || type == c.auto_array_type) {
		if flow_type == c.auto_type || flow_type == c.auto_array_type {
			if c.no_implicit_any {
				error(c, ast.get_name_of_declaration(declaration), diag.Variable_0_implicitly_has_type_1_in_some_locations_where_its_type_cannot_be_determined, symbol_to_string(c, symbol), type_to_string(c, flow_type))
				error(c, node, diag.Variable_0_implicitly_has_an_1_type, symbol_to_string(c, symbol), type_to_string(c, flow_type))
			}
			return convert_auto_to_any(c, flow_type)
		}
	} else if !assume_initialized && !contains_undefined_type(type) && contains_undefined_type(flow_type) {
		error(c, node, diag.Variable_0_is_used_before_being_assigned, symbol_to_string(c, symbol))
		return type
	}
	return assignment_kind != .None ? get_base_type_of_literal_type(c, flow_type) : flow_type
}

// isInCompoundLikeAssignment: the target of a compound assignment or of
// `x ||= ...` / `x &&= ...` / `x ??= ...`.
is_in_compound_like_assignment :: proc(node: ^Node) -> bool {
	target := ast.get_assignment_target(node)
	if target == nil || !ast.is_assignment_expression(target, true) { return false }
	right := ast.skip_parentheses(target.data.(ast.Binary).right)
	return right.kind == .Binary_Expression && is_shift_operator_or_higher(right.data.(ast.Binary).operator_token.kind)
}

is_shift_operator_or_higher :: proc(k: ast.Kind) -> bool {
	#partial switch k {
	case .Less_Than_Less_Than_Token, .Greater_Than_Greater_Than_Token, .Greater_Than_Greater_Than_Greater_Than_Token,
	     .Plus_Token, .Minus_Token, .Asterisk_Token, .Slash_Token, .Percent_Token, .Asterisk_Asterisk_Token:
		return true
	}
	return false
}

is_declaration_name :: proc(name: ^Node) -> bool {
	return name.kind != .Source_File && !ast.is_binding_pattern(name) && name.parent != nil && ast.is_declaration(name.parent) && ast.get_name_of_declaration(name.parent) == name
}

convert_auto_to_any :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type == c.auto_type { return c.any_type }
	if type == c.auto_array_type { return c.any_array_type }
	return type
}

get_non_nullable_type_if_needed :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return is_nullable_type(c, type) ? get_non_nullable_type(c, type) : type
}

is_nullable_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return has_type_facts(c, type, TFA_Is_Undefined_Or_Null)
}

mark_async_function_alias_referenced :: proc(c: ^Checker, location: ^Node) {
	if c.language_version < .ES2015 && get_function_flags(location) & FF_Async != 0 {
		mark_type_node_as_referenced(c, get_effective_return_type_node(location))
	}
}

mark_type_node_as_referenced :: proc(c: ^Checker, node: ^Node) {
	mark_entity_name_or_entity_expression_as_reference(c, node != nil ? get_entity_name_from_type_node(node) : nil, false)
}

mark_entity_name_or_entity_expression_as_reference :: proc(c: ^Checker, type_name: ^Node, for_decorator_metadata: bool) {
	if type_name == nil { return }
	root_name := get_first_identifier(type_name)
	meaning := (type_name.kind == .Identifier ? ast.SYMBOL_TYPE : ast.SYMBOL_NAMESPACE) + {.Alias}
	root_symbol := resolve_name(c, root_name, ast.identifier_text(root_name), meaning, nil, true)
	if root_symbol != nil && .Alias in root_symbol.flags {
		if c.can_collect_symbol_alias_accessability_data && symbol_is_value(c, root_symbol) &&
		   !is_const_enum_or_const_enum_only_module(resolve_alias(c, root_symbol)) && get_type_only_alias_declaration(c, root_symbol) == nil {
			mark_alias_symbol_as_referenced(c, root_symbol)
		}
	}
}

@(private = "file")
get_entity_name_for_decorator_metadata :: proc(c: ^Checker, node: ^Node) -> ^Node {
	if node == nil { return nil }
	#partial switch node.kind {
	case .Intersection_Type, .Union_Type:
		return get_entity_name_for_decorator_metadata_from_type_list(c, ast.nodes(node.data.(ast.List_Node).list))
	case .Conditional_Type:
		d := node.data.(ast.Conditional_Type)
		return get_entity_name_for_decorator_metadata_from_type_list(c, []^Node{d.true_type, d.false_type})
	case .Parenthesized_Type:
		return get_entity_name_for_decorator_metadata(c, node.data.(ast.Single).child)
	case .Named_Tuple_Member:
		return get_entity_name_for_decorator_metadata(c, node.data.(ast.Variable_Like).type)
	case .Type_Reference:
		return node.data.(ast.Type_Reference).name
	}
	return nil
}

@(private = "file")
get_entity_name_for_decorator_metadata_from_type_list :: proc(c: ^Checker, types: []^Node) -> ^Node {
	common: ^Node
	for t in types {
		type_node := t
		for {
			if type_node.kind == .Parenthesized_Type { type_node = type_node.data.(ast.Single).child } else if type_node.kind == .Named_Tuple_Member { type_node = type_node.data.(ast.Variable_Like).type } else { break }
		}
		if type_node.kind == .Never_Keyword { continue }
		if !c.strict_null_checks && (type_node.kind == .Literal_Type && type_node.data.(ast.Single).child.kind == .Null_Keyword || type_node.kind == .Undefined_Keyword) { continue }
		individual := get_entity_name_for_decorator_metadata(c, type_node)
		if individual == nil { return nil }
		if common != nil {
			if common.kind != .Identifier || individual.kind != .Identifier || ast.identifier_text(common) != ast.identifier_text(individual) { return nil }
		} else {
			common = individual
		}
	}
	return common
}

@(private = "file")
mark_decorator_medata_data_type_node_as_referenced :: proc(c: ^Checker, node: ^Node) {
	entity_name := get_entity_name_for_decorator_metadata(c, node)
	if entity_name != nil && (entity_name.kind == .Identifier || entity_name.kind == .Qualified_Name) {
		mark_entity_name_or_entity_expression_as_reference(c, entity_name, true)
	}
}

@(private = "file")
get_parameter_type_node_for_decorator_check :: proc(node: ^Node) -> ^Node {
	type_node := get_effective_type_annotation_node(node)
	if node.data.(ast.Variable_Like).dot_dot_dot_token != nil {
		if type_node == nil { return nil }
		if type_node.kind == .Array_Type { return type_node.data.(ast.Single).child }
		if type_node.kind == .Type_Reference {
			d := type_node.data.(ast.Type_Reference)
			args := ast.nodes(d.type_arguments)
			if d.name.kind == .Identifier && len(args) == 1 {
				n := ast.identifier_text(d.name)
				if n == "Array" || n == "ReadonlyArray" { return args[0] }
			}
		}
		return nil
	}
	return type_node
}

mark_decorator_alias_referenced :: proc(c: ^Checker, node: ^Node) {
	if !core.is_true(c.options.emit_decorator_metadata) { return }
	first_decorator: ^Node
	for m in ast.nodes(ast.node_modifiers(node)) { if m.kind == .Decorator { first_decorator = m; break } }
	if first_decorator == nil { return }
	check_external_emit_helpers(c, first_decorator, EEH_Metadata)
	#partial switch node.kind {
	case .Class_Declaration:
		ctor := get_first_constructor_with_body(node)
		if ctor != nil {
			for p in ast.nodes(ctor.data.(ast.Function_Like).parameters) { mark_decorator_medata_data_type_node_as_referenced(c, get_parameter_type_node_for_decorator_check(p)) }
		}
	case .Get_Accessor, .Set_Accessor:
		other_kind: ast.Kind = node.kind == .Get_Accessor ? .Set_Accessor : .Get_Accessor
		other := get_declaration_of_kind(get_symbol_of_declaration(c, node), other_kind)
		t := get_annotated_accessor_type_node(node)
		if t == nil && other != nil { t = get_annotated_accessor_type_node(other) }
		mark_decorator_medata_data_type_node_as_referenced(c, t)
	case .Method_Declaration:
		for p in ast.nodes(node.data.(ast.Function_Like).parameters) { mark_decorator_medata_data_type_node_as_referenced(c, get_parameter_type_node_for_decorator_check(p)) }
		mark_decorator_medata_data_type_node_as_referenced(c, get_effective_return_type_node(node))
	case .Property_Declaration:
		mark_decorator_medata_data_type_node_as_referenced(c, get_effective_type_annotation_node(node))
	case .Parameter:
		mark_decorator_medata_data_type_node_as_referenced(c, get_parameter_type_node_for_decorator_check(node))
		sig := node.parent
		for p in ast.nodes(sig.data.(ast.Function_Like).parameters) { mark_decorator_medata_data_type_node_as_referenced(c, get_parameter_type_node_for_decorator_check(p)) }
		mark_decorator_medata_data_type_node_as_referenced(c, get_effective_return_type_node(sig))
	}
}
