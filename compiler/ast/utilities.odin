package ast

import "core:strings"

// Syntax-tree predicates and accessors ported from TypeScript's
// utilities.ts / utilitiesPublic.ts. Names follow the TypeScript functions.

// Modifier_Flag mirrors TypeScript's ModifierFlags.
Modifier_Flag :: enum u8 {
	Public,
	Private,
	Protected,
	Readonly,
	Override,
	Export,
	Abstract,
	Ambient,
	Static,
	Accessor,
	Async,
	Default,
	Const,
	In,
	Out,
	Decorator,
	Deprecated,
}
Modifier_Flags :: bit_set[Modifier_Flag; u32]

MODIFIER_PARAMETER_PROPERTY :: Modifier_Flags{.Public, .Private, .Protected, .Readonly, .Override}
MODIFIER_NON_PUBLIC_ACCESSIBILITY :: Modifier_Flags{.Private, .Protected}
MODIFIER_ACCESSIBILITY :: Modifier_Flags{.Public, .Private, .Protected}

modifier_to_flag :: proc(k: Kind) -> Modifier_Flags {
	#partial switch k {
	case .Static_Keyword:    return {.Static}
	case .Public_Keyword:    return {.Public}
	case .Protected_Keyword: return {.Protected}
	case .Private_Keyword:   return {.Private}
	case .Abstract_Keyword:  return {.Abstract}
	case .Accessor_Keyword:  return {.Accessor}
	case .Export_Keyword:    return {.Export}
	case .Declare_Keyword:   return {.Ambient}
	case .Const_Keyword:     return {.Const}
	case .Default_Keyword:   return {.Default}
	case .Async_Keyword:     return {.Async}
	case .Readonly_Keyword:  return {.Readonly}
	case .Override_Keyword:  return {.Override}
	case .In_Keyword:        return {.In}
	case .Out_Keyword:       return {.Out}
	case .Decorator:         return {.Decorator}
	}
	return {}
}

get_syntactic_modifier_flags :: proc(n: ^Node) -> Modifier_Flags {
	flags: Modifier_Flags
	if mods := node_modifiers(n); mods != nil {
		for m in mods.nodes { flags += modifier_to_flag(m.kind) }
	}
	if .Nested_Namespace in n.flags || n.kind == .Identifier && .Has_Async_Functions in n.flags && .JSDoc in n.flags { flags += {.Export} }
	return flags
}

// get_effective_modifier_flags: syntactic modifiers plus, in JS files, the
// JSDoc modifier tags (@public, @private, @protected, @readonly, @override,
// @deprecated).
get_effective_modifier_flags :: proc(n: ^Node) -> Modifier_Flags {
	flags := get_syntactic_modifier_flags(n)
	if .JavaScript_File in n.flags && n.parent != nil && n.kind != .Parameter && n.kind > .Of_Keyword {
		flags += get_jsdoc_modifier_flags(n)
	}
	return flags
}

get_jsdoc_modifier_flags :: proc(n: ^Node) -> Modifier_Flags {
	flags: Modifier_Flags
	for tag in get_jsdoc_tags(n) {
		#partial switch tag.kind {
		case .JSDoc_Public_Tag: flags += {.Public}
		case .JSDoc_Private_Tag: flags += {.Private}
		case .JSDoc_Protected_Tag: flags += {.Protected}
		case .JSDoc_Readonly_Tag: flags += {.Readonly}
		case .JSDoc_Override_Tag: flags += {.Override}
		case .JSDoc_Deprecated_Tag: flags += {.Deprecated}
		}
	}
	return flags
}

has_syntactic_modifier :: proc(n: ^Node, f: Modifier_Flag) -> bool {
	return f in get_syntactic_modifier_flags(n)
}

has_syntactic_modifiers :: proc(n: ^Node, fs: Modifier_Flags) -> bool {
	return get_syntactic_modifier_flags(n) & fs != {}
}

walk_up_binding_elements_and_patterns :: proc(binding: ^Node) -> ^Node {
	node := binding.parent
	for node.parent != nil && node.parent.kind == .Binding_Element {
		node = node.parent.parent
	}
	return node.parent
}

get_combined_modifier_flags :: proc(node: ^Node) -> Modifier_Flags {
	node := node
	if node.kind == .Binding_Element { node = walk_up_binding_elements_and_patterns(node) }
	flags := get_effective_modifier_flags(node)
	if node.kind == .Variable_Declaration { node = node.parent }
	if node != nil && node.kind == .Variable_Declaration_List {
		flags += get_effective_modifier_flags(node)
		node = node.parent
	}
	if node != nil && node.kind == .Variable_Statement {
		flags += get_effective_modifier_flags(node)
	}
	return flags
}

get_combined_node_flags :: proc(node: ^Node) -> Node_Flags {
	node := node
	if node.kind == .Binding_Element { node = walk_up_binding_elements_and_patterns(node) }
	flags := node.flags
	if node.kind == .Variable_Declaration { node = node.parent }
	if node != nil && node.kind == .Variable_Declaration_List {
		flags += node.flags
		node = node.parent
	}
	if node != nil && node.kind == .Variable_Statement {
		flags += node.flags
	}
	return flags
}

// ---------------------------------------------------------------------------
// Field accessors

initializer :: proc(n: ^Node) -> ^Node {
	if n == nil { return nil }
	#partial switch d in n.data {
	case Variable_Like: return d.initializer
	case For_Like:      return d.initializer
	}
	return nil
}

// expression_of: the `expression` child of nodes that have one.
expression_of :: proc(n: ^Node) -> ^Node {
	if n == nil { return nil }
	#partial switch n.kind {
	case .Property_Access_Expression, .Element_Access_Expression:
		return n.data.(Access).expression
	case .Call_Expression, .New_Expression:
		return n.data.(Call).expression
	case .Parenthesized_Expression, .Non_Null_Expression, .Type_Of_Expression, .Delete_Expression,
	     .Void_Expression, .Await_Expression, .Spread_Element, .Spread_Assignment,
	     .Expression_Statement, .Return_Statement, .Throw_Statement, .Computed_Property_Name,
	     .Decorator, .Jsx_Spread_Attribute, .External_Module_Reference:
		return n.data.(Single).child
	case .As_Expression, .Satisfies_Expression:
		return n.data.(Pair).first
	case .Type_Assertion_Expression:
		return n.data.(Pair).second
	case .If_Statement:
		return n.data.(Triple).first
	case .While_Statement, .With_Statement, .Switch_Statement:
		return n.data.(Pair).first
	case .Do_Statement:
		return n.data.(Pair).second
	case .For_In_Statement, .For_Of_Statement:
		return n.data.(For_Like).condition
	case .Case_Clause:
		return n.data.(Case_Clause).expression
	case .Export_Assignment:
		return n.data.(Statement_Like).child
	case .Expression_With_Type_Arguments:
		return n.data.(Type_Reference).name
	case .Template_Span:
		return n.data.(Pair).first
	case .Jsx_Expression:
		return n.data.(Pair).second
	case .Yield_Expression:
		return n.data.(Pair).second
	}
	return nil
}

body_of :: proc(n: ^Node) -> ^Node {
	if n == nil { return nil }
	#partial switch d in n.data {
	case Function_Like: return d.body
	case Declaration:   if n.kind == .Module_Declaration { return d.body }
	}
	return nil
}

statements_of :: proc(n: ^Node) -> ^Node_List {
	if n == nil { return nil }
	#partial switch d in n.data {
	case List_Node:
		if n.kind == .Block || n.kind == .Module_Block { return d.list }
	case Source_File_Data: return d.statements
	case Case_Clause:      return d.statements
	}
	return nil
}

list_of :: proc(n: ^Node) -> ^Node_List {
	if n == nil { return nil }
	if d, ok := n.data.(List_Node); ok { return d.list }
	return nil
}

operator_of :: proc(n: ^Node) -> Kind {
	if n == nil { return .Unknown }
	#partial switch d in n.data {
	case Single: return d.op
	case Binary: return d.operator_token.kind
	}
	return .Unknown
}

operand_of :: proc(n: ^Node) -> ^Node {
	return n.data.(Single).child
}

question_dot_token :: proc(n: ^Node) -> ^Node {
	#partial switch d in n.data {
	case Access:          return d.question_dot_token
	case Call:            return d.question_dot_token
	case Tagged_Template: return d.question_dot_token
	}
	return nil
}

question_token :: proc(n: ^Node) -> ^Node {
	#partial switch d in n.data {
	case Variable_Like: return d.question_token
	case Function_Like: return d.question_token
	case Mapped_Type:   return d.question_token
	}
	return nil
}

parameters_of :: proc(n: ^Node) -> ^Node_List {
	if d, ok := n.data.(Function_Like); ok { return d.parameters }
	return nil
}

// property_name_of: Binding_Element / Import_Specifier / Export_Specifier.
property_name_of :: proc(n: ^Node) -> ^Node {
	#partial switch n.kind {
	case .Binding_Element:                  return n.data.(Variable_Like).property_name
	case .Import_Specifier, .Export_Specifier: return n.data.(Pair).first
	}
	return nil
}

// ---------------------------------------------------------------------------
// Kind predicates

is_function_like_declaration_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Function_Declaration, .Method_Declaration, .Constructor, .Get_Accessor, .Set_Accessor,
	     .Function_Expression, .Arrow_Function:
		return true
	}
	return false
}

is_function_like_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Method_Signature, .Call_Signature, .Construct_Signature, .Index_Signature, .Function_Type,
	     .JSDoc_Function_Type, .JSDoc_Signature, .Constructor_Type:
		return true
	}
	return is_function_like_declaration_kind(k)
}

is_function_like :: proc(n: ^Node) -> bool {
	return n != nil && is_function_like_kind(n.kind)
}

is_function_like_or_class_static_block_declaration :: proc(n: ^Node) -> bool {
	return n != nil && (is_function_like_kind(n.kind) || n.kind == .Class_Static_Block_Declaration)
}

is_class_like :: proc(n: ^Node) -> bool {
	return n != nil && (n.kind == .Class_Declaration || n.kind == .Class_Expression)
}

is_class_element :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Constructor, .Property_Declaration, .Method_Declaration, .Get_Accessor, .Set_Accessor,
	     .Index_Signature, .Class_Static_Block_Declaration, .Semicolon_Class_Element:
		return true
	}
	return false
}

is_binding_pattern :: proc(n: ^Node) -> bool {
	return n != nil && (n.kind == .Array_Binding_Pattern || n.kind == .Object_Binding_Pattern)
}

is_string_literal_like :: proc(n: ^Node) -> bool {
	return n != nil && (n.kind == .String_Literal || n.kind == .No_Substitution_Template_Literal)
}

is_string_or_numeric_literal_like :: proc(n: ^Node) -> bool {
	return is_string_literal_like(n) || (n != nil && n.kind == .Numeric_Literal)
}

is_signed_numeric_literal :: proc(n: ^Node) -> bool {
	if n.kind != .Prefix_Unary_Expression { return false }
	d := n.data.(Single)
	return (d.op == .Plus_Token || d.op == .Minus_Token) && d.child.kind == .Numeric_Literal
}

is_property_name_literal :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Identifier, .String_Literal, .No_Substitution_Template_Literal, .Numeric_Literal:
		return true
	}
	return false
}

is_declaration_statement_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Function_Declaration, .Missing_Declaration, .Class_Declaration, .Interface_Declaration,
	     .Type_Alias_Declaration, .Enum_Declaration, .Module_Declaration, .Import_Declaration,
	     .Import_Equals_Declaration, .Export_Declaration, .Export_Assignment,
	     .Namespace_Export_Declaration:
		return true
	}
	return false
}

is_statement_kind_but_not_declaration_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Break_Statement, .Continue_Statement, .Debugger_Statement, .Do_Statement,
	     .Expression_Statement, .Empty_Statement, .For_In_Statement, .For_Of_Statement,
	     .For_Statement, .If_Statement, .Labeled_Statement, .Return_Statement, .Switch_Statement,
	     .Throw_Statement, .Try_Statement, .Variable_Statement, .While_Statement, .With_Statement:
		return true
	}
	return false
}

is_declaration_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Arrow_Function, .Binding_Element, .Class_Declaration, .Class_Expression,
	     .Class_Static_Block_Declaration, .Constructor, .Enum_Declaration, .Enum_Member,
	     .Export_Specifier, .Function_Declaration, .Function_Expression, .Get_Accessor,
	     .Import_Clause, .Import_Equals_Declaration, .Import_Specifier, .Interface_Declaration,
	     .Jsx_Attribute, .Method_Declaration, .Method_Signature, .Module_Declaration,
	     .Namespace_Export_Declaration, .Namespace_Import, .Namespace_Export, .Parameter,
	     .Property_Assignment, .Property_Declaration, .Property_Signature, .Set_Accessor,
	     .Shorthand_Property_Assignment, .Type_Alias_Declaration, .Type_Parameter,
	     .Variable_Declaration, .Named_Tuple_Member, .JSDoc_Typedef_Tag, .JSDoc_Callback_Tag, .JSDoc_Property_Tag:
		return true
	}
	return false
}

is_declaration :: proc(n: ^Node) -> bool {
	if n.kind == .Type_Parameter {
		return (n.parent != nil && n.parent.kind != .JSDoc_Template_Tag) || is_in_js_file(n)
	}
	return is_declaration_kind(n.kind)
}

is_declaration_statement :: proc(n: ^Node) -> bool { return is_declaration_statement_kind(n.kind) }

is_statement_but_not_declaration :: proc(n: ^Node) -> bool {
	return is_statement_kind_but_not_declaration_kind(n.kind)
}

is_function_block :: proc(n: ^Node) -> bool {
	return n != nil && n.kind == .Block && is_function_like(n.parent)
}

is_block_statement :: proc(n: ^Node) -> bool {
	if n.kind != .Block { return false }
	if n.parent != nil && (n.parent.kind == .Try_Statement || n.parent.kind == .Catch_Clause) {
		return false
	}
	return !is_function_block(n)
}

is_statement :: proc(n: ^Node) -> bool {
	return is_statement_kind_but_not_declaration_kind(n.kind) || is_declaration_statement_kind(n.kind) ||
		is_block_statement(n)
}

is_left_hand_side_expression_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Property_Access_Expression, .Element_Access_Expression, .New_Expression, .Call_Expression,
	     .Jsx_Element, .Jsx_Self_Closing_Element, .Jsx_Fragment, .Tagged_Template_Expression,
	     .Array_Literal_Expression, .Parenthesized_Expression, .Object_Literal_Expression,
	     .Class_Expression, .Function_Expression, .Identifier, .Private_Identifier,
	     .Regular_Expression_Literal, .Numeric_Literal, .Big_Int_Literal, .String_Literal,
	     .No_Substitution_Template_Literal, .Template_Expression, .False_Keyword, .Null_Keyword,
	     .This_Keyword, .True_Keyword, .Super_Keyword, .Non_Null_Expression,
	     .Expression_With_Type_Arguments, .Meta_Property, .Import_Keyword, .Missing_Declaration:
		return true
	}
	return false
}

is_left_hand_side_expression :: proc(n: ^Node) -> bool {
	return is_left_hand_side_expression_kind(n.kind)
}

is_assignment_expression :: proc(n: ^Node, exclude_compound_assignment := false) -> bool {
	if n == nil || n.kind != .Binary_Expression { return false }
	d := n.data.(Binary)
	op := d.operator_token.kind
	ok := exclude_compound_assignment ? op == .Equals_Token : is_assignment_operator(op)
	return ok && is_left_hand_side_expression(d.left)
}

is_logical_or_coalescing_assignment_operator :: proc(k: Kind) -> bool {
	return k == .Bar_Bar_Equals_Token || k == .Ampersand_Ampersand_Equals_Token ||
		k == .Question_Question_Equals_Token
}

is_logical_or_coalescing_binary_operator :: proc(k: Kind) -> bool {
	return k == .Bar_Bar_Token || k == .Ampersand_Ampersand_Token || k == .Question_Question_Token
}

is_logical_or_coalescing_assignment_expression :: proc(n: ^Node) -> bool {
	return n.kind == .Binary_Expression && is_logical_or_coalescing_assignment_operator(n.data.(Binary).operator_token.kind)
}

is_logical_or_coalescing_binary_expression :: proc(n: ^Node) -> bool {
	return n.kind == .Binary_Expression && is_logical_or_coalescing_binary_operator(n.data.(Binary).operator_token.kind)
}

is_destructuring_assignment :: proc(n: ^Node) -> bool {
	if is_assignment_expression(n, true) {
		k := n.data.(Binary).left.kind
		return k == .Object_Literal_Expression || k == .Array_Literal_Expression
	}
	return false
}

is_nullish_coalesce :: proc(n: ^Node) -> bool {
	return n.kind == .Binary_Expression && n.data.(Binary).operator_token.kind == .Question_Question_Token
}

is_optional_chain :: proc(n: ^Node) -> bool {
	if n == nil || !(.Optional_Chain in n.flags) { return false }
	#partial switch n.kind {
	case .Property_Access_Expression, .Element_Access_Expression, .Call_Expression, .Non_Null_Expression:
		return true
	}
	return false
}

is_optional_chain_root :: proc(n: ^Node) -> bool {
	return is_optional_chain(n) && n.kind != .Non_Null_Expression && question_dot_token(n) != nil
}

is_expression_of_optional_chain_root :: proc(n: ^Node) -> bool {
	return is_optional_chain_root(n.parent) && expression_of(n.parent) == n
}

is_outermost_optional_chain :: proc(n: ^Node) -> bool {
	return !is_optional_chain(n.parent) || is_optional_chain_root(n.parent) || n != expression_of(n.parent)
}

skip_parentheses :: proc(n: ^Node) -> ^Node {
	n := n
	for n != nil && n.kind == .Parenthesized_Expression { n = n.data.(Single).child }
	return n
}

// skip_parentheses_excluding_jsdoc_assertions: TS skipParentheses(n, true);
// stops at a parenthesized JSDoc type assertion `/** @type {T} */ (x)`.
skip_parentheses_excluding_jsdoc_assertions :: proc(n: ^Node) -> ^Node {
	n := n
	for n != nil && n.kind == .Parenthesized_Expression && !is_jsdoc_type_assertion(n) { n = n.data.(Single).child }
	return n
}

is_entity_name_expression :: proc(n: ^Node) -> bool {
	return n.kind == .Identifier || is_property_access_entity_name_expression(n)
}

is_property_access_entity_name_expression :: proc(n: ^Node) -> bool {
	if n.kind != .Property_Access_Expression { return false }
	d := n.data.(Access)
	return d.name.kind == .Identifier && is_entity_name_expression(d.expression)
}

is_dotted_name :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Identifier, .This_Keyword, .Super_Keyword, .Meta_Property:
		return true
	case .Property_Access_Expression:
		return is_dotted_name(n.data.(Access).expression)
	case .Parenthesized_Expression:
		return is_dotted_name(n.data.(Single).child)
	}
	return false
}

is_push_or_unshift_identifier :: proc(n: ^Node) -> bool {
	t := identifier_text(n)
	return t == "push" || t == "unshift"
}

is_prologue_directive :: proc(n: ^Node) -> bool {
	return n.kind == .Expression_Statement && n.data.(Single).child.kind == .String_Literal
}

is_enum_const :: proc(n: ^Node) -> bool {
	return .Const in get_combined_modifier_flags(n)
}

is_async_function :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Function_Declaration, .Function_Expression, .Arrow_Function, .Method_Declaration:
		d := n.data.(Function_Like)
		return d.body != nil && d.asterisk_token == nil && has_syntactic_modifier(n, .Async)
	}
	return false
}

is_object_literal_or_class_expression_method_or_accessor :: proc(n: ^Node) -> bool {
	return (n.kind == .Method_Declaration || n.kind == .Get_Accessor || n.kind == .Set_Accessor) &&
		(n.parent.kind == .Object_Literal_Expression || n.parent.kind == .Class_Expression)
}

is_object_literal_method :: proc(n: ^Node) -> bool {
	return n != nil && n.kind == .Method_Declaration && n.parent.kind == .Object_Literal_Expression
}

is_static :: proc(n: ^Node) -> bool {
	return is_class_element(n) && has_syntactic_modifier(n, .Static) || n.kind == .Class_Static_Block_Declaration
}

is_parameter_property_declaration :: proc(n: ^Node, parent: ^Node) -> bool {
	return n.kind == .Parameter && has_syntactic_modifiers(n, MODIFIER_PARAMETER_PROPERTY) &&
		parent.kind == .Constructor
}

is_auto_accessor_property_declaration :: proc(n: ^Node) -> bool {
	return n.kind == .Property_Declaration && has_syntactic_modifier(n, .Accessor)
}

get_root_declaration :: proc(n: ^Node) -> ^Node {
	n := n
	for n.kind == .Binding_Element { n = n.parent.parent }
	return n
}

is_part_of_parameter_declaration :: proc(n: ^Node) -> bool {
	return get_root_declaration(n).kind == .Parameter
}

is_catch_clause_variable_declaration_or_binding_element :: proc(n: ^Node) -> bool {
	root := get_root_declaration(n)
	return root.kind == .Variable_Declaration && root.parent.kind == .Catch_Clause
}

is_block_or_catch_scoped :: proc(n: ^Node) -> bool {
	return get_combined_node_flags(n) & BLOCK_SCOPED_FLAGS != {} ||
		is_catch_clause_variable_declaration_or_binding_element(n)
}

is_global_scope_augmentation :: proc(n: ^Node) -> bool {
	return .Global_Augmentation in n.flags
}

is_ambient_module :: proc(n: ^Node) -> bool {
	return n != nil && n.kind == .Module_Declaration &&
		(n.data.(Declaration).name.kind == .String_Literal || is_global_scope_augmentation(n))
}

is_external_module :: proc(f: ^Source_File) -> bool {
	return f.external_module_indicator != nil
}

is_external_or_common_js_module :: proc(f: ^Source_File) -> bool {
	return f.external_module_indicator != nil || f.common_js_module_indicator != nil
}

is_module_augmentation_external :: proc(f: ^Source_File, n: ^Node) -> bool {
	#partial switch n.parent.kind {
	case .Source_File:
		return is_external_module(f)
	case .Module_Block:
		gp := n.parent.parent
		return is_ambient_module(gp) && gp.parent.kind == .Source_File && !is_external_module(f)
	}
	return false
}

find_ancestor :: proc(n: ^Node, pred: proc(n: ^Node) -> bool) -> ^Node {
	n := n
	for n != nil {
		if pred(n) { return n }
		n = n.parent
	}
	return nil
}

get_containing_class :: proc(n: ^Node) -> ^Node {
	return find_ancestor(n.parent, is_class_like)
}

get_this_container :: proc(node: ^Node, include_arrow_functions, include_class_computed_property_name: bool) -> ^Node {
	node := node
	for {
		node = node.parent
		if node == nil { return nil }
		#partial switch node.kind {
		case .Computed_Property_Name:
			if include_class_computed_property_name && is_class_like(node.parent.parent) { return node }
			node = node.parent.parent
		case .Decorator:
			if node.parent.kind == .Parameter && is_class_element(node.parent.parent) {
				node = node.parent.parent
			} else if is_class_element(node.parent) {
				node = node.parent
			}
		case .Arrow_Function:
			if include_arrow_functions { return node }
		case .Function_Declaration, .Function_Expression, .Module_Declaration,
		     .Class_Static_Block_Declaration, .Property_Declaration, .Property_Signature,
		     .Method_Declaration, .Method_Signature, .Constructor, .Get_Accessor, .Set_Accessor,
		     .Call_Signature, .Construct_Signature, .Index_Signature, .Enum_Declaration, .Source_File:
			return node
		}
	}
}

is_in_top_level_context :: proc(node: ^Node) -> bool {
	node := node
	if node.kind == .Identifier && (node.parent.kind == .Class_Declaration || node.parent.kind == .Function_Declaration) &&
	   node_name(node.parent) == node {
		node = node.parent
	}
	c := get_this_container(node, true, false)
	return c != nil && c.kind == .Source_File
}

is_identifier_name :: proc(node: ^Node) -> bool {
	parent := node.parent
	#partial switch parent.kind {
	case .Property_Declaration, .Property_Signature, .Method_Declaration, .Method_Signature,
	     .Get_Accessor, .Set_Accessor, .Enum_Member, .Property_Assignment, .Property_Access_Expression:
		return node_name(parent) == node
	case .Qualified_Name:
		return parent.data.(Pair).second == node
	case .Binding_Element, .Import_Specifier:
		return property_name_of(parent) == node
	case .Export_Specifier, .Jsx_Attribute, .Jsx_Self_Closing_Element, .Jsx_Opening_Element,
	     .Jsx_Closing_Element:
		return true
	}
	return false
}

is_part_of_type_query :: proc(node: ^Node) -> bool {
	node := node
	for node.kind == .Qualified_Name || node.kind == .Identifier { node = node.parent }
	return node.kind == .Type_Query
}

is_jsx_tag_name :: proc(node: ^Node) -> bool {
	p := node.parent
	#partial switch p.kind {
	case .Jsx_Opening_Element, .Jsx_Self_Closing_Element:
		return p.data.(Jsx_Opening).tag_name == node
	case .Jsx_Closing_Element:
		return p.data.(Single).child == node
	}
	return false
}

is_part_of_type_node :: proc(node: ^Node) -> bool {
	node := node
	if node.kind >= FIRST_TYPE_NODE && node.kind <= LAST_TYPE_NODE { return true }
	#partial switch node.kind {
	case .Any_Keyword, .Unknown_Keyword, .Number_Keyword, .Big_Int_Keyword, .String_Keyword,
	     .Boolean_Keyword, .Symbol_Keyword, .Object_Keyword, .Undefined_Keyword, .Null_Keyword,
	     .Never_Keyword:
		return true
	case .Void_Keyword:
		return node.parent.kind != .Void_Expression
	case .Expression_With_Type_Arguments:
		return is_part_of_type_expression_with_type_arguments(node)
	case .Type_Parameter:
		return node.parent.kind == .Mapped_Type || node.parent.kind == .Infer_Type
	case .Identifier:
		if node.parent.kind == .Qualified_Name && node.parent.data.(Pair).second == node {
			node = node.parent
		} else if node.parent.kind == .Property_Access_Expression && node.parent.data.(Access).name == node {
			node = node.parent
		}
		fallthrough
	case .Qualified_Name, .Property_Access_Expression, .This_Keyword:
		parent := node.parent
		if parent.kind == .Type_Query { return false }
		if parent.kind == .Import_Type { return !parent.data.(Import_Type).is_type_of }
		if parent.kind >= FIRST_TYPE_NODE && parent.kind <= LAST_TYPE_NODE { return true }
		#partial switch parent.kind {
		case .Expression_With_Type_Arguments:
			return is_part_of_type_expression_with_type_arguments(parent)
		case .Type_Parameter:
			d := parent.data.(Type_Parameter)
			return node == d.constraint
		case .Property_Declaration, .Property_Signature, .Parameter, .Variable_Declaration:
			return node == parent.data.(Variable_Like).type
		case .Function_Declaration, .Function_Expression, .Arrow_Function, .Constructor,
		     .Method_Declaration, .Method_Signature, .Get_Accessor, .Set_Accessor:
			return node == parent.data.(Function_Like).type
		case .Call_Signature, .Construct_Signature, .Index_Signature:
			return node == parent.data.(Function_Like).type
		case .Type_Assertion_Expression:
			return node == parent.data.(Pair).first
		case .Call_Expression, .New_Expression, .Tagged_Template_Expression:
			args: ^Node_List
			if parent.kind == .Tagged_Template_Expression {
				args = parent.data.(Tagged_Template).type_arguments
			} else {
				args = parent.data.(Call).type_arguments
			}
			if args != nil {
				for a in args.nodes { if a == node { return true } }
			}
			return false
		}
	}
	return false
}

@(private)
is_part_of_type_expression_with_type_arguments :: proc(node: ^Node) -> bool {
	p := node.parent
	if p.kind != .Heritage_Clause { return false }
	// not `class C extends X`
	return !(p.data.(List_Node).op == .Extends_Keyword && is_class_like(p.parent))
}

is_in_expression_context :: proc(node: ^Node) -> bool {
	parent := node.parent
	#partial switch parent.kind {
	case .Variable_Declaration, .Parameter, .Property_Declaration, .Property_Signature, .Enum_Member,
	     .Property_Assignment, .Binding_Element:
		return parent.data.(Variable_Like).initializer == node
	case .Expression_Statement, .If_Statement, .Do_Statement, .While_Statement, .Return_Statement,
	     .With_Statement, .Switch_Statement, .Case_Clause, .Throw_Statement:
		return expression_of(parent) == node
	case .For_Statement:
		d := parent.data.(For_Like)
		return (d.initializer == node && d.initializer.kind != .Variable_Declaration_List) ||
			d.condition == node || d.incrementor == node
	case .For_In_Statement, .For_Of_Statement:
		d := parent.data.(For_Like)
		return (d.initializer == node && d.initializer.kind != .Variable_Declaration_List) || d.condition == node
	case .Type_Assertion_Expression, .As_Expression, .Satisfies_Expression:
		return node == expression_of(parent)
	case .Template_Span:
		return node == parent.data.(Pair).first
	case .Computed_Property_Name:
		return node == parent.data.(Single).child
	case .Decorator, .Jsx_Expression, .Jsx_Spread_Attribute, .Spread_Assignment:
		return true
	case .Expression_With_Type_Arguments:
		return parent.data.(Type_Reference).name == node && !is_part_of_type_node(parent)
	case .Shorthand_Property_Assignment:
		return parent.data.(Variable_Like).initializer == node
	}
	return is_expression_node(parent)
}

// is_expression_node mirrors TypeScript's isExpressionNode.
is_expression_node :: proc(node: ^Node) -> bool {
	node := node
	#partial switch node.kind {
	case .Super_Keyword, .Null_Keyword, .True_Keyword, .False_Keyword, .Regular_Expression_Literal,
	     .Array_Literal_Expression, .Object_Literal_Expression, .Property_Access_Expression,
	     .Element_Access_Expression, .Call_Expression, .New_Expression, .Tagged_Template_Expression,
	     .As_Expression, .Type_Assertion_Expression, .Satisfies_Expression, .Non_Null_Expression,
	     .Parenthesized_Expression, .Function_Expression, .Class_Expression, .Arrow_Function,
	     .Void_Expression, .Delete_Expression, .Type_Of_Expression, .Prefix_Unary_Expression,
	     .Postfix_Unary_Expression, .Binary_Expression, .Conditional_Expression, .Spread_Element,
	     .Template_Expression, .Omitted_Expression, .Jsx_Element, .Jsx_Self_Closing_Element,
	     .Jsx_Fragment, .Yield_Expression, .Await_Expression:
		return true
	case .Meta_Property:
		p := node.parent
		return !(p.kind == .Call_Expression && p.data.(Call).expression == node && is_import_call(p))
	case .Expression_With_Type_Arguments:
		return node.parent.kind != .Heritage_Clause
	case .Qualified_Name:
		for node.parent.kind == .Qualified_Name { node = node.parent }
		return node.parent.kind == .Type_Query || is_jsx_tag_name(node)
	case .Private_Identifier:
		p := node.parent
		if p.kind != .Binary_Expression { return false }
		d := p.data.(Binary)
		return d.left == node && d.operator_token.kind == .In_Keyword
	case .Identifier:
		if node.parent.kind == .Type_Query || is_jsx_tag_name(node) { return true }
		return is_in_expression_context(node)
	case .Numeric_Literal, .Big_Int_Literal, .String_Literal, .No_Substitution_Template_Literal,
	     .This_Keyword:
		return is_in_expression_context(node)
	}
	return false
}

// is_import_call: `import(...)` or `import.defer(...)`.
is_import_call :: proc(n: ^Node) -> bool {
	if n.kind != .Call_Expression { return false }
	e := n.data.(Call).expression
	if e.kind == .Import_Keyword { return true }
	if e.kind == .Meta_Property {
		d := e.data.(Single)
		return d.op == .Import_Keyword && identifier_text(d.child) == "defer"
	}
	return false
}

is_assignment_target :: proc(node: ^Node) -> bool {
	return get_assignment_target(node) != nil
}

get_assignment_target :: proc(node: ^Node) -> ^Node {
	node := node
	parent := node.parent
	for {
		#partial switch parent.kind {
		case .Binary_Expression:
			d := parent.data.(Binary)
			return is_assignment_operator(d.operator_token.kind) && d.left == node ? parent : nil
		case .Prefix_Unary_Expression, .Postfix_Unary_Expression:
			op := parent.data.(Single).op
			return op == .Plus_Plus_Token || op == .Minus_Minus_Token ? parent : nil
		case .For_In_Statement, .For_Of_Statement:
			return parent.data.(For_Like).initializer == node ? parent : nil
		case .Parenthesized_Expression, .Array_Literal_Expression, .Spread_Element, .Non_Null_Expression:
			node = parent
		case .Spread_Assignment:
			node = parent.parent
		case .Shorthand_Property_Assignment:
			if parent.data.(Variable_Like).name != node { return nil }
			node = parent.parent
		case .Property_Assignment:
			if parent.data.(Variable_Like).name == node { return nil }
			node = parent.parent
		case:
			return nil
		}
		parent = node.parent
	}
}

get_immediately_invoked_function_expression :: proc(fn: ^Node) -> ^Node {
	if fn.kind == .Function_Expression || fn.kind == .Arrow_Function {
		prev := fn
		parent := fn.parent
		for parent.kind == .Parenthesized_Expression {
			prev = parent
			parent = parent.parent
		}
		if parent.kind == .Call_Expression && parent.data.(Call).expression == prev { return parent }
	}
	return nil
}

is_aliasable_expression :: proc(e: ^Node) -> bool {
	return is_entity_name_expression(e) || e.kind == .Class_Expression
}

export_assignment_is_alias :: proc(n: ^Node) -> bool {
	e := n.kind == .Export_Assignment ? n.data.(Statement_Like).child : n.data.(Binary).right
	return is_aliasable_expression(e)
}

is_dynamic_name :: proc(name: ^Node) -> bool {
	if !(name.kind == .Computed_Property_Name || name.kind == .Element_Access_Expression) { return false }
	expr := name.kind == .Element_Access_Expression ? skip_parentheses(name.data.(Access).name) : name.data.(Single).child
	return !is_string_or_numeric_literal_like(expr) && !is_signed_numeric_literal(expr)
}

has_dynamic_name :: proc(decl: ^Node) -> bool {
	name := get_name_of_declaration(decl)
	return name != nil && is_dynamic_name(name)
}

// ---------------------------------------------------------------------------
// Names

get_assigned_name :: proc(node: ^Node) -> ^Node {
	p := node.parent
	if p == nil { return nil }
	#partial switch p.kind {
	case .Property_Assignment, .Binding_Element:
		return p.data.(Variable_Like).name
	case .Binary_Expression:
		d := p.data.(Binary)
		if node == d.right {
			if d.left.kind == .Identifier { return d.left }
			if d.left.kind == .Property_Access_Expression || d.left.kind == .Element_Access_Expression {
				return get_element_or_property_access_argument_expression_or_name(d.left)
			}
		}
	case .Variable_Declaration:
		if n := p.data.(Variable_Like).name; n.kind == .Identifier { return n }
	}
	return nil
}

get_non_assigned_name_of_declaration :: proc(decl: ^Node) -> ^Node {
	#partial switch decl.kind {
	case .Identifier:
		return decl
	case .Call_Expression, .Binary_Expression:
		#partial switch get_assignment_declaration_kind(decl) {
		case .Exports_Property, .This_Property, .Property, .Prototype_Property:
			return get_element_or_property_access_argument_expression_or_name(decl.data.(Binary).left)
		case .Object_Define_Property_Value, .Object_Define_Property_Exports, .Object_Define_Prototype_Property:
			return decl.data.(Call).arguments.nodes[1]
		}
		return nil
	case .Export_Assignment:
		e := decl.data.(Statement_Like).child
		return e.kind == .Identifier ? e : nil
	case .Element_Access_Expression:
		if is_bindable_static_element_access_expression(decl) { return decl.data.(Access).name }
		return nil
	case .JSDoc_Property_Tag, .JSDoc_Parameter_Tag:
		name := decl.data.(JSDoc_Tag).name
		if name != nil && name.kind == .Qualified_Name { return name.data.(Pair).second }
		return name
	case .JSDoc_Typedef_Tag, .JSDoc_Callback_Tag:
		if name := decl.data.(JSDoc_Tag).name; name != nil { return name }
		return name_for_nameless_jsdoc_typedef(decl)
	case .JSDoc_Enum_Tag:
		return name_for_nameless_jsdoc_typedef(decl)
	}
	return node_name(decl)
}

@(private = "file")
get_declaration_identifier :: proc(n: ^Node) -> ^Node {
	name := get_name_of_declaration(n)
	return name != nil && name.kind == .Identifier ? name : nil
}

// name_for_nameless_jsdoc_typedef: TS nameForNamelessJSDocTypedef.
name_for_nameless_jsdoc_typedef :: proc(decl: ^Node) -> ^Node {
	if decl.parent == nil { return nil }
	host := decl.parent.parent
	if host == nil { return nil }
	if is_declaration(host) { return get_declaration_identifier(host) }
	#partial switch host.kind {
	case .Variable_Statement:
		if v := get_single_variable_of_variable_statement(host); v != nil { return get_declaration_identifier(v) }
	case .Expression_Statement:
		expr := host.data.(Single).child
		if expr.kind == .Binary_Expression && expr.data.(Binary).operator_token.kind == .Equals_Token {
			expr = expr.data.(Binary).left
		}
		#partial switch expr.kind {
		case .Property_Access_Expression:
			return expr.data.(Access).name
		case .Element_Access_Expression:
			arg := expr.data.(Access).name
			if arg != nil && arg.kind == .Identifier { return arg }
		}
	case .Parenthesized_Expression:
		return get_declaration_identifier(host.data.(Single).child)
	case .Labeled_Statement:
		st := host.data.(Pair).second
		if st != nil && (is_declaration(st) || is_expression_node(st)) { return get_declaration_identifier(st) }
	}
	return nil
}

get_name_of_declaration :: proc(decl: ^Node) -> ^Node {
	if decl == nil { return nil }
	if n := get_non_assigned_name_of_declaration(decl); n != nil { return n }
	if decl.kind == .Function_Expression || decl.kind == .Arrow_Function || decl.kind == .Class_Expression {
		return get_assigned_name(decl)
	}
	return nil
}

// get_text_of_identifier_or_literal: unescaped text of an identifier,
// private identifier or literal.
get_text_of_identifier_or_literal :: proc(n: ^Node) -> string {
	return identifier_text(n)
}

// ---------------------------------------------------------------------------
// JavaScript assignment declarations (utilities.ts)

Assignment_Declaration_Kind :: enum u8 {
	None,
	Exports_Property,
	Module_Exports,
	Prototype_Property,
	This_Property,
	Property,
	Prototype,
	Object_Define_Property_Value,
	Object_Define_Property_Exports,
	Object_Define_Prototype_Property,
}

is_in_js_file :: proc(n: ^Node) -> bool {
	return n != nil && .JavaScript_File in n.flags
}

is_access_expression :: proc(n: ^Node) -> bool {
	return n.kind == .Property_Access_Expression || n.kind == .Element_Access_Expression
}

is_literal_like_element_access :: proc(n: ^Node) -> bool {
	return n.kind == .Element_Access_Expression && is_string_or_numeric_literal_like(n.data.(Access).name)
}

is_literal_like_access :: proc(n: ^Node) -> bool {
	return n.kind == .Property_Access_Expression || is_literal_like_element_access(n)
}

is_bindable_static_access_expression :: proc(n: ^Node, exclude_this_keyword := false) -> bool {
	if n.kind == .Property_Access_Expression {
		d := n.data.(Access)
		if !exclude_this_keyword && d.expression.kind == .This_Keyword { return true }
		if d.name.kind == .Identifier && is_bindable_static_name_expression(d.expression, true) { return true }
	}
	return is_bindable_static_element_access_expression(n, exclude_this_keyword)
}

is_bindable_static_element_access_expression :: proc(n: ^Node, exclude_this_keyword := false) -> bool {
	if !is_literal_like_element_access(n) { return false }
	e := n.data.(Access).expression
	return (!exclude_this_keyword && e.kind == .This_Keyword) || is_entity_name_expression(e) ||
		is_bindable_static_access_expression(e, true)
}

is_bindable_static_name_expression :: proc(n: ^Node, exclude_this_keyword := false) -> bool {
	return is_entity_name_expression(n) || is_bindable_static_access_expression(n, exclude_this_keyword)
}

get_element_or_property_access_argument_expression_or_name :: proc(n: ^Node) -> ^Node {
	d := n.data.(Access)
	if n.kind == .Property_Access_Expression { return d.name }
	arg := skip_parentheses(d.name)
	if arg.kind == .Numeric_Literal || is_string_literal_like(arg) { return arg }
	return n
}

// get_element_or_property_access_name returns the escaped name, or ok=false.
get_element_or_property_access_name :: proc(n: ^Node, allocator := context.allocator) -> (string, bool) {
	name := get_element_or_property_access_argument_expression_or_name(n)
	if name == nil { return "", false }
	if name.kind == .Identifier { return escape_leading_underscores(identifier_text(name), allocator), true }
	if is_string_literal_like(name) || name.kind == .Numeric_Literal {
		return escape_leading_underscores(identifier_text(name), allocator), true
	}
	return "", false
}

access_name_is :: proc(n: ^Node, name: string) -> bool {
	s, ok := get_element_or_property_access_name(n, context.temp_allocator)
	return ok && s == name
}

is_exports_identifier :: proc(n: ^Node) -> bool {
	return n.kind == .Identifier && identifier_text(n) == "exports"
}

is_module_identifier :: proc(n: ^Node) -> bool {
	return n.kind == .Identifier && identifier_text(n) == "module"
}

is_module_exports_access_expression :: proc(n: ^Node) -> bool {
	return (n.kind == .Property_Access_Expression || is_literal_like_element_access(n)) &&
		is_module_identifier(n.data.(Access).expression) && access_name_is(n, "exports")
}

is_prototype_access :: proc(n: ^Node) -> bool {
	return is_bindable_static_access_expression(n) && access_name_is(n, "prototype")
}

get_right_most_assigned_expression :: proc(n: ^Node) -> ^Node {
	n := n
	for is_assignment_expression(n, true) { n = n.data.(Binary).right }
	return n
}

get_initializer_of_binary_expression :: proc(expr: ^Node) -> ^Node {
	expr := expr
	for expr.data.(Binary).right.kind == .Binary_Expression { expr = expr.data.(Binary).right }
	return expr.data.(Binary).right
}

is_void_zero :: proc(n: ^Node) -> bool {
	if n.kind != .Void_Expression { return false }
	e := n.data.(Single).child
	return e.kind == .Numeric_Literal && identifier_text(e) == "0"
}

is_bindable_object_define_property_call :: proc(expr: ^Node) -> bool {
	d := expr.data.(Call)
	if list_len(d.arguments) != 3 || d.expression.kind != .Property_Access_Expression { return false }
	pa := d.expression.data.(Access)
	return pa.expression.kind == .Identifier && identifier_text(pa.expression) == "Object" &&
		identifier_text(pa.name) == "defineProperty" &&
		is_string_or_numeric_literal_like(d.arguments.nodes[1]) &&
		is_bindable_static_name_expression(d.arguments.nodes[0], true)
}

get_assignment_declaration_kind :: proc(expr: ^Node) -> Assignment_Declaration_Kind {
	special := get_assignment_declaration_kind_worker(expr)
	return special == .Property || is_in_js_file(expr) ? special : .None
}

@(private)
get_assignment_declaration_kind_worker :: proc(expr: ^Node) -> Assignment_Declaration_Kind {
	if expr.kind == .Call_Expression {
		if !is_bindable_object_define_property_call(expr) { return .None }
		entity_name := expr.data.(Call).arguments.nodes[0]
		if is_exports_identifier(entity_name) || is_module_exports_access_expression(entity_name) {
			return .Object_Define_Property_Exports
		}
		if is_bindable_static_access_expression(entity_name) && access_name_is(entity_name, "prototype") {
			return .Object_Define_Prototype_Property
		}
		return .Object_Define_Property_Value
	}
	d := expr.data.(Binary)
	if d.operator_token.kind != .Equals_Token || !is_access_expression(d.left) ||
	   is_void_zero(get_right_most_assigned_expression(expr)) {
		return .None
	}
	if is_bindable_static_name_expression(d.left.data.(Access).expression, true) &&
	   access_name_is(d.left, "prototype") &&
	   get_initializer_of_binary_expression(expr).kind == .Object_Literal_Expression {
		return .Prototype
	}
	return get_assignment_declaration_property_access_kind(d.left)
}

get_assignment_declaration_property_access_kind :: proc(lhs: ^Node) -> Assignment_Declaration_Kind {
	e := lhs.data.(Access).expression
	if e.kind == .This_Keyword { return .This_Property }
	if is_module_exports_access_expression(lhs) { return .Module_Exports }
	if is_bindable_static_name_expression(e, true) {
		if is_prototype_access(e) { return .Prototype_Property }
		next_to_last := lhs
		for next_to_last.data.(Access).expression.kind != .Identifier {
			next_to_last = next_to_last.data.(Access).expression
		}
		id := identifier_text(next_to_last.data.(Access).expression)
		if (id == "exports" || id == "module" && access_name_is(next_to_last, "exports")) &&
		   is_bindable_static_access_expression(lhs) {
			return .Exports_Property
		}
		if is_bindable_static_name_expression(lhs, true) || (lhs.kind == .Element_Access_Expression && is_dynamic_name(lhs)) {
			return .Property
		}
	}
	return .None
}

is_assignment_declaration :: proc(decl: ^Node) -> bool {
	#partial switch decl.kind {
	case .Binary_Expression, .Property_Access_Expression, .Element_Access_Expression, .Identifier, .Call_Expression:
		return true
	}
	return false
}

is_effective_module_declaration :: proc(n: ^Node) -> bool {
	return n.kind == .Module_Declaration || n.kind == .Identifier
}

set_value_declaration :: proc(symbol: ^Symbol, node: ^Node) {
	vd := symbol.value_declaration
	if vd == nil ||
	   !(.Ambient in node.flags && !is_in_js_file(node) && !(.Ambient in vd.flags)) &&
	   (is_assignment_declaration(vd) && !is_assignment_declaration(node)) ||
	   (vd.kind != node.kind && is_effective_module_declaration(vd)) {
		symbol.value_declaration = node
	}
}

is_require_call :: proc(n: ^Node, require_string_literal_like_argument: bool) -> bool {
	if n.kind != .Call_Expression { return false }
	d := n.data.(Call)
	if d.expression.kind != .Identifier || identifier_text(d.expression) != "require" { return false }
	if list_len(d.arguments) != 1 { return false }
	return !require_string_literal_like_argument || is_string_literal_like(d.arguments.nodes[0])
}

get_leftmost_access_expression :: proc(expr: ^Node) -> ^Node {
	expr := expr
	for is_access_expression(expr) { expr = expr.data.(Access).expression }
	return expr
}

is_variable_declaration_initialized_to_bare_or_accessed_require :: proc(n: ^Node) -> bool {
	if n.kind != .Variable_Declaration { return false }
	init := n.data.(Variable_Like).initializer
	return init != nil && is_require_call(get_leftmost_access_expression(init), true)
}

is_this_initialized_declaration :: proc(n: ^Node) -> bool {
	if n == nil || n.kind != .Variable_Declaration { return false }
	init := n.data.(Variable_Like).initializer
	return init != nil && init.kind == .This_Keyword
}

is_empty_object_literal :: proc(n: ^Node) -> bool {
	return n.kind == .Object_Literal_Expression && list_len(n.data.(List_Node).list) == 0
}

Assignment_Kind :: enum u8 { None, Definite, Compound }

get_assignment_target_kind :: proc(node: ^Node) -> Assignment_Kind {
	target := get_assignment_target(node)
	if target == nil { return .None }
	#partial switch target.kind {
	case .Binary_Expression:
		op := target.data.(Binary).operator_token.kind
		return op == .Equals_Token || is_logical_or_coalescing_assignment_operator(op) ? .Definite : .Compound
	case .Prefix_Unary_Expression, .Postfix_Unary_Expression:
		return .Compound
	case .For_In_Statement, .For_Of_Statement:
		return .Definite
	}
	return .None
}

is_property_name :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Identifier, .Private_Identifier, .String_Literal, .Numeric_Literal, .Computed_Property_Name, .No_Substitution_Template_Literal, .Big_Int_Literal:
		return true
	}
	return false
}

is_call_like_expression :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Jsx_Opening_Element, .Jsx_Self_Closing_Element, .Call_Expression, .New_Expression, .Tagged_Template_Expression, .Decorator:
		return true
	}
	return false
}

is_call_or_new_expression :: proc(node: ^Node) -> bool {
	return node.kind == .Call_Expression || node.kind == .New_Expression
}

is_type_alias :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Type_Alias_Declaration, .JSDoc_Typedef_Tag, .JSDoc_Callback_Tag, .JSDoc_Enum_Tag:
		return true
	}
	return false
}

is_private_identifier_class_element_declaration :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Property_Declaration, .Method_Declaration, .Get_Accessor, .Set_Accessor:
		name := get_name_of_declaration(node)
		return name != nil && name.kind == .Private_Identifier
	}
	return false
}

return_flow_node :: proc(node: ^Node) -> ^Flow_Node {
	if fl, ok := node.data.(Function_Like); ok { return fl.return_flow_node }
	return nil
}

is_json_source_file :: proc(node: ^Node) -> bool {
	return node.kind == .Source_File && node.data.(Source_File_Data).file.is_json
}

is_accessor :: proc(node: ^Node) -> bool {
	return node.kind == .Get_Accessor || node.kind == .Set_Accessor
}

source_file :: proc(node: ^Node) -> ^Source_File {
	return node.data.(Source_File_Data).file
}

// is_prototype_property_assignment: `x.prototype.y = ...` (or element access).
is_prototype_property_assignment :: proc(node: ^Node) -> bool {
	return node.kind == .Binary_Expression && get_assignment_declaration_kind(node) == .Prototype_Property
}

is_this_identifier :: proc(node: ^Node) -> bool {
	return node != nil && node.kind == .Identifier && identifier_text(node) == "this"
}

// for_each_return_statement visits the return statements of a function
// body, not descending into nested functions or classes.
for_each_return_statement :: proc(body: ^Node, visit: Visitor, user: rawptr) -> bool {
	Ctx :: struct { visit: Visitor, user: rawptr }
	ctx := Ctx{visit, user}
	traverse :: proc(node: ^Node, user: rawptr) -> bool {
		x := cast(^Ctx)user
		#partial switch node.kind {
		case .Return_Statement:
			return x.visit(node, x.user)
		case .Case_Block, .Block, .If_Statement, .Do_Statement, .While_Statement, .For_Statement, .For_In_Statement, .For_Of_Statement,
		     .With_Statement, .Switch_Statement, .Case_Clause, .Default_Clause, .Labeled_Statement, .Try_Statement, .Catch_Clause:
			return for_each_child(node, traverse, user)
		}
		return false
	}
	return traverse(body, &ctx)
}

parameter_is_this_keyword :: proc(parameter: ^Node) -> bool {
	return is_this_identifier(parameter.data.(Variable_Like).name)
}

// get_effective_type_annotation_node: the type annotation of a declaration
// (JSDoc types are not consulted).
get_effective_type_annotation_node :: proc(node: ^Node) -> ^Node {
	if node.kind == .Function_Declaration && !is_in_js_file(node) { return nil }
	t: ^Node
	#partial switch d in node.data {
	case Variable_Like: t = d.type
	case Function_Like: t = d.type
	}
	if t != nil || !is_in_js_file(node) || node.kind == .Type_Alias_Declaration { return t }
	return get_jsdoc_type_annotation(node)
}

get_effective_return_type_node :: proc(node: ^Node) -> ^Node {
	if node.kind == .JSDoc_Signature {
		rt := node.data.(Function_Like).type
		return rt != nil ? type_of_type_expression(jsdoc_tag(rt).type_expression) : nil
	}
	t: ^Node
	if d, ok := node.data.(Function_Like); ok { t = d.type }
	if t != nil || !is_in_js_file(node) { return t }
	return get_jsdoc_return_type(node)
}

has_context_sensitive_parameters :: proc(node: ^Node) -> bool {
	fl := node.data.(Function_Like)
	if fl.type_parameters == nil {
		params := fl.parameters != nil ? fl.parameters.nodes[:] : nil
		for p in params {
			if get_effective_type_annotation_node(p) == nil { return true }
		}
		if node.kind != .Arrow_Function {
			if len(params) == 0 || !parameter_is_this_keyword(params[0]) { return true }
		}
	}
	return false
}

// isHyphenatedJsxName: JSX attribute names containing a hyphen (e.g. data-foo).
is_hyphenated_jsx_name :: proc(name: string) -> bool {
	return strings.contains_rune(name, '-')
}

is_jsx_attributes :: proc(node: ^Node) -> bool { return node.kind == .Jsx_Attributes }
is_jsx_attribute :: proc(node: ^Node) -> bool { return node.kind == .Jsx_Attribute }
is_jsx_opening_like_element :: proc(node: ^Node) -> bool {
	return node.kind == .Jsx_Opening_Element || node.kind == .Jsx_Self_Closing_Element
}

// identifier_to_keyword_kind: the keyword an identifier's text spells, if any.
identifier_to_keyword_kind :: proc(node: ^Node) -> Maybe(Kind) {
	if k, ok := keyword_from_text(identifier_text(node)); ok { return k }
	return nil
}

is_type_node_kind :: proc(kind: Kind) -> bool {
	#partial switch kind {
	case .Any_Keyword, .Unknown_Keyword, .Number_Keyword, .Big_Int_Keyword, .Object_Keyword, .Boolean_Keyword,
	     .String_Keyword, .Symbol_Keyword, .Void_Keyword, .Undefined_Keyword, .Never_Keyword, .Intrinsic_Keyword,
	     .Expression_With_Type_Arguments, .JSDoc_All_Type, .JSDoc_Unknown_Type, .JSDoc_Nullable_Type,
	     .JSDoc_Non_Nullable_Type, .JSDoc_Optional_Type, .JSDoc_Function_Type, .JSDoc_Variadic_Type:
		return true
	}
	return kind >= FIRST_TYPE_NODE && kind <= LAST_TYPE_NODE
}


is_function_like_declaration :: proc(node: ^Node) -> bool {
	return node != nil && is_function_like_declaration_kind(node.kind)
}

// is_expression mirrors TypeScript's isExpression (a kind test).
is_expression :: proc(n: ^Node) -> bool {
	#partial switch n.kind {
	case .Conditional_Expression, .Yield_Expression, .Arrow_Function, .Binary_Expression, .Spread_Element,
	     .As_Expression, .Omitted_Expression, .Satisfies_Expression,
	     .Prefix_Unary_Expression, .Postfix_Unary_Expression, .Delete_Expression, .Type_Of_Expression,
	     .Void_Expression, .Await_Expression, .Type_Assertion_Expression, .Synthetic_Expression:
		return true
	}
	return is_left_hand_side_expression_kind(n.kind)
}

walk_up_parenthesized_expressions :: proc(node: ^Node) -> ^Node {
	n := node
	for n != nil && n.kind == .Parenthesized_Expression { n = n.parent }
	return n
}

is_exclusively_type_only_import_or_export :: proc(decl: ^Node) -> bool {
	if decl.kind == .JSDoc_Import_Tag {
		ic := decl.data.(JSDoc_Tag).import_clause
		return ic != nil && ic.data.(Pair).is_type_only
	}
	d := decl.data.(Module_Import_Export)
	if decl.kind == .Export_Declaration { return d.is_type_only }
	return d.clause != nil && d.clause.data.(Pair).is_type_only
}

// import_attributes_of: the `with { ... }` attributes of an import/export
// declaration or JSDoc @import tag.
import_attributes_of :: proc(decl: ^Node) -> ^Node {
	if decl.kind == .JSDoc_Import_Tag { return decl.data.(JSDoc_Tag).attributes }
	return decl.data.(Module_Import_Export).attributes
}
