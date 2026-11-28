package ast

// Transform flags (TS TransformFlags): facts about a subtree that the
// transformers use to skip work. TS computes them in the node factory; here
// they are computed lazily, bottom-up, and cached on the node.

Transform_Flags :: distinct u32

TF_NONE                                    :: Transform_Flags(0)
TF_CONTAINS_TYPESCRIPT                     :: Transform_Flags(1 << 0)
TF_CONTAINS_JSX                            :: Transform_Flags(1 << 1)
TF_CONTAINS_ESNEXT                         :: Transform_Flags(1 << 2)
TF_CONTAINS_ES2022                         :: Transform_Flags(1 << 3)
TF_CONTAINS_ES2021                         :: Transform_Flags(1 << 4)
TF_CONTAINS_ES2020                         :: Transform_Flags(1 << 5)
TF_CONTAINS_ES2019                         :: Transform_Flags(1 << 6)
TF_CONTAINS_ES2018                         :: Transform_Flags(1 << 7)
TF_CONTAINS_ES2017                         :: Transform_Flags(1 << 8)
TF_CONTAINS_ES2016                         :: Transform_Flags(1 << 9)
TF_CONTAINS_ES2015                         :: Transform_Flags(1 << 10)
TF_CONTAINS_GENERATOR                      :: Transform_Flags(1 << 11)
TF_CONTAINS_DESTRUCTURING_ASSIGNMENT       :: Transform_Flags(1 << 12)
TF_CONTAINS_TYPESCRIPT_CLASS_SYNTAX        :: Transform_Flags(1 << 13)
TF_CONTAINS_LEXICAL_THIS                   :: Transform_Flags(1 << 14)
TF_CONTAINS_REST_OR_SPREAD                 :: Transform_Flags(1 << 15)
TF_CONTAINS_OBJECT_REST_OR_SPREAD          :: Transform_Flags(1 << 16)
TF_CONTAINS_COMPUTED_PROPERTY_NAME         :: Transform_Flags(1 << 17)
TF_CONTAINS_BLOCK_SCOPED_BINDING           :: Transform_Flags(1 << 18)
TF_CONTAINS_BINDING_PATTERN                :: Transform_Flags(1 << 19)
TF_CONTAINS_YIELD                          :: Transform_Flags(1 << 20)
TF_CONTAINS_AWAIT                          :: Transform_Flags(1 << 21)
TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION :: Transform_Flags(1 << 22)
TF_CONTAINS_DYNAMIC_IMPORT                 :: Transform_Flags(1 << 23)
TF_CONTAINS_CLASS_FIELDS                   :: Transform_Flags(1 << 24)
TF_CONTAINS_DECORATORS                     :: Transform_Flags(1 << 25)
TF_CONTAINS_POSSIBLE_TOP_LEVEL_AWAIT       :: Transform_Flags(1 << 26)
TF_CONTAINS_LEXICAL_SUPER                  :: Transform_Flags(1 << 27)
TF_CONTAINS_UPDATE_EXPRESSION_FOR_IDENTIFIER :: Transform_Flags(1 << 28)
TF_CONTAINS_PRIVATE_IDENTIFIER_IN_EXPRESSION :: Transform_Flags(1 << 29)
TF_HAS_COMPUTED_FLAGS                      :: Transform_Flags(1 << 31)

TF_CONTAINS_LEXICAL_THIS_OR_SUPER :: TF_CONTAINS_LEXICAL_THIS | TF_CONTAINS_LEXICAL_SUPER
TF_PROPERTY_NAME_PROPAGATING :: TF_CONTAINS_LEXICAL_THIS | TF_CONTAINS_LEXICAL_SUPER

TF_OUTER_EXPRESSION_EXCLUDES :: TF_HAS_COMPUTED_FLAGS
TF_PROPERTY_ACCESS_EXCLUDES :: TF_OUTER_EXPRESSION_EXCLUDES
TF_NODE_EXCLUDES :: TF_PROPERTY_ACCESS_EXCLUDES
TF_ARROW_FUNCTION_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_TYPESCRIPT_CLASS_SYNTAX | TF_CONTAINS_BLOCK_SCOPED_BINDING | TF_CONTAINS_YIELD | TF_CONTAINS_AWAIT | TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION | TF_CONTAINS_BINDING_PATTERN | TF_CONTAINS_OBJECT_REST_OR_SPREAD | TF_CONTAINS_POSSIBLE_TOP_LEVEL_AWAIT
TF_FUNCTION_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_TYPESCRIPT_CLASS_SYNTAX | TF_CONTAINS_LEXICAL_THIS | TF_CONTAINS_LEXICAL_SUPER | TF_CONTAINS_BLOCK_SCOPED_BINDING | TF_CONTAINS_YIELD | TF_CONTAINS_AWAIT | TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION | TF_CONTAINS_BINDING_PATTERN | TF_CONTAINS_OBJECT_REST_OR_SPREAD | TF_CONTAINS_POSSIBLE_TOP_LEVEL_AWAIT
TF_CONSTRUCTOR_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_LEXICAL_THIS | TF_CONTAINS_LEXICAL_SUPER | TF_CONTAINS_BLOCK_SCOPED_BINDING | TF_CONTAINS_YIELD | TF_CONTAINS_AWAIT | TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION | TF_CONTAINS_BINDING_PATTERN | TF_CONTAINS_OBJECT_REST_OR_SPREAD | TF_CONTAINS_POSSIBLE_TOP_LEVEL_AWAIT
TF_METHOD_OR_ACCESSOR_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_LEXICAL_THIS | TF_CONTAINS_LEXICAL_SUPER | TF_CONTAINS_BLOCK_SCOPED_BINDING | TF_CONTAINS_YIELD | TF_CONTAINS_AWAIT | TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION | TF_CONTAINS_BINDING_PATTERN | TF_CONTAINS_OBJECT_REST_OR_SPREAD
TF_PROPERTY_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_LEXICAL_THIS | TF_CONTAINS_LEXICAL_SUPER
TF_CLASS_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_TYPESCRIPT_CLASS_SYNTAX | TF_CONTAINS_COMPUTED_PROPERTY_NAME
TF_MODULE_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_TYPESCRIPT_CLASS_SYNTAX | TF_CONTAINS_LEXICAL_THIS | TF_CONTAINS_LEXICAL_SUPER | TF_CONTAINS_BLOCK_SCOPED_BINDING | TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION | TF_CONTAINS_POSSIBLE_TOP_LEVEL_AWAIT
TF_TYPE_EXCLUDES :: ~TF_CONTAINS_TYPESCRIPT
TF_OBJECT_LITERAL_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_TYPESCRIPT_CLASS_SYNTAX | TF_CONTAINS_COMPUTED_PROPERTY_NAME | TF_CONTAINS_OBJECT_REST_OR_SPREAD
TF_ARRAY_LITERAL_OR_CALL_OR_NEW_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_REST_OR_SPREAD
TF_VARIABLE_DECLARATION_LIST_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_BINDING_PATTERN | TF_CONTAINS_OBJECT_REST_OR_SPREAD
TF_PARAMETER_EXCLUDES :: TF_NODE_EXCLUDES
TF_CATCH_CLAUSE_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_OBJECT_REST_OR_SPREAD
TF_BINDING_PATTERN_EXCLUDES :: TF_NODE_EXCLUDES | TF_CONTAINS_REST_OR_SPREAD

// Scanner token flag bits stored in Literal.token_flags (scanner.Token_Flag).
@(private) TOKEN_EXTENDED_UNICODE_ESCAPE :: u32(1) << 3
@(private) TOKEN_BINARY_OR_OCTAL_SPECIFIER :: u32(1) << 7 | u32(1) << 8
@(private) TOKEN_CONTAINS_INVALID_ESCAPE :: u32(1) << 11

get_transform_flags_subtree_exclusions :: proc(kind: Kind) -> Transform_Flags {
	if kind >= FIRST_TYPE_NODE && kind <= LAST_TYPE_NODE { return TF_TYPE_EXCLUDES }
	#partial switch kind {
	case .Call_Expression, .New_Expression, .Array_Literal_Expression: return TF_ARRAY_LITERAL_OR_CALL_OR_NEW_EXCLUDES
	case .Module_Declaration: return TF_MODULE_EXCLUDES
	case .Parameter: return TF_PARAMETER_EXCLUDES
	case .Arrow_Function: return TF_ARROW_FUNCTION_EXCLUDES
	case .Function_Expression, .Function_Declaration: return TF_FUNCTION_EXCLUDES
	case .Variable_Declaration_List: return TF_VARIABLE_DECLARATION_LIST_EXCLUDES
	case .Class_Declaration, .Class_Expression: return TF_CLASS_EXCLUDES
	case .Constructor: return TF_CONSTRUCTOR_EXCLUDES
	case .Property_Declaration: return TF_PROPERTY_EXCLUDES
	case .Method_Declaration, .Get_Accessor, .Set_Accessor: return TF_METHOD_OR_ACCESSOR_EXCLUDES
	case .Any_Keyword, .Number_Keyword, .Big_Int_Keyword, .Never_Keyword, .String_Keyword, .Object_Keyword,
	     .Boolean_Keyword, .Symbol_Keyword, .Void_Keyword, .Type_Parameter, .Property_Signature, .Method_Signature,
	     .Call_Signature, .Construct_Signature, .Index_Signature, .Interface_Declaration, .Type_Alias_Declaration:
		return TF_TYPE_EXCLUDES
	case .Object_Literal_Expression: return TF_OBJECT_LITERAL_EXCLUDES
	case .Catch_Clause: return TF_CATCH_CLAUSE_EXCLUDES
	case .Object_Binding_Pattern, .Array_Binding_Pattern: return TF_BINDING_PATTERN_EXCLUDES
	case .Type_Assertion_Expression, .Satisfies_Expression, .As_Expression, .Partially_Emitted_Expression,
	     .Parenthesized_Expression, .Super_Keyword:
		return TF_OUTER_EXPRESSION_EXCLUDES
	case .Property_Access_Expression, .Element_Access_Expression: return TF_PROPERTY_ACCESS_EXCLUDES
	}
	return TF_NODE_EXCLUDES
}

get_transform_flags :: proc(n: ^Node) -> Transform_Flags {
	if n == nil { return TF_NONE }
	if n.transform_flags & TF_HAS_COMPUTED_FLAGS != 0 { return n.transform_flags & ~TF_HAS_COMPUTED_FLAGS }
	f := compute_transform_flags(n)
	n.transform_flags = f | TF_HAS_COMPUTED_FLAGS
	return f
}

// set_transform_flags overrides the computed flags (used by transforms that
// set node.transformFlags directly).
set_transform_flags :: proc(n: ^Node, f: Transform_Flags) {
	n.transform_flags = f | TF_HAS_COMPUTED_FLAGS
}

@(private)
declaration_name_of :: proc(n: ^Node) -> ^Node {
	#partial switch d in n.data {
	case Variable_Like: return d.name
	case Function_Like: return d.name
	case Class_Like: return d.name
	case Declaration: return d.name
	}
	return nil
}

propagate_child_flags :: proc(child: ^Node) -> Transform_Flags {
	if child == nil { return TF_NONE }
	child_flags := get_transform_flags(child) & ~get_transform_flags_subtree_exclusions(child.kind)
	if name := declaration_name_of(child); name != nil && name.kind == .Computed_Property_Name {
		child_flags |= get_transform_flags(name) & TF_PROPERTY_NAME_PROPAGATING
	}
	return child_flags
}

propagate_children_flags :: proc(l: ^Node_List) -> Transform_Flags {
	if l == nil { return TF_NONE }
	f := TF_NONE
	for c in l.nodes { f |= propagate_child_flags(c) }
	return f
}

@(private)
propagate_name_flags :: proc(n: ^Node) -> Transform_Flags {
	if n != nil && n.kind == .Identifier { return propagate_child_flags(n) & ~TF_CONTAINS_POSSIBLE_TOP_LEVEL_AWAIT }
	return propagate_child_flags(n)
}

@(private)
modifier_flags_of_list :: proc(l: ^Node_List) -> Modifier_Flags {
	flags: Modifier_Flags
	if l != nil { for m in l.nodes { flags += modifier_to_flag(m.kind) } }
	return flags
}

@(private)
async_generator_flags :: proc(mods: ^Node_List, asterisk: ^Node) -> Transform_Flags {
	is_async := .Async in modifier_flags_of_list(mods)
	is_gen := asterisk != nil
	if is_async && is_gen { return TF_CONTAINS_ES2018 }
	if is_async { return TF_CONTAINS_ES2017 }
	if is_gen { return TF_CONTAINS_GENERATOR }
	return TF_NONE
}

@(private)
template_literal_like_flags :: proc(n: ^Node) -> Transform_Flags {
	f := TF_CONTAINS_ES2015
	if lit, ok := n.data.(Literal); ok && lit.token_flags & TOKEN_CONTAINS_INVALID_ESCAPE != 0 { f |= TF_CONTAINS_ES2018 }
	return f
}

@(private)
has_invalid_escape :: proc(template: ^Node) -> bool {
	has :: proc(n: ^Node) -> bool {
		lit, ok := n.data.(Literal)
		return ok && lit.token_flags & TOKEN_CONTAINS_INVALID_ESCAPE != 0
	}
	if template.kind == .No_Substitution_Template_Literal { return has(template) }
	d := template.data.(Template)
	if has(d.head) { return true }
	for span in nodes(d.spans) {
		if has(span.data.(Pair).second) { return true }
	}
	return false
}

@(private)
is_super_property :: proc(n: ^Node) -> bool {
	return (n.kind == .Property_Access_Expression || n.kind == .Element_Access_Expression) && n.data.(Access).expression.kind == .Super_Keyword
}

// contains_object_rest_or_spread: TS containsObjectRestOrSpread (for an
// assignment pattern).
contains_object_rest_or_spread :: proc(node: ^Node) -> bool {
	f := get_transform_flags(node)
	if f & TF_CONTAINS_OBJECT_REST_OR_SPREAD != 0 { return true }
	if f & TF_CONTAINS_ES2018 != 0 {
		for element in nodes(node.data.(List_Node).list) {
			target := element
			#partial switch element.kind {
			case .Property_Assignment: target = element.data.(Variable_Like).initializer
			case .Shorthand_Property_Assignment: target = element.data.(Variable_Like).name
			case .Spread_Assignment, .Spread_Element: target = element.data.(Single).child
			}
			for target != nil && target.kind == .Binary_Expression && target.data.(Binary).operator_token.kind == .Equals_Token {
				target = target.data.(Binary).left
			}
			if target != nil && (target.kind == .Object_Literal_Expression || target.kind == .Array_Literal_Expression) {
				tf := get_transform_flags(target)
				if tf & TF_CONTAINS_OBJECT_REST_OR_SPREAD != 0 { return true }
				if tf & TF_CONTAINS_ES2018 != 0 && contains_object_rest_or_spread(target) { return true }
			}
		}
	}
	return false
}

@(private)
is_local_name_node :: proc(n: ^Node) -> bool {
	return .Local_Name in get_emit_flags(n)
}

@(private)
compute_transform_flags :: proc(n: ^Node) -> Transform_Flags {
	pc :: propagate_child_flags
	pl :: propagate_children_flags
	pn :: propagate_name_flags
	TS :: TF_CONTAINS_TYPESCRIPT
	NOT_TLA :: ~TF_CONTAINS_POSSIBLE_TOP_LEVEL_AWAIT
	if n.kind >= FIRST_TYPE_NODE && n.kind <= LAST_TYPE_NODE { return TS }
	#partial switch n.kind {
	// tokens
	case .Async_Keyword: return TF_CONTAINS_ES2017 | TF_CONTAINS_ES2018
	case .Using_Keyword: return TF_CONTAINS_ESNEXT
	case .Public_Keyword, .Private_Keyword, .Protected_Keyword, .Readonly_Keyword, .Abstract_Keyword, .Declare_Keyword,
	     .Const_Keyword, .Any_Keyword, .Number_Keyword, .Big_Int_Keyword, .Never_Keyword, .Object_Keyword, .In_Keyword,
	     .Out_Keyword, .Override_Keyword, .String_Keyword, .Boolean_Keyword, .Symbol_Keyword, .Void_Keyword,
	     .Unknown_Keyword, .Undefined_Keyword:
		return TS
	case .Super_Keyword: return TF_CONTAINS_ES2015 | TF_CONTAINS_LEXICAL_SUPER
	case .Static_Keyword: return TF_CONTAINS_ES2015
	case .Accessor_Keyword: return TF_CONTAINS_CLASS_FIELDS
	case .This_Keyword: return TF_CONTAINS_LEXICAL_THIS

	// literals and names
	case .Numeric_Literal:
		return n.data.(Literal).token_flags & TOKEN_BINARY_OR_OCTAL_SPECIFIER != 0 ? TF_CONTAINS_ES2015 : TF_NONE
	case .Big_Int_Literal: return TF_CONTAINS_ES2020
	case .String_Literal:
		return n.data.(Literal).token_flags & TOKEN_EXTENDED_UNICODE_ESCAPE != 0 ? TF_CONTAINS_ES2015 : TF_NONE
	case .Identifier:
		return n.data.(Identifier).text == "await" ? TF_CONTAINS_POSSIBLE_TOP_LEVEL_AWAIT : TF_NONE
	case .Private_Identifier: return TF_CONTAINS_CLASS_FIELDS
	case .No_Substitution_Template_Literal, .Template_Head, .Template_Middle, .Template_Tail:
		return template_literal_like_flags(n)
	case .Qualified_Name:
		d := n.data.(Pair)
		return pc(d.first) | pn(d.second)
	case .Computed_Property_Name:
		return pc(n.data.(Single).child) | TF_CONTAINS_ES2015 | TF_CONTAINS_COMPUTED_PROPERTY_NAME

	// signature elements and class members
	case .Type_Parameter, .Property_Signature, .Method_Signature, .Call_Signature, .Construct_Signature,
	     .Index_Signature, .Interface_Declaration, .Type_Alias_Declaration, .Template_Literal_Type_Span,
	     .Named_Tuple_Member, .JSDoc_Function_Type:
		return TS
	case .Parameter:
		d := n.data.(Variable_Like)
		if d.name != nil && d.name.kind == .Identifier && d.name.data.(Identifier).text == "this" { return TS }
		f := pl(d.modifiers) | pc(d.dot_dot_dot_token) | pn(d.name) | pc(d.question_token) | pc(d.initializer)
		if d.question_token != nil || d.type != nil { f |= TS }
		if d.dot_dot_dot_token != nil || d.initializer != nil { f |= TF_CONTAINS_ES2015 }
		if modifier_flags_of_list(d.modifiers) & MODIFIER_PARAMETER_PROPERTY != {} { f |= TF_CONTAINS_TYPESCRIPT_CLASS_SYNTAX }
		return f
	case .Decorator:
		return pc(n.data.(Single).child) | TS | TF_CONTAINS_TYPESCRIPT_CLASS_SYNTAX | TF_CONTAINS_DECORATORS
	case .Property_Declaration:
		d := n.data.(Variable_Like)
		mf := modifier_flags_of_list(d.modifiers)
		f := pl(d.modifiers) | pn(d.name) | pc(d.initializer) | TF_CONTAINS_CLASS_FIELDS
		if .Ambient in n.flags || .Ambient in mf || d.question_token != nil || d.exclamation_token != nil || d.type != nil { f |= TS }
		if d.name.kind == .Computed_Property_Name || .Static in mf && d.initializer != nil { f |= TF_CONTAINS_TYPESCRIPT_CLASS_SYNTAX }
		return f
	case .Method_Declaration:
		d := n.data.(Function_Like)
		if d.body == nil { return TS }
		f := pl(d.modifiers) | pc(d.asterisk_token) | pn(d.name) | pc(d.question_token) | pl(d.type_parameters) |
			pl(d.parameters) | pc(d.type) | (pc(d.body) & NOT_TLA) | async_generator_flags(d.modifiers, d.asterisk_token) | TF_CONTAINS_ES2015
		if d.question_token != nil || d.type_parameters != nil || d.type != nil { f |= TS }
		return f
	case .Class_Static_Block_Declaration:
		return pc(n.data.(Function_Like).body) | TF_CONTAINS_CLASS_FIELDS
	case .Constructor:
		d := n.data.(Function_Like)
		if d.body == nil { return TS }
		return pl(d.modifiers) | pl(d.parameters) | (pc(d.body) & NOT_TLA) | TF_CONTAINS_ES2015
	case .Get_Accessor, .Set_Accessor:
		d := n.data.(Function_Like)
		if d.body == nil { return TS }
		f := pl(d.modifiers) | pn(d.name) | pl(d.parameters) | (pc(d.body) & NOT_TLA)
		if n.kind == .Get_Accessor { f |= pc(d.type) }
		if d.type != nil { f |= TS }
		return f
	case .Semicolon_Class_Element: return TF_CONTAINS_ES2015

	// binding patterns
	case .Object_Binding_Pattern:
		f := pl(n.data.(List_Node).list) | TF_CONTAINS_ES2015 | TF_CONTAINS_BINDING_PATTERN
		if f & TF_CONTAINS_REST_OR_SPREAD != 0 { f |= TF_CONTAINS_ES2018 | TF_CONTAINS_OBJECT_REST_OR_SPREAD }
		return f
	case .Array_Binding_Pattern:
		return pl(n.data.(List_Node).list) | TF_CONTAINS_ES2015 | TF_CONTAINS_BINDING_PATTERN
	case .Binding_Element:
		d := n.data.(Variable_Like)
		f := pc(d.dot_dot_dot_token) | pn(d.property_name) | pn(d.name) | pc(d.initializer) | TF_CONTAINS_ES2015
		if d.dot_dot_dot_token != nil { f |= TF_CONTAINS_REST_OR_SPREAD }
		return f

	// expressions
	case .Array_Literal_Expression, .Object_Literal_Expression, .Block, .Module_Block, .Case_Block:
		return pl(n.data.(List_Node).list)
	case .Property_Access_Expression:
		d := n.data.(Access)
		f := pc(d.expression) | pc(d.question_dot_token)
		if d.name.kind == .Identifier { f |= pn(d.name) } else { f |= pc(d.name) | TF_CONTAINS_PRIVATE_IDENTIFIER_IN_EXPRESSION }
		if .Optional_Chain in n.flags { f |= TF_CONTAINS_ES2020 } else if d.expression.kind == .Super_Keyword { f |= TF_CONTAINS_ES2017 | TF_CONTAINS_ES2018 }
		return f
	case .Element_Access_Expression:
		d := n.data.(Access)
		f := pc(d.expression) | pc(d.question_dot_token) | pc(d.name)
		if .Optional_Chain in n.flags { f |= TF_CONTAINS_ES2020 } else if d.expression.kind == .Super_Keyword { f |= TF_CONTAINS_ES2017 | TF_CONTAINS_ES2018 }
		return f
	case .Call_Expression:
		d := n.data.(Call)
		f := pc(d.expression) | pc(d.question_dot_token) | pl(d.type_arguments) | pl(d.arguments)
		if d.type_arguments != nil { f |= TS }
		if is_super_property(d.expression) { f |= TF_CONTAINS_LEXICAL_THIS }
		if .Optional_Chain in n.flags { f |= TF_CONTAINS_ES2020 } else if d.expression.kind == .Import_Keyword { f |= TF_CONTAINS_DYNAMIC_IMPORT }
		return f
	case .New_Expression:
		d := n.data.(Call)
		f := pc(d.expression) | pl(d.type_arguments) | pl(d.arguments) | TF_CONTAINS_ES2020
		if d.type_arguments != nil { f |= TS }
		return f
	case .Tagged_Template_Expression:
		d := n.data.(Tagged_Template)
		f := pc(d.tag) | pl(d.type_arguments) | pc(d.template) | TF_CONTAINS_ES2015
		if d.type_arguments != nil { f |= TS }
		if has_invalid_escape(d.template) { f |= TF_CONTAINS_ES2018 }
		return f
	case .Type_Assertion_Expression:
		d := n.data.(Pair)
		return pc(d.second) | pc(d.first) | TS
	case .As_Expression, .Satisfies_Expression:
		d := n.data.(Pair)
		return pc(d.first) | pc(d.second) | TS
	case .Non_Null_Expression:
		return pc(n.data.(Single).child) | TS
	case .Parenthesized_Expression, .Delete_Expression, .Type_Of_Expression, .Void_Expression, .Throw_Statement,
	     .Expression_Statement, .External_Module_Reference:
		return pc(n.data.(Single).child)
	case .Function_Expression, .Function_Declaration:
		d := n.data.(Function_Like)
		if n.kind == .Function_Declaration && (d.body == nil || .Ambient in modifier_flags_of_list(d.modifiers)) { return TS }
		f := pl(d.modifiers) | pc(d.asterisk_token) | pn(d.name) | pl(d.type_parameters) | pl(d.parameters) | pc(d.type) |
			(pc(d.body) & NOT_TLA) | async_generator_flags(d.modifiers, d.asterisk_token) | TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION
		if d.type_parameters != nil || d.type != nil { f |= TS }
		return f
	case .Arrow_Function:
		d := n.data.(Function_Like)
		f := pl(d.modifiers) | pl(d.type_parameters) | pl(d.parameters) | pc(d.type) | pc(d.equals_greater_than_token) |
			(pc(d.body) & NOT_TLA) | TF_CONTAINS_ES2015
		if d.type_parameters != nil || d.type != nil { f |= TS }
		if .Async in modifier_flags_of_list(d.modifiers) { f |= TF_CONTAINS_ES2017 | TF_CONTAINS_LEXICAL_THIS }
		return f
	case .Await_Expression:
		return pc(n.data.(Single).child) | TF_CONTAINS_ES2017 | TF_CONTAINS_ES2018 | TF_CONTAINS_AWAIT
	case .Prefix_Unary_Expression:
		d := n.data.(Single)
		f := pc(d.child)
		if (d.op == .Plus_Plus_Token || d.op == .Minus_Minus_Token) && d.child.kind == .Identifier &&
		   !is_generated_identifier(d.child) && !is_local_name_node(d.child) {
			f |= TF_CONTAINS_UPDATE_EXPRESSION_FOR_IDENTIFIER
		}
		return f
	case .Postfix_Unary_Expression:
		d := n.data.(Single)
		f := pc(d.child)
		if d.child.kind == .Identifier && !is_generated_identifier(d.child) && !is_local_name_node(d.child) {
			f |= TF_CONTAINS_UPDATE_EXPRESSION_FOR_IDENTIFIER
		}
		return f
	case .Binary_Expression:
		d := n.data.(Binary)
		op := d.operator_token.kind
		f := pc(d.left) | pc(d.operator_token) | pc(d.right)
		#partial switch op {
		case .Question_Question_Token:
			f |= TF_CONTAINS_ES2020
		case .Equals_Token:
			if d.left.kind == .Object_Literal_Expression {
				f |= TF_CONTAINS_ES2015 | TF_CONTAINS_ES2018 | TF_CONTAINS_DESTRUCTURING_ASSIGNMENT
				if contains_object_rest_or_spread(d.left) { f |= TF_CONTAINS_OBJECT_REST_OR_SPREAD }
			} else if d.left.kind == .Array_Literal_Expression {
				f |= TF_CONTAINS_ES2015 | TF_CONTAINS_DESTRUCTURING_ASSIGNMENT
				if contains_object_rest_or_spread(d.left) { f |= TF_CONTAINS_OBJECT_REST_OR_SPREAD }
			}
		case .Asterisk_Asterisk_Token, .Asterisk_Asterisk_Equals_Token:
			f |= TF_CONTAINS_ES2016
		case .Bar_Bar_Equals_Token, .Ampersand_Ampersand_Equals_Token, .Question_Question_Equals_Token:
			f |= TF_CONTAINS_ES2021
		}
		if op == .In_Keyword && d.left.kind == .Private_Identifier { f |= TF_CONTAINS_PRIVATE_IDENTIFIER_IN_EXPRESSION }
		return f
	case .Conditional_Expression:
		d := n.data.(Conditional_Expression)
		return pc(d.condition) | pc(d.question_token) | pc(d.when_true) | pc(d.colon_token) | pc(d.when_false)
	case .Template_Expression:
		d := n.data.(Template)
		return pc(d.head) | pl(d.spans) | TF_CONTAINS_ES2015
	case .Template_Span:
		d := n.data.(Pair)
		return pc(d.first) | pc(d.second) | TF_CONTAINS_ES2015
	case .Yield_Expression:
		d := n.data.(Pair)
		return pc(d.second) | pc(d.first) | TF_CONTAINS_ES2015 | TF_CONTAINS_ES2018 | TF_CONTAINS_YIELD
	case .Spread_Element:
		return pc(n.data.(Single).child) | TF_CONTAINS_ES2015 | TF_CONTAINS_REST_OR_SPREAD
	case .Class_Expression, .Class_Declaration:
		d := n.data.(Class_Like)
		if n.kind == .Class_Declaration && .Ambient in modifier_flags_of_list(d.modifiers) { return TS }
		f := pl(d.modifiers) | pn(d.name) | pl(d.type_parameters) | pl(d.heritage_clauses) | pl(d.members) | TF_CONTAINS_ES2015
		if d.type_parameters != nil { f |= TS }
		if n.kind == .Class_Declaration && f & TF_CONTAINS_TYPESCRIPT_CLASS_SYNTAX != 0 { f |= TS }
		return f
	case .Expression_With_Type_Arguments:
		d := n.data.(Type_Reference)
		return pc(d.name) | pl(d.type_arguments) | TF_CONTAINS_ES2015
	case .Meta_Property:
		d := n.data.(Single)
		return pc(d.child) | (d.op == .New_Keyword ? TF_CONTAINS_ES2015 : TF_CONTAINS_ES2020)
	case .Partially_Emitted_Expression:
		return pc(n.data.(Single).child) | TS
	case .Comma_List_Expression:
		return pl(n.data.(List_Node).list)
	case .Synthetic_Reference_Expression:
		d := n.data.(Pair)
		return pc(d.first) | pc(d.second)

	// statements
	case .Variable_Statement:
		d := n.data.(Statement_Like)
		if .Ambient in modifier_flags_of_list(d.modifiers) { return TS }
		return pl(d.modifiers) | pc(d.child)
	case .If_Statement, .Try_Statement:
		d := n.data.(Triple)
		return pc(d.first) | pc(d.second) | pc(d.third)
	case .Do_Statement, .While_Statement, .With_Statement, .Switch_Statement, .Labeled_Statement:
		d := n.data.(Pair)
		return pc(d.first) | pc(d.second)
	case .For_Statement, .For_In_Statement:
		d := n.data.(For_Like)
		return pc(d.initializer) | pc(d.condition) | pc(d.incrementor) | pc(d.statement)
	case .For_Of_Statement:
		d := n.data.(For_Like)
		f := pc(d.await_modifier) | pc(d.initializer) | pc(d.condition) | pc(d.statement) | TF_CONTAINS_ES2015
		if d.await_modifier != nil { f |= TF_CONTAINS_ES2018 }
		return f
	case .Continue_Statement, .Break_Statement:
		return pc(n.data.(Single).child) | TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION
	case .Return_Statement:
		return pc(n.data.(Single).child) | TF_CONTAINS_ES2018 | TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION
	case .Variable_Declaration:
		d := n.data.(Variable_Like)
		f := pn(d.name) | pc(d.initializer)
		if d.exclamation_token != nil || d.type != nil { f |= TS }
		return f
	case .Variable_Declaration_List:
		f := pl(n.data.(List_Node).list) | TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION
		if n.flags & BLOCK_SCOPED_FLAGS != {} { f |= TF_CONTAINS_ES2015 | TF_CONTAINS_BLOCK_SCOPED_BINDING }
		if .Using in n.flags { f |= TF_CONTAINS_ESNEXT }
		return f
	case .Enum_Declaration:
		d := n.data.(Declaration)
		return (pl(d.modifiers) | pc(d.name) | pl(d.members) | TS) & NOT_TLA
	case .Module_Declaration:
		d := n.data.(Declaration)
		if .Ambient in modifier_flags_of_list(d.modifiers) { return TS & NOT_TLA }
		return (pl(d.modifiers) | pc(d.name) | pc(d.body) | TS) & NOT_TLA
	case .Namespace_Export_Declaration:
		return pn(n.data.(Declaration).name) | TS
	case .Import_Equals_Declaration:
		d := n.data.(Declaration)
		f := pl(d.modifiers) | pn(d.name) | pc(d.body)
		if d.body == nil || d.body.kind != .External_Module_Reference { f |= TS }
		return f & NOT_TLA
	case .Import_Declaration:
		d := n.data.(Module_Import_Export)
		return (pc(d.clause) | pc(d.module_specifier)) & NOT_TLA
	case .Import_Clause:
		d := n.data.(Pair)
		f := pc(d.first) | pc(d.second)
		if d.is_type_only { f |= TS }
		return f & NOT_TLA
	case .Import_Attributes, .Import_Attribute:
		return TF_CONTAINS_ESNEXT
	case .Namespace_Import:
		return pc(n.data.(Single).child) & NOT_TLA
	case .Namespace_Export:
		return (pc(n.data.(Single).child) | TF_CONTAINS_ES2020) & NOT_TLA
	case .Named_Imports, .Named_Exports:
		return pl(n.data.(List_Node).list) & NOT_TLA
	case .Import_Specifier, .Export_Specifier:
		d := n.data.(Pair)
		return (pc(d.first) | pc(d.second)) & NOT_TLA
	case .Export_Assignment:
		d := n.data.(Statement_Like)
		return (pl(d.modifiers) | pc(d.child)) & NOT_TLA
	case .Export_Declaration:
		d := n.data.(Module_Import_Export)
		return (pl(d.modifiers) | pc(d.clause) | pc(d.module_specifier)) & NOT_TLA

	// JSX
	case .Jsx_Element, .Jsx_Fragment:
		d := n.data.(Jsx_Element)
		return pc(d.opening) | pl(d.children) | pc(d.closing) | TF_CONTAINS_JSX
	case .Jsx_Self_Closing_Element, .Jsx_Opening_Element:
		d := n.data.(Jsx_Opening)
		f := pc(d.tag_name) | pl(d.type_arguments) | pc(d.attributes) | TF_CONTAINS_JSX
		if d.type_arguments != nil { f |= TS }
		return f
	case .Jsx_Closing_Element, .Jsx_Spread_Attribute:
		return pc(n.data.(Single).child) | TF_CONTAINS_JSX
	case .Jsx_Text, .Jsx_Opening_Fragment, .Jsx_Closing_Fragment:
		return TF_CONTAINS_JSX
	case .Jsx_Attribute, .Jsx_Expression, .Jsx_Namespaced_Name:
		d := n.data.(Pair)
		return pc(d.first) | pc(d.second) | TF_CONTAINS_JSX
	case .Jsx_Attributes:
		return pl(n.data.(List_Node).list) | TF_CONTAINS_JSX

	// clauses and object members
	case .Case_Clause, .Default_Clause:
		d := n.data.(Case_Clause)
		return pc(d.expression) | pl(d.statements)
	case .Heritage_Clause:
		d := n.data.(List_Node)
		return pl(d.list) | (d.op == .Extends_Keyword ? TF_CONTAINS_ES2015 : TS)
	case .Catch_Clause:
		d := n.data.(Pair)
		return pc(d.first) | pc(d.second) | (d.first == nil ? TF_CONTAINS_ES2019 : TF_NONE)
	case .Property_Assignment:
		d := n.data.(Variable_Like)
		return pn(d.name) | pc(d.initializer)
	case .Shorthand_Property_Assignment:
		d := n.data.(Variable_Like)
		return pn(d.name) | pc(d.initializer) | TF_CONTAINS_ES2015
	case .Spread_Assignment:
		return pc(n.data.(Single).child) | TF_CONTAINS_ES2018 | TF_CONTAINS_OBJECT_REST_OR_SPREAD
	case .Enum_Member:
		d := n.data.(Variable_Like)
		return pc(d.name) | pc(d.initializer) | TS
	case .Source_File:
		d := n.data.(Source_File_Data)
		return pl(d.statements) | pc(d.end_of_file_token)
	}
	// Remaining kinds: propagate children generically.
	f := TF_NONE
	Acc :: struct { f: ^Transform_Flags }
	acc := Acc{&f}
	for_each_child(n, proc(c: ^Node, user: rawptr) -> bool {
		a := cast(^Acc)user
		a.f^ |= propagate_child_flags(c)
		return false
	}, &acc)
	return f
}
