package ast

import "core:mem/virtual"

import diag "../diagnostics"

// Node_Flag mirrors TypeScript's NodeFlags bit for bit.
Node_Flag :: enum u8 {
	Let,
	Const,
	Using,
	Nested_Namespace,
	Synthesized,
	Namespace,
	Optional_Chain,
	Export_Context,
	Contains_This,
	Has_Implicit_Return,
	Has_Explicit_Return,
	Global_Augmentation,
	Has_Async_Functions,
	Disallow_In_Context,
	Yield_Context,
	Decorator_Context,
	Await_Context,
	Disallow_Conditional_Types_Context,
	This_Node_Has_Error,
	JavaScript_File,
	This_Node_Or_Any_Sub_Nodes_Has_Error,
	Has_Aggregated_Child_Data,
	Possibly_Contains_Dynamic_Import,
	Possibly_Contains_Import_Meta,
	JSDoc,
	Ambient,
	In_With_Statement,
	Json_File,
	Type_Cached,
	Deprecated,
}
Node_Flags :: bit_set[Node_Flag; u32]

AWAIT_USING_FLAGS :: Node_Flags{.Const, .Using}
BLOCK_SCOPED_FLAGS :: Node_Flags{.Let, .Const, .Using}
CONTEXT_FLAGS :: Node_Flags{
	.Disallow_In_Context, .Disallow_Conditional_Types_Context, .Yield_Context, .Decorator_Context,
	.Await_Context, .JavaScript_File, .In_With_Statement, .Ambient,
}

// Node_List is TypeScript's NodeArray: a list with its own text range.
Node_List :: struct {
	pos, end:           int,
	nodes:              []^Node,
	has_trailing_comma: bool,
	is_missing:         bool, // created by error recovery (createMissingList)
}

// Node is one syntax tree node. `pos` includes leading trivia, as in
// TypeScript. The shape of `data` depends on `kind`; the comment on each
// variant lists which kinds use it. Fields are declared in the order
// TypeScript's forEachChild visits them.
Node :: struct {
	kind:   Kind,
	flags:  Node_Flags,
	pos:    int,
	end:    int,
	parent: ^Node,
	id:     u32, // assigned lazily by the binder/checker
	data:   Node_Data,
	// set by the binder
	symbol:         ^Symbol,       // the declared symbol
	local_symbol:   ^Symbol,       // local symbol of an exported declaration
	locals:         ^Symbol_Table, // containers with locals
	next_container: ^Node,         // next container with locals, in declaration order
	flow_node:      ^Flow_Node,
	links:          rawptr, // checker's Node_Links
	// set by transforms (TS node.original / node.emitNode)
	original:       ^Node,
	emit_node:      ^Emit_Node,
	transform_flags: Transform_Flags, // computed lazily (see get_transform_flags)
	// JSDoc comments attached by the parser (node.jsDoc), JS files only
	jsdoc:          []^Node,
}

// JSDoc: the comment text and the tags.
JSDoc_Data :: struct {
	comment: string,
	tags:    ^Node_List,
	// links: the names of the {@link ...} tags in the comment and in the
	// comments of its tags (the links themselves are kept as text).
	links:   []^Node,
}

// All JSDoc tags. Which fields are used depends on the kind:
//   parameter/property: name (entity name), type_expression, is_bracketed, is_name_first
//   return/type/this/enum/throws/satisfies: type_expression
//   template: constraint (a JSDoc_Type_Expression), type_parameters
//   typedef: type_expression (JSDoc_Type_Expression or JSDoc_Type_Literal), full_name
//   callback/overload: type_expression (JSDoc_Signature), full_name
//   augments/implements: class_ (Expression_With_Type_Arguments)
//   see: name (JSDoc_Name_Reference)
//   import: import_clause, module_specifier, attributes
JSDoc_Tag :: struct {
	tag_name:         ^Node,
	comment:          string,
	type_expression:  ^Node,
	name:             ^Node,
	full_name:        ^Node,
	constraint:       ^Node,
	type_parameters:  ^Node_List,
	class_:           ^Node,
	import_clause:    ^Node,
	module_specifier: ^Node,
	attributes:       ^Node,
	is_bracketed:     bool,
	is_name_first:    bool,
}

JSDoc_Type_Literal_Data :: struct {
	property_tags: ^Node_List,
	is_array_type: bool,
}

Node_Data :: union {
	Identifier,
	Literal,
	Single,
	Pair,
	Triple,
	List_Node,
	Type_Parameter,
	Variable_Like,
	Function_Like,
	Class_Like,
	Type_Reference,
	Conditional_Type,
	Import_Type,
	Mapped_Type,
	Access,
	Call,
	Tagged_Template,
	Binary,
	Conditional_Expression,
	For_Like,
	Case_Clause,
	Template,
	Declaration,
	Module_Import_Export,
	Statement_Like,
	Source_File_Data,
	Jsx_Element,
	Jsx_Opening,
	Synthetic,
	JSDoc_Data,
	JSDoc_Tag,
	JSDoc_Type_Literal_Data,
}

// Synthetic_Expression: created by the checker for spread tuple elements and
// decorator arguments. `type` is a checker ^Type.
Synthetic :: struct {
	type:              rawptr,
	is_spread:         bool,
	tuple_name_source: ^Node,
}

// Identifier
Identifier :: struct {
	text:             string,
	original_keyword: Kind, // keyword kind if the identifier was a keyword token
}

// Numeric_Literal, Big_Int_Literal, String_Literal, Regular_Expression_Literal,
// No_Substitution_Template_Literal, Template_Head/Middle/Tail, Private_Identifier
Literal :: struct {
	text:        string, // cooked value
	raw:         string, // source text of template parts
	token_flags: u32,
	single_quote: bool,  // String_Literal written with single quotes
	text_source_node: ^Node, // synthesized String_Literal: take text from this node
}

// One child (and an optional operator/keyword kind):
// Computed_Property_Name, Decorator, Parenthesized_Expression, Delete/Type_Of/
// Void/Await_Expression, Spread_Element, Spread_Assignment, Non_Null_Expression,
// Throw/Return/Expression_Statement, External_Module_Reference,
// Parenthesized_Type, Array_Type, Optional_Type, Rest_Type, Type_Operator (op),
// Literal_Type, Infer_Type, Meta_Property (op = keyword), Prefix/Postfix_Unary
// (op = operator), Break/Continue_Statement (label), Namespace_Import,
// Namespace_Export, JSDoc_Nullable/Non_Nullable/Optional/Variadic_Type,
// Jsx_Closing_Element (tag_name), Jsx_Spread_Attribute
Single :: struct {
	child: ^Node,
	op:    Kind,
}

// Two children: Qualified_Name (left, right), Type_Assertion_Expression (type,
// expression), As/Satisfies_Expression (expression, type), Indexed_Access_Type
// (object, index), Do_Statement (statement, expression), While/With_Statement
// (expression, statement), Switch_Statement (expression, case_block),
// Labeled_Statement (label, statement), Catch_Clause (variable, block),
// Import_Clause (name, named_bindings), Import_Attribute (name, value),
// Import/Export_Specifier (property_name, name), Template_Span and
// Template_Literal_Type_Span (expression/type, literal), Yield_Expression
// (asterisk, expression), Jsx_Attribute (name, initializer), Jsx_Expression
// (dot_dot_dot, expression), Jsx_Namespaced_Name (namespace, name).
Pair :: struct {
	first, second:       ^Node,
	is_type_only:        bool,
	possibly_exhaustive: bool, // Switch_Statement, set by the binder
	is_defer:            bool, // Import_Clause: `import defer`
}

// Three children: If_Statement (expression, then, else), Try_Statement (try,
// catch, finally), Type_Predicate (asserts, parameter_name, type).
Triple :: struct {
	first, second, third: ^Node,
}

// A list (and an optional token kind): Type_Literal, Tuple_Type, Union_Type,
// Intersection_Type, Object/Array_Binding_Pattern, Array/Object_Literal_Expression,
// Block, Module_Block, Case_Block, Variable_Declaration_List, Named_Imports,
// Named_Exports, Heritage_Clause (op = extends/implements), Import_Attributes
// (op = with/assert), Default_Clause, Jsx_Attributes.
List_Node :: struct {
	list:      ^Node_List,
	op:        Kind,
	multiline: bool,
}

Type_Parameter :: struct {
	modifiers:  ^Node_List,
	name:       ^Node,
	constraint: ^Node,
	default_:   ^Node,
	expression: ^Node,
}

// Parameter, Property_Declaration, Property_Signature, Property_Assignment,
// Shorthand_Property_Assignment, Variable_Declaration, Binding_Element,
// Enum_Member, Named_Tuple_Member.
Variable_Like :: struct {
	modifiers:          ^Node_List,
	dot_dot_dot_token:  ^Node,
	property_name:      ^Node,
	name:               ^Node,
	question_token:     ^Node,
	exclamation_token:  ^Node,
	type:               ^Node,
	equals_token:       ^Node,
	initializer:        ^Node,
}

// Function_Declaration, Function_Expression, Arrow_Function,
// Method_Declaration, Method_Signature, Constructor, Get/Set_Accessor,
// Call/Construct_Signature, Index_Signature, Function_Type,
// Constructor_Type, JSDoc_Function_Type, Class_Static_Block_Declaration
// (modifiers, body).
Function_Like :: struct {
	modifiers:                 ^Node_List,
	asterisk_token:            ^Node,
	name:                      ^Node,
	question_token:            ^Node,
	exclamation_token:         ^Node,
	type_parameters:           ^Node_List,
	parameters:                ^Node_List,
	type:                      ^Node,
	equals_greater_than_token: ^Node,
	body:                      ^Node,
	end_flow_node:             ^Flow_Node, // set by the binder
	return_flow_node:          ^Flow_Node,
}

// Class_Declaration, Class_Expression, Interface_Declaration.
Class_Like :: struct {
	modifiers:        ^Node_List,
	name:             ^Node,
	type_parameters:  ^Node_List,
	heritage_clauses: ^Node_List,
	members:          ^Node_List,
}

// Type_Reference (type_name), Type_Query (expr_name),
// Expression_With_Type_Arguments (expression).
Type_Reference :: struct {
	name:           ^Node,
	type_arguments: ^Node_List,
}

Conditional_Type :: struct {
	check_type, extends_type, true_type, false_type: ^Node,
}

Import_Type :: struct {
	argument:       ^Node,
	attributes:     ^Node,
	qualifier:      ^Node,
	type_arguments: ^Node_List,
	is_type_of:     bool,
}

Mapped_Type :: struct {
	readonly_token: ^Node,
	type_parameter: ^Node,
	name_type:      ^Node,
	question_token: ^Node,
	type:           ^Node,
	members:        ^Node_List,
}

// Property_Access_Expression (name), Element_Access_Expression (argument).
Access :: struct {
	expression:         ^Node,
	question_dot_token: ^Node,
	name:               ^Node,
}

// Call_Expression, New_Expression (arguments may be nil).
Call :: struct {
	expression:         ^Node,
	question_dot_token: ^Node,
	type_arguments:     ^Node_List,
	arguments:          ^Node_List,
}

Tagged_Template :: struct {
	tag:                ^Node,
	question_dot_token: ^Node,
	type_arguments:     ^Node_List,
	template:           ^Node,
}

Binary :: struct {
	left:           ^Node,
	operator_token: ^Node,
	right:          ^Node,
}

Conditional_Expression :: struct {
	condition:      ^Node,
	question_token: ^Node,
	when_true:      ^Node,
	colon_token:    ^Node,
	when_false:     ^Node,
	flow_node_when_true:  ^Flow_Node, // set by the binder
	flow_node_when_false: ^Flow_Node,
}

// For_Statement (initializer, condition, incrementor, statement),
// For_In_Statement and For_Of_Statement (initializer, expression in
// `condition`, statement; For_Of adds await_modifier).
For_Like :: struct {
	await_modifier: ^Node,
	initializer:    ^Node,
	condition:      ^Node,
	incrementor:    ^Node,
	statement:      ^Node,
}

// Case_Clause, Default_Clause (expression = nil).
Case_Clause :: struct {
	expression:            ^Node,
	statements:            ^Node_List,
	fallthrough_flow_node: ^Flow_Node, // set by the binder
}

// Template_Expression, Template_Literal_Type.
Template :: struct {
	head:  ^Node,
	spans: ^Node_List,
}

// Type_Alias_Declaration (modifiers, name, type_parameters, type),
// Enum_Declaration (modifiers, name, members), Module_Declaration (modifiers,
// name, body), Import_Equals_Declaration (modifiers, name, module_reference
// in `body`), Namespace_Export_Declaration (modifiers, name),
// Missing_Declaration (modifiers).
Declaration :: struct {
	modifiers:       ^Node_List,
	name:            ^Node,
	type_parameters: ^Node_List,
	members:         ^Node_List,
	body:            ^Node,
	is_type_only:    bool,
}

// Import_Declaration (import_clause in `clause`), Export_Declaration
// (export_clause in `clause`).
Module_Import_Export :: struct {
	modifiers:        ^Node_List,
	clause:           ^Node,
	module_specifier: ^Node,
	attributes:       ^Node,
	is_type_only:     bool,
}

// Variable_Statement (modifiers, declaration_list), Export_Assignment
// (modifiers, expression).
Statement_Like :: struct {
	modifiers:       ^Node_List,
	child:           ^Node,
	is_export_equals: bool,
}

// Jsx_Element (opening_element, children, closing_element), Jsx_Fragment
// (opening_fragment, children, closing_fragment).
Jsx_Element :: struct {
	opening:  ^Node,
	children: ^Node_List,
	closing:  ^Node,
}

// Jsx_Opening_Element, Jsx_Self_Closing_Element.
Jsx_Opening :: struct {
	tag_name:       ^Node,
	type_arguments: ^Node_List,
	attributes:     ^Node,
}

// Jsx_Text uses Literal; this bit in token_flags marks
// containsOnlyTriviaWhiteSpaces.
JSX_TEXT_ALL_WHITE_SPACES :: u32(1) << 31

Source_File_Data :: struct {
	statements:        ^Node_List,
	end_of_file_token: ^Node,
	end_flow_node:     ^Flow_Node, // set by the binder
	file:              ^Source_File,
}

// Source_File owns every node parsed from one file.
Source_File :: struct {
	file_name:   string,
	text:        string, // borrowed; must outlive the Source_File
	root:        ^Node,  // kind == .Source_File
	diagnostics: [dynamic]diag.Diagnostic,
	jsdoc_diagnostics: [dynamic]diag.Diagnostic, // JSDoc parse errors (checkJs only)
	is_js:       bool,
	is_declaration_file: bool,
	is_json:     bool,
	arena:       virtual.Arena,
	node_count:  int,
	// TypeScript's isFileProbablyExternalModule: the first import/export
	// statement, or an `import.meta` expression.
	external_module_indicator:   ^Node,
	common_js_module_indicator:  ^Node,
	// set by the binder
	bound:                       bool,
	bind_diagnostics:            [dynamic]diag.Diagnostic,
	bind_suggestion_diagnostics: [dynamic]diag.Diagnostic,
	symbol_count:                int,
	classifiable_names:          map[string]struct{},
	pattern_ambient_modules:     [dynamic]Pattern_Ambient_Module,
	js_global_augmentations:     ^Symbol_Table,
	// set by the parser from leading comment pragmas
	referenced_files:            [dynamic]File_Reference,
	type_reference_directives:   [dynamic]File_Reference,
	lib_reference_directives:    [dynamic]File_Reference,
	amd_dependencies:            [dynamic]Amd_Dependency,
	has_no_default_lib:          bool,
	check_js_directive:          Maybe(Check_Js_Directive),
	module_name:                 string, // amd-module name
	jsx_pragmas:                 [Jsx_Pragma_Kind]Maybe(string), // first factory argument of each pragma
	comment_directives:          [dynamic]Comment_Directive,
	// set by the program (TS impliedNodeFormat / packageJsonScope "type")
	implied_node_format:         Resolution_Mode,
	implied_node_format_set:     bool,
	package_json_type:           string,
	package_json_directory:      string, // the package.json scope's directory ("" when none)
}

File_Reference :: struct {
	pos, end:        int,
	file_name:       string,
	resolution_mode: Resolution_Mode,
	preserve:        bool,
}

// Resolution_Mode: the resolution-mode of a reference or import attribute.
Resolution_Mode :: enum u8 { None, Common_JS, ES_Next }

Amd_Dependency :: struct { path, name: string }

Check_Js_Directive :: struct {
	enabled:  bool,
	pos, end: int,
}

Jsx_Pragma_Kind :: enum u8 { Jsx, Jsx_Frag, Jsx_Import_Source, Jsx_Runtime }

Comment_Directive_Kind :: enum u8 { Expect_Error, Ignore }

// Comment_Directive: a `// @ts-ignore` or `// @ts-expect-error` comment.
Comment_Directive :: struct {
	pos, end: int,
	kind:     Comment_Directive_Kind,
}

// Pattern_Ambient_Module: `declare module "foo*"`.
Pattern_Ambient_Module :: struct {
	prefix, suffix: string,
	symbol:         ^Symbol,
}

source_file_destroy :: proc(f: ^Source_File) {
	virtual.arena_destroy(&f.arena)
	free(f)
}

// ---------------------------------------------------------------------------
// Typed accessors for common fields.

node_name :: proc(n: ^Node) -> ^Node {
	if n == nil { return nil }
	#partial switch d in n.data {
	case Variable_Like:  return d.name
	case Function_Like:  return d.name
	case Class_Like:     return d.name
	case Declaration:    return d.name
	case Type_Parameter: return d.name
	case JSDoc_Tag:      return d.name
	case Access:         if n.kind == .Property_Access_Expression { return d.name }
	case Pair:
		#partial switch n.kind {
		case .Import_Specifier, .Export_Specifier, .Import_Clause: return n.kind == .Import_Clause ? d.first : d.second
		case .Jsx_Attribute, .Jsx_Namespaced_Name: return d.first if n.kind == .Jsx_Attribute else d.second
		}
	case Single:
		#partial switch n.kind {
		case .Namespace_Import, .Namespace_Export, .Meta_Property: return d.child
		}
	}
	return nil
}

node_modifiers :: proc(n: ^Node) -> ^Node_List {
	if n == nil { return nil }
	#partial switch d in n.data {
	case Variable_Like:        return d.modifiers
	case Function_Like:        return d.modifiers
	case Class_Like:           return d.modifiers
	case Declaration:          return d.modifiers
	case Type_Parameter:       return d.modifiers
	case Module_Import_Export: return d.modifiers
	case Statement_Like:       return d.modifiers
	}
	return nil
}

has_modifier :: proc(n: ^Node, kind: Kind) -> bool {
	mods := node_modifiers(n)
	if mods == nil { return false }
	for m in mods.nodes {
		if m.kind == kind { return true }
	}
	return false
}

identifier_text :: proc(n: ^Node) -> string {
	if n == nil { return "" }
	#partial switch d in n.data {
	case Identifier: return d.text
	case Literal:    return d.text
	}
	return ""
}

list_len :: proc(l: ^Node_List) -> int {
	return l == nil ? 0 : len(l.nodes)
}

// node_is_missing: a zero-width node produced by error recovery.
node_is_missing :: proc(n: ^Node) -> bool {
	if n == nil { return true }
	return n.pos == n.end && n.pos >= 0 && n.kind != .End_Of_File
}

// nodes: the elements of a possibly-nil list.
nodes :: #force_inline proc(l: ^Node_List) -> []^Node {
	return l == nil ? nil : l.nodes
}

module_specifier_of :: proc(n: ^Node) -> ^Node {
	if d, ok := n.data.(Module_Import_Export); ok { return d.module_specifier }
	if n.kind == .JSDoc_Import_Tag { return n.data.(JSDoc_Tag).module_specifier }
	return nil
}

// get_source_file_of_node: the Source_File containing a node.
get_source_file_of_node :: proc(n: ^Node) -> ^Source_File {
	n := n
	for n != nil && n.kind != .Source_File { n = n.parent }
	if n == nil { return nil }
	return n.data.(Source_File_Data).file
}
