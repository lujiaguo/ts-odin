package ast

// Kind mirrors TypeScript's `SyntaxKind`. Only the token portion (trivia,
// literals, punctuation, identifiers and keywords) is defined so far; node
// kinds are appended when the parser lands. Keep the order: range markers
// below depend on it.
Kind :: enum u16 {
	Unknown,
	End_Of_File,

	// Trivia
	Single_Line_Comment_Trivia,
	Multi_Line_Comment_Trivia,
	New_Line_Trivia,
	Whitespace_Trivia,
	Shebang_Trivia,
	Conflict_Marker_Trivia,
	Non_Text_File_Marker_Trivia,
	JSDoc_Comment_Text_Token,

	// Literals
	Numeric_Literal,
	Big_Int_Literal,
	String_Literal,
	Jsx_Text,
	Jsx_Text_All_White_Spaces,
	Regular_Expression_Literal,
	No_Substitution_Template_Literal,

	// Pseudo-literals
	Template_Head,
	Template_Middle,
	Template_Tail,

	// Punctuation
	Open_Brace_Token,
	Close_Brace_Token,
	Open_Paren_Token,
	Close_Paren_Token,
	Open_Bracket_Token,
	Close_Bracket_Token,
	Dot_Token,
	Dot_Dot_Dot_Token,
	Semicolon_Token,
	Comma_Token,
	Question_Dot_Token,
	Less_Than_Token,
	Less_Than_Slash_Token,
	Greater_Than_Token,
	Less_Than_Equals_Token,
	Greater_Than_Equals_Token,
	Equals_Equals_Token,
	Exclamation_Equals_Token,
	Equals_Equals_Equals_Token,
	Exclamation_Equals_Equals_Token,
	Equals_Greater_Than_Token,
	Plus_Token,
	Minus_Token,
	Asterisk_Token,
	Asterisk_Asterisk_Token,
	Slash_Token,
	Percent_Token,
	Plus_Plus_Token,
	Minus_Minus_Token,
	Less_Than_Less_Than_Token,
	Greater_Than_Greater_Than_Token,
	Greater_Than_Greater_Than_Greater_Than_Token,
	Ampersand_Token,
	Bar_Token,
	Caret_Token,
	Exclamation_Token,
	Tilde_Token,
	Ampersand_Ampersand_Token,
	Bar_Bar_Token,
	Question_Token,
	Colon_Token,
	At_Token,
	Question_Question_Token,
	Backtick_Token,
	Hash_Token,

	// Assignments
	Equals_Token,
	Plus_Equals_Token,
	Minus_Equals_Token,
	Asterisk_Equals_Token,
	Asterisk_Asterisk_Equals_Token,
	Slash_Equals_Token,
	Percent_Equals_Token,
	Less_Than_Less_Than_Equals_Token,
	Greater_Than_Greater_Than_Equals_Token,
	Greater_Than_Greater_Than_Greater_Than_Equals_Token,
	Ampersand_Equals_Token,
	Bar_Equals_Token,
	Bar_Bar_Equals_Token,
	Ampersand_Ampersand_Equals_Token,
	Question_Question_Equals_Token,
	Caret_Equals_Token,

	// Identifiers
	Identifier,
	Private_Identifier,

	// Reserved words
	Break_Keyword,
	Case_Keyword,
	Catch_Keyword,
	Class_Keyword,
	Const_Keyword,
	Continue_Keyword,
	Debugger_Keyword,
	Default_Keyword,
	Delete_Keyword,
	Do_Keyword,
	Else_Keyword,
	Enum_Keyword,
	Export_Keyword,
	Extends_Keyword,
	False_Keyword,
	Finally_Keyword,
	For_Keyword,
	Function_Keyword,
	If_Keyword,
	Import_Keyword,
	In_Keyword,
	Instance_Of_Keyword,
	New_Keyword,
	Null_Keyword,
	Return_Keyword,
	Super_Keyword,
	Switch_Keyword,
	This_Keyword,
	Throw_Keyword,
	True_Keyword,
	Try_Keyword,
	Type_Of_Keyword,
	Var_Keyword,
	Void_Keyword,
	While_Keyword,
	With_Keyword,

	// Strict mode reserved words
	Implements_Keyword,
	Interface_Keyword,
	Let_Keyword,
	Package_Keyword,
	Private_Keyword,
	Protected_Keyword,
	Public_Keyword,
	Static_Keyword,
	Yield_Keyword,

	// Contextual keywords
	Abstract_Keyword,
	Accessor_Keyword,
	As_Keyword,
	Asserts_Keyword,
	Assert_Keyword,
	Any_Keyword,
	Async_Keyword,
	Await_Keyword,
	Boolean_Keyword,
	Constructor_Keyword,
	Declare_Keyword,
	Get_Keyword,
	Infer_Keyword,
	Intrinsic_Keyword,
	Is_Keyword,
	Key_Of_Keyword,
	Module_Keyword,
	Namespace_Keyword,
	Never_Keyword,
	Out_Keyword,
	Readonly_Keyword,
	Require_Keyword,
	Number_Keyword,
	Object_Keyword,
	Satisfies_Keyword,
	Set_Keyword,
	String_Keyword,
	Symbol_Keyword,
	Type_Keyword,
	Undefined_Keyword,
	Unique_Keyword,
	Unknown_Keyword,
	Using_Keyword,
	From_Keyword,
	Global_Keyword,
	Big_Int_Keyword,
	Override_Keyword,
	Of_Keyword,
	Defer_Keyword,

	// Names
	Qualified_Name,
	Computed_Property_Name,

	// Signature elements
	Type_Parameter,
	Parameter,
	Decorator,

	// Type members
	Property_Signature,
	Property_Declaration,
	Method_Signature,
	Method_Declaration,
	Class_Static_Block_Declaration,
	Constructor,
	Get_Accessor,
	Set_Accessor,
	Call_Signature,
	Construct_Signature,
	Index_Signature,

	// Types
	Type_Predicate,
	Type_Reference,
	Function_Type,
	Constructor_Type,
	Type_Query,
	Type_Literal,
	Array_Type,
	Tuple_Type,
	Optional_Type,
	Rest_Type,
	Union_Type,
	Intersection_Type,
	Conditional_Type,
	Infer_Type,
	Parenthesized_Type,
	This_Type,
	Type_Operator,
	Indexed_Access_Type,
	Mapped_Type,
	Literal_Type,
	Named_Tuple_Member,
	Template_Literal_Type,
	Template_Literal_Type_Span,
	Import_Type,

	// Binding patterns
	Object_Binding_Pattern,
	Array_Binding_Pattern,
	Binding_Element,

	// Expressions
	Array_Literal_Expression,
	Object_Literal_Expression,
	Property_Access_Expression,
	Element_Access_Expression,
	Call_Expression,
	New_Expression,
	Tagged_Template_Expression,
	Type_Assertion_Expression,
	Parenthesized_Expression,
	Function_Expression,
	Arrow_Function,
	Delete_Expression,
	Type_Of_Expression,
	Void_Expression,
	Await_Expression,
	Prefix_Unary_Expression,
	Postfix_Unary_Expression,
	Binary_Expression,
	Conditional_Expression,
	Template_Expression,
	Yield_Expression,
	Spread_Element,
	Class_Expression,
	Omitted_Expression,
	Expression_With_Type_Arguments,
	As_Expression,
	Non_Null_Expression,
	Meta_Property,
	Satisfies_Expression,
	Synthetic_Expression, // checker-created argument placeholder

	// Misc
	Template_Span,
	Semicolon_Class_Element,

	// Statements
	Block,
	Empty_Statement,
	Variable_Statement,
	Expression_Statement,
	If_Statement,
	Do_Statement,
	While_Statement,
	For_Statement,
	For_In_Statement,
	For_Of_Statement,
	Continue_Statement,
	Break_Statement,
	Return_Statement,
	With_Statement,
	Switch_Statement,
	Labeled_Statement,
	Throw_Statement,
	Try_Statement,
	Debugger_Statement,
	Variable_Declaration,
	Variable_Declaration_List,
	Function_Declaration,
	Class_Declaration,
	Interface_Declaration,
	Type_Alias_Declaration,
	Enum_Declaration,
	Module_Declaration,
	Module_Block,
	Case_Block,
	Namespace_Export_Declaration,
	Import_Equals_Declaration,
	Import_Declaration,
	Import_Clause,
	Namespace_Import,
	Named_Imports,
	Import_Specifier,
	Export_Assignment,
	Export_Declaration,
	Named_Exports,
	Namespace_Export,
	Export_Specifier,
	Missing_Declaration,

	// Module references
	External_Module_Reference,

	// JSX
	Jsx_Element,
	Jsx_Self_Closing_Element,
	Jsx_Opening_Element,
	Jsx_Closing_Element,
	Jsx_Fragment,
	Jsx_Opening_Fragment,
	Jsx_Closing_Fragment,
	Jsx_Attribute,
	Jsx_Attributes,
	Jsx_Spread_Attribute,
	Jsx_Expression,
	Jsx_Namespaced_Name,

	// Clauses
	Case_Clause,
	Default_Clause,
	Heritage_Clause,
	Catch_Clause,
	Import_Attributes,
	Import_Attribute,

	// Property assignments
	Property_Assignment,
	Shorthand_Property_Assignment,
	Spread_Assignment,

	// Enum
	Enum_Member,

	// Top level
	Source_File,

	// JSDoc-style types (only produced in error recovery / tuple `T?`)
	JSDoc_All_Type,
	JSDoc_Unknown_Type,
	JSDoc_Nullable_Type,
	JSDoc_Non_Nullable_Type,
	JSDoc_Optional_Type,
	JSDoc_Function_Type,
	JSDoc_Variadic_Type,
	JSDoc_Namepath_Type,

	// JSDoc comments
	JSDoc,
	JSDoc_Type_Expression,
	JSDoc_Name_Reference,
	JSDoc_Member_Name,
	JSDoc_Type_Literal,
	JSDoc_Signature,
	JSDoc_Link,
	JSDoc_Link_Code,
	JSDoc_Link_Plain,
	JSDoc_Unknown_Tag,
	JSDoc_Augments_Tag,
	JSDoc_Implements_Tag,
	JSDoc_Author_Tag,
	JSDoc_Deprecated_Tag,
	JSDoc_Class_Tag,
	JSDoc_Public_Tag,
	JSDoc_Private_Tag,
	JSDoc_Protected_Tag,
	JSDoc_Readonly_Tag,
	JSDoc_Override_Tag,
	JSDoc_Callback_Tag,
	JSDoc_Overload_Tag,
	JSDoc_Enum_Tag,
	JSDoc_Parameter_Tag,
	JSDoc_Return_Tag,
	JSDoc_This_Tag,
	JSDoc_Type_Tag,
	JSDoc_Template_Tag,
	JSDoc_Typedef_Tag,
	JSDoc_See_Tag,
	JSDoc_Property_Tag,
	JSDoc_Throws_Tag,
	JSDoc_Satisfies_Tag,
	JSDoc_Import_Tag,

	// Transformation nodes (synthesized by transforms only)
	Not_Emitted_Statement,
	Not_Emitted_Type_Element,
	Partially_Emitted_Expression, // Single
	Comma_List_Expression,        // List_Node
	Synthetic_Reference_Expression, // Pair (expression, this_arg)
	Syntax_List,                  // List_Node: several nodes returned by a transform visitor
}

FIRST_TRIVIA_TOKEN       :: Kind.Single_Line_Comment_Trivia
LAST_TRIVIA_TOKEN        :: Kind.Conflict_Marker_Trivia
FIRST_LITERAL_TOKEN      :: Kind.Numeric_Literal
LAST_LITERAL_TOKEN       :: Kind.No_Substitution_Template_Literal
FIRST_TEMPLATE_TOKEN     :: Kind.No_Substitution_Template_Literal
LAST_TEMPLATE_TOKEN      :: Kind.Template_Tail
FIRST_PUNCTUATION        :: Kind.Open_Brace_Token
LAST_PUNCTUATION         :: Kind.Caret_Equals_Token
FIRST_ASSIGNMENT         :: Kind.Equals_Token
LAST_ASSIGNMENT          :: Kind.Caret_Equals_Token
FIRST_COMPOUND_ASSIGNMENT :: Kind.Plus_Equals_Token
LAST_COMPOUND_ASSIGNMENT :: Kind.Caret_Equals_Token
FIRST_RESERVED_WORD      :: Kind.Break_Keyword
LAST_RESERVED_WORD       :: Kind.With_Keyword
FIRST_KEYWORD            :: Kind.Break_Keyword
LAST_KEYWORD             :: Kind.Defer_Keyword
FIRST_FUTURE_RESERVED_WORD :: Kind.Implements_Keyword
LAST_FUTURE_RESERVED_WORD  :: Kind.Yield_Keyword
FIRST_CONTEXTUAL_KEYWORD :: Kind.Abstract_Keyword
LAST_CONTEXTUAL_KEYWORD  :: Kind.Defer_Keyword
FIRST_NODE               :: Kind.Qualified_Name
FIRST_TYPE_NODE          :: Kind.Type_Predicate
LAST_TYPE_NODE           :: Kind.Import_Type

is_trivia :: proc "contextless" (k: Kind) -> bool {
	return k >= FIRST_TRIVIA_TOKEN && k <= LAST_TRIVIA_TOKEN
}

is_keyword :: proc "contextless" (k: Kind) -> bool {
	return k >= FIRST_KEYWORD && k <= LAST_KEYWORD
}

is_reserved_word :: proc "contextless" (k: Kind) -> bool {
	return k >= FIRST_RESERVED_WORD && k <= LAST_RESERVED_WORD
}

is_contextual_keyword :: proc "contextless" (k: Kind) -> bool {
	return k >= FIRST_CONTEXTUAL_KEYWORD && k <= LAST_CONTEXTUAL_KEYWORD
}

is_punctuation :: proc "contextless" (k: Kind) -> bool {
	return k >= FIRST_PUNCTUATION && k <= LAST_PUNCTUATION
}

is_assignment_operator :: proc "contextless" (k: Kind) -> bool {
	return k >= FIRST_ASSIGNMENT && k <= LAST_ASSIGNMENT
}

is_literal :: proc "contextless" (k: Kind) -> bool {
	return k >= FIRST_LITERAL_TOKEN && k <= LAST_LITERAL_TOKEN
}

is_template_literal_token :: proc "contextless" (k: Kind) -> bool {
	return k >= FIRST_TEMPLATE_TOKEN && k <= LAST_TEMPLATE_TOKEN
}

// Identifier or any keyword: what TypeScript calls `tokenIsIdentifierOrKeyword`.
// Matches TypeScript's `tokenIsIdentifierOrKeyword`, which (because of the
// enum layout) also accepts Private_Identifier.
is_identifier_or_keyword :: proc "contextless" (k: Kind) -> bool {
	return k >= .Identifier && k <= LAST_KEYWORD
}

// keyword_from_text returns the keyword kind for `text`, if it is one.
keyword_from_text :: proc "contextless" (text: string) -> (Kind, bool) {
	switch text {
	case "abstract":    return .Abstract_Keyword, true
	case "accessor":    return .Accessor_Keyword, true
	case "any":         return .Any_Keyword, true
	case "as":          return .As_Keyword, true
	case "asserts":     return .Asserts_Keyword, true
	case "assert":      return .Assert_Keyword, true
	case "bigint":      return .Big_Int_Keyword, true
	case "boolean":     return .Boolean_Keyword, true
	case "break":       return .Break_Keyword, true
	case "case":        return .Case_Keyword, true
	case "catch":       return .Catch_Keyword, true
	case "class":       return .Class_Keyword, true
	case "continue":    return .Continue_Keyword, true
	case "const":       return .Const_Keyword, true
	case "constructor": return .Constructor_Keyword, true
	case "debugger":    return .Debugger_Keyword, true
	case "declare":     return .Declare_Keyword, true
	case "default":     return .Default_Keyword, true
	case "defer":       return .Defer_Keyword, true
	case "delete":      return .Delete_Keyword, true
	case "do":          return .Do_Keyword, true
	case "else":        return .Else_Keyword, true
	case "enum":        return .Enum_Keyword, true
	case "export":      return .Export_Keyword, true
	case "extends":     return .Extends_Keyword, true
	case "false":       return .False_Keyword, true
	case "finally":     return .Finally_Keyword, true
	case "for":         return .For_Keyword, true
	case "from":        return .From_Keyword, true
	case "function":    return .Function_Keyword, true
	case "get":         return .Get_Keyword, true
	case "if":          return .If_Keyword, true
	case "implements":  return .Implements_Keyword, true
	case "import":      return .Import_Keyword, true
	case "in":          return .In_Keyword, true
	case "infer":       return .Infer_Keyword, true
	case "instanceof":  return .Instance_Of_Keyword, true
	case "interface":   return .Interface_Keyword, true
	case "intrinsic":   return .Intrinsic_Keyword, true
	case "is":          return .Is_Keyword, true
	case "keyof":       return .Key_Of_Keyword, true
	case "let":         return .Let_Keyword, true
	case "module":      return .Module_Keyword, true
	case "namespace":   return .Namespace_Keyword, true
	case "never":       return .Never_Keyword, true
	case "new":         return .New_Keyword, true
	case "null":        return .Null_Keyword, true
	case "number":      return .Number_Keyword, true
	case "object":      return .Object_Keyword, true
	case "package":     return .Package_Keyword, true
	case "private":     return .Private_Keyword, true
	case "protected":   return .Protected_Keyword, true
	case "public":      return .Public_Keyword, true
	case "override":    return .Override_Keyword, true
	case "out":         return .Out_Keyword, true
	case "readonly":    return .Readonly_Keyword, true
	case "require":     return .Require_Keyword, true
	case "global":      return .Global_Keyword, true
	case "return":      return .Return_Keyword, true
	case "satisfies":   return .Satisfies_Keyword, true
	case "set":         return .Set_Keyword, true
	case "static":      return .Static_Keyword, true
	case "string":      return .String_Keyword, true
	case "super":       return .Super_Keyword, true
	case "switch":      return .Switch_Keyword, true
	case "symbol":      return .Symbol_Keyword, true
	case "this":        return .This_Keyword, true
	case "throw":       return .Throw_Keyword, true
	case "true":        return .True_Keyword, true
	case "try":         return .Try_Keyword, true
	case "type":        return .Type_Keyword, true
	case "typeof":      return .Type_Of_Keyword, true
	case "undefined":   return .Undefined_Keyword, true
	case "unique":      return .Unique_Keyword, true
	case "unknown":     return .Unknown_Keyword, true
	case "using":       return .Using_Keyword, true
	case "var":         return .Var_Keyword, true
	case "void":        return .Void_Keyword, true
	case "while":       return .While_Keyword, true
	case "with":        return .With_Keyword, true
	case "yield":       return .Yield_Keyword, true
	case "async":       return .Async_Keyword, true
	case "await":       return .Await_Keyword, true
	case "of":          return .Of_Keyword, true
	}
	return .Unknown, false
}

// token_text returns the fixed source text of a punctuation or keyword token,
// or "" for tokens whose text varies (identifiers, literals, trivia).
token_text :: proc "contextless" (k: Kind) -> string {
	#partial switch k {
	case .Open_Brace_Token:      return "{"
	case .Close_Brace_Token:     return "}"
	case .Open_Paren_Token:      return "("
	case .Close_Paren_Token:     return ")"
	case .Open_Bracket_Token:    return "["
	case .Close_Bracket_Token:   return "]"
	case .Dot_Token:             return "."
	case .Dot_Dot_Dot_Token:     return "..."
	case .Semicolon_Token:       return ";"
	case .Comma_Token:           return ","
	case .Question_Dot_Token:    return "?."
	case .Less_Than_Token:       return "<"
	case .Less_Than_Slash_Token: return "</"
	case .Greater_Than_Token:    return ">"
	case .Less_Than_Equals_Token:    return "<="
	case .Greater_Than_Equals_Token: return ">="
	case .Equals_Equals_Token:       return "=="
	case .Exclamation_Equals_Token:  return "!="
	case .Equals_Equals_Equals_Token:      return "==="
	case .Exclamation_Equals_Equals_Token: return "!=="
	case .Equals_Greater_Than_Token: return "=>"
	case .Plus_Token:            return "+"
	case .Minus_Token:           return "-"
	case .Asterisk_Token:        return "*"
	case .Asterisk_Asterisk_Token: return "**"
	case .Slash_Token:           return "/"
	case .Percent_Token:         return "%"
	case .Plus_Plus_Token:       return "++"
	case .Minus_Minus_Token:     return "--"
	case .Less_Than_Less_Than_Token:       return "<<"
	case .Greater_Than_Greater_Than_Token: return ">>"
	case .Greater_Than_Greater_Than_Greater_Than_Token: return ">>>"
	case .Ampersand_Token:       return "&"
	case .Bar_Token:             return "|"
	case .Caret_Token:           return "^"
	case .Exclamation_Token:     return "!"
	case .Tilde_Token:           return "~"
	case .Ampersand_Ampersand_Token: return "&&"
	case .Bar_Bar_Token:         return "||"
	case .Question_Token:        return "?"
	case .Colon_Token:           return ":"
	case .At_Token:              return "@"
	case .Question_Question_Token: return "??"
	case .Backtick_Token:        return "`"
	case .Hash_Token:            return "#"
	case .Equals_Token:          return "="
	case .Plus_Equals_Token:     return "+="
	case .Minus_Equals_Token:    return "-="
	case .Asterisk_Equals_Token: return "*="
	case .Asterisk_Asterisk_Equals_Token: return "**="
	case .Slash_Equals_Token:    return "/="
	case .Percent_Equals_Token:  return "%="
	case .Less_Than_Less_Than_Equals_Token:       return "<<="
	case .Greater_Than_Greater_Than_Equals_Token: return ">>="
	case .Greater_Than_Greater_Than_Greater_Than_Equals_Token: return ">>>="
	case .Ampersand_Equals_Token: return "&="
	case .Bar_Equals_Token:      return "|="
	case .Bar_Bar_Equals_Token:  return "||="
	case .Ampersand_Ampersand_Equals_Token: return "&&="
	case .Question_Question_Equals_Token:   return "??="
	case .Caret_Equals_Token:    return "^="

	case .Break_Keyword:       return "break"
	case .Case_Keyword:        return "case"
	case .Catch_Keyword:       return "catch"
	case .Class_Keyword:       return "class"
	case .Const_Keyword:       return "const"
	case .Continue_Keyword:    return "continue"
	case .Debugger_Keyword:    return "debugger"
	case .Default_Keyword:     return "default"
	case .Delete_Keyword:      return "delete"
	case .Do_Keyword:          return "do"
	case .Else_Keyword:        return "else"
	case .Enum_Keyword:        return "enum"
	case .Export_Keyword:      return "export"
	case .Extends_Keyword:     return "extends"
	case .False_Keyword:       return "false"
	case .Finally_Keyword:     return "finally"
	case .For_Keyword:         return "for"
	case .Function_Keyword:    return "function"
	case .If_Keyword:          return "if"
	case .Import_Keyword:      return "import"
	case .In_Keyword:          return "in"
	case .Instance_Of_Keyword: return "instanceof"
	case .New_Keyword:         return "new"
	case .Null_Keyword:        return "null"
	case .Return_Keyword:      return "return"
	case .Super_Keyword:       return "super"
	case .Switch_Keyword:      return "switch"
	case .This_Keyword:        return "this"
	case .Throw_Keyword:       return "throw"
	case .True_Keyword:        return "true"
	case .Try_Keyword:         return "try"
	case .Type_Of_Keyword:     return "typeof"
	case .Var_Keyword:         return "var"
	case .Void_Keyword:        return "void"
	case .While_Keyword:       return "while"
	case .With_Keyword:        return "with"
	case .Implements_Keyword:  return "implements"
	case .Interface_Keyword:   return "interface"
	case .Let_Keyword:         return "let"
	case .Package_Keyword:     return "package"
	case .Private_Keyword:     return "private"
	case .Protected_Keyword:   return "protected"
	case .Public_Keyword:      return "public"
	case .Static_Keyword:      return "static"
	case .Yield_Keyword:       return "yield"
	case .Abstract_Keyword:    return "abstract"
	case .Accessor_Keyword:    return "accessor"
	case .As_Keyword:          return "as"
	case .Asserts_Keyword:     return "asserts"
	case .Assert_Keyword:      return "assert"
	case .Any_Keyword:         return "any"
	case .Async_Keyword:       return "async"
	case .Await_Keyword:       return "await"
	case .Boolean_Keyword:     return "boolean"
	case .Constructor_Keyword: return "constructor"
	case .Declare_Keyword:     return "declare"
	case .Get_Keyword:         return "get"
	case .Infer_Keyword:       return "infer"
	case .Intrinsic_Keyword:   return "intrinsic"
	case .Is_Keyword:          return "is"
	case .Key_Of_Keyword:      return "keyof"
	case .Module_Keyword:      return "module"
	case .Namespace_Keyword:   return "namespace"
	case .Never_Keyword:       return "never"
	case .Out_Keyword:         return "out"
	case .Readonly_Keyword:    return "readonly"
	case .Require_Keyword:     return "require"
	case .Number_Keyword:      return "number"
	case .Object_Keyword:      return "object"
	case .Satisfies_Keyword:   return "satisfies"
	case .Set_Keyword:         return "set"
	case .String_Keyword:      return "string"
	case .Symbol_Keyword:      return "symbol"
	case .Type_Keyword:        return "type"
	case .Undefined_Keyword:   return "undefined"
	case .Unique_Keyword:      return "unique"
	case .Unknown_Keyword:     return "unknown"
	case .Using_Keyword:       return "using"
	case .From_Keyword:        return "from"
	case .Global_Keyword:      return "global"
	case .Big_Int_Keyword:     return "bigint"
	case .Override_Keyword:    return "override"
	case .Of_Keyword:          return "of"
	case .Defer_Keyword:       return "defer"
	}
	return ""
}
