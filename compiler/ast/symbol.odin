package ast

import "core:mem"

// Symbol_Flag mirrors TypeScript's SymbolFlags bit for bit.
Symbol_Flag :: enum u8 {
	Function_Scoped_Variable, // var or parameter
	Block_Scoped_Variable,    // let or const
	Property,
	Enum_Member,
	Function,
	Class,
	Interface,
	Const_Enum,
	Regular_Enum,
	Value_Module,     // instantiated module
	Namespace_Module, // uninstantiated module
	Type_Literal,
	Object_Literal,
	Method,
	Constructor,
	Get_Accessor,
	Set_Accessor,
	Signature,
	Type_Parameter,
	Type_Alias,
	Export_Value,
	Alias,
	Prototype,
	Export_Star,
	Optional,
	Transient,
	Assignment,
	Module_Exports,
}
Symbol_Flags :: bit_set[Symbol_Flag; u32]

SYMBOL_ALL :: Symbol_Flags{
	.Function_Scoped_Variable, .Block_Scoped_Variable, .Property, .Enum_Member, .Function, .Class,
	.Interface, .Const_Enum, .Regular_Enum, .Value_Module, .Namespace_Module, .Type_Literal,
	.Object_Literal, .Method, .Constructor, .Get_Accessor, .Set_Accessor, .Signature,
	.Type_Parameter, .Type_Alias, .Export_Value, .Alias, .Prototype, .Export_Star, .Optional,
	.Transient, .Assignment, .Module_Exports,
}

SYMBOL_ENUM :: Symbol_Flags{.Regular_Enum, .Const_Enum}
SYMBOL_VARIABLE :: Symbol_Flags{.Function_Scoped_Variable, .Block_Scoped_Variable}
SYMBOL_VALUE :: SYMBOL_VARIABLE + Symbol_Flags{
	.Property, .Enum_Member, .Object_Literal, .Function, .Class, .Value_Module, .Method,
	.Get_Accessor, .Set_Accessor,
} + SYMBOL_ENUM
SYMBOL_TYPE :: Symbol_Flags{.Class, .Interface, .Enum_Member, .Type_Literal, .Type_Parameter, .Type_Alias} + SYMBOL_ENUM
SYMBOL_NAMESPACE :: Symbol_Flags{.Value_Module, .Namespace_Module} + SYMBOL_ENUM
SYMBOL_MODULE :: Symbol_Flags{.Value_Module, .Namespace_Module}
SYMBOL_ACCESSOR :: Symbol_Flags{.Get_Accessor, .Set_Accessor}

FUNCTION_SCOPED_VARIABLE_EXCLUDES :: SYMBOL_VALUE - {.Function_Scoped_Variable}
BLOCK_SCOPED_VARIABLE_EXCLUDES :: SYMBOL_VALUE
PARAMETER_EXCLUDES :: SYMBOL_VALUE
PROPERTY_EXCLUDES :: Symbol_Flags{}
ENUM_MEMBER_EXCLUDES :: SYMBOL_VALUE + SYMBOL_TYPE
FUNCTION_EXCLUDES :: SYMBOL_VALUE - {.Function, .Value_Module, .Class}
CLASS_EXCLUDES :: (SYMBOL_VALUE + SYMBOL_TYPE) - {.Value_Module, .Interface, .Function}
INTERFACE_EXCLUDES :: SYMBOL_TYPE - {.Interface, .Class}
REGULAR_ENUM_EXCLUDES :: (SYMBOL_VALUE + SYMBOL_TYPE) - {.Regular_Enum, .Value_Module}
CONST_ENUM_EXCLUDES :: (SYMBOL_VALUE + SYMBOL_TYPE) - {.Const_Enum}
VALUE_MODULE_EXCLUDES :: SYMBOL_VALUE - {.Function, .Class, .Regular_Enum, .Value_Module}
NAMESPACE_MODULE_EXCLUDES :: Symbol_Flags{}
METHOD_EXCLUDES :: SYMBOL_VALUE - {.Method}
GET_ACCESSOR_EXCLUDES :: SYMBOL_VALUE - {.Set_Accessor}
SET_ACCESSOR_EXCLUDES :: SYMBOL_VALUE - {.Get_Accessor}
ACCESSOR_EXCLUDES :: SYMBOL_VALUE - SYMBOL_ACCESSOR
TYPE_PARAMETER_EXCLUDES :: SYMBOL_TYPE - {.Type_Parameter}
TYPE_ALIAS_EXCLUDES :: SYMBOL_TYPE
ALIAS_EXCLUDES :: Symbol_Flags{.Alias}

SYMBOL_MODULE_MEMBER :: SYMBOL_VARIABLE + Symbol_Flags{.Function, .Class, .Interface, .Type_Alias, .Alias} + SYMBOL_ENUM + SYMBOL_MODULE
SYMBOL_EXPORT_HAS_LOCAL :: Symbol_Flags{.Function, .Class, .Value_Module} + SYMBOL_ENUM
SYMBOL_BLOCK_SCOPED :: Symbol_Flags{.Block_Scoped_Variable, .Class} + SYMBOL_ENUM
SYMBOL_PROPERTY_OR_ACCESSOR :: Symbol_Flags{.Property} + SYMBOL_ACCESSOR
SYMBOL_CLASS_MEMBER :: Symbol_Flags{.Method, .Property} + SYMBOL_ACCESSOR
SYMBOL_EXPORT_SUPPORTS_DEFAULT_MODIFIER :: Symbol_Flags{.Class, .Function, .Interface}
SYMBOL_CLASSIFIABLE :: Symbol_Flags{.Class, .Type_Alias, .Interface, .Type_Parameter, .Alias} + SYMBOL_ENUM + SYMBOL_MODULE
SYMBOL_LATE_BINDING_CONTAINER :: Symbol_Flags{.Class, .Interface, .Type_Literal, .Object_Literal, .Function}

// Internal symbol names (TypeScript's InternalSymbolName).
NAME_CALL :: "__call"
NAME_CONSTRUCTOR :: "__constructor"
NAME_NEW :: "__new"
NAME_INDEX :: "__index"
NAME_EXPORT_STAR :: "__export"
NAME_GLOBAL :: "__global"
NAME_MISSING :: "__missing"
NAME_TYPE :: "__type"
NAME_OBJECT :: "__object"
NAME_JSX_ATTRIBUTES :: "__jsxAttributes"
NAME_CLASS :: "__class"
NAME_FUNCTION :: "__function"
NAME_COMPUTED :: "__computed"
NAME_RESOLVING :: "__resolving__"
NAME_EXPORT_EQUALS :: "export="
NAME_DEFAULT :: "default"
NAME_THIS :: "this"
NAME_INSTANTIATION_EXPRESSION :: "__instantiationExpression"
NAME_IMPORT_ATTRIBUTES :: "__importAttributes"

Symbol :: struct {
	flags:                    Symbol_Flags,
	escaped_name:             string,
	declarations:             [dynamic]^Node,
	value_declaration:        ^Node,
	members:                  ^Symbol_Table,
	exports:                  ^Symbol_Table,
	global_exports:           ^Symbol_Table,
	id:                       u32,
	merge_id:                 u32,
	parent:                   ^Symbol,
	export_symbol:            ^Symbol,
	const_enum_only_module:   Maybe(bool),
	is_referenced:            Symbol_Flags,
	last_assignment_pos:      int,
	is_replaceable_by_method: bool,
	// detected late-bound assignment declarations, keyed by node id
	assignment_declaration_members: ^map[u32]^Node,
	// set by the checker
	check_flags: u32,    // CheckFlags of a transient symbol
	links:       rawptr, // checker's Symbol_Links
}

// Symbol_Table is an insertion-ordered map from escaped name to symbol, so
// iteration order matches TypeScript's Map.
Symbol_Table :: struct {
	index:     map[string]int,
	names:     [dynamic]string,
	symbols:   [dynamic]^Symbol,
	allocator: mem.Allocator,
}

symbol_table_make :: proc(allocator: mem.Allocator) -> ^Symbol_Table {
	t := new(Symbol_Table, allocator)
	t.allocator = allocator
	t.index = make(map[string]int, allocator)
	t.names = make([dynamic]string, allocator)
	t.symbols = make([dynamic]^Symbol, allocator)
	return t
}

symbol_table_get :: proc(t: ^Symbol_Table, name: string) -> ^Symbol {
	if t == nil { return nil }
	if i, ok := t.index[name]; ok { return t.symbols[i] }
	return nil
}

symbol_table_has :: proc(t: ^Symbol_Table, name: string) -> bool {
	if t == nil { return false }
	return name in t.index
}

// symbol_table_set adds or replaces; a replaced entry keeps its position.
symbol_table_set :: proc(t: ^Symbol_Table, name: string, s: ^Symbol) {
	if i, ok := t.index[name]; ok {
		t.symbols[i] = s
		return
	}
	t.index[name] = len(t.symbols)
	append(&t.names, name)
	append(&t.symbols, s)
}

symbol_table_delete :: proc(t: ^Symbol_Table, name: string) {
	i, ok := t.index[name]
	if !ok { return }
	ordered_remove(&t.names, i)
	ordered_remove(&t.symbols, i)
	delete_key(&t.index, name)
	for j in i ..< len(t.names) { t.index[t.names[j]] = j }
}

symbol_table_len :: proc(t: ^Symbol_Table) -> int {
	return t == nil ? 0 : len(t.symbols)
}

// escape_leading_underscores: names starting with "__" get one more "_",
// so they cannot collide with internal symbol names.
escape_leading_underscores :: proc(text: string, allocator := context.allocator) -> string {
	if len(text) >= 2 && text[0] == '_' && text[1] == '_' {
		b := make([]u8, len(text) + 1, allocator)
		b[0] = '_'
		copy(b[1:], text)
		return string(b)
	}
	return text
}

unescape_leading_underscores :: proc(name: string) -> string {
	if len(name) >= 3 && name[0] == '_' && name[1] == '_' && name[2] == '_' {
		return name[1:]
	}
	return name
}

// symbol_name: the display name of a symbol (TypeScript's symbolName for
// non-transient symbols).
symbol_name :: proc(s: ^Symbol) -> string {
	return unescape_leading_underscores(s.escaped_name)
}
