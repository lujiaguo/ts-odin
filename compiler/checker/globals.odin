package checker

// Global types (checker.ts getTypeOfGlobalSymbol .. createArrayType).

import "../ast"
import diag "../diagnostics"

get_type_of_global_symbol :: proc(c: ^Checker, symbol: ^Symbol, arity: int) -> ^Type {
	get_type_declaration :: proc(symbol: ^Symbol) -> ^Node {
		for declaration in symbol.declarations {
			#partial switch declaration.kind {
			case .Class_Declaration, .Interface_Declaration, .Enum_Declaration:
				return declaration
			}
		}
		return nil
	}
	if symbol == nil {
		return arity > 0 ? c.empty_generic_type : c.empty_object_type
	}
	type := get_declared_type_of_symbol(c, symbol)
	if type.flags & TF_Object == 0 {
		error(c, get_type_declaration(symbol), diag.Global_type_0_must_be_a_class_or_interface_type, ast.symbol_name(symbol))
		return arity > 0 ? c.empty_generic_type : c.empty_object_type
	}
	n := 0
	if it, ok := type.data.(Interface_Data); ok { n = len(it.type_parameters) }
	if n != arity {
		error(c, get_type_declaration(symbol), diag.Global_type_0_must_have_1_type_parameter_s, ast.symbol_name(symbol), itoa(arity))
		return arity > 0 ? c.empty_generic_type : c.empty_object_type
	}
	return type
}

get_global_value_symbol :: proc(c: ^Checker, name: string, report_errors: bool) -> ^Symbol {
	return get_global_symbol(c, name, ast.SYMBOL_VALUE, report_errors ? diag.Cannot_find_global_value_0 : nil)
}

get_global_type_symbol :: proc(c: ^Checker, name: string, report_errors: bool) -> ^Symbol {
	return get_global_symbol(c, name, ast.SYMBOL_TYPE, report_errors ? diag.Cannot_find_global_type_0 : nil)
}

get_global_type_alias_symbol :: proc(c: ^Checker, name: string, arity: int, report_errors: bool) -> ^Symbol {
	symbol := get_global_symbol(c, name, ast.SYMBOL_TYPE, report_errors ? diag.Cannot_find_global_type_0 : nil)
	if symbol != nil {
		get_declared_type_of_symbol(c, symbol)
		if len(get_symbol_links(c, symbol).type_parameters) != arity {
			decl: ^Node
			for d in symbol.declarations { if d.kind == .Type_Alias_Declaration { decl = d; break } }
			error(c, decl, diag.Global_type_0_must_have_1_type_parameter_s, ast.symbol_name(symbol), itoa(arity))
			return nil
		}
	}
	return symbol
}

get_global_symbol :: proc(c: ^Checker, name: string, meaning: Symbol_Flags, diagnostic: Maybe(Message)) -> ^Symbol {
	return resolve_name(c, nil, name, meaning, diagnostic, false, false)
}

get_global_type :: proc(c: ^Checker, name: string, arity: int, report_errors: bool) -> ^Type {
	symbol := get_global_type_symbol(c, name, report_errors)
	return symbol != nil || report_errors ? get_type_of_global_symbol(c, symbol, arity) : nil
}

get_global_builtin_types :: proc(c: ^Checker, type_names: []string, arity: int) -> []^Type {
	types := make([dynamic]^Type, c.allocator)
	for type_name in type_names {
		if t := get_global_type(c, type_name, arity, false); t != nil { append(&types, t) }
	}
	return types[:]
}

// deferred_global_type: TS `deferredX ||= getGlobalType(name, arity, reportErrors)`,
// falling back to `fallback` when not found.
@(private = "file")
deferred_global_type :: proc(c: ^Checker, name: string, arity: int, report_errors: bool, fallback: ^Type) -> ^Type {
	t := c.deferred_global_types[name]
	if t == nil {
		t = get_global_type(c, name, arity, report_errors)
		if t != nil { c.deferred_global_types[name] = t }
	}
	return t != nil ? t : fallback
}

get_global_typed_property_descriptor_type :: proc(c: ^Checker) -> ^Type {
	return deferred_global_type(c, "TypedPropertyDescriptor", 1, true, c.empty_generic_type)
}
get_global_template_strings_array_type :: proc(c: ^Checker) -> ^Type {
	return deferred_global_type(c, "TemplateStringsArray", 0, true, c.empty_object_type)
}
get_global_import_meta_type :: proc(c: ^Checker) -> ^Type {
	return deferred_global_type(c, "ImportMeta", 0, true, c.empty_object_type)
}

get_global_import_meta_expression_type :: proc(c: ^Checker) -> ^Type {
	key :: "#ImportMetaExpression"
	if t, ok := c.deferred_global_types[key]; ok { return t }
	symbol := create_symbol(c, {}, "ImportMetaExpression")
	import_meta_type := get_global_import_meta_type(c)
	meta_property_symbol := create_symbol(c, {.Property}, "meta", CF_Readonly)
	meta_property_symbol.parent = symbol
	get_symbol_links(c, meta_property_symbol).type = import_meta_type
	members := symbol_table_from(c, {meta_property_symbol})
	symbol.members = members
	t := create_anonymous_type(c, symbol, members, nil, nil, nil)
	c.deferred_global_types[key] = t
	return t
}

get_global_import_call_options_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "ImportCallOptions", 0, report_errors, c.empty_object_type)
}
get_global_import_attributes_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "ImportAttributes", 0, report_errors, c.empty_object_type)
}

@(private = "file")
deferred_global_symbol :: proc(c: ^Checker, key: string, s: ^Symbol) -> ^Symbol {
	if s != nil { c.deferred_global_symbols[key] = s }
	return s
}

get_global_es_symbol_constructor_symbol :: proc(c: ^Checker, report_errors: bool) -> ^Symbol {
	if s := c.deferred_global_symbols["v:Symbol"]; s != nil { return s }
	return deferred_global_symbol(c, "v:Symbol", get_global_value_symbol(c, "Symbol", report_errors))
}
get_global_es_symbol_constructor_type_symbol :: proc(c: ^Checker, report_errors: bool) -> ^Symbol {
	if s := c.deferred_global_symbols["t:SymbolConstructor"]; s != nil { return s }
	return deferred_global_symbol(c, "t:SymbolConstructor", get_global_type_symbol(c, "SymbolConstructor", report_errors))
}
get_global_es_symbol_type :: proc(c: ^Checker) -> ^Type {
	return deferred_global_type(c, "Symbol", 0, false, c.empty_object_type)
}
get_global_promise_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "Promise", 1, report_errors, c.empty_generic_type)
}
get_global_promise_like_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "PromiseLike", 1, report_errors, c.empty_generic_type)
}
get_global_promise_constructor_symbol :: proc(c: ^Checker, report_errors: bool) -> ^Symbol {
	if s := c.deferred_global_symbols["v:Promise"]; s != nil { return s }
	return deferred_global_symbol(c, "v:Promise", get_global_value_symbol(c, "Promise", report_errors))
}
get_global_promise_constructor_like_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "PromiseConstructorLike", 0, report_errors, c.empty_object_type)
}
get_global_async_iterable_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "AsyncIterable", 3, report_errors, c.empty_generic_type)
}
get_global_async_iterator_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "AsyncIterator", 3, report_errors, c.empty_generic_type)
}
get_global_async_iterable_iterator_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "AsyncIterableIterator", 3, report_errors, c.empty_generic_type)
}
get_global_async_iterator_object_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "AsyncIteratorObject", 3, report_errors, c.empty_generic_type)
}
get_global_async_generator_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "AsyncGenerator", 3, report_errors, c.empty_generic_type)
}
get_global_iterable_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "Iterable", 3, report_errors, c.empty_generic_type)
}
get_global_iterator_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "Iterator", 3, report_errors, c.empty_generic_type)
}
get_global_iterable_iterator_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "IterableIterator", 3, report_errors, c.empty_generic_type)
}
get_builtin_iterator_return_type :: proc(c: ^Checker) -> ^Type {
	return c.strict_builtin_iterator_return ? c.undefined_type : c.any_type
}
get_global_iterator_object_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "IteratorObject", 3, report_errors, c.empty_generic_type)
}
get_global_generator_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "Generator", 3, report_errors, c.empty_generic_type)
}
get_global_iterator_yield_result_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "IteratorYieldResult", 1, report_errors, c.empty_generic_type)
}
get_global_iterator_return_result_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "IteratorReturnResult", 1, report_errors, c.empty_generic_type)
}
get_global_disposable_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "Disposable", 0, report_errors, c.empty_object_type)
}
get_global_async_disposable_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "AsyncDisposable", 0, report_errors, c.empty_object_type)
}

get_global_builtin_iterator_types :: proc(c: ^Checker) -> []^Type {
	@(static) cached: []^Type
	@(static) cached_for: ^Checker
	if cached_for != c {
		cached = get_global_builtin_types(c, {"ArrayIterator", "MapIterator", "SetIterator", "StringIterator"}, 1)
		cached_for = c
	}
	return cached
}

get_global_builtin_async_iterator_types :: proc(c: ^Checker) -> []^Type {
	@(static) cached: []^Type
	@(static) cached_for: ^Checker
	if cached_for != c {
		cached = get_global_builtin_types(c, {"ReadableStreamAsyncIterator"}, 1)
		cached_for = c
	}
	return cached
}

get_global_type_or_undefined :: proc(c: ^Checker, name: string, arity := 0) -> ^Type {
	symbol := get_global_symbol(c, name, ast.SYMBOL_TYPE, nil)
	return symbol != nil ? get_type_of_global_symbol(c, symbol, arity) : nil
}

@(private = "file")
deferred_global_alias :: proc(c: ^Checker, name: string, arity: int, report_errors: bool, cache_unknown: bool) -> ^Symbol {
	key := concat("a:", name)
	s := c.deferred_global_symbols[key]
	if s == nil {
		s = get_global_type_alias_symbol(c, name, arity, report_errors)
		if s == nil && cache_unknown { s = c.unknown_symbol }
		if s != nil { c.deferred_global_symbols[key] = s }
	}
	return s == c.unknown_symbol ? nil : s
}

get_global_extract_symbol :: proc(c: ^Checker) -> ^Symbol { return deferred_global_alias(c, "Extract", 2, true, true) }
get_global_omit_symbol :: proc(c: ^Checker) -> ^Symbol { return deferred_global_alias(c, "Omit", 2, true, true) }
get_global_awaited_symbol :: proc(c: ^Checker, report_errors: bool) -> ^Symbol { return deferred_global_alias(c, "Awaited", 1, report_errors, report_errors) }
get_global_record_symbol :: proc(c: ^Checker) -> ^Symbol { return deferred_global_alias(c, "Record", 2, true, true) }

get_global_big_int_type :: proc(c: ^Checker) -> ^Type {
	return deferred_global_type(c, "BigInt", 0, false, c.empty_object_type)
}
get_global_class_decorator_context_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "ClassDecoratorContext", 1, report_errors, c.empty_generic_type)
}
get_global_class_method_decorator_context_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "ClassMethodDecoratorContext", 2, report_errors, c.empty_generic_type)
}
get_global_class_getter_decorator_context_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "ClassGetterDecoratorContext", 2, report_errors, c.empty_generic_type)
}
get_global_class_setter_decorator_context_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "ClassSetterDecoratorContext", 2, report_errors, c.empty_generic_type)
}
get_global_class_accessor_decorator_context_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "ClassAccessorDecoratorContext", 2, report_errors, c.empty_generic_type)
}
get_global_class_accessor_decorator_target_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "ClassAccessorDecoratorTarget", 2, report_errors, c.empty_generic_type)
}
get_global_class_accessor_decorator_result_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "ClassAccessorDecoratorResult", 2, report_errors, c.empty_generic_type)
}
get_global_class_field_decorator_context_type :: proc(c: ^Checker, report_errors: bool) -> ^Type {
	return deferred_global_type(c, "ClassFieldDecoratorContext", 2, report_errors, c.empty_generic_type)
}
get_global_nan_symbol :: proc(c: ^Checker) -> ^Symbol {
	if s := c.deferred_global_symbols["v:NaN"]; s != nil { return s }
	return deferred_global_symbol(c, "v:NaN", get_global_value_symbol(c, "NaN", false))
}

create_type_from_generic_global_type :: proc(c: ^Checker, generic_global_type: ^Type, type_arguments: []^Type) -> ^Type {
	return generic_global_type != c.empty_generic_type ? create_type_reference(c, generic_global_type, type_arguments) : c.empty_object_type
}

create_typed_property_descriptor_type :: proc(c: ^Checker, property_type: ^Type) -> ^Type {
	return create_type_from_generic_global_type(c, get_global_typed_property_descriptor_type(c), {property_type})
}

create_iterable_type :: proc(c: ^Checker, iterated_type: ^Type) -> ^Type {
	return create_type_from_generic_global_type(c, get_global_iterable_type(c, true), {iterated_type, c.void_type, c.undefined_type})
}

create_array_type :: proc(c: ^Checker, element_type: ^Type, readonly := false) -> ^Type {
	return create_type_from_generic_global_type(c, readonly ? c.global_readonly_array_type : c.global_array_type, {element_type})
}
