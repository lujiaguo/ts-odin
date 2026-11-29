package checker

// JSX factory / namespace resolution (TS getJsxNamespace,
// getLocalJsxNamespace, getJsxFactoryEntity, getJsxFragmentFactoryEntity,
// getJSXImplicitImportBase, getJSXRuntimeImport, markJsxAliasReferenced).

import "core:strings"

import "../ast"
import "../core"
import diag "../diagnostics"
import "../program"
import "../scanner"

Jsx_File_Names :: struct {
	local_jsx_namespace:          string,
	local_jsx_factory:            ^Node,
	local_jsx_fragment_namespace: string,
	local_jsx_fragment_factory:   ^Node,
	resolved_local:               bool,
}

@(private = "file")
jsx_file_names :: proc(c: ^Checker, file: ^ast.Source_File) -> ^Jsx_File_Names {
	@(static) table: map[^ast.Source_File]^Jsx_File_Names
	if r, ok := table[file]; ok { return r }
	r := new(Jsx_File_Names)
	table[file] = r
	return r
}

// parse_isolated_entity_name parses `a.b.c` into a synthesized entity name,
// or nil when the text is not a valid entity name.
parse_isolated_entity_name :: proc(c: ^Checker, text: string) -> ^Node {
	parts := strings.split(text, ".", context.temp_allocator)
	result: ^Node
	for part in parts {
		if !scanner.is_identifier_text(part) { return nil }
		id := create_synthetic_identifier(c, strings.clone(part))
		if result == nil {
			result = id
		} else {
			q := new_synthetic_node(c, .Qualified_Name, ast.Pair{first = result, second = id})
			result.parent = q
			id.parent = q
			result = q
		}
	}
	return result
}

get_local_jsx_namespace :: proc(c: ^Checker, file: ^ast.Source_File) -> string {
	names := jsx_file_names(c, file)
	if names.local_jsx_namespace != "" { return names.local_jsx_namespace }
	if pragma, ok := file.jsx_pragmas[.Jsx].?; ok {
		names.local_jsx_factory = parse_isolated_entity_name(c, pragma)
		if names.local_jsx_factory != nil {
			names.local_jsx_namespace = escaped_text_of(get_first_identifier(names.local_jsx_factory))
			return names.local_jsx_namespace
		}
	}
	return ""
}

get_jsx_namespace :: proc(c: ^Checker, location: ^Node) -> string {
	if location != nil {
		file := ast.get_source_file_of_node(location)
		if file != nil {
			names := jsx_file_names(c, file)
			if location.kind == .Jsx_Opening_Fragment {
				if names.local_jsx_fragment_namespace != "" { return names.local_jsx_fragment_namespace }
				if pragma, ok := file.jsx_pragmas[.Jsx_Frag].?; ok {
					names.local_jsx_fragment_factory = parse_isolated_entity_name(c, pragma)
					if names.local_jsx_fragment_factory != nil {
						names.local_jsx_fragment_namespace = escaped_text_of(get_first_identifier(names.local_jsx_fragment_factory))
						return names.local_jsx_fragment_namespace
					}
				}
				entity := get_jsx_fragment_factory_entity(c, location)
				if entity != nil {
					names.local_jsx_fragment_factory = entity
					names.local_jsx_fragment_namespace = escaped_text_of(get_first_identifier(entity))
					return names.local_jsx_fragment_namespace
				}
			} else {
				local := get_local_jsx_namespace(c, file)
				if local != "" { return local }
			}
		}
	}
	if c.jsx_namespace == "" {
		c.jsx_namespace = "React"
		if f, ok := c.options.jsx_factory.?; ok && f != "" {
			c.jsx_factory_entity = parse_isolated_entity_name(c, f)
			if c.jsx_factory_entity != nil { c.jsx_namespace = escaped_text_of(get_first_identifier(c.jsx_factory_entity)) }
		} else if ns, ok2 := c.options.react_namespace.?; ok2 && ns != "" {
			c.jsx_namespace = ns
		}
	}
	if c.jsx_factory_entity == nil {
		left := create_synthetic_identifier(c, c.jsx_namespace)
		right := create_synthetic_identifier(c, "createElement")
		q := new_synthetic_node(c, .Qualified_Name, ast.Pair{first = left, second = right})
		left.parent = q
		right.parent = q
		c.jsx_factory_entity = q
	}
	return c.jsx_namespace
}

get_jsx_factory_entity :: proc(c: ^Checker, location: ^Node) -> ^Node {
	if location != nil {
		get_jsx_namespace(c, location)
		file := ast.get_source_file_of_node(location)
		if file != nil {
			if f := jsx_file_names(c, file).local_jsx_factory; f != nil { return f }
		}
	}
	return c.jsx_factory_entity
}

get_jsx_fragment_factory_entity :: proc(c: ^Checker, location: ^Node) -> ^Node {
	if location != nil {
		file := ast.get_source_file_of_node(location)
		if file != nil {
			names := jsx_file_names(c, file)
			if names.local_jsx_fragment_factory != nil { return names.local_jsx_fragment_factory }
			if pragma, ok := file.jsx_pragmas[.Jsx_Frag].?; ok {
				names.local_jsx_fragment_factory = parse_isolated_entity_name(c, pragma)
				return names.local_jsx_fragment_factory
			}
		}
	}
	if f, ok := c.options.jsx_fragment_factory.?; ok && f != "" {
		return parse_isolated_entity_name(c, f)
	}
	return nil
}

get_jsx_implicit_import_base :: proc(options: ^core.Compiler_Options, file: ^ast.Source_File) -> (string, bool) {
	return program.get_jsx_implicit_import_base(options, file)
}

get_jsx_runtime_import :: proc(base: string, options: ^core.Compiler_Options) -> string {
	return program.get_jsx_runtime_import(base, options)
}

mark_jsx_alias_referenced :: proc(c: ^Checker, node: ^Node) {
	file := ast.get_source_file_of_node(node)
	if get_jsx_namespace_container_for_implicit_import(c, node) != nil { return }
	jsx := c.options.jsx.? or_else .None
	ref_err: Maybe(Message)
	if jsx == .React { ref_err = diag.This_JSX_tag_requires_0_to_be_in_scope_but_it_could_not_be_found }
	namespace := get_jsx_namespace(c, node)
	location := node.kind == .Jsx_Opening_Fragment ? node : node.data.(ast.Jsx_Opening).tag_name
	should_err := jsx != .Preserve && jsx != .React_Native
	meaning := should_err ? ast.SYMBOL_VALUE : ast.SYMBOL_VALUE - ast.SYMBOL_ENUM
	sym: ^Symbol
	if !(node.kind == .Jsx_Opening_Fragment && namespace == "null") {
		sym = resolve_name(c, location, namespace, meaning, ref_err, true)
	}
	if sym != nil {
		sym.is_referenced = ast.SYMBOL_ALL
		if c.can_collect_symbol_alias_accessability_data && .Alias in sym.flags && get_type_only_alias_declaration(c, sym) == nil { mark_alias_symbol_as_referenced(c, sym) }
	}
	if node.kind == .Jsx_Opening_Fragment {
		if entity := get_jsx_factory_entity(c, file.root); entity != nil {
			resolve_name(c, location, escaped_text_of(get_first_identifier(entity)), meaning, ref_err, true)
		}
	}
}

get_jsx_namespace_container_for_implicit_import :: proc(c: ^Checker, location: ^Node) -> ^Symbol {
	if location == nil { return nil }
	file := ast.get_source_file_of_node(location)
	if file == nil { return nil }
	links := get_node_links(c, file.root)
	if links.jsx_implicit_import_container_set { return links.jsx_implicit_import_container }
	base, ok := get_jsx_implicit_import_base(c.options, file)
	if !ok { return nil }
	runtime_import := get_jsx_runtime_import(base, c.options)
	error_message := core.get_emit_module_resolution_kind(c.options) == .Classic \
		? diag.Cannot_find_module_0_Did_you_mean_to_set_the_moduleResolution_option_to_nodenext_or_to_add_aliases_to_the_paths_option \
		: diag.This_JSX_tag_requires_the_module_path_0_to_exist_but_none_could_be_found_Make_sure_you_have_types_for_the_appropriate_package_installed
	specifier := program.get_jsx_runtime_import_specifier(c.program, file, runtime_import)
	mod := resolve_external_module(c, specifier != nil ? specifier : location, runtime_import, error_message, location)
	result: ^Symbol
	if mod != nil && mod != c.unknown_symbol { result = get_merged_symbol(c, resolve_symbol(c, mod)) }
	links.jsx_implicit_import_container = result
	links.jsx_implicit_import_container_set = true
	return result
}
