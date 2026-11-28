package transformers

// Emit helper factory (TS factory/emitHelpers.ts createEmitHelperFactory).

import "core:slice"
import "core:strings"
import "../ast"
import "../core"
import ef "../emitter"

get_unscoped_helper_name :: proc(name: string) -> ^Node {
	return ast.set_emit_flags(ef.create_identifier(name), {.Helper_Name, .Advise_On_Emit_Node})
}

create_rest_helper :: proc(ctx: ^Context, value: ^Node, elements: []^Node, computed_temps: []^Node, location: ^Node) -> ^Node {
	request_emit_helper(ctx, &REST_HELPER)
	property_names := make([dynamic]^Node)
	offset := 0
	for i in 0 ..< len(elements) - 1 {
		pn := try_get_property_name_of_binding_or_assignment_element(elements[i])
		if pn == nil { continue }
		if pn.kind == .Computed_Property_Name {
			temp := computed_temps[offset]
			offset += 1
			append(&property_names, ef.create_conditional(ef.create_type_check(temp, "symbol"), temp, ef.create_binary(temp, .Plus_Token, ef.create_string_literal(""))))
		} else {
			append(&property_names, ef.create_string_literal_from_node(pn))
		}
	}
	arr := ef.create_array_literal(ef.list_of(property_names))
	if location != nil { ef.set_text_range(arr, location) }
	return ef.create_call(get_unscoped_helper_name("__rest"), nil, ef.lists(value, arr))
}

// create_read_helper: count < 0 means no count argument.
create_read_helper :: proc(ctx: ^Context, iterator_record: ^Node, count: int) -> ^Node {
	request_emit_helper(ctx, &READ_HELPER)
	if count >= 0 {
		return ef.create_call(get_unscoped_helper_name("__read"), nil, ef.lists(iterator_record, ef.create_numeric_literal_f64(f64(count))))
	}
	return ef.create_call(get_unscoped_helper_name("__read"), nil, ef.list1(iterator_record))
}

EXTERNAL_HELPERS_MODULE_NAME_TEXT :: "tslib"

// file_identifier_names: every identifier text in the file (used for
// TS isFileLevelUniqueName outside the printer).
file_identifier_names :: proc(sf: ^ast.Source_File) -> map[string]struct{} {
	set := make(map[string]struct{})
	walk :: proc(n: ^Node, user: rawptr) -> bool {
		set := (^map[string]struct{})(user)
		if n.kind == .Identifier || n.kind == .Private_Identifier { set[ast.identifier_text(n)] = {} }
		ast.for_each_child(n, walk, user)
		return false
	}
	if sf.root != nil { walk(sf.root, &set) }
	return set
}

get_external_helpers_module_name :: proc(sf_node: ^Node) -> ^Node {
	parse := ast.get_original_node(sf_node)
	return parse.emit_node != nil ? parse.emit_node.external_helpers_module_name : nil
}

has_recorded_external_helpers :: proc(sf_node: ^Node) -> bool {
	parse := ast.get_original_node(sf_node)
	return parse.emit_node != nil && (parse.emit_node.external_helpers_module_name != nil || parse.emit_node.external_helpers)
}

// is_esm_helpers_output: the ES-module branch of TS
// createExternalHelpersImportDeclarationIfNeeded.
@(private = "file")
is_esm_helpers_output :: proc(ctx: ^Context, sf: ^ast.Source_File) -> bool {
	mk := ctx.module_kind
	esm_file := strings.has_suffix(sf.file_name, ".mts") || strings.has_suffix(sf.file_name, ".mjs")
	cjs_file := strings.has_suffix(sf.file_name, ".cts") || strings.has_suffix(sf.file_name, ".cjs") || (mk >= .Node16 && mk <= .NodeNext && !esm_file)
	if cjs_file { return false }
	return (mk >= .ES2015 && mk <= .ESNext) || esm_file || mk == .Preserve
}

// create_external_helpers_import_declaration_if_needed: TS factory/utilities.ts.
create_external_helpers_import_declaration_if_needed :: proc(ctx: ^Context, sf_node: ^Node, has_export_stars_to_export_values := false, has_import_star := false, has_import_default := false) -> ^Node {
	sf := sf_node.data.(ast.Source_File_Data).file
	if !(ctx.options.import_helpers.? or_else false) { return nil }
	if !(ast.is_external_module(sf) || (is_common_js_containing_module_kind(ctx.module_kind) && sf.common_js_module_indicator != nil)) { return nil }
	helpers := make([dynamic]^ast.Emit_Helper, context.temp_allocator)
	for h in ast.get_emit_helpers(sf_node) { if !h.scoped { append(&helpers, h) } }
	parse := ast.get_original_node(sf_node)
	if is_esm_helpers_output(ctx, sf) {
		names := make([dynamic]string, context.temp_allocator)
		outer: for h in helpers {
			if h.import_name == "" { continue }
			for n in names { if n == h.import_name { continue outer } }
			append(&names, h.import_name)
		}
		if len(names) == 0 { return nil }
		slice.sort(names[:])
		ids := file_identifier_names(sf)
		specs := make([dynamic]^Node)
		for name in names {
			if name not_in ids {
				append(&specs, ef.create_import_specifier(false, nil, ef.create_identifier(name)))
			} else {
				append(&specs, ef.create_import_specifier(false, ef.create_identifier(name), get_unscoped_helper_name(name)))
			}
		}
		ast.get_or_create_emit_node(parse).external_helpers = true
		decl := ef.create_import_declaration(nil, ef.create_import_clause(false, nil, ef.create_named_imports(ef.list_of(specs))), ef.create_string_literal(EXTERNAL_HELPERS_MODULE_NAME_TEXT))
		ast.add_internal_emit_flags(decl, {.Never_Apply_Import_Helper})
		return decl
	}
	name := get_external_helpers_module_name(sf_node)
	if name == nil {
		create := len(helpers) > 0 || ((has_export_stars_to_export_values || (core.get_es_module_interop(ctx.options) && (has_import_star || has_import_default))) && ctx.module_kind < .System)
		if create {
			en := ast.get_or_create_emit_node(parse)
			if en.external_helpers_module_name == nil { en.external_helpers_module_name = ef.create_unique_name(EXTERNAL_HELPERS_MODULE_NAME_TEXT) }
			name = en.external_helpers_module_name
		}
	}
	if name == nil { return nil }
	decl := ef.create_import_equals_declaration(nil, false, name, ef.create_external_module_reference(ef.create_string_literal(EXTERNAL_HELPERS_MODULE_NAME_TEXT)))
	ast.add_internal_emit_flags(decl, {.Never_Apply_Import_Helper})
	return decl
}
