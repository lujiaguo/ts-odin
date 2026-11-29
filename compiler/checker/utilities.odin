package checker

// Syntax helpers used by the checker (TypeScript utilities.ts and
// utilitiesPublic.ts functions not needed by the parser or binder).

import "core:fmt"
import "core:math"
import "core:strconv"
import "core:strings"

import "../ast"
import "../core"
import "../jsnum"
import "../utils"

concat :: proc{concat_strings, concat_slices}

concat_strings :: proc(parts: ..string) -> string {
	return strings.concatenate(parts, context.allocator)
}

// concat_slices: TypeScript's concatenate(); returns one input unchanged
// when the other is empty.
concat_slices :: proc(a, b: []$T) -> []T {
	if len(a) == 0 { return b }
	if len(b) == 0 { return a }
	result := make([]T, len(a) + len(b))
	copy(result, a)
	copy(result[len(a):], b)
	return result
}

itoa :: proc(v: int) -> string {
	return fmt.aprintf("%d", v)
}

source_file_of :: proc(n: ^Node) -> ^ast.Source_File {
	return n.data.(ast.Source_File_Data).file
}

// escaped_text_of: the escaped name of an identifier, private identifier or
// string literal (TS `escapedText` / escapeLeadingUnderscores(text)).
escaped_text_of :: proc(n: ^Node) -> string {
	return ast.escape_leading_underscores(ast.identifier_text(n))
}

text_of_node :: proc(n: ^Node) -> string {
	return utils.get_text_of_node(ast.get_source_file_of_node(n), n)
}

declaration_name_to_string :: proc(name: ^Node) -> string {
	if name == nil { return "(Missing)" }
	return utils.declaration_name_to_string(ast.get_source_file_of_node(name), name)
}

index_of :: proc(list: []$T, item: T) -> int {
	for x, i in list { if x == item { return i } }
	return -1
}

append_unique :: proc(list: ^[dynamic]$T, item: T) -> bool {
	for x in list { if x == item { return false } }
	append(list, item)
	return true
}

find_ancestor_kind :: proc(n: ^Node, kind: ast.Kind) -> ^Node {
	for n := n; n != nil; n = n.parent {
		if n.kind == kind { return n }
	}
	return nil
}

find_ancestor_pred :: proc(n: ^Node, pred: proc(n: ^Node) -> bool) -> ^Node {
	return ast.find_ancestor(n, pred)
}

is_type_node_kind :: proc(k: ast.Kind) -> bool {
	#partial switch k {
	case .Any_Keyword, .Unknown_Keyword, .Number_Keyword, .Big_Int_Keyword, .Object_Keyword, .Boolean_Keyword,
	     .String_Keyword, .Symbol_Keyword, .Void_Keyword, .Undefined_Keyword, .Never_Keyword, .Intrinsic_Keyword,
	     .Expression_With_Type_Arguments, .JSDoc_All_Type, .JSDoc_Unknown_Type, .JSDoc_Nullable_Type,
	     .JSDoc_Non_Nullable_Type, .JSDoc_Optional_Type, .JSDoc_Function_Type, .JSDoc_Variadic_Type:
		return true
	}
	return k >= .Type_Predicate && k <= .Import_Type
}

is_type_node :: proc(n: ^Node) -> bool {
	return is_type_node_kind(n.kind)
}

is_function_like_declaration :: proc(n: ^Node) -> bool {
	return n != nil && ast.is_function_like_declaration_kind(n.kind)
}

is_assertion_expression :: proc(n: ^Node) -> bool {
	return n.kind == .Type_Assertion_Expression || n.kind == .As_Expression
}

// assertion_type_node: the type of an `as` or `<T>` assertion.
assertion_type_node :: proc(n: ^Node) -> ^Node {
	d := n.data.(ast.Pair)
	return n.kind == .As_Expression || n.kind == .Satisfies_Expression ? d.second : d.first
}

is_const_type_reference :: proc(n: ^Node) -> bool {
	if n == nil || n.kind != .Type_Reference { return false }
	d := n.data.(ast.Type_Reference)
	return d.name.kind == .Identifier && ast.identifier_text(d.name) == "const" && d.type_arguments == nil
}

is_const_assertion :: proc(location: ^Node) -> bool {
	return is_assertion_expression(location) && is_const_type_reference(assertion_type_node(location))
}

is_module_or_enum_declaration :: proc(n: ^Node) -> bool {
	return n.kind == .Module_Declaration || n.kind == .Enum_Declaration
}

is_global_source_file :: proc(n: ^Node) -> bool {
	return n.kind == .Source_File && !ast.is_external_or_common_js_module(source_file_of(n))
}

find_constructor_declaration :: proc(class_node: ^Node) -> ^Node {
	for m in ast.nodes(class_node.data.(ast.Class_Like).members) {
		if m.kind == .Constructor && ast.body_of(m) != nil && !ast.node_is_missing(ast.body_of(m)) { return m }
	}
	return nil
}

get_declaration_of_kind :: proc(symbol: ^Symbol, kind: ast.Kind) -> ^Node {
	for d in symbol.declarations {
		if d.kind == kind { return d }
	}
	return nil
}

is_block_scope :: proc(node, parent: ^Node) -> bool {
	#partial switch node.kind {
	case .Source_File, .Case_Block, .Catch_Clause, .Module_Declaration, .For_Statement, .For_In_Statement,
	     .For_Of_Statement, .Constructor, .Method_Declaration, .Get_Accessor, .Set_Accessor,
	     .Function_Declaration, .Function_Expression, .Arrow_Function, .Property_Declaration,
	     .Class_Static_Block_Declaration:
		return true
	case .Block:
		return !ast.is_function_like_or_class_static_block_declaration(parent)
	}
	return false
}

get_enclosing_block_scope_container :: proc(node: ^Node) -> ^Node {
	for n := node.parent; n != nil; n = n.parent {
		if is_block_scope(n, n.parent) { return n }
	}
	return nil
}

is_in_type_query :: proc(node: ^Node) -> bool {
	for n := node; n != nil; n = n.parent {
		if n.kind == .Type_Query { return true }
		if n.kind != .Identifier && n.kind != .Qualified_Name { return false }
	}
	return false
}

is_in_ambient_or_type_node :: proc(node: ^Node) -> bool {
	if .Ambient in node.flags { return true }
	for n := node; n != nil; n = n.parent {
		if n.kind == .Interface_Declaration || n.kind == .Type_Alias_Declaration || n.kind == .Type_Literal { return true }
	}
	return false
}

is_this_property :: proc(node: ^Node) -> bool {
	return (node.kind == .Property_Access_Expression || node.kind == .Element_Access_Expression) &&
		node.data.(ast.Access).expression.kind == .This_Keyword
}

is_type_reference_identifier :: proc(node: ^Node) -> bool {
	node := node
	for node.parent.kind == .Qualified_Name { node = node.parent }
	return node.parent.kind == .Type_Reference
}

// Function_Flags (TS FunctionFlags).
FF_Normal          :: 0
FF_Generator       :: 1 << 0
FF_Async           :: 1 << 1
FF_Invalid         :: 1 << 2
FF_Async_Generator :: FF_Async | FF_Generator

get_function_flags :: proc(node: ^Node) -> int {
	if node == nil { return FF_Invalid }
	flags := FF_Normal
	#partial switch node.kind {
	case .Function_Declaration, .Function_Expression, .Method_Declaration:
		if node.data.(ast.Function_Like).asterisk_token != nil { flags |= FF_Generator }
		fallthrough
	case .Arrow_Function:
		if ast.has_syntactic_modifier(node, .Async) { flags |= FF_Async }
	}
	if ast.body_of(node) == nil { flags |= FF_Invalid }
	return flags
}

is_valid_type_only_alias_use_site :: proc(use_site: ^Node) -> bool {
	return .Ambient in use_site.flags || .JSDoc in use_site.flags || ast.is_part_of_type_query(use_site) ||
		is_identifier_in_non_emitting_heritage_clause(use_site) ||
		is_part_of_possibly_valid_type_or_abstract_computed_property_name(use_site) ||
		!(ast.is_expression_node(use_site) || is_shorthand_property_name_use_site(use_site))
}

@(private = "file")
is_shorthand_property_name_use_site :: proc(use_site: ^Node) -> bool {
	return use_site.kind == .Identifier && use_site.parent.kind == .Shorthand_Property_Assignment && ast.node_name(use_site.parent) == use_site
}

@(private = "file")
is_part_of_possibly_valid_type_or_abstract_computed_property_name :: proc(node: ^Node) -> bool {
	node := node
	for node.kind == .Identifier || node.kind == .Property_Access_Expression { node = node.parent }
	if node.kind != .Computed_Property_Name { return false }
	if ast.has_syntactic_modifier(node.parent, .Abstract) { return true }
	k := node.parent.parent.kind
	return k == .Interface_Declaration || k == .Type_Literal
}

@(private = "file")
is_identifier_in_non_emitting_heritage_clause :: proc(node: ^Node) -> bool {
	if node.kind != .Identifier { return false }
	for p := node.parent; p != nil; p = p.parent {
		#partial switch p.kind {
		case .Heritage_Clause:
			return p.data.(ast.List_Node).op == .Implements_Keyword || p.parent.kind == .Interface_Declaration
		case .Property_Access_Expression, .Expression_With_Type_Arguments:
			continue
		}
		return false
	}
	return false
}

is_type_only_import_declaration :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Import_Specifier:
		return node.data.(ast.Pair).is_type_only || node.parent.parent.data.(ast.Pair).is_type_only
	case .Namespace_Import:
		return node.parent.data.(ast.Pair).is_type_only
	case .Import_Clause:
		return node.data.(ast.Pair).is_type_only
	case .Import_Equals_Declaration:
		return node.data.(ast.Declaration).is_type_only
	}
	return false
}

is_type_only_export_declaration :: proc(node: ^Node) -> bool {
	#partial switch node.kind {
	case .Export_Specifier:
		return node.data.(ast.Pair).is_type_only || node.parent.parent.data.(ast.Module_Import_Export).is_type_only
	case .Export_Declaration:
		d := node.data.(ast.Module_Import_Export)
		return d.is_type_only && d.module_specifier != nil && d.clause == nil
	case .Namespace_Export:
		return node.parent.data.(ast.Module_Import_Export).is_type_only
	}
	return false
}

is_type_only_import_or_export_declaration :: proc(node: ^Node) -> bool {
	return is_type_only_import_declaration(node) || is_type_only_export_declaration(node)
}

is_part_of_type_only_import_or_export_declaration :: proc(node: ^Node) -> bool {
	for n := node; n != nil; n = n.parent {
		if is_type_only_import_or_export_declaration(n) { return true }
	}
	return false
}

is_right_side_of_qualified_name_or_property_access :: proc(node: ^Node) -> bool {
	p := node.parent
	#partial switch p.kind {
	case .Qualified_Name:             return p.data.(ast.Pair).second == node
	case .Property_Access_Expression: return p.data.(ast.Access).name == node
	case .Meta_Property:              return p.data.(ast.Single).child == node
	}
	return false
}

is_entity_name :: proc(n: ^Node) -> bool {
	return n.kind == .Identifier || n.kind == .Qualified_Name
}

get_first_identifier :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Identifier:
		return node
	case .Qualified_Name:
		n := node
		for n.kind != .Identifier { n = n.data.(ast.Pair).first }
		return n
	case .Property_Access_Expression:
		n := node
		for n.kind != .Identifier { n = n.data.(ast.Access).expression }
		return n
	}
	return nil
}

entity_name_to_string :: proc(name: ^Node) -> string {
	#partial switch name.kind {
	case .This_Keyword:
		return "this"
	case .Private_Identifier, .Identifier:
		return ast.node_is_missing(name) ? ast.identifier_text(name) : text_of_node(name)
	case .Qualified_Name:
		d := name.data.(ast.Pair)
		return concat(entity_name_to_string(d.first), ".", entity_name_to_string(d.second))
	case .Property_Access_Expression:
		d := name.data.(ast.Access)
		if d.name.kind == .Identifier || d.name.kind == .Private_Identifier {
			return concat(entity_name_to_string(d.expression), ".", entity_name_to_string(d.name))
		}
	case .Jsx_Namespaced_Name:
		d := name.data.(ast.Pair)
		return concat(entity_name_to_string(d.first), ":", entity_name_to_string(d.second))
	}
	return text_of_node(name)
}

get_namespace_declaration_node :: proc(node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Import_Declaration:
		clause := node.data.(ast.Module_Import_Export).clause
		if clause != nil {
			nb := clause.data.(ast.Pair).second
			if nb != nil && nb.kind == .Namespace_Import { return nb }
		}
		return nil
	case .Import_Equals_Declaration:
		return node
	case .Export_Declaration:
		clause := node.data.(ast.Module_Import_Export).clause
		return clause != nil && clause.kind == .Namespace_Export ? clause : nil
	}
	return nil
}

is_side_effect_import :: proc(node: ^Node) -> bool {
	ancestor := find_ancestor_kind(node, .Import_Declaration)
	return ancestor != nil && ancestor.data.(ast.Module_Import_Export).clause == nil
}

is_shorthand_ambient_module_symbol :: proc(module_symbol: ^Symbol) -> bool {
	n := module_symbol.value_declaration
	return n != nil && n.kind == .Module_Declaration && n.data.(ast.Declaration).body == nil
}

get_non_augmentation_declaration :: proc(symbol: ^Symbol) -> ^Node {
	for d in symbol.declarations {
		if !(ast.is_ambient_module(d) || d.kind == .Module_Declaration) || !is_module_augmentation(d) { return d }
	}
	return nil
}

is_module_augmentation :: proc(d: ^Node) -> bool {
	if !ast.is_ambient_module(d) { return false }
	return ast.is_global_scope_augmentation(d) || ast.is_module_augmentation_external(ast.get_source_file_of_node(d), d)
}

get_source_file_of_module :: proc(module: ^Symbol) -> ^ast.Source_File {
	n := module.value_declaration
	if n == nil { n = get_non_augmentation_declaration(module) }
	return n != nil ? ast.get_source_file_of_node(n) : nil
}

module_export_name_text_unescaped :: proc(node: ^Node) -> string {
	return ast.identifier_text(node)
}

module_export_name_text_escaped :: proc(c: ^Checker, node: ^Node) -> string {
	return node.kind == .String_Literal ? ast.identifier_text(node) : escaped_text_of(node)
}

module_export_name_is_default :: proc(node: ^Node) -> bool {
	return ast.identifier_text(node) == ast.NAME_DEFAULT
}

is_common_js_require :: proc(c: ^Checker, node: ^Node) -> bool {
	if !ast.is_require_call(node, true) { return false }
	callee := node.data.(ast.Call).expression
	if callee.kind != .Identifier { panic("require callee") }
	resolved_require := resolve_name(c, callee, escaped_text_of(callee), ast.SYMBOL_VALUE, nil, true)
	if resolved_require == c.require_symbol { return true }
	if resolved_require == nil || .Alias in resolved_require.flags { return false }
	target_kind: ast.Kind
	if .Function in resolved_require.flags {
		target_kind = .Function_Declaration
	} else if resolved_require.flags & ast.SYMBOL_VARIABLE != {} {
		target_kind = .Variable_Declaration
	} else {
		return false
	}
	decl := get_declaration_of_kind(resolved_require, target_kind)
	return decl != nil && .Ambient in decl.flags
}

get_external_module_require_argument :: proc(node: ^Node) -> ^Node {
	if node.kind != .Variable_Declaration && node.kind != .Binding_Element { return nil }
	if !ast.is_variable_declaration_initialized_to_bare_or_accessed_require(node) { return nil }
	call := ast.get_leftmost_access_expression(ast.initializer(node))
	return call.data.(ast.Call).arguments.nodes[0]
}

get_external_module_import_equals_declaration_expression :: proc(node: ^Node) -> ^Node {
	return node.data.(ast.Declaration).body.data.(ast.Single).child
}

is_external_module_import_equals_declaration :: proc(node: ^Node) -> bool {
	return node.kind == .Import_Equals_Declaration && node.data.(ast.Declaration).body.kind == .External_Module_Reference
}

// find_best_pattern_match: the pattern with the longest prefix that matches
// `candidate` (TS findBestPatternMatch).
find_best_pattern_match :: proc(patterns: []ast.Pattern_Ambient_Module, candidate: string) -> ^ast.Pattern_Ambient_Module {
	best: ^ast.Pattern_Ambient_Module
	longest := -1
	for &p in patterns {
		if len(candidate) >= len(p.prefix) + len(p.suffix) && strings.has_prefix(candidate, p.prefix) && strings.has_suffix(candidate, p.suffix) && len(p.prefix) > longest {
			longest = len(p.prefix)
			best = &p
		}
	}
	return best
}

TS_EXTENSIONS_FOR_EXTRACT :: [?]string{".d.json.ts", ".d.ts", ".d.mts", ".d.cts", ".mjs", ".mts", ".cjs", ".cts", ".ts", ".js", ".tsx", ".jsx", ".json"}

try_extract_ts_extension :: proc(file_name: string) -> string {
	for ext in ([?]string{".d.ts", ".d.mts", ".d.cts", ".mts", ".cts", ".ts", ".tsx"}) {
		if strings.has_suffix(file_name, ext) { return ext }
	}
	return ""
}

// resolved_using_ts_extension: the specifier itself names a TS extension.
resolved_using_ts_extension :: proc(module_reference: string) -> bool {
	return try_extract_ts_extension(module_reference) != ""
}

is_declaration_file_name :: proc(name: string) -> bool {
	if strings.has_suffix(name, ".d.ts") || strings.has_suffix(name, ".d.mts") || strings.has_suffix(name, ".d.cts") { return true }
	// .d.<ext>.ts
	if strings.has_suffix(name, ".ts") {
		base := name[:len(name) - 3]
		slash := strings.last_index_byte(base, '/')
		file := base[slash + 1:]
		if i := strings.index(file, ".d."); i >= 0 && strings.index_byte(file[i + 3:], '.') < 0 { return true }
	}
	return false
}

should_allow_importing_ts_extension :: proc(c: ^Checker, from_file_name: string) -> bool {
	return core.is_true(c.options.allow_importing_ts_extensions) || core.is_true(c.options.rewrite_relative_import_extensions) ||
		from_file_name != "" && is_declaration_file_name(from_file_name)
}

resolution_extension_is_ts_or_json :: proc(ext: string) -> bool {
	switch ext {
	case ".ts", ".tsx", ".d.ts", ".mts", ".d.mts", ".cts", ".d.cts", ".json":
		return true
	}
	return false
}

has_json_module_emit_enabled :: proc(c: ^Checker) -> bool {
	#partial switch c.module_kind {
	case .None, .System, .UMD:
		return false
	}
	return true
}

is_plain_js_file :: proc(file: ^ast.Source_File, check_js: Maybe(bool)) -> bool {
	if file == nil || !file.is_js || file.is_json { return false }
	_, has_directive := file.check_js_directive.?
	_, has_check_js := check_js.?
	return !has_directive && !has_check_js
}

// string_to_number: JavaScript's unary `+` applied to a string (simplified:
// decimal, hex/octal/binary integer literals and Infinity; NaN otherwise).
string_to_number :: proc(s_in: string) -> f64 {
	s := strings.trim_space(s_in)
	if s == "" { return 0 }
	if len(s) > 2 && s[0] == '0' {
		base := 0
		switch s[1] {
		case 'x', 'X': base = 16
		case 'o', 'O': base = 8
		case 'b', 'B': base = 2
		}
		if base != 0 {
			v: f64
			for ch in s[2:] {
				d := -1
				switch ch {
				case '0' ..= '9': d = int(ch - '0')
				case 'a' ..= 'f': d = int(ch - 'a') + 10
				case 'A' ..= 'F': d = int(ch - 'A') + 10
				}
				if d < 0 || d >= base { return math.nan_f64() }
				v = v * f64(base) + f64(d)
			}
			return v
		}
	}
	switch s {
	case "Infinity", "+Infinity": return math.inf_f64(1)
	case "-Infinity": return math.inf_f64(-1)
	}
	for ch in s {
		switch ch {
		case '0' ..= '9', '.', 'e', 'E', '+', '-':
		case: return math.nan_f64()
		}
	}
	v, ok := strconv.parse_f64(s)
	if !ok { return math.nan_f64() }
	return v
}

// is_numeric_literal_name: (+name).toString() === name.
is_numeric_literal_name :: proc(name: string) -> bool {
	return jsnum.to_string(string_to_number(name), context.temp_allocator) == name
}

get_effective_modifier_flags :: ast.get_effective_modifier_flags

get_combined_modifier_flags_cached :: proc(c: ^Checker, node: ^Node) -> ast.Modifier_Flags {
	if c.last_get_combined_modifier_flags_node == node { return c.last_get_combined_modifier_flags_result }
	c.last_get_combined_modifier_flags_node = node
	c.last_get_combined_modifier_flags_result = ast.get_combined_modifier_flags(node)
	return c.last_get_combined_modifier_flags_result
}

get_combined_node_flags_cached :: proc(c: ^Checker, node: ^Node) -> ast.Node_Flags {
	if c.last_get_combined_node_flags_node == node { return c.last_get_combined_node_flags_result }
	c.last_get_combined_node_flags_node = node
	c.last_get_combined_node_flags_result = ast.get_combined_node_flags(node)
	return c.last_get_combined_node_flags_result
}

jsx_children_of :: proc(node: ^Node) -> []^Node {
	if d, ok := node.data.(ast.Jsx_Element); ok && d.children != nil { return d.children.nodes[:] }
	return nil
}

get_effective_type_annotation_node :: ast.get_effective_type_annotation_node
get_effective_return_type_node :: ast.get_effective_return_type_node

// escapeString: escapes a string for display inside double quotes.
escape_string :: proc(s: string, quote: rune = '"', allocator := context.allocator) -> string {
	b := strings.builder_make(allocator)
	for r in s {
		switch r {
		case '\\': strings.write_string(&b, "\\\\")
		case '\n': strings.write_string(&b, "\\n")
		case '\r': strings.write_string(&b, "\\r")
		case '\t': strings.write_string(&b, "\\t")
		case '\v': strings.write_string(&b, "\\v")
		case '\f': strings.write_string(&b, "\\f")
		case '\b': strings.write_string(&b, "\\b")
		case 0: strings.write_string(&b, "\\0")
		case 0x2028: strings.write_string(&b, "\\u2028")
		case 0x2029: strings.write_string(&b, "\\u2029")
		case 0x85: strings.write_string(&b, "\\u0085")
		case:
			if r == quote {
				strings.write_rune(&b, '\\')
			}
			strings.write_rune(&b, r)
		}
	}
	return strings.to_string(b)
}

// isCheckJsEnabledForFile: a `// @ts-check` / `// @ts-nocheck` directive wins
// over the checkJs option.
is_check_js_enabled_for_file :: proc(file: ^ast.Source_File, options: ^core.Compiler_Options) -> bool {
	if d, ok := file.check_js_directive.?; ok { return d.enabled }
	return core.is_true(options.check_js)
}

// parse_pseudo_big_int: the base-10 digits of a bigint literal's text
// (without the trailing `n`; 0x/0o/0b prefixes allowed).
parse_pseudo_big_int :: proc(text: string) -> string {
	base := 10
	text := text
	if len(text) > 0 && text[len(text) - 1] == 'n' { text = text[:len(text) - 1] }
	digits := text
	if len(text) > 2 && text[0] == '0' {
		switch text[1] {
		case 'x', 'X': base = 16; digits = text[2:]
		case 'o', 'O': base = 8; digits = text[2:]
		case 'b', 'B': base = 2; digits = text[2:]
		}
	}
	if base == 10 {
		i := 0
		for i < len(digits) - 1 && digits[i] == '0' { i += 1 }
		return strings.clone(digits[i:])
	}
	// Repeated multiply-and-add on a little-endian base-10 digit array.
	dec := make([dynamic]u8)
	append(&dec, 0)
	for ch in transmute([]u8)digits {
		d: int
		switch {
		case ch >= '0' && ch <= '9': d = int(ch - '0')
		case ch >= 'a' && ch <= 'f': d = int(ch - 'a') + 10
		case ch >= 'A' && ch <= 'F': d = int(ch - 'A') + 10
		case: continue
		}
		carry := d
		for k in 0 ..< len(dec) {
			v := int(dec[k]) * base + carry
			dec[k] = u8(v % 10)
			carry = v / 10
		}
		for carry > 0 {
			append(&dec, u8(carry % 10))
			carry /= 10
		}
	}
	out := make([]u8, len(dec))
	for k in 0 ..< len(dec) {
		out[len(dec) - 1 - k] = '0' + dec[k]
	}
	return string(out)
}

// isValidBigIntString: `s` followed by `n` scans as a bigint literal,
// optionally preceded by `-`, with no numeric separators.
is_valid_big_int_string :: proc(s: string, round_trip_only: bool) -> bool {
	if s == "" { return false }
	text := s
	negative := false
	if text[0] == '-' {
		negative = true
		text = text[1:]
	}
	if text == "" { return false }
	base := 10
	digits := text
	if len(text) > 1 && text[0] == '0' && (text[1] == 'x' || text[1] == 'X' || text[1] == 'o' || text[1] == 'O' || text[1] == 'b' || text[1] == 'B') {
		switch text[1] {
		case 'x', 'X': base = 16
		case 'o', 'O': base = 8
		case: base = 2
		}
		digits = text[2:]
		if digits == "" { return false }
	} else if len(text) > 1 && text[0] == '0' {
		return false // legacy octal-like literals cannot be bigints
	}
	for ch in transmute([]u8)digits {
		ok: bool
		switch base {
		case 16: ok = (ch >= '0' && ch <= '9') || (ch >= 'a' && ch <= 'f') || (ch >= 'A' && ch <= 'F')
		case 8:  ok = ch >= '0' && ch <= '7'
		case 2:  ok = ch == '0' || ch == '1'
		case:    ok = ch >= '0' && ch <= '9'
		}
		if !ok { return false }
	}
	if round_trip_only {
		return s == pseudo_big_int_to_string(Pseudo_Big_Int{negative = negative, base10_value = parse_pseudo_big_int(text)})
	}
	return true
}

// parseValidBigInt: a valid bigint string (no trailing `n`, optional `-`).
parse_valid_big_int :: proc(text: string) -> Pseudo_Big_Int {
	negative := len(text) > 0 && text[0] == '-'
	return Pseudo_Big_Int{negative = negative, base10_value = parse_pseudo_big_int(negative ? text[1:] : text)}
}

// isValidNumberString: `s` can be parsed as a finite number (and, with
// round_trip_only, converts back to the same string).
is_valid_number_string :: proc(s: string, round_trip_only: bool) -> bool {
	if s == "" { return false }
	n := string_to_number(s)
	if math.is_nan(n) || math.is_inf(n) { return false }
	return !round_trip_only || jsnum.to_string(n) == s
}

// getExpandoInitializer
get_expando_initializer :: proc(initializer: ^Node, is_prototype_assignment: bool) -> ^Node {
	if initializer == nil { return nil }
	if initializer.kind == .Call_Expression {
		e := ast.skip_parentheses(initializer.data.(ast.Call).expression)
		return e.kind == .Function_Expression || e.kind == .Arrow_Function ? initializer : nil
	}
	if initializer.kind == .Function_Expression || initializer.kind == .Class_Expression || initializer.kind == .Arrow_Function { return initializer }
	if initializer.kind == .Object_Literal_Expression && (len(ast.list_of(initializer).nodes) == 0 || is_prototype_assignment) { return initializer }
	return nil
}

// getDeclaredExpandoInitializer
get_declared_expando_initializer :: proc(node: ^Node) -> ^Node {
	init := ast.initializer(node)
	if init == nil { return nil }
	name := ast.get_name_of_declaration(node)
	return get_expando_initializer(init, name != nil && ast.is_prototype_access(name))
}

object_mapper :: proc(type: ^Type) -> ^Type_Mapper {
	#partial switch d in type.data {
	case Anonymous_Data: return d.mapper
	case Mapped_Data: return d.mapper
	case Reference_Data: return d.mapper
	}
	return nil
}

skip_parentheses :: ast.skip_parentheses
has_context_sensitive_parameters :: ast.has_context_sensitive_parameters

get_type_of_parameter :: proc(c: ^Checker, symbol: ^Symbol) -> ^Type {
	declaration := symbol.value_declaration
	optional := declaration != nil && (ast.initializer(declaration) != nil || is_optional_declaration(c, declaration))
	return add_optionality(c, get_type_of_symbol(c, symbol), false, optional)
}

literal_data :: #force_inline proc(t: ^Type) -> ^Literal_Data { return &t.data.(Literal_Data) }
substitution_data :: #force_inline proc(t: ^Type) -> ^Substitution_Data { return &t.data.(Substitution_Data) }
type_parameter_data :: #force_inline proc(t: ^Type) -> ^Type_Parameter_Data { return &t.data.(Type_Parameter_Data) }

get_first_constructor_with_body :: proc(node: ^Node) -> ^Node {
	for member in ast.nodes(node.data.(ast.Class_Like).members) {
		if member.kind == .Constructor && ast.body_of(member) != nil { return member }
	}
	return nil
}

node_can_be_decorated :: proc(use_legacy_decorators: bool, node: ^Node, parent: ^Node = nil, grandparent: ^Node = nil) -> bool {
	if use_legacy_decorators {
		name := ast.node_name(node)
		if name != nil && name.kind == .Private_Identifier { return false }
	}
	#partial switch node.kind {
	case .Class_Declaration:
		return true
	case .Class_Expression:
		return !use_legacy_decorators
	case .Property_Declaration:
		if parent == nil { return false }
		if use_legacy_decorators { return parent.kind == .Class_Declaration }
		return ast.is_class_like(parent) && !ast.has_syntactic_modifier(node, .Abstract) && !ast.has_syntactic_modifier(node, .Ambient)
	case .Get_Accessor, .Set_Accessor, .Method_Declaration:
		return ast.body_of(node) != nil && parent != nil && (use_legacy_decorators ? parent.kind == .Class_Declaration : ast.is_class_like(parent))
	case .Parameter:
		if !use_legacy_decorators { return false }
		return parent != nil && ast.body_of(parent) != nil && (parent.kind == .Constructor || parent.kind == .Method_Declaration || parent.kind == .Set_Accessor) &&
			get_this_parameter(parent) != node && grandparent != nil && grandparent.kind == .Class_Declaration
	}
	return false
}

node_is_decorated :: proc(use_legacy_decorators: bool, node: ^Node, parent: ^Node = nil, grandparent: ^Node = nil) -> bool {
	return has_decorators(node) && node_can_be_decorated(use_legacy_decorators, node, parent, grandparent)
}

node_or_child_is_decorated :: proc(use_legacy_decorators: bool, node: ^Node, parent: ^Node = nil, grandparent: ^Node = nil) -> bool {
	return node_is_decorated(use_legacy_decorators, node, parent, grandparent) || child_is_decorated(use_legacy_decorators, node, parent)
}

child_is_decorated :: proc(use_legacy_decorators: bool, node: ^Node, parent: ^Node = nil) -> bool {
	#partial switch node.kind {
	case .Class_Declaration, .Class_Expression:
		if node.kind == .Class_Expression && use_legacy_decorators { return false }
		for m in ast.nodes(node.data.(ast.Class_Like).members) { if node_or_child_is_decorated(use_legacy_decorators, m, node, parent) { return true } }
	case .Method_Declaration, .Set_Accessor, .Constructor:
		for p in ast.parameters_of(node).nodes { if node_is_decorated(use_legacy_decorators, p, node, parent) { return true } }
	}
	return false
}

class_or_constructor_parameter_is_decorated :: proc(use_legacy_decorators: bool, node: ^Node) -> bool {
	if node_is_decorated(use_legacy_decorators, node) { return true }
	ctor := get_first_constructor_with_body(node)
	return ctor != nil && child_is_decorated(use_legacy_decorators, ctor, node)
}

resolution_extension_is_ts :: proc(ext: string) -> bool {
	switch ext {
	case ".ts", ".tsx", ".d.ts", ".mts", ".d.mts", ".cts", ".d.cts":
		return true
	}
	return false
}
