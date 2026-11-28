package ast

// Emit-time annotations (TypeScript's EmitNode, EmitFlags, AutoGenerateInfo).

Emit_Flag :: enum u32 {
	Single_Line,
	Multi_Line,
	Advise_On_Emit_Node,
	No_Substitution,
	Captures_This,
	No_Leading_Source_Map,
	No_Trailing_Source_Map,
	No_Nested_Source_Maps,
	No_Token_Leading_Source_Maps,
	No_Token_Trailing_Source_Maps,
	No_Leading_Comments,
	No_Trailing_Comments,
	No_Nested_Comments,
	Helper_Name,
	Export_Name,
	Local_Name,
	Internal_Name,
	Indented,
	No_Indentation,
	Async_Function_Body,
	Reuse_Temp_Variable_Scope,
	Custom_Prologue,
	No_Hoisting,
	Iterator,
	No_Ascii_Escaping,
}
Emit_Flags :: bit_set[Emit_Flag; u32]

EF_NO_SOURCE_MAP :: Emit_Flags{.No_Leading_Source_Map, .No_Trailing_Source_Map}
EF_NO_TOKEN_SOURCE_MAPS :: Emit_Flags{.No_Token_Leading_Source_Maps, .No_Token_Trailing_Source_Maps}
EF_NO_COMMENTS :: Emit_Flags{.No_Leading_Comments, .No_Trailing_Comments}

Internal_Emit_Flag :: enum u8 {
	TypeScript_Class_Wrapper,
	Never_Apply_Import_Helper,
	Ignore_Source_Newlines,
	Immutable,
	Indirect_Call,
	Transform_Private_Static_Elements,
}
Internal_Emit_Flags :: bit_set[Internal_Emit_Flag; u8]

Synthesized_Comment :: struct {
	kind:                Kind, // Single_Line_Comment_Trivia / Multi_Line_Comment_Trivia
	text:                string,
	has_trailing_new_line: bool,
	has_leading_new_line:  bool,
}

Text_Range :: struct {
	pos, end: int,
}

// Source_Map_Range: a text range, optionally in another source.
Source_Map_Range :: struct {
	pos, end: int,
	source:   rawptr, // emitter's source map source; nil = current file
}

Emit_Helper :: struct {
	name:         string,
	scoped:       bool,
	text:         string,
	// text_callback is used instead of text when set (helpers that refer to
	// other unscoped helpers by unique name).
	text_callback: proc(make_unique_name: proc(user: rawptr, name: string) -> string, user: rawptr) -> string,
	priority:     int,
	has_priority: bool,
	dependencies: []^Emit_Helper,
	import_name:  string,
}

Generated_Identifier_Kind :: enum u8 {
	None,
	Auto,
	Loop,
	Unique,
	Node,
}

Generated_Identifier_Flag :: enum u8 {
	Reserved_In_Nested_Scopes,
	Optimistic,
	File_Level,
	Allow_Name_Substitution,
}
Generated_Identifier_Flags :: bit_set[Generated_Identifier_Flag; u8]

Auto_Generate_Info :: struct {
	kind:   Generated_Identifier_Kind,
	flags:  Generated_Identifier_Flags,
	id:     int,
	prefix: string,
	// TS GeneratedNamePart {prefix, node, suffix} used as the prefix: when
	// prefix_node is set, `prefix` is the part's prefix and prefix_node_suffix
	// its suffix.
	prefix_node: ^Node,
	prefix_node_suffix: string,
	suffix: string,
}

Constant_Value :: union {
	f64,
	string,
}

Emit_Node :: struct {
	flags:                   Emit_Flags,
	internal_flags:          Internal_Emit_Flags,
	leading_comments:        [dynamic]Synthesized_Comment,
	trailing_comments:       [dynamic]Synthesized_Comment,
	comment_range:           Maybe(Text_Range),
	source_map_range:        Maybe(Source_Map_Range),
	token_source_map_ranges: map[Kind]Source_Map_Range,
	constant_value:          Constant_Value,
	external_helpers_module_name: ^Node,
	external_helpers:        bool,
	helpers:                 [dynamic]^Emit_Helper,
	starts_on_new_line:      Maybe(bool),
	type_node:               ^Node,
	class_this:              ^Node,
	assigned_name:           ^Node,
	auto_generate:           ^Auto_Generate_Info,
	generated_import_reference: ^Node,
}

get_or_create_emit_node :: proc(node: ^Node) -> ^Emit_Node {
	if node.emit_node == nil {
		node.emit_node = new(Emit_Node)
	}
	return node.emit_node
}

get_emit_flags :: proc(node: ^Node) -> Emit_Flags {
	return node.emit_node != nil ? node.emit_node.flags : {}
}

get_internal_emit_flags :: proc(node: ^Node) -> Internal_Emit_Flags {
	return node.emit_node != nil ? node.emit_node.internal_flags : {}
}

set_emit_flags :: proc(node: ^Node, flags: Emit_Flags) -> ^Node {
	get_or_create_emit_node(node).flags = flags
	return node
}

add_emit_flags :: proc(node: ^Node, flags: Emit_Flags) -> ^Node {
	e := get_or_create_emit_node(node)
	e.flags += flags
	return node
}

set_internal_emit_flags :: proc(node: ^Node, flags: Internal_Emit_Flags) -> ^Node {
	get_or_create_emit_node(node).internal_flags = flags
	return node
}

add_internal_emit_flags :: proc(node: ^Node, flags: Internal_Emit_Flags) -> ^Node {
	e := get_or_create_emit_node(node)
	e.internal_flags += flags
	return node
}

// get_source_map_range: TS getSourceMapRange (defaults to the node itself).
get_source_map_range :: proc(node: ^Node) -> Source_Map_Range {
	if node.emit_node != nil {
		if r, ok := node.emit_node.source_map_range.?; ok { return r }
	}
	return {node.pos, node.end, nil}
}

set_source_map_range :: proc(node: ^Node, r: Maybe(Source_Map_Range)) -> ^Node {
	get_or_create_emit_node(node).source_map_range = r
	return node
}

get_token_source_map_range :: proc(node: ^Node, token: Kind) -> (Source_Map_Range, bool) {
	if node.emit_node == nil || node.emit_node.token_source_map_ranges == nil { return {}, false }
	r, ok := node.emit_node.token_source_map_ranges[token]
	return r, ok
}

set_token_source_map_range :: proc(node: ^Node, token: Kind, r: Source_Map_Range) -> ^Node {
	e := get_or_create_emit_node(node)
	if e.token_source_map_ranges == nil { e.token_source_map_ranges = make(map[Kind]Source_Map_Range) }
	e.token_source_map_ranges[token] = r
	return node
}

get_comment_range :: proc(node: ^Node) -> Text_Range {
	if node.emit_node != nil {
		if r, ok := node.emit_node.comment_range.?; ok { return r }
	}
	return {node.pos, node.end}
}

set_comment_range :: proc(node: ^Node, r: Text_Range) -> ^Node {
	get_or_create_emit_node(node).comment_range = r
	return node
}

get_starts_on_new_line :: proc(node: ^Node) -> (bool, bool) {
	if node.emit_node != nil {
		if v, ok := node.emit_node.starts_on_new_line.?; ok { return v, true }
	}
	return false, false
}

set_starts_on_new_line :: proc(node: ^Node, v: bool) -> ^Node {
	get_or_create_emit_node(node).starts_on_new_line = v
	return node
}

get_synthetic_leading_comments :: proc(node: ^Node) -> []Synthesized_Comment {
	return node.emit_node != nil ? node.emit_node.leading_comments[:] : nil
}

get_synthetic_trailing_comments :: proc(node: ^Node) -> []Synthesized_Comment {
	return node.emit_node != nil ? node.emit_node.trailing_comments[:] : nil
}

add_synthetic_leading_comment :: proc(node: ^Node, kind: Kind, text: string, has_trailing_new_line := false) -> ^Node {
	e := get_or_create_emit_node(node)
	append(&e.leading_comments, Synthesized_Comment{kind = kind, text = text, has_trailing_new_line = has_trailing_new_line})
	return node
}

add_synthetic_trailing_comment :: proc(node: ^Node, kind: Kind, text: string, has_trailing_new_line := false) -> ^Node {
	e := get_or_create_emit_node(node)
	append(&e.trailing_comments, Synthesized_Comment{kind = kind, text = text, has_trailing_new_line = has_trailing_new_line})
	return node
}

get_constant_value :: proc(node: ^Node) -> Constant_Value {
	return node.emit_node != nil ? node.emit_node.constant_value : nil
}

set_constant_value :: proc(node: ^Node, v: Constant_Value) -> ^Node {
	get_or_create_emit_node(node).constant_value = v
	return node
}

add_emit_helper :: proc(node: ^Node, helper: ^Emit_Helper) -> ^Node {
	e := get_or_create_emit_node(node)
	for h in e.helpers { if h == helper { return node } }
	append(&e.helpers, helper)
	return node
}

add_emit_helpers :: proc(node: ^Node, helpers: []^Emit_Helper) -> ^Node {
	for h in helpers { add_emit_helper(node, h) }
	return node
}

get_emit_helpers :: proc(node: ^Node) -> []^Emit_Helper {
	return node.emit_node != nil ? node.emit_node.helpers[:] : nil
}

get_auto_generate :: proc(node: ^Node) -> ^Auto_Generate_Info {
	return node != nil && node.emit_node != nil ? node.emit_node.auto_generate : nil
}

// is_generated_identifier: TS isGeneratedIdentifier.
is_generated_identifier :: proc(node: ^Node) -> bool {
	return node != nil && node.kind == .Identifier && get_auto_generate(node) != nil
}

is_generated_private_identifier :: proc(node: ^Node) -> bool {
	return node != nil && node.kind == .Private_Identifier && get_auto_generate(node) != nil
}

// get_original_node: TS getOriginalNode.
get_original_node :: proc(node: ^Node) -> ^Node {
	n := node
	if n != nil {
		for n.original != nil { n = n.original }
	}
	return n
}

// get_parse_tree_node: TS getParseTreeNode (nil for synthesized nodes).
get_parse_tree_node :: proc(node: ^Node) -> ^Node {
	if node == nil { return nil }
	if .Synthesized not_in node.flags { return node }
	n := node.original
	for n != nil {
		if .Synthesized not_in n.flags { return n }
		n = n.original
	}
	return nil
}

is_parse_tree_node :: proc(node: ^Node) -> bool {
	return .Synthesized not_in node.flags
}

// set_original_node: TS setOriginalNode (merges the original's emit node).
set_original_node :: proc(node, original: ^Node) -> ^Node {
	if node == nil { return node }
	node.original = original
	if original != nil && original.emit_node != nil {
		merge_emit_node(original.emit_node, get_or_create_emit_node(node))
	}
	return node
}

@(private = "file")
merge_emit_node :: proc(src, dst: ^Emit_Node) {
	// TS mergeEmitNode: copies when the destination lacks a value.
	if len(src.leading_comments) > 0 {
		lc := make([dynamic]Synthesized_Comment)
		append(&lc, ..src.leading_comments[:])
		append(&lc, ..dst.leading_comments[:])
		dst.leading_comments = lc
	}
	if len(src.trailing_comments) > 0 {
		tc := make([dynamic]Synthesized_Comment)
		append(&tc, ..src.trailing_comments[:])
		append(&tc, ..dst.trailing_comments[:])
		dst.trailing_comments = tc
	}
	if src.flags != {} { dst.flags = src.flags }
	if src.internal_flags != {} { dst.internal_flags = src.internal_flags - {.Immutable} }
	if r, ok := src.comment_range.?; ok { dst.comment_range = r }
	if r, ok := src.source_map_range.?; ok { dst.source_map_range = r }
	if src.token_source_map_ranges != nil {
		if dst.token_source_map_ranges == nil { dst.token_source_map_ranges = make(map[Kind]Source_Map_Range) }
		for k, v in src.token_source_map_ranges { dst.token_source_map_ranges[k] = v }
	}
	if src.constant_value != nil { dst.constant_value = src.constant_value }
	for h in src.helpers {
		found := false
		for d in dst.helpers { if d == h { found = true; break } }
		if !found { append(&dst.helpers, h) }
	}
	if v, ok := src.starts_on_new_line.?; ok { dst.starts_on_new_line = v }
	if src.class_this != nil { dst.class_this = src.class_this }
	if src.assigned_name != nil { dst.assigned_name = src.assigned_name }
}
