package emitter

// The printer: TypeScript's createPrinter (emitter.ts). Turns a (possibly
// transformed) syntax tree back into source text, preserving comments.

import "core:slice"
import "core:strconv"
import "core:strings"
import "core:unicode/utf8"

import "../ast"
import "../scanner"
import "../utils"

Node :: ast.Node
Kind :: ast.Kind
Node_List :: ast.Node_List

Emit_Hint :: enum u8 {
	Source_File,
	Expression,
	Identifier_Name,
	Mapped_Type_Parameter,
	Unspecified,
	Embedded_Statement,
	Jsx_Attribute_Value,
	Import_Type_Node_Attributes,
}

// List_Format mirrors TypeScript's ListFormat.
List_Format :: distinct u32

LF_NONE                    :: List_Format(0)
LF_SINGLE_LINE             :: List_Format(0)
LF_MULTI_LINE              :: List_Format(1 << 0)
LF_PRESERVE_LINES          :: List_Format(1 << 1)
LF_LINES_MASK              :: LF_SINGLE_LINE | LF_MULTI_LINE | LF_PRESERVE_LINES
LF_NOT_DELIMITED           :: List_Format(0)
LF_BAR_DELIMITED           :: List_Format(1 << 2)
LF_AMPERSAND_DELIMITED     :: List_Format(1 << 3)
LF_COMMA_DELIMITED         :: List_Format(1 << 4)
LF_ASTERISK_DELIMITED      :: List_Format(1 << 5)
LF_DELIMITERS_MASK         :: LF_BAR_DELIMITED | LF_AMPERSAND_DELIMITED | LF_COMMA_DELIMITED | LF_ASTERISK_DELIMITED
LF_ALLOW_TRAILING_COMMA    :: List_Format(1 << 6)
LF_INDENTED                :: List_Format(1 << 7)
LF_SPACE_BETWEEN_BRACES    :: List_Format(1 << 8)
LF_SPACE_BETWEEN_SIBLINGS  :: List_Format(1 << 9)
LF_BRACES                  :: List_Format(1 << 10)
LF_PARENTHESIS             :: List_Format(1 << 11)
LF_ANGLE_BRACKETS          :: List_Format(1 << 12)
LF_SQUARE_BRACKETS         :: List_Format(1 << 13)
LF_BRACKETS_MASK           :: LF_BRACES | LF_PARENTHESIS | LF_ANGLE_BRACKETS | LF_SQUARE_BRACKETS
LF_OPTIONAL_IF_UNDEFINED   :: List_Format(1 << 14)
LF_OPTIONAL_IF_EMPTY       :: List_Format(1 << 15)
LF_OPTIONAL                :: LF_OPTIONAL_IF_UNDEFINED | LF_OPTIONAL_IF_EMPTY
LF_PREFER_NEW_LINE         :: List_Format(1 << 16)
LF_NO_TRAILING_NEW_LINE    :: List_Format(1 << 17)
LF_NO_INTERVENING_COMMENTS :: List_Format(1 << 18)
LF_NO_SPACE_IF_EMPTY       :: List_Format(1 << 19)
LF_SINGLE_ELEMENT          :: List_Format(1 << 20)
LF_SPACE_AFTER_LIST        :: List_Format(1 << 21)

LF_MODIFIERS                        :: LF_SINGLE_LINE | LF_SPACE_BETWEEN_SIBLINGS | LF_NO_INTERVENING_COMMENTS | LF_SPACE_AFTER_LIST
LF_HERITAGE_CLAUSES                 :: LF_SINGLE_LINE | LF_SPACE_BETWEEN_SIBLINGS
LF_SINGLE_LINE_TYPE_LITERAL_MEMBERS :: LF_SINGLE_LINE | LF_SPACE_BETWEEN_BRACES | LF_SPACE_BETWEEN_SIBLINGS
LF_MULTI_LINE_TYPE_LITERAL_MEMBERS  :: LF_MULTI_LINE | LF_INDENTED | LF_OPTIONAL_IF_EMPTY
LF_SINGLE_LINE_TUPLE_TYPE_ELEMENTS  :: LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE
LF_MULTI_LINE_TUPLE_TYPE_ELEMENTS   :: LF_COMMA_DELIMITED | LF_INDENTED | LF_SPACE_BETWEEN_SIBLINGS | LF_MULTI_LINE
LF_UNION_TYPE_CONSTITUENTS          :: LF_BAR_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE
LF_INTERSECTION_TYPE_CONSTITUENTS   :: LF_AMPERSAND_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE
LF_OBJECT_BINDING_PATTERN_ELEMENTS  :: LF_SINGLE_LINE | LF_ALLOW_TRAILING_COMMA | LF_SPACE_BETWEEN_BRACES | LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_NO_SPACE_IF_EMPTY
LF_ARRAY_BINDING_PATTERN_ELEMENTS   :: LF_SINGLE_LINE | LF_ALLOW_TRAILING_COMMA | LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_NO_SPACE_IF_EMPTY
LF_OBJECT_LITERAL_EXPRESSION_PROPERTIES :: LF_PRESERVE_LINES | LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SPACE_BETWEEN_BRACES | LF_INDENTED | LF_BRACES | LF_NO_SPACE_IF_EMPTY
LF_IMPORT_ATTRIBUTES                :: LF_PRESERVE_LINES | LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SPACE_BETWEEN_BRACES | LF_INDENTED | LF_BRACES | LF_NO_SPACE_IF_EMPTY
LF_ARRAY_LITERAL_EXPRESSION_ELEMENTS :: LF_PRESERVE_LINES | LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_ALLOW_TRAILING_COMMA | LF_INDENTED | LF_SQUARE_BRACKETS
LF_COMMA_LIST_ELEMENTS              :: LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE
LF_CALL_EXPRESSION_ARGUMENTS        :: LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE | LF_PARENTHESIS
LF_NEW_EXPRESSION_ARGUMENTS         :: LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE | LF_PARENTHESIS | LF_OPTIONAL_IF_UNDEFINED
LF_TEMPLATE_EXPRESSION_SPANS        :: LF_SINGLE_LINE | LF_NO_INTERVENING_COMMENTS
LF_SINGLE_LINE_BLOCK_STATEMENTS     :: LF_SPACE_BETWEEN_BRACES | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE
LF_MULTI_LINE_BLOCK_STATEMENTS      :: LF_INDENTED | LF_MULTI_LINE
LF_VARIABLE_DECLARATION_LIST        :: LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE
LF_SINGLE_LINE_FUNCTION_BODY_STATEMENTS :: LF_SINGLE_LINE | LF_SPACE_BETWEEN_SIBLINGS | LF_SPACE_BETWEEN_BRACES
LF_MULTI_LINE_FUNCTION_BODY_STATEMENTS :: LF_MULTI_LINE
LF_CLASS_HERITAGE_CLAUSES           :: LF_SINGLE_LINE
LF_CLASS_MEMBERS                    :: LF_INDENTED | LF_MULTI_LINE
LF_INTERFACE_MEMBERS                :: LF_INDENTED | LF_MULTI_LINE
LF_ENUM_MEMBERS                     :: LF_COMMA_DELIMITED | LF_INDENTED | LF_MULTI_LINE
LF_CASE_BLOCK_CLAUSES               :: LF_INDENTED | LF_MULTI_LINE
LF_NAMED_IMPORTS_OR_EXPORTS_ELEMENTS :: LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_ALLOW_TRAILING_COMMA | LF_SINGLE_LINE | LF_SPACE_BETWEEN_BRACES | LF_NO_SPACE_IF_EMPTY
LF_JSX_ELEMENT_OR_FRAGMENT_CHILDREN :: LF_SINGLE_LINE | LF_NO_INTERVENING_COMMENTS
LF_JSX_ELEMENT_ATTRIBUTES           :: LF_SINGLE_LINE | LF_SPACE_BETWEEN_SIBLINGS | LF_NO_INTERVENING_COMMENTS
LF_CASE_OR_DEFAULT_CLAUSE_STATEMENTS :: LF_INDENTED | LF_MULTI_LINE | LF_NO_TRAILING_NEW_LINE | LF_OPTIONAL_IF_EMPTY
LF_HERITAGE_CLAUSE_TYPES            :: LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE
LF_SOURCE_FILE_STATEMENTS           :: LF_MULTI_LINE | LF_NO_TRAILING_NEW_LINE
LF_DECORATORS                       :: LF_MULTI_LINE | LF_OPTIONAL | LF_SPACE_AFTER_LIST
LF_TYPE_ARGUMENTS                   :: LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE | LF_ANGLE_BRACKETS | LF_OPTIONAL
LF_TYPE_PARAMETERS                  :: LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE | LF_ANGLE_BRACKETS | LF_OPTIONAL
LF_PARAMETERS                       :: LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE | LF_PARENTHESIS
LF_INDEX_SIGNATURE_PARAMETERS       :: LF_COMMA_DELIMITED | LF_SPACE_BETWEEN_SIBLINGS | LF_SINGLE_LINE | LF_INDENTED | LF_SQUARE_BRACKETS

// Paren_Rule: a parenthesizer rule (see parenthesizer.odin).
Paren_Rule :: struct {
	fn: proc(n: ^Node, op: Kind) -> ^Node,
	op: Kind,
}

rule :: proc(fn: proc(n: ^Node, op: Kind) -> ^Node, op := Kind.Unknown) -> Paren_Rule { return {fn, op} }

apply_rule :: proc(r: Paren_Rule, n: ^Node) -> ^Node { return r.fn != nil ? r.fn(n, r.op) : n }

Printer_Options :: struct {
	remove_comments:               bool,
	new_line:                      string, // "\n" (default) or "\r\n"
	target:                        int,    // core.Script_Target ordinal
	module_kind:                   int,
	never_ascii_escape:            bool,
	terminate_unterminated_literals: bool,
	no_emit_helpers:               bool,
	omit_trailing_semicolon:       bool,
	preserve_source_newlines:      bool,
	only_print_js_doc_style:       bool,
}

// Print_Handlers: TS PrintHandlers. `user` is passed back to each.
Print_Handlers :: struct {
	user:                         rawptr,
	has_global_name:              proc(user: rawptr, name: string) -> bool,
	// on_emit_node must call `printer_emit_next(p, hint, node)` to continue.
	on_emit_node:                 proc(user: rawptr, p: ^Printer, hint: Emit_Hint, node: ^Node),
	is_emit_notification_enabled: proc(user: rawptr, node: ^Node) -> bool,
	substitute_node:              proc(user: rawptr, hint: Emit_Hint, node: ^Node) -> ^Node,
	has_recorded_external_helpers: proc(user: rawptr, sf: ^ast.Source_File) -> bool,
}

@(private)
Phase :: enum u8 {
	Notification,
	Substitution,
	Comments,
	Source_Maps,
	Emit,
}

@(private)
Detached_Comment_Info :: struct {
	node_pos, detached_comment_end_pos: int,
}

TEMP_FLAGS_AUTO       :: 0x00000000
TEMP_FLAGS_COUNT_MASK :: 0x0FFFFFFF
TEMP_FLAGS_I          :: 0x10000000

Name_Set :: map[string]struct{}

Printer :: struct {
	options:  Printer_Options,
	handlers: Print_Handlers,
	writer:   ^Text_Writer,
	own_writer: Text_Writer,
	new_line: string,

	current_source_file: ^ast.Source_File,
	current_line_map:    []int,
	file_identifiers:    map[^ast.Source_File]^Name_Set,

	node_to_generated_name:         map[^Node]string,
	node_to_generated_private_name: map[^Node]string,
	auto_generated_id_to_name:      map[int]string,
	generated_names:                Name_Set,
	formatted_name_temp_flags_stack: [dynamic]^map[string]int,
	formatted_name_temp_flags:      ^map[string]int,
	private_name_temp_flags_stack:  [dynamic]int,
	private_name_temp_flags:        int,
	temp_flags_stack:               [dynamic]int,
	temp_flags:                     int,
	reserved_names_stack:           [dynamic]^Name_Set,
	reserved_names:                 ^Name_Set,
	reserved_private_names_stack:   [dynamic]^Name_Set,
	reserved_private_names:         ^Name_Set,
	preserve_source_newlines:       bool,
	next_list_element_pos:          int,
	has_next_list_element_pos:      bool,

	container_pos:                  int,
	container_end:                  int,
	declaration_list_container_end: int,
	detached_comments_info:         [dynamic]Detached_Comment_Info,
	has_written_comment:            bool,
	comments_disabled:              bool,
	last_substitution:              ^Node,
	current_paren_rule:             Paren_Rule,
	bundled_helpers:                map[string]bool,
	is_own_file_emit:               bool,

	// source maps (nil generator: disabled)
	source_map:                     ^Source_Map_Generator,
	source_maps_disabled:           bool,
	source_map_source:              ^ast.Source_File,
	source_map_source_index:        int,
	source_map_line_map:            []int,
	source_map_sources_directory:   string,
	source_map_inline_sources:      bool,
	source_map_source_name:         proc(sources_directory, file_name: string) -> string,
}

// printer_set_source_map enables source maps for the next print_file.
// source_name maps a source file name to the path recorded in the map.
printer_set_source_map :: proc(p: ^Printer, g: ^Source_Map_Generator, sources_directory: string, inline_sources: bool, source_name: proc(sources_directory, file_name: string) -> string) {
	p.source_map = g
	p.source_map_sources_directory = sources_directory
	p.source_map_inline_sources = inline_sources
	p.source_map_source_name = source_name
	p.source_maps_disabled = g == nil
	p.source_map_source = nil
}

printer_make :: proc(options: Printer_Options = {}, handlers: Print_Handlers = {}) -> ^Printer {
	p := new(Printer)
	p.options = options
	p.handlers = handlers
	p.new_line = options.new_line != "" ? options.new_line : "\n"
	p.comments_disabled = options.remove_comments
	p.preserve_source_newlines = options.preserve_source_newlines
	p.bundled_helpers = make(map[string]bool)
	p.file_identifiers = make(map[^ast.Source_File]^Name_Set)
	writer_init(&p.own_writer, p.new_line)
	printer_reset(p)
	return p
}

@(private)
printer_reset :: proc(p: ^Printer) {
	p.node_to_generated_name = make(map[^Node]string)
	p.node_to_generated_private_name = make(map[^Node]string)
	p.auto_generated_id_to_name = make(map[int]string)
	p.generated_names = make(Name_Set)
	p.formatted_name_temp_flags_stack = make([dynamic]^map[string]int)
	p.formatted_name_temp_flags = new(map[string]int)
	p.private_name_temp_flags_stack = make([dynamic]int)
	p.private_name_temp_flags = TEMP_FLAGS_AUTO
	p.temp_flags_stack = make([dynamic]int)
	p.temp_flags = TEMP_FLAGS_AUTO
	p.reserved_names_stack = make([dynamic]^Name_Set)
	p.reserved_names = nil
	p.reserved_private_names_stack = make([dynamic]^Name_Set)
	p.reserved_private_names = nil
	p.current_source_file = nil
	p.current_line_map = nil
	p.detached_comments_info = nil
	p.container_pos = -1
	p.container_end = -1
	p.declaration_list_container_end = -1
	p.writer = nil
}

// print_file: TS printer.printFile.
print_file :: proc(p: ^Printer, sf: ^ast.Source_File, root: ^Node = nil) -> string {
	writer_reset(&p.own_writer)
	write_file(p, sf, &p.own_writer, root)
	return strings.clone(writer_text(&p.own_writer))
}

// print_node: TS printer.printNode.
print_node :: proc(p: ^Printer, hint: Emit_Hint, node: ^Node, sf: ^ast.Source_File) -> string {
	writer_reset(&p.own_writer)
	write_node(p, hint, node, sf, &p.own_writer)
	return strings.clone(writer_text(&p.own_writer))
}

write_node :: proc(p: ^Printer, hint: Emit_Hint, node: ^Node, sf: ^ast.Source_File, output: ^Text_Writer) {
	previous := p.writer
	set_writer(p, output)
	print_(p, hint, node, sf)
	printer_reset(p)
	p.writer = previous
}

// write_file: TS writeFile. `root` is the (transformed) Source_File node to
// print; it defaults to sf.root.
write_file :: proc(p: ^Printer, sf: ^ast.Source_File, output: ^Text_Writer, root: ^Node = nil) {
	p.is_own_file_emit = true
	previous := p.writer
	set_writer(p, output)
	node := root != nil ? root : sf.root
	set_source_file(p, sf)
	emit_shebang_if_needed(p, sf)
	emit_prologue_directives(p, statements_of_source_file(node), sf)
	print_(p, .Source_File, node, sf)
	printer_reset(p)
	p.writer = previous
}

@(private)
set_writer :: proc(p: ^Printer, w: ^Text_Writer) {
	if w != nil && p.options.omit_trailing_semicolon { w.defer_semicolons = true }
	p.writer = w
}

@(private)
print_ :: proc(p: ^Printer, hint: Emit_Hint, node: ^Node, sf: ^ast.Source_File) {
	if sf != nil { set_source_file(p, sf) }
	pipeline_emit(p, hint, node, {})
}

@(private)
set_source_file :: proc(p: ^Printer, sf: ^ast.Source_File) {
	p.current_source_file = sf
	p.current_line_map = nil
	p.detached_comments_info = nil
	if sf != nil && p.source_map != nil { set_source_map_source(p, sf) }
}

// ---------------------------------------------------------------------------
// Source maps

@(private)
set_source_map_source :: proc(p: ^Printer, sf: ^ast.Source_File) {
	if p.source_maps_disabled || p.source_map_source == sf { return }
	p.source_map_source = sf
	p.source_map_line_map = utils.compute_line_starts(sf.text)[:]
	if sf.is_json { return }
	name := sf.file_name
	if p.source_map_source_name != nil { name = p.source_map_source_name(p.source_map_sources_directory, sf.file_name) }
	p.source_map_source_index = sm_add_source(p.source_map, name, sf.file_name)
	if p.source_map_inline_sources { sm_set_source_content(p.source_map, p.source_map_source_index, sf.text) }
}

// emit_pos: TS emitPos.
@(private)
emit_pos :: proc(p: ^Printer, pos: int) {
	if p.source_maps_disabled || p.source_map == nil || pos < 0 || p.source_map_source == nil || p.source_map_source.is_json { return }
	text := p.source_map_source.text
	lm := p.source_map_line_map
	line := utils.line_of_position(lm, pos)
	character := utf16_length(text[lm[line]:min(pos, len(text))])
	sm_add_mapping(p.source_map, p.writer.line_count, writer_utf16_column(p.writer), p.source_map_source_index, line, character, true)
}

@(private)
utf16_length :: proc(s: string) -> int {
	n := 0
	for r in s { n += r >= 0x10000 ? 2 : 1 }
	return n
}

@(private)
writer_utf16_column :: proc(w: ^Text_Writer) -> int {
	if w.line_start { return w.indent * INDENT_SIZE }
	out := strings.to_string(w.output)
	return utf16_length(out[w.line_pos:])
}

@(private)
emit_source_maps_before_node :: proc(p: ^Printer, node: ^Node) {
	flags := ast.get_emit_flags(node)
	r := ast.get_source_map_range(node)
	if node.kind != .Not_Emitted_Statement && .No_Leading_Source_Map not_in flags && r.pos >= 0 {
		if r.source == nil && p.source_map_source != nil {
			emit_pos(p, scanner.skip_trivia(p.source_map_source.text, r.pos))
		}
	}
	if .No_Nested_Source_Maps in flags { p.source_maps_disabled = true }
}

@(private)
emit_source_maps_after_node :: proc(p: ^Printer, node: ^Node) {
	flags := ast.get_emit_flags(node)
	r := ast.get_source_map_range(node)
	if .No_Nested_Source_Maps in flags { p.source_maps_disabled = false }
	if node.kind != .Not_Emitted_Statement && .No_Trailing_Source_Map not_in flags && r.end >= 0 && r.source == nil {
		emit_pos(p, r.end)
	}
}

@(private)
pipeline_emit_with_source_maps :: proc(p: ^Printer, hint: Emit_Hint, node: ^Node) {
	emit_source_maps_before_node(p, node)
	pipeline_emit_with_hint(p, hint, node)
	emit_source_maps_after_node(p, node)
}

@(private)
source_maps_apply :: proc(p: ^Printer, node: ^Node) -> bool {
	return p.source_map != nil && node.kind != .Source_File && !(.Json_File in node.flags)
}

// emit_token_with_source_map: TS emitTokenWithSourceMap.
@(private)
emit_token_with_source_map :: proc(p: ^Printer, node: ^Node, token: Kind, token_pos: int) -> int {
	if node != nil && (.Json_File in node.flags) { return write_token_text(p, token, token_pos) }
	flags: ast.Emit_Flags
	r: Maybe(ast.Source_Map_Range)
	if node != nil && node.emit_node != nil {
		flags = node.emit_node.flags
		if tr, ok := node.emit_node.token_source_map_ranges[token]; ok { r = tr }
	}
	pos := token_pos
	if rr, ok := r.?; ok { pos = rr.pos }
	if pos >= 0 && p.source_map_source != nil { pos = scanner.skip_trivia(p.source_map_source.text, pos) }
	if .No_Token_Leading_Source_Maps not_in flags && pos >= 0 { emit_pos(p, pos) }
	pos = write_token_text(p, token, pos)
	if rr, ok := r.?; ok { pos = rr.end }
	if .No_Token_Trailing_Source_Maps not_in flags && pos >= 0 { emit_pos(p, pos) }
	return pos
}

@(private)
get_current_line_map :: proc(p: ^Printer) -> []int {
	if p.current_line_map == nil && p.current_source_file != nil {
		p.current_line_map = utils.compute_line_starts(p.current_source_file.text)[:]
	}
	return p.current_line_map
}

statements_of_source_file :: proc(n: ^Node) -> ^Node_List {
	return n.data.(ast.Source_File_Data).statements
}

// ---------------------------------------------------------------------------
// Pipeline

emit :: proc(p: ^Printer, node: ^Node, rule: Paren_Rule = {}) {
	if node == nil { return }
	pipeline_emit(p, .Unspecified, node, rule)
}

emit_identifier_name :: proc(p: ^Printer, node: ^Node) {
	if node == nil { return }
	pipeline_emit(p, .Identifier_Name, node, {})
}

emit_expression :: proc(p: ^Printer, node: ^Node, rule: Paren_Rule = {}) {
	if node == nil { return }
	pipeline_emit(p, .Expression, node, rule)
}

@(private)
emit_jsx_attribute_value :: proc(p: ^Printer, node: ^Node) {
	pipeline_emit(p, node.kind == .String_Literal ? .Jsx_Attribute_Value : .Unspecified, node, {})
}

pipeline_emit :: proc(p: ^Printer, hint: Emit_Hint, node: ^Node, rule: Paren_Rule) {
	p.current_paren_rule = rule
	phase, n := get_pipeline_phase(p, .Notification, hint, node)
	run_phase(p, phase, hint, n)
	p.current_paren_rule = {}
}

@(private)
should_emit_comments :: proc(p: ^Printer, node: ^Node) -> bool {
	return !p.comments_disabled && node.kind != .Source_File
}

// get_pipeline_phase returns the phase to run, and the node to run it on
// (the substitution, when one applies).
@(private)
get_pipeline_phase :: proc(p: ^Printer, phase: Phase, hint: Emit_Hint, node: ^Node) -> (Phase, ^Node) {
	if phase <= .Notification {
		if p.handlers.on_emit_node != nil && (p.handlers.is_emit_notification_enabled == nil || p.handlers.is_emit_notification_enabled(p.handlers.user, node)) {
			return .Notification, node
		}
	}
	if phase <= .Substitution {
		if p.handlers.substitute_node != nil {
			sub := p.handlers.substitute_node(p.handlers.user, hint, node)
			if sub != nil && sub != node {
				if p.current_paren_rule.fn != nil { sub = apply_rule(p.current_paren_rule, sub) }
				// continue with the substituted node from the next phase
				return get_pipeline_phase(p, .Comments, hint, sub)
			}
		}
	}
	if phase <= .Comments {
		if should_emit_comments(p, node) { return .Comments, node }
	}
	if phase <= .Source_Maps {
		if source_maps_apply(p, node) { return .Source_Maps, node }
	}
	return .Emit, node
}

@(private)
run_phase :: proc(p: ^Printer, phase: Phase, hint: Emit_Hint, node: ^Node) {
	switch phase {
	case .Notification:
		p.handlers.on_emit_node(p.handlers.user, p, hint, node)
	case .Source_Maps:
		pipeline_emit_with_source_maps(p, hint, node)
	case .Substitution, .Emit:
		pipeline_emit_with_hint(p, hint, node)
	case .Comments:
		pipeline_emit_with_comments(p, hint, node)
	}
}

// printer_emit_next continues emit after an on_emit_node notification.
printer_emit_next :: proc(p: ^Printer, hint: Emit_Hint, node: ^Node) {
	phase, n := get_pipeline_phase(p, .Substitution, hint, node)
	run_phase(p, phase, hint, n)
}

@(private)
pipeline_emit_with_comments :: proc(p: ^Printer, hint: Emit_Hint, node: ^Node) {
	saved_pos, saved_end, saved_decl_end := p.container_pos, p.container_end, p.declaration_list_container_end
	emit_comments_before_node(p, node)
	if source_maps_apply(p, node) { pipeline_emit_with_source_maps(p, hint, node) } else { pipeline_emit_with_hint(p, hint, node) }
	emit_comments_after_node(p, node, saved_pos, saved_end, saved_decl_end)
}

@(private)
pipeline_emit_with_hint :: proc(p: ^Printer, hint: Emit_Hint, node: ^Node) {
	if p.preserve_source_newlines {
		saved := p.preserve_source_newlines
		if .Ignore_Source_Newlines in ast.get_internal_emit_flags(node) { p.preserve_source_newlines = false }
		pipeline_emit_with_hint_worker(p, hint, node)
		p.preserve_source_newlines = saved
	} else {
		pipeline_emit_with_hint_worker(p, hint, node)
	}
	p.current_paren_rule = {}
}

// ---------------------------------------------------------------------------
// Writers

write_ :: proc(p: ^Printer, s: string) { writer_write(p.writer, s) }
write_punctuation :: proc(p: ^Printer, s: string) { writer_write(p.writer, s) }
write_keyword :: proc(p: ^Printer, s: string) { writer_write(p.writer, s) }
write_operator :: proc(p: ^Printer, s: string) { writer_write(p.writer, s) }
write_space :: proc(p: ^Printer) { writer_write(p.writer, " ") }
write_literal :: proc(p: ^Printer, s: string) { writer_write_literal(p.writer, s) }
write_comment :: proc(p: ^Printer, s: string) { writer_write_comment(p.writer, s) }
write_trailing_semicolon :: proc(p: ^Printer) { writer_write_trailing_semicolon(p.writer) }

write_line :: proc(p: ^Printer, count := 1) {
	for i in 0 ..< count { writer_write_line(p.writer, i > 0) }
}

increase_indent :: proc(p: ^Printer) { writer_increase_indent(p.writer) }
decrease_indent :: proc(p: ^Printer) { writer_decrease_indent(p.writer) }

@(private)
write_token :: proc(p: ^Printer, token: Kind, pos: int, ctx: ^Node = nil) -> int {
	if p.source_map != nil && !p.source_maps_disabled { return emit_token_with_source_map(p, ctx, token, pos) }
	return write_token_text(p, token, pos)
}

@(private)
write_token_node :: proc(p: ^Printer, node: ^Node) {
	write_(p, ast.token_text(node.kind))
}

@(private)
write_token_text :: proc(p: ^Printer, token: Kind, pos := -1) -> int {
	s := ast.token_text(token)
	write_(p, s)
	return pos < 0 ? pos : pos + len(s)
}

@(private)
write_line_or_space :: proc(p: ^Printer, parent, prev, next: ^Node) {
	if .Single_Line in ast.get_emit_flags(parent) {
		write_space(p)
	} else if p.preserve_source_newlines {
		lines := get_lines_between_nodes(p, parent, prev, next)
		if lines > 0 { write_line(p, lines) } else { write_space(p) }
	} else {
		write_line(p)
	}
}

// write_lines: TS writeLines (helper text).
write_lines :: proc(p: ^Printer, text: string) {
	lines := make([dynamic]string, context.temp_allocator)
	start := 0
	i := 0
	for i < len(text) {
		if text[i] == '\r' || text[i] == '\n' {
			append(&lines, text[start:i])
			if text[i] == '\r' && i + 1 < len(text) && text[i + 1] == '\n' { i += 1 }
			i += 1
			start = i
		} else {
			i += 1
		}
	}
	append(&lines, text[start:])
	indentation := guess_indentation(lines[:])
	for line_text in lines {
		line := indentation > 0 && len(line_text) >= indentation ? line_text[indentation:] : line_text
		if len(line) > 0 {
			write_line(p)
			write_(p, line)
		}
	}
}

@(private)
guess_indentation :: proc(lines: []string) -> int {
	indentation := max(int)
	for line in lines {
		if len(line) == 0 { continue }
		i := 0
		for i < len(line) && i < indentation {
			if !scanner.is_white_space_like(rune(line[i])) { break }
			i += 1
		}
		if i < indentation { indentation = i }
		if indentation == 0 { return 0 }
	}
	return indentation == max(int) ? 0 : indentation
}

@(private)
write_lines_and_indent :: proc(p: ^Printer, line_count: int, write_space_if_not_indenting: bool) {
	if line_count > 0 {
		increase_indent(p)
		write_line(p, line_count)
	} else if write_space_if_not_indenting {
		write_space(p)
	}
}

@(private)
decrease_indent_if :: proc(p: ^Printer, v1: int, v2 := 0) {
	if v1 != 0 { decrease_indent(p) }
	if v2 != 0 { decrease_indent(p) }
}

// ---------------------------------------------------------------------------
// Line helpers

@(private)
position_is_synthesized :: #force_inline proc(pos: int) -> bool { return pos < 0 }

@(private)
node_is_synthesized :: #force_inline proc(n: ^Node) -> bool { return n.pos < 0 }

@(private)
line_of :: proc(p: ^Printer, pos: int) -> int {
	return utils.line_of_position(get_current_line_map(p), max(pos, 0))
}

@(private)
start_of_range :: proc(p: ^Printer, pos: int, include_comments := false) -> int {
	if pos < 0 { return -1 }
	return scanner.skip_trivia(p.current_source_file.text, pos, false, include_comments)
}

@(private)
positions_on_same_line :: proc(p: ^Printer, a, b: int) -> bool {
	return line_of(p, a) == line_of(p, b)
}

@(private)
range_is_on_single_line :: proc(p: ^Printer, n: ^Node) -> bool {
	return positions_on_same_line(p, start_of_range(p, n.pos), n.end)
}

@(private)
range_start_positions_on_same_line :: proc(p: ^Printer, a, b: ^Node) -> bool {
	return positions_on_same_line(p, start_of_range(p, a.pos), start_of_range(p, b.pos))
}

@(private)
range_end_positions_on_same_line :: proc(p: ^Printer, a_end, b_end: int) -> bool {
	return positions_on_same_line(p, a_end, b_end)
}

@(private)
range_end_on_same_line_as_range_start :: proc(p: ^Printer, a_end: int, b_pos: int) -> bool {
	return positions_on_same_line(p, a_end, start_of_range(p, b_pos))
}

@(private)
lines_between_range_end_and_range_start :: proc(p: ^Printer, a_end, b_pos: int, include_comments: bool) -> int {
	next_start := start_of_range(p, b_pos, include_comments)
	return line_of(p, next_start) - line_of(p, a_end)
}

@(private)
lines_between_position_and_preceding_non_whitespace :: proc(p: ^Printer, pos, stop_pos: int, include_comments: bool) -> int {
	start := scanner.skip_trivia(p.current_source_file.text, pos, false, include_comments)
	prev := get_previous_non_whitespace_position(p.current_source_file.text, start, stop_pos)
	return line_of(p, start) - line_of(p, prev >= 0 ? prev : stop_pos)
}

@(private)
lines_between_position_and_next_non_whitespace :: proc(p: ^Printer, pos, stop_pos: int, include_comments: bool) -> int {
	next := scanner.skip_trivia(p.current_source_file.text, pos, false, include_comments)
	return line_of(p, min(stop_pos, next)) - line_of(p, pos)
}

@(private)
get_previous_non_whitespace_position :: proc(text: string, pos_in: int, stop_pos := 0) -> int {
	pos := pos_in - 1
	for pos >= stop_pos {
		if !scanner.is_white_space_like(rune(text[pos])) { return pos }
		pos -= 1
	}
	return -1
}

@(private)
get_effective_lines :: proc(p: ^Printer, f: proc(p: ^Printer, a, b: int, include_comments: bool) -> int, a, b: int) -> int {
	lines := f(p, a, b, true)
	if lines == 0 { return f(p, a, b, false) }
	return lines
}

@(private)
get_lines_between_nodes :: proc(p: ^Printer, parent_in, node1, node2: ^Node) -> int {
	if .No_Indentation in ast.get_emit_flags(parent_in) { return 0 }
	parent := skip_synthesized_parentheses(parent_in)
	n1 := skip_synthesized_parentheses(node1)
	n2 := skip_synthesized_parentheses(node2)
	if v, ok := ast.get_starts_on_new_line(n2); ok && v { return 1 }
	if p.current_source_file != nil && !node_is_synthesized(parent) && !node_is_synthesized(n1) && !node_is_synthesized(n2) {
		if p.preserve_source_newlines {
			return get_effective_lines(p, lines_between_range_end_and_range_start, n1.end, n2.pos)
		}
		return range_end_on_same_line_as_range_start(p, n1.end, n2.pos) ? 0 : 1
	}
	return 0
}

@(private)
skip_synthesized_parentheses :: proc(n: ^Node) -> ^Node {
	n := n
	for n.kind == .Parenthesized_Expression && node_is_synthesized(n) {
		n = n.data.(ast.Single).child
	}
	return n
}

@(private)
synthesized_node_starts_on_new_line :: proc(n: ^Node, format: List_Format) -> bool {
	if node_is_synthesized(n) {
		if v, ok := ast.get_starts_on_new_line(n); ok { return v }
		return format & LF_PREFER_NEW_LINE != 0
	}
	return format & LF_PREFER_NEW_LINE != 0
}

@(private)
get_leading_line_terminator_count :: proc(p: ^Printer, parent, first_child: ^Node, format: List_Format) -> int {
	if format & LF_PRESERVE_LINES != 0 || p.preserve_source_newlines {
		if format & LF_PREFER_NEW_LINE != 0 { return 1 }
		if first_child == nil {
			return parent == nil || p.current_source_file != nil && range_is_on_single_line(p, parent) ? 0 : 1
		}
		if p.has_next_list_element_pos && first_child.pos == p.next_list_element_pos { return 0 }
		if first_child.kind == .Jsx_Text { return 0 }
		if p.current_source_file != nil && parent != nil && !position_is_synthesized(parent.pos) && !node_is_synthesized(first_child) &&
		   (first_child.parent == nil || ast.get_original_node(first_child.parent) == ast.get_original_node(parent)) {
			if p.preserve_source_newlines {
				return get_effective_lines(p, lines_between_position_and_preceding_non_whitespace, first_child.pos, parent.pos)
			}
			return range_start_positions_on_same_line(p, parent, first_child) ? 0 : 1
		}
		if synthesized_node_starts_on_new_line(first_child, format) { return 1 }
	}
	return format & LF_MULTI_LINE != 0 ? 1 : 0
}

@(private)
original_nodes_have_same_parent :: proc(a, b: ^Node) -> bool {
	na := ast.get_original_node(a)
	return na.parent != nil && na.parent == ast.get_original_node(b).parent
}

@(private)
get_separating_line_terminator_count :: proc(p: ^Printer, previous, next: ^Node, format: List_Format) -> int {
	if format & LF_PRESERVE_LINES != 0 || p.preserve_source_newlines {
		if previous == nil || next == nil { return 0 }
		if next.kind == .Jsx_Text { return 0 }
		if p.current_source_file != nil && !node_is_synthesized(previous) && !node_is_synthesized(next) {
			if p.preserve_source_newlines && sibling_node_positions_are_comparable(previous, next) {
				return get_effective_lines(p, lines_between_range_end_and_range_start, previous.end, next.pos)
			} else if !p.preserve_source_newlines && original_nodes_have_same_parent(previous, next) {
				return range_end_on_same_line_as_range_start(p, previous.end, next.pos) ? 0 : 1
			}
			return format & LF_PREFER_NEW_LINE != 0 ? 1 : 0
		} else if synthesized_node_starts_on_new_line(previous, format) || synthesized_node_starts_on_new_line(next, format) {
			return 1
		}
	} else if v, ok := ast.get_starts_on_new_line(next); ok && v {
		return 1
	}
	return format & LF_MULTI_LINE != 0 ? 1 : 0
}

@(private)
sibling_node_positions_are_comparable :: proc(previous, next: ^Node) -> bool {
	if next.pos < previous.end { return false }
	prev := ast.get_original_node(previous)
	nxt := ast.get_original_node(next)
	parent := prev.parent
	if parent == nil || parent != nxt.parent { return false }
	list := containing_node_list(prev)
	if list == nil { return false }
	idx := -1
	for c, i in list.nodes { if c == prev { idx = i; break } }
	return idx >= 0 && idx + 1 < len(list.nodes) && list.nodes[idx + 1] == nxt
}

// containing_node_list: TS getContainingNodeArray (the common cases).
@(private)
containing_node_list :: proc(n: ^Node) -> ^Node_List {
	parent := n.parent
	if parent == nil { return nil }
	lists := make([dynamic]^Node_List, context.temp_allocator)
	collect_child_lists(parent, &lists)
	for l in lists {
		for c in l.nodes { if c == n { return l } }
	}
	return nil
}

@(private)
collect_child_lists :: proc(n: ^Node, out: ^[dynamic]^Node_List) {
	add :: proc(out: ^[dynamic]^Node_List, l: ^Node_List) { if l != nil { append(out, l) } }
	switch d in n.data {
	case ast.List_Node: add(out, d.list)
	case ast.Source_File_Data: add(out, d.statements)
	case ast.Case_Clause: add(out, d.statements)
	case ast.Function_Like: add(out, d.modifiers); add(out, d.type_parameters); add(out, d.parameters)
	case ast.Class_Like: add(out, d.modifiers); add(out, d.type_parameters); add(out, d.heritage_clauses); add(out, d.members)
	case ast.Call: add(out, d.type_arguments); add(out, d.arguments)
	case ast.Declaration: add(out, d.modifiers); add(out, d.type_parameters); add(out, d.members)
	case ast.Template: add(out, d.spans)
	case ast.Type_Reference: add(out, d.type_arguments)
	case ast.Variable_Like: add(out, d.modifiers)
	case ast.Jsx_Element: add(out, d.children)
	case ast.Statement_Like: add(out, d.modifiers)
	case ast.Module_Import_Export: add(out, d.modifiers)
	case ast.Identifier, ast.Literal, ast.Single, ast.Pair, ast.Triple, ast.Type_Parameter, ast.Conditional_Type,
	     ast.Import_Type, ast.Mapped_Type, ast.Access, ast.Tagged_Template, ast.Binary, ast.Conditional_Expression,
	     ast.For_Like, ast.Jsx_Opening, ast.Synthetic, ast.JSDoc_Data, ast.JSDoc_Tag, ast.JSDoc_Type_Literal_Data:
	}
}

@(private)
get_closing_line_terminator_count :: proc(p: ^Printer, parent, last_child: ^Node, format: List_Format, children_end := -1) -> int {
	if format & LF_PRESERVE_LINES != 0 || p.preserve_source_newlines {
		if format & LF_PREFER_NEW_LINE != 0 { return 1 }
		if last_child == nil {
			return parent == nil || p.current_source_file != nil && range_is_on_single_line(p, parent) ? 0 : 1
		}
		if p.current_source_file != nil && parent != nil && !position_is_synthesized(parent.pos) && !node_is_synthesized(last_child) &&
		   (last_child.parent == nil || last_child.parent == parent) {
			if p.preserve_source_newlines {
				end := children_end >= 0 ? children_end : last_child.end
				return get_effective_lines(p, lines_between_position_and_next_non_whitespace, end, parent.end)
			}
			return range_end_positions_on_same_line(p, parent.end, last_child.end) ? 0 : 1
		}
		if synthesized_node_starts_on_new_line(last_child, format) { return 1 }
	}
	if format & LF_MULTI_LINE != 0 && format & LF_NO_TRAILING_NEW_LINE == 0 { return 1 }
	return 0
}

@(private)
write_line_separators_and_indent_before :: proc(p: ^Printer, node, parent: ^Node) -> int {
	leading := p.preserve_source_newlines ? get_leading_line_terminator_count(p, parent, node, LF_NONE) : 0
	if leading > 0 { write_lines_and_indent(p, leading, false) }
	return leading
}

@(private)
write_line_separators_after :: proc(p: ^Printer, node, parent: ^Node) {
	trailing := p.preserve_source_newlines ? get_closing_line_terminator_count(p, parent, node, LF_NONE) : 0
	if trailing > 0 { write_line(p, trailing) }
}

// ---------------------------------------------------------------------------
// Lists

emit_list :: proc(p: ^Printer, parent: ^Node, children: ^Node_List, format: List_Format, rule: Paren_Rule = {}, start := 0, count := -1, first_rule_only := false) {
	f := format
	if parent != nil && .Multi_Line in ast.get_emit_flags(parent) { f |= LF_PREFER_NEW_LINE }
	emit_node_list(p, false, parent, children, f, rule, start, count, first_rule_only)
}

emit_expression_list :: proc(p: ^Printer, parent: ^Node, children: ^Node_List, format: List_Format, rule: Paren_Rule = {}, start := 0, count := -1) {
	emit_node_list(p, true, parent, children, format, rule, start, count, false)
}

@(private)
opening_bracket :: proc(format: List_Format) -> string {
	switch format & LF_BRACKETS_MASK {
	case LF_BRACES: return "{"
	case LF_PARENTHESIS: return "("
	case LF_ANGLE_BRACKETS: return "<"
	case LF_SQUARE_BRACKETS: return "["
	}
	return ""
}

@(private)
closing_bracket :: proc(format: List_Format) -> string {
	switch format & LF_BRACKETS_MASK {
	case LF_BRACES: return "}"
	case LF_PARENTHESIS: return ")"
	case LF_ANGLE_BRACKETS: return ">"
	case LF_SQUARE_BRACKETS: return "]"
	}
	return ""
}

@(private)
emit_node_list :: proc(p: ^Printer, as_expression: bool, parent: ^Node, children: ^Node_List, format: List_Format, rule: Paren_Rule, start: int, count: int, first_rule_only: bool) {
	is_undefined := children == nil
	if is_undefined && format & LF_OPTIONAL_IF_UNDEFINED != 0 { return }
	n := children != nil ? len(children.nodes) : 0
	count := count < 0 ? n - start : count
	is_empty := children == nil || start >= n || count == 0
	if is_empty && format & LF_OPTIONAL_IF_EMPTY != 0 { return }
	if format & LF_BRACKETS_MASK != 0 {
		write_punctuation(p, opening_bracket(format))
		if is_empty && children != nil {
			emit_trailing_comments_of_position(p, children.pos, true)
		}
	}
	if is_empty {
		if format & LF_MULTI_LINE != 0 && !(p.preserve_source_newlines && (parent == nil || p.current_source_file != nil && range_is_on_single_line(p, parent))) {
			write_line(p)
		} else if format & LF_SPACE_BETWEEN_BRACES != 0 && format & LF_NO_SPACE_IF_EMPTY == 0 {
			write_space(p)
		}
	} else {
		emit_node_list_items(p, as_expression, parent, children.nodes, format, rule, start, count, children.has_trailing_comma, children.pos, children.end, first_rule_only)
	}
	if format & LF_BRACKETS_MASK != 0 {
		if is_empty && children != nil {
			emit_leading_comments_of_position(p, children.end)
		}
		write_punctuation(p, closing_bracket(format))
	}
}

@(private)
write_delimiter :: proc(p: ^Printer, format: List_Format) {
	switch format & LF_DELIMITERS_MASK {
	case LF_COMMA_DELIMITED:
		write_punctuation(p, ",")
	case LF_BAR_DELIMITED:
		write_space(p)
		write_punctuation(p, "|")
	case LF_ASTERISK_DELIMITED:
		write_space(p)
		write_punctuation(p, "*")
		write_space(p)
	case LF_AMPERSAND_DELIMITED:
		write_space(p)
		write_punctuation(p, "&")
	}
}

emit_node_list_items :: proc(p: ^Printer, as_expression: bool, parent: ^Node, children: []^Node, format: List_Format, rule: Paren_Rule, start, count: int, has_trailing_comma: bool, range_pos, range_end: int, first_rule_only := false) {
	may_emit_intervening_comments := format & LF_NO_INTERVENING_COMMENTS == 0
	should_emit_intervening_comments := may_emit_intervening_comments

	leading := get_leading_line_terminator_count(p, parent, children[start], format)
	if leading > 0 {
		write_line(p, leading)
		should_emit_intervening_comments = false
	} else if format & LF_SPACE_BETWEEN_BRACES != 0 {
		write_space(p)
	}
	if format & LF_INDENTED != 0 { increase_indent(p) }

	previous_sibling: ^Node
	should_decrease_indent_after_emit := false
	parent_end := parent != nil ? parent.end : -1
	for i in 0 ..< count {
		child := children[start + i]
		if format & LF_ASTERISK_DELIMITED != 0 {
			write_line(p)
			write_delimiter(p, format)
		} else if previous_sibling != nil {
			if format & LF_DELIMITERS_MASK != 0 && previous_sibling.end != parent_end {
				if .No_Trailing_Comments not_in ast.get_emit_flags(previous_sibling) {
					emit_leading_comments_of_position(p, previous_sibling.end)
				}
			}
			write_delimiter(p, format)
			sep := get_separating_line_terminator_count(p, previous_sibling, child, format)
			if sep > 0 {
				if format & (LF_LINES_MASK | LF_INDENTED) == LF_SINGLE_LINE {
					increase_indent(p)
					should_decrease_indent_after_emit = true
				}
				if should_emit_intervening_comments && format & LF_DELIMITERS_MASK != 0 && !position_is_synthesized(child.pos) {
					cr := ast.get_comment_range(child)
					emit_trailing_comments_of_position(p, cr.pos, format & LF_SPACE_BETWEEN_SIBLINGS != 0, true)
				}
				write_line(p, sep)
				should_emit_intervening_comments = false
			} else if format & LF_SPACE_BETWEEN_SIBLINGS != 0 {
				write_space(p)
			}
		}
		if should_emit_intervening_comments {
			cr := ast.get_comment_range(child)
			emit_trailing_comments_of_position(p, cr.pos)
		} else {
			should_emit_intervening_comments = may_emit_intervening_comments
		}
		p.next_list_element_pos = child.pos
		p.has_next_list_element_pos = true
		r := rule
		if first_rule_only && i + start != 0 { r = {} }
		if as_expression {
			emit_expression(p, child, r)
		} else {
			emit(p, child, r)
		}
		if should_decrease_indent_after_emit {
			decrease_indent(p)
			should_decrease_indent_after_emit = false
		}
		previous_sibling = child
	}

	emit_flags := previous_sibling != nil ? ast.get_emit_flags(previous_sibling) : {}
	skip_trailing_comments := p.comments_disabled || .No_Trailing_Comments in emit_flags
	emit_trailing_comma := has_trailing_comma && format & LF_ALLOW_TRAILING_COMMA != 0 && format & LF_COMMA_DELIMITED != 0
	if emit_trailing_comma {
		if previous_sibling != nil && !skip_trailing_comments {
			emit_token_with_comment(p, .Comma_Token, previous_sibling.end, previous_sibling)
		} else {
			write_punctuation(p, ",")
		}
	}
	if previous_sibling != nil && parent_end != previous_sibling.end && format & LF_DELIMITERS_MASK != 0 && !skip_trailing_comments {
		emit_leading_comments_of_position(p, emit_trailing_comma && range_end > 0 ? range_end : previous_sibling.end)
	}
	if format & LF_INDENTED != 0 { decrease_indent(p) }
	closing := get_closing_line_terminator_count(p, parent, children[start + count - 1], format, range_end)
	if closing > 0 {
		write_line(p, closing)
	} else if format & (LF_SPACE_AFTER_LIST | LF_SPACE_BETWEEN_BRACES) != 0 {
		write_space(p)
	}
}

// ---------------------------------------------------------------------------
// Token emit with comments

emit_token_with_comment :: proc(p: ^Printer, token: Kind, pos: int, ctx: ^Node, indent_leading := false) -> int {
	node := ast.get_parse_tree_node(ctx)
	is_similar := node != nil && node.kind == ctx.kind
	start_pos := pos
	pos := pos
	if is_similar && p.current_source_file != nil && pos >= 0 {
		pos = scanner.skip_trivia(p.current_source_file.text, pos)
	}
	if is_similar && ctx.pos != start_pos {
		needs_indent := indent_leading && p.current_source_file != nil && !positions_on_same_line(p, start_pos, pos)
		if needs_indent { increase_indent(p) }
		emit_leading_comments_of_position(p, start_pos)
		if needs_indent { decrease_indent(p) }
	}
	// braces get source positions (for coverage tools); other tokens do not
	if token == .Open_Brace_Token || token == .Close_Brace_Token {
		pos = write_token(p, token, pos, ctx)
	} else {
		pos = write_token_text(p, token, pos)
	}
	if is_similar && ctx.end != pos {
		is_jsx := ctx.kind == .Jsx_Expression
		emit_trailing_comments_of_position(p, pos, !is_jsx, is_jsx)
	}
	return pos
}

// ---------------------------------------------------------------------------
// Comments

@(private)
emit_comments_before_node :: proc(p: ^Printer, node: ^Node) {
	flags := ast.get_emit_flags(node)
	cr := ast.get_comment_range(node)
	emit_leading_comments_of_node(p, node, flags, cr.pos, cr.end)
	if .No_Nested_Comments in flags { p.comments_disabled = true }
}

@(private)
emit_comments_after_node :: proc(p: ^Printer, node: ^Node, saved_pos, saved_end, saved_decl_end: int) {
	flags := ast.get_emit_flags(node)
	cr := ast.get_comment_range(node)
	if .No_Nested_Comments in flags { p.comments_disabled = false }
	emit_trailing_comments_of_node(p, node, flags, cr.pos, cr.end, saved_pos, saved_end, saved_decl_end)
	if node.emit_node != nil && node.emit_node.type_node != nil {
		tn := node.emit_node.type_node
		emit_trailing_comments_of_node(p, node, flags, tn.pos, tn.end, saved_pos, saved_end, saved_decl_end)
	}
}

@(private)
emit_leading_comments_of_node :: proc(p: ^Printer, node: ^Node, flags: ast.Emit_Flags, pos, end: int) {
	p.has_written_comment = false
	skip_leading := pos < 0 || .No_Leading_Comments in flags || node.kind == .Jsx_Text
	skip_trailing := end < 0 || .No_Trailing_Comments in flags || node.kind == .Jsx_Text
	if (pos > 0 || end > 0) && pos != end {
		if !skip_leading {
			emit_leading_comments(p, pos, node.kind != .Not_Emitted_Statement)
		}
		if !skip_leading || (pos >= 0 && .No_Leading_Comments in flags) {
			p.container_pos = pos
		}
		if !skip_trailing || (end >= 0 && .No_Trailing_Comments in flags) {
			p.container_end = end
			if node.kind == .Variable_Declaration_List { p.declaration_list_container_end = end }
		}
	}
	for c in ast.get_synthetic_leading_comments(node) { emit_leading_synthesized_comment(p, c) }
}

@(private)
emit_trailing_comments_of_node :: proc(p: ^Printer, node: ^Node, flags: ast.Emit_Flags, pos, end: int, saved_pos, saved_end, saved_decl_end: int) {
	skip_trailing := end < 0 || .No_Trailing_Comments in flags || node.kind == .Jsx_Text
	for c in ast.get_synthetic_trailing_comments(node) { emit_trailing_synthesized_comment(p, c) }
	if (pos > 0 || end > 0) && pos != end {
		p.container_pos = saved_pos
		p.container_end = saved_end
		p.declaration_list_container_end = saved_decl_end
		if !skip_trailing && node.kind != .Not_Emitted_Statement {
			emit_trailing_comments(p, end)
		}
	}
}

@(private)
emit_leading_synthesized_comment :: proc(p: ^Printer, c: ast.Synthesized_Comment) {
	if c.has_leading_new_line || c.kind == .Single_Line_Comment_Trivia { writer_write_line(p.writer) }
	write_synthesized_comment(p, c)
	if c.has_trailing_new_line || c.kind == .Single_Line_Comment_Trivia {
		writer_write_line(p.writer)
	} else {
		writer_write(p.writer, " ")
	}
}

@(private)
emit_trailing_synthesized_comment :: proc(p: ^Printer, c: ast.Synthesized_Comment) {
	if !p.writer.line_start { writer_write(p.writer, " ") }
	write_synthesized_comment(p, c)
	if c.has_trailing_new_line { writer_write_line(p.writer) }
}

@(private)
write_synthesized_comment :: proc(p: ^Printer, c: ast.Synthesized_Comment) {
	text := c.kind == .Multi_Line_Comment_Trivia ? strings.concatenate({"/*", c.text, "*/"}, context.temp_allocator) : strings.concatenate({"//", c.text}, context.temp_allocator)
	line_map := c.kind == .Multi_Line_Comment_Trivia ? utils.compute_line_starts(text, context.temp_allocator)[:] : nil
	write_comment_range(p, text, line_map, 0, len(text))
}

// emit_body_with_detached_comments: TS emitBodyWithDetachedComments.
@(private)
emit_body_with_detached_comments :: proc(p: ^Printer, node: ^Node, range_pos, range_end: int, callback: proc(p: ^Printer, node: ^Node, extra: bool), extra := false) {
	flags := ast.get_emit_flags(node)
	skip_leading := range_pos < 0 || .No_Leading_Comments in flags
	skip_trailing := p.comments_disabled || range_end < 0 || .No_Trailing_Comments in flags
	if !skip_leading {
		emit_detached_comments_and_update_comments_info(p, range_pos, range_end)
	}
	if .No_Nested_Comments in flags && !p.comments_disabled {
		p.comments_disabled = true
		callback(p, node, extra)
		p.comments_disabled = false
	} else {
		callback(p, node, extra)
	}
	if !skip_trailing {
		emit_leading_comments(p, range_end, true)
		if p.has_written_comment && !p.writer.line_start { writer_write_line(p.writer) }
	}
}

@(private)
Comment_Cb :: enum u8 {
	Leading,
	Triple_Slash_Leading,
	Non_Triple_Slash_Leading,
	Trailing,
	Trailing_Of_Position,
	Trailing_Of_Position_No_Newline,
}

@(private)
emit_leading_comments :: proc(p: ^Printer, pos: int, is_emitted_node: bool) {
	p.has_written_comment = false
	if is_emitted_node {
		if pos == 0 && p.current_source_file != nil && p.current_source_file.is_declaration_file {
			for_each_leading_comment_to_emit(p, pos, .Non_Triple_Slash_Leading)
		} else {
			for_each_leading_comment_to_emit(p, pos, .Leading)
		}
	} else if pos == 0 {
		for_each_leading_comment_to_emit(p, pos, .Triple_Slash_Leading)
	}
}

@(private)
run_comment_cb :: proc(p: ^Printer, cb: Comment_Cb, c: scanner.Comment_Range, range_pos: int) {
	kind := c.multi_line ? Kind.Multi_Line_Comment_Trivia : Kind.Single_Line_Comment_Trivia
	switch cb {
	case .Leading:
		emit_leading_comment(p, c.pos, c.end, kind, c.has_trailing_newline, range_pos)
	case .Triple_Slash_Leading:
		if is_recognized_triple_slash_comment(p.current_source_file.text, c.pos, c.end) {
			emit_leading_comment(p, c.pos, c.end, kind, c.has_trailing_newline, range_pos)
		}
	case .Non_Triple_Slash_Leading:
		if !is_recognized_triple_slash_comment(p.current_source_file.text, c.pos, c.end) {
			emit_leading_comment(p, c.pos, c.end, kind, c.has_trailing_newline, range_pos)
		}
	case .Trailing:
		emit_trailing_comment(p, c.pos, c.end, c.has_trailing_newline)
	case .Trailing_Of_Position:
		write_comment_range(p, p.current_source_file.text, get_current_line_map(p), c.pos, c.end)
		if c.has_trailing_newline { writer_write_line(p.writer) } else { writer_write(p.writer, " ") }
	case .Trailing_Of_Position_No_Newline:
		write_comment_range(p, p.current_source_file.text, get_current_line_map(p), c.pos, c.end)
		if kind == .Single_Line_Comment_Trivia { writer_write_line(p.writer) }
	}
}

@(private)
should_write_comment :: proc(p: ^Printer, text: string, pos: int) -> bool {
	if p.options.only_print_js_doc_style {
		return is_js_doc_like_text(text, pos) || is_pinned_comment(text, pos)
	}
	return true
}

@(private)
is_js_doc_like_text :: proc(text: string, pos: int) -> bool {
	return pos + 3 < len(text) && text[pos + 1] == '*' && text[pos + 2] == '*' && text[pos + 3] != '/'
}

is_pinned_comment :: proc(text: string, pos: int) -> bool {
	return pos + 2 < len(text) && text[pos + 1] == '*' && text[pos + 2] == '!'
}

@(private)
emit_leading_comment :: proc(p: ^Printer, comment_pos, comment_end: int, kind: Kind, has_trailing_new_line: bool, range_pos: int) {
	if p.current_source_file == nil || !should_write_comment(p, p.current_source_file.text, comment_pos) { return }
	if !p.has_written_comment {
		lm := get_current_line_map(p)
		if range_pos != comment_pos && utils.line_of_position(lm, range_pos) != utils.line_of_position(lm, comment_pos) {
			writer_write_line(p.writer)
		}
		p.has_written_comment = true
	}
	write_comment_range(p, p.current_source_file.text, get_current_line_map(p), comment_pos, comment_end)
	if has_trailing_new_line {
		writer_write_line(p.writer)
	} else if kind == .Multi_Line_Comment_Trivia {
		writer_write(p.writer, " ")
	}
}

emit_leading_comments_of_position :: proc(p: ^Printer, pos: int) {
	if p.comments_disabled || pos == -1 { return }
	emit_leading_comments(p, pos, true)
}

@(private)
emit_trailing_comments :: proc(p: ^Printer, pos: int) {
	for_each_trailing_comment_to_emit(p, pos, .Trailing)
}

@(private)
emit_trailing_comment :: proc(p: ^Printer, comment_pos, comment_end: int, has_trailing_new_line: bool) {
	if p.current_source_file == nil || !should_write_comment(p, p.current_source_file.text, comment_pos) { return }
	if !p.writer.line_start { writer_write(p.writer, " ") }
	write_comment_range(p, p.current_source_file.text, get_current_line_map(p), comment_pos, comment_end)
	if has_trailing_new_line { writer_write_line(p.writer) }
}

emit_trailing_comments_of_position :: proc(p: ^Printer, pos: int, prefix_space := false, force_no_newline := false) {
	if p.comments_disabled { return }
	cb := prefix_space ? Comment_Cb.Trailing : force_no_newline ? Comment_Cb.Trailing_Of_Position_No_Newline : Comment_Cb.Trailing_Of_Position
	for_each_trailing_comment_to_emit(p, pos, cb)
}

@(private)
for_each_leading_comment_to_emit :: proc(p: ^Printer, pos: int, cb: Comment_Cb) {
	if p.current_source_file != nil && (p.container_pos == -1 || pos != p.container_pos) {
		start := pos
		if len(p.detached_comments_info) > 0 && p.detached_comments_info[len(p.detached_comments_info) - 1].node_pos == pos {
			start = pop(&p.detached_comments_info).detached_comment_end_pos
		}
		if start < 0 { return }
		ranges := scanner.get_leading_comment_ranges(p.current_source_file.text, start, context.temp_allocator)
		for c in ranges { run_comment_cb(p, cb, c, start) }
	}
}

@(private)
for_each_trailing_comment_to_emit :: proc(p: ^Printer, end: int, cb: Comment_Cb) {
	if p.current_source_file != nil && (p.container_end == -1 || (end != p.container_end && end != p.declaration_list_container_end)) {
		if end < 0 { return }
		ranges := scanner.get_trailing_comment_ranges(p.current_source_file.text, end, context.temp_allocator)
		for c in ranges { run_comment_cb(p, cb, c, end) }
	}
}

@(private)
emit_detached_comments_and_update_comments_info :: proc(p: ^Printer, range_pos, range_end: int) {
	if p.current_source_file == nil { return }
	text := p.current_source_file.text
	lm := get_current_line_map(p)
	leading: [dynamic]scanner.Comment_Range
	if p.comments_disabled {
		if range_pos == 0 {
			all := scanner.get_leading_comment_ranges(text, range_pos, context.temp_allocator)
			leading = make([dynamic]scanner.Comment_Range, context.temp_allocator)
			for c in all { if is_pinned_comment(text, c.pos) { append(&leading, c) } }
		}
	} else {
		leading = scanner.get_leading_comment_ranges(text, range_pos, context.temp_allocator)
	}
	if len(leading) == 0 { return }
	detached := make([dynamic]scanner.Comment_Range, context.temp_allocator)
	last_comment: ^scanner.Comment_Range
	for &c in leading {
		if last_comment != nil {
			last_line := utils.line_of_position(lm, last_comment.end)
			line := utils.line_of_position(lm, c.pos)
			if line >= last_line + 2 { break }
		}
		append(&detached, c)
		last_comment = &c
	}
	if len(detached) == 0 { return }
	last_line := utils.line_of_position(lm, detached[len(detached) - 1].end)
	node_line := utils.line_of_position(lm, scanner.skip_trivia(text, range_pos))
	if node_line >= last_line + 2 {
		// emitNewLineBeforeLeadingComments
		if range_pos != leading[0].pos && utils.line_of_position(lm, range_pos) != utils.line_of_position(lm, leading[0].pos) {
			writer_write_line(p.writer)
		}
		// emitComments(..., leadingSeparator=false, trailingSeparator=true)
		emit_intervening := false
		for c in detached {
			if emit_intervening {
				writer_write(p.writer, " ")
				emit_intervening = false
			}
			if should_write_comment(p, text, c.pos) {
				write_comment_range(p, text, lm, c.pos, c.end)
			}
			if c.has_trailing_newline {
				writer_write_line(p.writer)
			} else {
				emit_intervening = true
			}
		}
		if emit_intervening { writer_write(p.writer, " ") }
		append(&p.detached_comments_info, Detached_Comment_Info{range_pos, detached[len(detached) - 1].end})
	}
}

// write_comment_range: TS writeCommentRange.
write_comment_range :: proc(p: ^Printer, text: string, line_map: []int, comment_pos, comment_end: int) {
	// comments from the source file map to themselves (emitPos around writeCommentRange)
	from_source := p.source_map != nil && p.current_source_file != nil && raw_data(text) == raw_data(p.current_source_file.text)
	if from_source { emit_pos(p, comment_pos) }
	defer if from_source { emit_pos(p, comment_end) }
	w := p.writer
	if comment_pos + 1 < len(text) && text[comment_pos + 1] == '*' {
		first_line := utils.line_of_position(line_map, comment_pos)
		line_count := len(line_map)
		first_comment_line_indent := -1
		pos := comment_pos
		current_line := first_line
		for pos < comment_end {
			next_line_start := current_line + 1 == line_count ? len(text) + 1 : line_map[current_line + 1]
			if pos != comment_pos {
				if first_comment_line_indent < 0 {
					first_comment_line_indent = calculate_indent(text, line_map[first_line], comment_pos)
				}
				current_writer_indent_spacing := w.indent * INDENT_SIZE
				spaces_to_emit := current_writer_indent_spacing - first_comment_line_indent + calculate_indent(text, pos, next_line_start)
				if spaces_to_emit > 0 {
					single := spaces_to_emit % INDENT_SIZE
					writer_raw_write(w, get_indent_string((spaces_to_emit - single) / INDENT_SIZE))
					for _ in 0 ..< single { writer_raw_write(w, " ") }
				} else {
					writer_raw_write(w, "")
				}
			}
			// writeTrimmedCurrentLine
			end := min(comment_end, next_line_start - 1)
			line_text := strings.trim_space(text[pos:max(end, pos)])
			if len(line_text) > 0 {
				writer_write_comment(w, line_text)
				if end != comment_end { writer_write_line(w) }
			} else {
				writer_raw_write(w, p.new_line)
			}
			pos = next_line_start
			current_line += 1
		}
	} else {
		writer_write_comment(w, text[comment_pos:comment_end])
	}
}

@(private)
calculate_indent :: proc(text: string, pos, end: int) -> int {
	indent := 0
	pos := pos
	for pos < end && pos < len(text) {
		r, size := utf8.decode_rune_in_string(text[pos:])
		if !scanner.is_white_space_single_line(r) { break }
		if r == '\t' {
			indent += INDENT_SIZE - indent % INDENT_SIZE
		} else {
			indent += 1
		}
		pos += size
	}
	return indent
}

// is_recognized_triple_slash_comment: TS isRecognizedTripleSlashComment.
is_recognized_triple_slash_comment :: proc(text: string, pos, end: int) -> bool {
	if !(pos + 2 < end && text[pos + 1] == '/' && text[pos + 2] == '/') { return false }
	s := text[pos + 3:end]
	s = strings.trim_left_space(s)
	if !strings.has_prefix(s, "<") { return false }
	s = s[1:]
	if strings.has_prefix(s, "reference") {
		rest := s[len("reference"):]
		if len(rest) == 0 || !(rest[0] == ' ' || rest[0] == '\t') { return false }
		rest = strings.trim_left_space(rest)
		for attr in ([]string{"path", "types", "lib", "no-default-lib"}) {
			if strings.has_prefix(rest, attr) {
				r := strings.trim_left_space(rest[len(attr):])
				if !strings.has_prefix(r, "=") { continue }
				r = strings.trim_left_space(r[1:])
				if len(r) == 0 || (r[0] != '\'' && r[0] != '"') { return false }
				q := r[0]
				close := strings.index_byte(r[1:], q)
				if close < 0 { return false }
				r = r[close + 2:]
				if attr == "no-default-lib" { return strings.has_prefix(strings.trim_left_space(r), "/>") }
				return strings.contains(r, "/>")
			}
		}
		return false
	}
	if strings.has_prefix(s, "amd-dependency") {
		rest := strings.trim_left_space(s[len("amd-dependency"):])
		if !strings.has_prefix(rest, "path") { return false }
		r := strings.trim_left_space(rest[4:])
		if !strings.has_prefix(r, "=") { return false }
		r = strings.trim_left_space(r[1:])
		if len(r) == 0 || (r[0] != '\'' && r[0] != '"') { return false }
		close := strings.index_byte(r[1:], r[0])
		if close < 0 { return false }
		return strings.contains(r[close + 2:], "/>")
	}
	if strings.has_prefix(s, "amd-module") {
		rest := s[len("amd-module"):]
		if len(rest) == 0 || !(rest[0] == ' ' || rest[0] == '\t' || rest[0] == '/') { return false }
		return strings.contains(rest, "/>")
	}
	return false
}

// ---------------------------------------------------------------------------
// Prologues, shebang, helpers

@(private)
emit_shebang_if_needed :: proc(p: ^Printer, sf: ^ast.Source_File) -> bool {
	n := scanner.shebang_length(sf.text)
	if n > 0 {
		write_comment(p, sf.text[:n])
		write_line(p)
		return true
	}
	return false
}

// emit_prologue_directives returns the index of the first non-prologue statement.
emit_prologue_directives :: proc(p: ^Printer, statements: ^Node_List, sf: ^ast.Source_File = nil) -> int {
	if statements == nil { return 0 }
	for statement, i in statements.nodes {
		if ast.is_prologue_directive(statement) {
			write_line(p)
			emit(p, statement)
		} else {
			return i
		}
	}
	return len(statements.nodes)
}

@(private)
compare_emit_helpers :: proc(a, b: ^ast.Emit_Helper) -> bool {
	if a == b { return false }
	if a.has_priority != b.has_priority { return a.has_priority }
	if a.has_priority { return a.priority < b.priority }
	return false
}

emit_helpers :: proc(p: ^Printer, node: ^Node) -> bool {
	helpers_emitted := false
	sf := node.kind == .Source_File ? node.data.(ast.Source_File_Data).file : p.current_source_file
	should_skip := p.options.no_emit_helpers || (sf != nil && p.handlers.has_recorded_external_helpers != nil && p.handlers.has_recorded_external_helpers(p.handlers.user, sf))
	should_bundle := node.kind == .Source_File && !p.is_own_file_emit
	helpers := ast.get_emit_helpers(node)
	if len(helpers) == 0 { return false }
	sorted := slice.clone(helpers, context.temp_allocator)
	slice.stable_sort_by(sorted, compare_emit_helpers)
	for helper in sorted {
		if !helper.scoped {
			if should_skip { continue }
			if should_bundle {
				if p.bundled_helpers[helper.name] { continue }
				p.bundled_helpers[helper.name] = true
			}
		}
		if helper.text_callback != nil {
			write_lines(p, helper.text_callback(proc(user: rawptr, name: string) -> string {
				return make_file_level_optimistic_unique_name((^Printer)(user), name)
			}, p))
		} else {
			write_lines(p, helper.text)
		}
		helpers_emitted = true
	}
	return helpers_emitted
}

// ---------------------------------------------------------------------------
// Text of nodes

get_text_of_node :: proc(p: ^Printer, node: ^Node, include_trivia := false) -> string {
	if ast.is_generated_identifier(node) || ast.is_generated_private_identifier(node) {
		return generate_name(p, node)
	}
	if node.kind == .String_Literal {
		if src := node.data.(ast.Literal).text_source_node; src != nil {
			return get_text_of_node(p, src, include_trivia)
		}
	}
	sf := p.current_source_file
	can_use_source_file := sf != nil && node.parent != nil && !node_is_synthesized(node)
	#partial switch node.kind {
	case .Identifier, .Private_Identifier:
		if !can_use_source_file || ast.get_source_file_of_node(node) != sf {
			return ast.identifier_text(node)
		}
	case .Jsx_Namespaced_Name:
		if !can_use_source_file || ast.get_source_file_of_node(node) != sf {
			d := node.data.(ast.Pair)
			return strings.concatenate({ast.identifier_text(d.first), ":", ast.identifier_text(d.second)}, context.temp_allocator)
		}
	case:
		if !can_use_source_file { return node.data.(ast.Literal).text }
	}
	return source_text_of_node(sf, node, include_trivia)
}

@(private)
source_text_of_node :: proc(sf: ^ast.Source_File, node: ^Node, include_trivia := false) -> string {
	start := include_trivia ? node.pos : scanner.skip_trivia(sf.text, node.pos)
	if start > node.end { return "" }
	return sf.text[start:node.end]
}

// get_literal_text_of_node: TS getLiteralTextOfNode.
get_literal_text_of_node :: proc(p: ^Printer, node: ^Node, never_ascii_escape: bool, jsx_attribute_escape: bool) -> string {
	if node.kind == .String_Literal {
		lit := node.data.(ast.Literal)
		if src := lit.text_source_node; src != nil {
			#partial switch src.kind {
			case .Identifier, .Private_Identifier, .Numeric_Literal, .Jsx_Namespaced_Name:
				text := src.kind == .Numeric_Literal ? src.data.(ast.Literal).text : get_text_of_node(p, src)
				if jsx_attribute_escape { return strings.concatenate({"\"", escape_jsx_attribute_string(text, '"'), "\""}, context.temp_allocator) }
				if never_ascii_escape || .No_Ascii_Escaping in ast.get_emit_flags(node) {
					return strings.concatenate({"\"", escape_string(text, '"'), "\""}, context.temp_allocator)
				}
				return strings.concatenate({"\"", escape_non_ascii_string(text, '"'), "\""}, context.temp_allocator)
			case:
				return get_literal_text_of_node(p, src, never_ascii_escape, jsx_attribute_escape)
			}
		}
	}
	return get_literal_text(p, node, never_ascii_escape || p.options.never_ascii_escape, jsx_attribute_escape)
}

@(private)
can_use_original_text :: proc(p: ^Printer, node: ^Node) -> bool {
	if node_is_synthesized(node) || node.parent == nil { return false }
	lit := node.data.(ast.Literal)
	flags := transmute(scanner.Token_Flags)lit.token_flags
	if p.options.terminate_unterminated_literals && .Unterminated in flags { return false }
	if node.kind == .Numeric_Literal {
		if flags & {.Octal, .Contains_Leading_Zero, .Contains_Invalid_Separator} != {} { return false }
		if .Contains_Separator in flags { return p.options.target >= 8 } // ES2021
	}
	return node.kind != .Big_Int_Literal
}

@(private)
get_literal_text :: proc(p: ^Printer, node: ^Node, never_ascii_escape, jsx_attribute_escape: bool) -> string {
	sf := p.current_source_file
	if sf != nil && can_use_original_text(p, node) {
		// a declaration file built from the source shares its text
		if nsf := ast.get_source_file_of_node(node); nsf == sf || nsf != nil && raw_data(nsf.text) == raw_data(sf.text) && len(nsf.text) == len(sf.text) {
			return source_text_of_node(sf, node)
		}
	}
	lit := node.data.(ast.Literal)
	#partial switch node.kind {
	case .String_Literal:
		quote: u8 = lit.single_quote ? '\'' : '"'
		esc: string
		if jsx_attribute_escape {
			esc = escape_jsx_attribute_string(lit.text, quote)
		} else if never_ascii_escape || .No_Ascii_Escaping in ast.get_emit_flags(node) {
			esc = escape_string(lit.text, quote)
		} else {
			esc = escape_non_ascii_string(lit.text, quote)
		}
		q := lit.single_quote ? "'" : "\""
		return strings.concatenate({q, esc, q}, context.temp_allocator)
	case .No_Substitution_Template_Literal, .Template_Head, .Template_Middle, .Template_Tail:
		raw := lit.raw
		if raw == "" && lit.text != "" || raw == "" && node_is_synthesized(node) {
			e := never_ascii_escape || .No_Ascii_Escaping in ast.get_emit_flags(node) ? escape_string(lit.text, '`') : escape_non_ascii_string(lit.text, '`')
			raw = escape_template_substitution(e)
		}
		#partial switch node.kind {
		case .No_Substitution_Template_Literal: return strings.concatenate({"`", raw, "`"}, context.temp_allocator)
		case .Template_Head: return strings.concatenate({"`", raw, "${"}, context.temp_allocator)
		case .Template_Middle: return strings.concatenate({"}", raw, "${"}, context.temp_allocator)
		case .Template_Tail: return strings.concatenate({"}", raw, "`"}, context.temp_allocator)
		}
	case .Numeric_Literal, .Big_Int_Literal:
		return lit.text
	case .Regular_Expression_Literal:
		flags := transmute(scanner.Token_Flags)lit.token_flags
		if p.options.terminate_unterminated_literals && .Unterminated in flags {
			if len(lit.text) > 0 && lit.text[len(lit.text) - 1] == '\\' {
				return strings.concatenate({lit.text, " /"}, context.temp_allocator)
			}
			return strings.concatenate({lit.text, "/"}, context.temp_allocator)
		}
		return lit.text
	case .Jsx_Text:
		return lit.text
	}
	return lit.text
}

// escape_template_substitution: TS escapeTemplateSubstitution (`${` -> `\${`).
@(private)
escape_template_substitution :: proc(s: string) -> string {
	if !strings.contains(s, "${") { return s }
	b := strings.builder_make(context.temp_allocator)
	i := 0
	for i < len(s) {
		if s[i] == '$' && i + 1 < len(s) && s[i + 1] == '{' {
			// count preceding backslashes: an odd count already escapes it
			bs := 0
			j := i - 1
			for j >= 0 && s[j] == '\\' { bs += 1; j -= 1 }
			if bs % 2 == 0 { strings.write_byte(&b, '\\') }
		}
		strings.write_byte(&b, s[i])
		i += 1
	}
	return strings.to_string(b)
}

@(private)
write_utf16_escape :: proc(b: ^strings.Builder, unit: u32) {
	strings.write_string(b, "\\u")
	buf: [8]u8
	hex := strconv.write_uint(buf[:], u64(unit), 16)
	for _ in len(hex) ..< 4 { strings.write_byte(b, '0') }
	for c in hex {
		strings.write_byte(b, c >= 'a' && c <= 'f' ? u8(c) - 32 : u8(c))
	}
}

// escape_string: TS escapeString.
escape_string :: proc(s: string, quote: u8 = '"') -> string {
	return escape_string_worker(s, quote, false)
}

// escape_non_ascii_string: TS escapeNonAsciiString.
escape_non_ascii_string :: proc(s: string, quote: u8 = '"') -> string {
	return escape_string_worker(s, quote, true)
}

@(private)
escape_string_worker :: proc(s: string, quote: u8, non_ascii: bool) -> string {
	b := strings.builder_make(context.temp_allocator)
	i := 0
	for i < len(s) {
		c := s[i]
		if c < 0x80 {
			switch {
			case c == '\r' && quote == '`' && i + 1 < len(s) && s[i + 1] == '\n':
				strings.write_string(&b, "\\r\\n")
				i += 2
				continue
			case c == '\n' && quote == '`':
				strings.write_byte(&b, '\n')
			case c == '\t': strings.write_string(&b, "\\t")
			case c == '\v': strings.write_string(&b, "\\v")
			case c == '\f': strings.write_string(&b, "\\f")
			case c == '\b': strings.write_string(&b, "\\b")
			case c == '\r': strings.write_string(&b, "\\r")
			case c == '\n': strings.write_string(&b, "\\n")
			case c == '\\': strings.write_string(&b, "\\\\")
			case c == quote:
				strings.write_byte(&b, '\\')
				strings.write_byte(&b, c)
			case c == 0:
				if i + 1 < len(s) && s[i + 1] >= '0' && s[i + 1] <= '9' {
					strings.write_string(&b, "\\x00")
				} else {
					strings.write_string(&b, "\\0")
				}
			case c < 0x20:
				write_utf16_escape(&b, u32(c))
			case:
				strings.write_byte(&b, c)
			}
			i += 1
			continue
		}
		if c == 0xED && i + 2 < len(s) && s[i + 1] >= 0xA0 && s[i + 1] <= 0xBF {
			// WTF-8 lone surrogate (see scanner write_code_point)
			cp := u32(c & 0x0F) << 12 | u32(s[i + 1] & 0x3F) << 6 | u32(s[i + 2] & 0x3F)
			if non_ascii { write_utf16_escape(&b, cp) } else { strings.write_string(&b, "\uFFFD") }
			i += 3
			continue
		}
		r, size := utf8_decode(s[i:])
		if r == 0x2028 || r == 0x2029 || r == 0x85 || non_ascii {
			if r >= 0x10000 {
				v := u32(r) - 0x10000
				write_utf16_escape(&b, 0xD800 + (v >> 10))
				write_utf16_escape(&b, 0xDC00 + (v & 0x3FF))
			} else {
				write_utf16_escape(&b, u32(r))
			}
		} else {
			strings.write_string(&b, s[i:i + size])
		}
		i += size
	}
	return strings.to_string(b)
}

@(private)
utf8_decode :: proc(s: string) -> (rune, int) {
	for r, i in s {
		if i == 0 {
			size := 1
			for size < len(s) && s[size] & 0xC0 == 0x80 { size += 1 }
			return r, size
		}
	}
	return 0, 1
}

// escape_jsx_attribute_string: TS escapeJsxAttributeString.
escape_jsx_attribute_string :: proc(s: string, quote: u8 = '"') -> string {
	b := strings.builder_make(context.temp_allocator)
	i := 0
	for i < len(s) {
		c := s[i]
		if c < 0x80 {
			if c == quote {
				strings.write_string(&b, quote == '"' ? "&quot;" : "&apos;")
			} else if c < 0x20 {
				buf: [8]u8
				strings.write_string(&b, "&#x")
				hex := strconv.write_uint(buf[:], u64(c), 16)
				for h in hex { strings.write_byte(&b, h >= 'a' && h <= 'f' ? u8(h) - 32 : u8(h)) }
				strings.write_byte(&b, ';')
			} else {
				strings.write_byte(&b, c)
			}
			i += 1
			continue
		}
		r, size := utf8_decode(s[i:])
		if r == 0x2028 || r == 0x2029 || r == 0x85 {
			buf: [8]u8
			strings.write_string(&b, "&#x")
			hex := strconv.write_uint(buf[:], u64(r), 16)
			for h in hex { strings.write_byte(&b, h >= 'a' && h <= 'f' ? u8(h) - 32 : u8(h)) }
			strings.write_byte(&b, ';')
		} else {
			strings.write_string(&b, s[i:i + size])
		}
		i += size
	}
	return strings.to_string(b)
}
