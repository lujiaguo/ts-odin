package checker

import "../ast"
import "../utils"

// Grammar error reporting helpers (TS grammarErrorOnNode and friends). They
// only report when the file has no syntax errors.

has_parse_diagnostics :: proc(sf: ^ast.Source_File) -> bool {
	return len(sf.diagnostics) > 0
}

grammar_error_on_node :: proc(c: ^Checker, node: ^Node, message: Message, args: ..string) -> bool {
	sf := ast.get_source_file_of_node(node)
	if !has_parse_diagnostics(sf) {
		diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node(c, node, message, ..args))
		return true
	}
	return false
}

grammar_error_on_first_token :: proc(c: ^Checker, node: ^Node, message: Message, args: ..string) -> bool {
	sf := ast.get_source_file_of_node(node)
	if !has_parse_diagnostics(sf) {
		span := utils.get_span_of_token_at_position(sf, node.pos)
		diagnostic_collection_add(&c.diagnostics, create_file_diagnostic(c, sf, span.start, span.length, message, ..args))
		return true
	}
	return false
}

grammar_error_at_pos :: proc(c: ^Checker, node_for_source_file: ^Node, start, length: int, message: Message, args: ..string) -> bool {
	sf := ast.get_source_file_of_node(node_for_source_file)
	if !has_parse_diagnostics(sf) {
		diagnostic_collection_add(&c.diagnostics, create_file_diagnostic(c, sf, start, length, message, ..args))
		return true
	}
	return false
}

grammar_error_after_first_token :: proc(c: ^Checker, node: ^Node, message: Message, args: ..string) -> bool {
	sf := ast.get_source_file_of_node(node)
	if !has_parse_diagnostics(sf) {
		span := utils.get_span_of_token_at_position(sf, node.pos)
		diagnostic_collection_add(&c.diagnostics, create_file_diagnostic(c, sf, span.start + span.length, 0, message, ..args))
		return true
	}
	return false
}
