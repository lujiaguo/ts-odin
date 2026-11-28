package transformers

// Shared transformer helpers (TS transformers/utilities.ts and parts of
// factory/utilities.ts).

import "../ast"
import "../scanner"
import ef "../emitter"

modifiers_of :: proc(n: ^Node) -> ^List { return ast.node_modifiers(n) }

has_decorators :: proc(n: ^Node) -> bool {
	l := ast.node_modifiers(n)
	if l == nil { return false }
	for m in l.nodes { if m.kind == .Decorator { return true } }
	return false
}

is_modifier_kind :: proc(k: Kind) -> bool {
	#partial switch k {
	case .Abstract_Keyword, .Accessor_Keyword, .Async_Keyword, .Const_Keyword, .Declare_Keyword, .Default_Keyword,
	     .Export_Keyword, .In_Keyword, .Public_Keyword, .Private_Keyword, .Protected_Keyword, .Readonly_Keyword,
	     .Static_Keyword, .Out_Keyword, .Override_Keyword:
		return true
	}
	return false
}

is_modifier :: proc(n: ^Node) -> bool { return n != nil && is_modifier_kind(n.kind) }

TYPESCRIPT_MODIFIERS :: ast.Modifier_Flags{.Ambient, .Public, .Private, .Protected, .Readonly, .Abstract, .Const, .Override, .In, .Out}

// insert_statements_after_standard_prologue: TS insertStatementsAfterStandardPrologue.
insert_statements_after_standard_prologue :: proc(to: ^[dynamic]^Node, from: []^Node) {
	if len(from) == 0 { return }
	i := 0
	for i < len(to) && ast.is_prologue_directive(to[i]) { i += 1 }
	inject_at_elems(to, i, ..from)
}

// copy_custom_prologue: TS copyCustomPrologue.
copy_custom_prologue :: proc(source: []^Node, target: ^[dynamic]^Node, statement_offset: int, v: Visitor, has_visitor := true) -> int {
	offset := statement_offset
	for offset < len(source) {
		s := source[offset]
		if .Custom_Prologue not_in ast.get_emit_flags(s) { break }
		r := has_visitor ? visit_node(s, v) : s
		if r != nil { append(target, r) }
		offset += 1
	}
	return offset
}

// copy_prologue: TS factory copyPrologue.
copy_prologue :: proc(source: []^Node, target: ^[dynamic]^Node, ensure_use_strict: bool, v: Visitor) -> int {
	offset := ef.copy_standard_prologue(source, target, 0, ensure_use_strict)
	return copy_custom_prologue(source, target, offset, v)
}

statements_of :: proc(n: ^Node) -> ^List {
	#partial switch d in n.data {
	case ast.List_Node: return d.list
	case ast.Source_File_Data: return d.statements
	case ast.Case_Clause: return d.statements
	}
	return nil
}

list_nodes :: proc(l: ^List) -> []^Node { return l == nil ? nil : l.nodes }

// get_super_call_from_statement: TS getSuperCallFromStatement.
get_super_call_from_statement :: proc(s: ^Node) -> ^Node {
	if s.kind != .Expression_Statement { return nil }
	e := ef.skip_outer_expressions(s.data.(ast.Single).child, ef.OUTER_PARENTHESES)
	if e.kind == .Call_Expression && e.data.(ast.Call).expression.kind == .Super_Keyword { return e }
	return nil
}

find_super_statement_index_path :: proc(statements: []^Node, start: int) -> [dynamic]int {
	indices := make([dynamic]int)
	worker :: proc(statements: []^Node, start: int, indices: ^[dynamic]int) -> bool {
		for i in start ..< len(statements) {
			s := statements[i]
			if get_super_call_from_statement(s) != nil {
				inject_at(indices, 0, i)
				return true
			} else if s.kind == .Try_Statement {
				tb := s.data.(ast.Triple).first
				if worker(list_nodes(statements_of(tb)), 0, indices) {
					inject_at(indices, 0, i)
					return true
				}
			}
		}
		return false
	}
	worker(statements, start, &indices)
	return indices
}

is_simple_copiable_expression :: proc(e: ^Node) -> bool {
	#partial switch e.kind {
	case .String_Literal, .No_Substitution_Template_Literal, .Numeric_Literal, .Identifier:
		return true
	}
	return ast.is_keyword(e.kind)
}

is_simple_inlineable_expression :: proc(e: ^Node) -> bool {
	return e.kind != .Identifier && is_simple_copiable_expression(e)
}

// create_expression_from_entity_name: TS createExpressionFromEntityName.
create_expression_from_entity_name :: proc(node: ^Node) -> ^Node {
	if node.kind == .Qualified_Name {
		d := node.data.(ast.Pair)
		left := create_expression_from_entity_name(d.first)
		right := ef.set_text_range(ef.clone_node(d.second), d.second)
		right.parent = d.second.parent
		return ef.set_text_range(ef.create_property_access(left, right), node)
	}
	n := ef.set_text_range(ef.clone_node(node), node)
	n.parent = node.parent
	return n
}

move_range_pos :: proc(n: ^Node, pos: int) -> ast.Text_Range { return {pos, n.end} }

move_range_past_decorators :: proc(n: ^Node) -> ast.Text_Range {
	l := ast.node_modifiers(n)
	if l != nil {
		#reverse for m in l.nodes {
			if m.kind == .Decorator {
				if m.end >= 0 { return move_range_pos(n, m.end) }
				break
			}
		}
	}
	return {n.pos, n.end}
}

move_range_past_modifiers :: proc(n: ^Node) -> ast.Text_Range {
	if n.kind == .Property_Declaration || n.kind == .Method_Declaration {
		return move_range_pos(n, ast.node_name(n).pos)
	}
	l := ast.node_modifiers(n)
	if l != nil && len(l.nodes) > 0 {
		last := l.nodes[len(l.nodes) - 1]
		if last.end >= 0 { return move_range_pos(n, last.end) }
	}
	return move_range_past_decorators(n)
}

set_range :: proc(n: ^Node, r: ast.Text_Range) -> ^Node {
	n.pos, n.end = r.pos, r.end
	return n
}

source_map_range :: proc(r: ast.Text_Range) -> ast.Source_Map_Range { return {pos = r.pos, end = r.end} }

node_text_range :: proc(n: ^Node) -> ast.Text_Range { return {n.pos, n.end} }

// get_source_text_of_node: TS getTextOfNode (no trivia).
get_source_text_of_node :: proc(n: ^Node) -> string {
	sf := ast.get_source_file_of_node(n)
	if sf == nil || n.pos < 0 { return "" }
	start := scanner.skip_trivia(sf.text, n.pos)
	if start > n.end { return "" }
	return sf.text[start:n.end]
}

start_on_new_line :: proc(n: ^Node) -> ^Node { return ast.set_starts_on_new_line(n, true) }

remove_all_comments :: proc(n: ^Node) -> ^Node {
	en := ast.get_or_create_emit_node(n)
	en.flags += ast.EF_NO_COMMENTS
	clear(&en.leading_comments)
	clear(&en.trailing_comments)
	return n
}

clear_synthetic_comments :: proc(n: ^Node) {
	if n.emit_node == nil { return }
	clear(&n.emit_node.leading_comments)
	clear(&n.emit_node.trailing_comments)
}

is_static :: proc(n: ^Node) -> bool { return ast.has_syntactic_modifier(n, .Static) }

// get_properties: TS getProperties(node, requireInitializer, isStatic).
has_initialized_property :: proc(node: ^Node, require_initializer, static_: bool) -> bool {
	for m in list_nodes(node.data.(ast.Class_Like).members) {
		if m.kind != .Property_Declaration { continue }
		d := m.data.(ast.Variable_Like)
		if (d.initializer != nil || !require_initializer) && is_static(m) == static_ { return true }
	}
	return false
}
