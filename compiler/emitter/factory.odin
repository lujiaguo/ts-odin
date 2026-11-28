package emitter

// Minimal node factory for synthesized nodes used by the printer and transforms.

import "../ast"

create_node :: proc(kind: Kind, data: ast.Node_Data) -> ^Node {
	n := new(Node)
	n.kind = kind
	n.flags = {.Synthesized}
	n.pos, n.end = -1, -1
	n.data = data
	return n
}

create_parenthesized_expression :: proc(e: ^Node) -> ^Node {
	return create_node(.Parenthesized_Expression, ast.Single{child = e})
}

create_parenthesized_type :: proc(t: ^Node) -> ^Node {
	return create_node(.Parenthesized_Type, ast.Single{child = t})
}

set_text_range :: proc(n: ^Node, r: ^Node) -> ^Node {
	if r != nil { n.pos, n.end = r.pos, r.end }
	return n
}
