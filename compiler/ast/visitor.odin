package ast

// Visitor returns true to stop the walk early.
Visitor :: #type proc(node: ^Node, user: rawptr) -> bool

// for_each_child visits the direct children of `node` in the same order as
// TypeScript's forEachChild. Returns true if the visitor stopped early.
for_each_child :: proc(node: ^Node, visit: Visitor, user: rawptr) -> bool {
	if node == nil { return false }

	v :: #force_inline proc(n: ^Node, visit: Visitor, user: rawptr) -> bool {
		return n != nil && visit(n, user)
	}
	vl :: #force_inline proc(l: ^Node_List, visit: Visitor, user: rawptr) -> bool {
		if l == nil { return false }
		for n in l.nodes {
			if visit(n, user) { return true }
		}
		return false
	}

	switch d in node.data {
	case Identifier, Literal, Synthetic:
		return false
	case Single:
		return v(d.child, visit, user)
	case Pair:
		return v(d.first, visit, user) || v(d.second, visit, user)
	case Triple:
		return v(d.first, visit, user) || v(d.second, visit, user) || v(d.third, visit, user)
	case List_Node:
		return vl(d.list, visit, user)
	case Type_Parameter:
		return vl(d.modifiers, visit, user) || v(d.name, visit, user) ||
			v(d.constraint, visit, user) || v(d.default_, visit, user) ||
			v(d.expression, visit, user)
	case Variable_Like:
		return vl(d.modifiers, visit, user) || v(d.dot_dot_dot_token, visit, user) ||
			v(d.property_name, visit, user) || v(d.name, visit, user) ||
			v(d.question_token, visit, user) || v(d.exclamation_token, visit, user) ||
			v(d.type, visit, user) || v(d.equals_token, visit, user) ||
			v(d.initializer, visit, user)
	case Function_Like:
		return vl(d.modifiers, visit, user) || v(d.asterisk_token, visit, user) ||
			v(d.name, visit, user) || v(d.question_token, visit, user) ||
			v(d.exclamation_token, visit, user) || vl(d.type_parameters, visit, user) ||
			vl(d.parameters, visit, user) || v(d.type, visit, user) ||
			v(d.equals_greater_than_token, visit, user) || v(d.body, visit, user)
	case Class_Like:
		return vl(d.modifiers, visit, user) || v(d.name, visit, user) ||
			vl(d.type_parameters, visit, user) || vl(d.heritage_clauses, visit, user) ||
			vl(d.members, visit, user)
	case Type_Reference:
		return v(d.name, visit, user) || vl(d.type_arguments, visit, user)
	case Conditional_Type:
		return v(d.check_type, visit, user) || v(d.extends_type, visit, user) ||
			v(d.true_type, visit, user) || v(d.false_type, visit, user)
	case Import_Type:
		return v(d.argument, visit, user) || v(d.attributes, visit, user) ||
			v(d.qualifier, visit, user) || vl(d.type_arguments, visit, user)
	case Mapped_Type:
		return v(d.readonly_token, visit, user) || v(d.type_parameter, visit, user) ||
			v(d.name_type, visit, user) || v(d.question_token, visit, user) ||
			v(d.type, visit, user) || vl(d.members, visit, user)
	case Access:
		return v(d.expression, visit, user) || v(d.question_dot_token, visit, user) ||
			v(d.name, visit, user)
	case Call:
		return v(d.expression, visit, user) || v(d.question_dot_token, visit, user) ||
			vl(d.type_arguments, visit, user) || vl(d.arguments, visit, user)
	case Tagged_Template:
		return v(d.tag, visit, user) || v(d.question_dot_token, visit, user) ||
			vl(d.type_arguments, visit, user) || v(d.template, visit, user)
	case Binary:
		return v(d.left, visit, user) || v(d.operator_token, visit, user) || v(d.right, visit, user)
	case Conditional_Expression:
		return v(d.condition, visit, user) || v(d.question_token, visit, user) ||
			v(d.when_true, visit, user) || v(d.colon_token, visit, user) ||
			v(d.when_false, visit, user)
	case For_Like:
		return v(d.await_modifier, visit, user) || v(d.initializer, visit, user) ||
			v(d.condition, visit, user) || v(d.incrementor, visit, user) ||
			v(d.statement, visit, user)
	case Case_Clause:
		return v(d.expression, visit, user) || vl(d.statements, visit, user)
	case Template:
		return v(d.head, visit, user) || vl(d.spans, visit, user)
	case Declaration:
		return vl(d.modifiers, visit, user) || v(d.name, visit, user) ||
			vl(d.type_parameters, visit, user) || vl(d.members, visit, user) ||
			v(d.body, visit, user)
	case Module_Import_Export:
		return vl(d.modifiers, visit, user) || v(d.clause, visit, user) ||
			v(d.module_specifier, visit, user) || v(d.attributes, visit, user)
	case Statement_Like:
		return vl(d.modifiers, visit, user) || v(d.child, visit, user)
	case Source_File_Data:
		return vl(d.statements, visit, user) || v(d.end_of_file_token, visit, user)
	case Jsx_Element:
		return v(d.opening, visit, user) || vl(d.children, visit, user) || v(d.closing, visit, user)
	case Jsx_Opening:
		return v(d.tag_name, visit, user) || vl(d.type_arguments, visit, user) || v(d.attributes, visit, user)
	case JSDoc_Data:
		return vl(d.tags, visit, user)
	case JSDoc_Type_Literal_Data:
		return vl(d.property_tags, visit, user)
	case JSDoc_Tag:
		if v(d.tag_name, visit, user) { return true }
		#partial switch node.kind {
		case .JSDoc_Parameter_Tag, .JSDoc_Property_Tag:
			if d.is_name_first { return v(d.name, visit, user) || v(d.type_expression, visit, user) }
			return v(d.type_expression, visit, user) || v(d.name, visit, user)
		case .JSDoc_Typedef_Tag:
			if d.type_expression != nil && d.type_expression.kind == .JSDoc_Type_Expression {
				return v(d.type_expression, visit, user) || v(d.full_name, visit, user)
			}
			return v(d.full_name, visit, user) || v(d.type_expression, visit, user)
		case .JSDoc_Callback_Tag:
			return v(d.full_name, visit, user) || v(d.type_expression, visit, user)
		case .JSDoc_Template_Tag:
			return v(d.constraint, visit, user) || vl(d.type_parameters, visit, user)
		case .JSDoc_Augments_Tag, .JSDoc_Implements_Tag:
			return v(d.class_, visit, user)
		case .JSDoc_See_Tag:
			return v(d.name, visit, user)
		case .JSDoc_Import_Tag:
			return v(d.import_clause, visit, user) || v(d.module_specifier, visit, user) || v(d.attributes, visit, user)
		}
		return v(d.type_expression, visit, user)
	}
	return false
}

// set_parent_pointers walks the tree and fills in `parent` on every node.
set_parent_pointers :: proc(root: ^Node) {
	walk :: proc(n: ^Node, user: rawptr) -> bool {
		n.parent = (^Node)(user)
		for_each_child(n, walk, n)
		for j in n.jsdoc {
			j.parent = n
			for_each_child(j, walk, j)
		}
		return false
	}
	for_each_child(root, walk, root)
}
