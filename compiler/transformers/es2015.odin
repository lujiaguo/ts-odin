package transformers

// ES2015 downlevel (TS transformers/es2015.ts transformES2015): classes to
// constructor functions, arrow functions, block-scoped bindings (with loop
// body conversion for captured bindings), default/rest parameters,
// destructuring, for-of, spread, computed property names, template
// literals, shorthand properties, `new.target` and `super`.

import "core:strings"
import "../ast"
import "../checker"
import "../core"
import ef "../emitter"
import "../scanner"

@(private = "file") HF_NONE                        :: u32(0)
@(private = "file") HF_FUNCTION                    :: u32(1 << 0)
@(private = "file") HF_ARROW_FUNCTION              :: u32(1 << 1)
@(private = "file") HF_ASYNC_FUNCTION_BODY         :: u32(1 << 2)
@(private = "file") HF_NON_STATIC_CLASS_ELEMENT    :: u32(1 << 3)
@(private = "file") HF_CAPTURES_THIS               :: u32(1 << 4)
@(private = "file") HF_EXPORTED_VARIABLE_STATEMENT :: u32(1 << 5)
@(private = "file") HF_TOP_LEVEL                   :: u32(1 << 6)
@(private = "file") HF_BLOCK                       :: u32(1 << 7)
@(private = "file") HF_ITERATION_STATEMENT         :: u32(1 << 8)
@(private = "file") HF_ITERATION_STATEMENT_BLOCK   :: u32(1 << 9)
@(private = "file") HF_ITERATION_CONTAINER         :: u32(1 << 10)
@(private = "file") HF_FOR_STATEMENT               :: u32(1 << 11)
@(private = "file") HF_FOR_IN_OR_FOR_OF_STATEMENT  :: u32(1 << 12)
@(private = "file") HF_CONSTRUCTOR_WITH_SUPER_CALL :: u32(1 << 13)
@(private = "file") HF_STATIC_INITIALIZER          :: u32(1 << 14)
@(private = "file") HF_ANCESTOR_FACTS_MASK         :: (HF_STATIC_INITIALIZER << 1) - 1
@(private = "file") HF_BLOCK_SCOPE_INCLUDES        :: HF_NONE
@(private = "file") HF_BLOCK_SCOPE_EXCLUDES        :: HF_TOP_LEVEL | HF_BLOCK | HF_ITERATION_STATEMENT | HF_ITERATION_STATEMENT_BLOCK | HF_FOR_STATEMENT | HF_FOR_IN_OR_FOR_OF_STATEMENT
@(private = "file") HF_SOURCE_FILE_INCLUDES        :: HF_TOP_LEVEL
@(private = "file") HF_SOURCE_FILE_EXCLUDES        :: HF_BLOCK_SCOPE_EXCLUDES & ~HF_TOP_LEVEL | HF_ITERATION_CONTAINER
@(private = "file") HF_FUNCTION_INCLUDES           :: HF_FUNCTION | HF_TOP_LEVEL
@(private = "file") HF_FUNCTION_EXCLUDES           :: HF_BLOCK_SCOPE_EXCLUDES & ~HF_TOP_LEVEL | HF_ARROW_FUNCTION | HF_ASYNC_FUNCTION_BODY | HF_CAPTURES_THIS | HF_NON_STATIC_CLASS_ELEMENT | HF_CONSTRUCTOR_WITH_SUPER_CALL | HF_ITERATION_CONTAINER | HF_STATIC_INITIALIZER
@(private = "file") HF_ASYNC_FUNCTION_BODY_INCLUDES :: HF_FUNCTION_INCLUDES | HF_ASYNC_FUNCTION_BODY
@(private = "file") HF_ASYNC_FUNCTION_BODY_EXCLUDES :: HF_FUNCTION_EXCLUDES & ~HF_NON_STATIC_CLASS_ELEMENT
@(private = "file") HF_ARROW_FUNCTION_INCLUDES     :: HF_ARROW_FUNCTION | HF_TOP_LEVEL
@(private = "file") HF_ARROW_FUNCTION_EXCLUDES     :: HF_BLOCK_SCOPE_EXCLUDES & ~HF_TOP_LEVEL | HF_CONSTRUCTOR_WITH_SUPER_CALL
@(private = "file") HF_CONSTRUCTOR_INCLUDES        :: HF_FUNCTION_INCLUDES | HF_NON_STATIC_CLASS_ELEMENT
@(private = "file") HF_CONSTRUCTOR_EXCLUDES        :: HF_FUNCTION_EXCLUDES & ~HF_NON_STATIC_CLASS_ELEMENT
@(private = "file") HF_DO_OR_WHILE_INCLUDES        :: HF_ITERATION_STATEMENT | HF_ITERATION_CONTAINER
@(private = "file") HF_DO_OR_WHILE_EXCLUDES        :: HF_NONE
@(private = "file") HF_FOR_INCLUDES                :: HF_ITERATION_STATEMENT | HF_FOR_STATEMENT | HF_ITERATION_CONTAINER
@(private = "file") HF_FOR_EXCLUDES                :: HF_BLOCK_SCOPE_EXCLUDES & ~HF_FOR_STATEMENT
@(private = "file") HF_FOR_IN_OF_INCLUDES          :: HF_ITERATION_STATEMENT | HF_FOR_IN_OR_FOR_OF_STATEMENT | HF_ITERATION_CONTAINER
@(private = "file") HF_FOR_IN_OF_EXCLUDES          :: HF_BLOCK_SCOPE_EXCLUDES & ~HF_FOR_IN_OR_FOR_OF_STATEMENT
@(private = "file") HF_BLOCK_INCLUDES              :: HF_BLOCK
@(private = "file") HF_BLOCK_EXCLUDES              :: HF_BLOCK_SCOPE_EXCLUDES & ~HF_BLOCK
@(private = "file") HF_ITERATION_BLOCK_INCLUDES    :: HF_ITERATION_STATEMENT_BLOCK
@(private = "file") HF_ITERATION_BLOCK_EXCLUDES    :: HF_BLOCK_SCOPE_EXCLUDES
@(private = "file") HF_STATIC_INITIALIZER_INCLUDES :: HF_FUNCTION_INCLUDES | HF_STATIC_INITIALIZER
@(private = "file") HF_STATIC_INITIALIZER_EXCLUDES :: HF_FUNCTION_EXCLUDES
@(private = "file") HF_NEW_TARGET                  :: u32(1 << 15)
@(private = "file") HF_LEXICAL_THIS                :: u32(1 << 16)
@(private = "file") HF_CAPTURED_LEXICAL_THIS       :: u32(1 << 17)
@(private = "file") HF_SUBTREE_FACTS_MASK          :: ~HF_ANCESTOR_FACTS_MASK
@(private = "file") HF_ARROW_FUNCTION_SUBTREE_EXCLUDES :: HF_NONE
@(private = "file") HF_FUNCTION_SUBTREE_EXCLUDES   :: HF_NEW_TARGET | HF_LEXICAL_THIS | HF_CAPTURED_LEXICAL_THIS

@(private = "file") JUMP_BREAK    :: u8(1 << 1)
@(private = "file") JUMP_CONTINUE :: u8(1 << 2)
@(private = "file") JUMP_RETURN   :: u8(1 << 3)

@(private = "file") OUT_BODY        :: u8(1 << 0)
@(private = "file") OUT_INITIALIZER :: u8(1 << 1)

@(private = "file")
Loop_Out_Parameter :: struct {
	flags:          u8,
	original_name:  ^Node,
	out_param_name: ^Node,
}

@(private = "file")
Label_Entry :: struct { label, marker: string }

@(private = "file")
Converted_Loop_State :: struct {
	labels:                     map[string]bool,
	has_labels:                 bool,
	labeled_non_local_breaks:   [dynamic]Label_Entry,
	labeled_non_local_continues: [dynamic]Label_Entry,
	non_local_jumps:            u8,
	allowed_non_labeled_jumps:  u8,
	arguments_name:             ^Node,
	this_name:                  ^Node,
	contains_lexical_this:      bool,
	hoisted_local_variables:    ^[dynamic]^Node,
	condition_variable:         ^Node,
	loop_parameters:            [dynamic]^Node,
	loop_out_parameters:        [dynamic]Loop_Out_Parameter,
}

ES2015_Transformer :: struct {
	ctx:                   ^Context,
	resolver:              ^checker.Checker,
	options:               ^core.Compiler_Options,
	current_source_file:   ^Node,
	current_text:          string,
	hierarchy_facts:       u32,
	tagged_template_string_declarations: [dynamic]^Node,
	converted_loop_state:  ^Converted_Loop_State,
	subst_captured_this:   bool,
	subst_block_scoped:    bool,
}

@(private = "file")
T15 :: ES2015_Transformer

transform_es2015_create :: proc(ctx: ^Context) -> ^ES2015_Transformer {
	t := new(ES2015_Transformer)
	t.ctx = ctx
	t.resolver = ctx.resolver
	t.options = ctx.options
	add_emit_hook(ctx, es2015_on_emit_node, t)
	add_substitute_hook(ctx, es2015_on_substitute_node, t)
	return t
}

transform_es2015_source_file :: proc(t: ^T15, node: ^Node) -> ^Node {
	sf := node.data.(ast.Source_File_Data).file
	if sf.is_declaration_file { return node }
	t.current_source_file = node
	t.current_text = sf.text
	t.tagged_template_string_declarations = nil
	visited := visit_source_file(t, node)
	ast.add_emit_helpers(visited, read_emit_helpers(t.ctx)[:])
	t.current_source_file = nil
	t.current_text = ""
	t.tagged_template_string_declarations = nil
	t.hierarchy_facts = HF_NONE
	return visited
}

@(private = "file")
enter_subtree :: proc(t: ^T15, exclude, include: u32) -> u32 {
	ancestor := t.hierarchy_facts
	t.hierarchy_facts = (t.hierarchy_facts & ~exclude | include) & HF_ANCESTOR_FACTS_MASK
	return ancestor
}

@(private = "file")
exit_subtree :: proc(t: ^T15, ancestor, exclude, include: u32) {
	t.hierarchy_facts = (t.hierarchy_facts & ~exclude | include) & HF_SUBTREE_FACTS_MASK | ancestor
}

@(private = "file")
record_tagged_template_string :: proc(user: rawptr, temp: ^Node) {
	t := cast(^T15)user
	append(&t.tagged_template_string_declarations, ef.create_variable_declaration(temp))
}

@(private = "file")
is_return_void_statement_in_constructor_with_captured_super :: proc(t: ^T15, node: ^Node) -> bool {
	return t.hierarchy_facts & HF_CONSTRUCTOR_WITH_SUPER_CALL != 0 && node.kind == .Return_Statement && node.data.(ast.Single).child == nil
}

@(private = "file")
is_or_may_contain_return_completion :: proc(node: ^Node) -> bool {
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_HOISTED_DECLARATION_OR_COMPLETION == 0 { return false }
	#partial switch node.kind {
	case .Return_Statement, .If_Statement, .With_Statement, .Switch_Statement, .Case_Block, .Case_Clause, .Default_Clause,
	     .Try_Statement, .Catch_Clause, .Labeled_Statement, .Block:
		return true
	}
	return checker.is_iteration_statement(node, false)
}

@(private = "file")
should_visit_node :: proc(t: ^T15, node: ^Node) -> bool {
	return ast.get_transform_flags(node) & ast.TF_CONTAINS_ES2015 != 0 ||
		t.converted_loop_state != nil ||
		(t.hierarchy_facts & HF_CONSTRUCTOR_WITH_SUPER_CALL != 0 && is_or_may_contain_return_completion(node)) ||
		(checker.is_iteration_statement(node, false) && should_convert_iteration_statement(t, node)) ||
		.TypeScript_Class_Wrapper in ast.get_internal_emit_flags(node)
}

@(private = "file") v15  :: proc(t: ^T15) -> Visitor { return Visitor{e15_visitor, t} }
@(private = "file") vu15 :: proc(t: ^T15) -> Visitor { return Visitor{e15_visitor_unused, t} }

@(private = "file")
e15_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^T15)user
	return should_visit_node(t, node) ? visitor_worker(t, node, false) : node
}

@(private = "file")
e15_visitor_unused :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^T15)user
	return should_visit_node(t, node) ? visitor_worker(t, node, true) : node
}

@(private = "file")
class_wrapper_statement_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^T15)user
	if should_visit_node(t, node) {
		original := ast.get_original_node(node)
		if original.kind == .Property_Declaration && is_static(original) {
			ancestor := enter_subtree(t, HF_STATIC_INITIALIZER_EXCLUDES, HF_STATIC_INITIALIZER_INCLUDES)
			result := visitor_worker(t, node, false)
			exit_subtree(t, ancestor, HF_FUNCTION_SUBTREE_EXCLUDES, HF_NONE)
			return result
		}
		return visitor_worker(t, node, false)
	}
	return node
}

@(private = "file")
call_expression_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^T15)user
	if node.kind == .Super_Keyword { return visit_super_keyword(t, node, true) }
	return e15_visitor(user, node)
}

@(private = "file")
visitor_worker :: proc(t: ^T15, node: ^Node, unused: bool) -> ^Node {
	#partial switch node.kind {
	case .Static_Keyword: return nil
	case .Class_Declaration: return visit_class_declaration(t, node)
	case .Class_Expression: return transform_class_like_declaration_to_expression(t, node)
	case .Parameter: return visit_parameter(t, node)
	case .Function_Declaration: return visit_function_declaration(t, node)
	case .Arrow_Function: return visit_arrow_function(t, node)
	case .Function_Expression: return visit_function_expression(t, node)
	case .Variable_Declaration: return visit_variable_declaration(t, node)
	case .Identifier: return visit_identifier(t, node)
	case .Variable_Declaration_List: return visit_variable_declaration_list(t, node)
	case .Switch_Statement: return visit_switch_statement(t, node)
	case .Case_Block:
		ancestor := enter_subtree(t, HF_BLOCK_SCOPE_EXCLUDES, HF_BLOCK_SCOPE_INCLUDES)
		updated := visit_each_child(node, v15(t), t.ctx)
		exit_subtree(t, ancestor, HF_NONE, HF_NONE)
		return updated
	case .Block: return visit_block(t, node, false)
	case .Break_Statement, .Continue_Statement: return visit_break_or_continue_statement(t, node)
	case .Labeled_Statement: return visit_labeled_statement(t, node)
	case .Do_Statement, .While_Statement:
		return visit_iteration_statement_with_facts(t, HF_DO_OR_WHILE_EXCLUDES, HF_DO_OR_WHILE_INCLUDES, node, nil, .None)
	case .For_Statement:
		return visit_iteration_statement_with_facts(t, HF_FOR_EXCLUDES, HF_FOR_INCLUDES, node, nil, .None)
	case .For_In_Statement:
		return visit_iteration_statement_with_facts(t, HF_FOR_IN_OF_EXCLUDES, HF_FOR_IN_OF_INCLUDES, node, nil, .None)
	case .For_Of_Statement: return visit_for_of_statement_e15(t, node, nil)
	case .Expression_Statement: return visit_each_child(node, vu15(t), t.ctx)
	case .Object_Literal_Expression: return visit_object_literal_expression_e15(t, node)
	case .Catch_Clause: return visit_catch_clause_e15(t, node)
	case .Shorthand_Property_Assignment:
		d := node.data.(ast.Variable_Like)
		return ef.set_text_range(ef.create_property_assignment(d.name, visit_identifier(t, ef.clone_node(d.name))), node)
	case .Computed_Property_Name: return visit_each_child(node, v15(t), t.ctx)
	case .Array_Literal_Expression:
		d := node.data.(ast.List_Node)
		for e in list_nodes(d.list) {
			if e.kind == .Spread_Element {
				return transform_and_spread_elements(t, list_nodes(d.list), false, d.multiline, d.list.has_trailing_comma)
			}
		}
		return visit_each_child(node, v15(t), t.ctx)
	case .Call_Expression: return visit_call_expression(t, node)
	case .New_Expression: return visit_new_expression(t, node)
	case .Parenthesized_Expression: return visit_each_child(node, unused ? vu15(t) : v15(t), t.ctx)
	case .Binary_Expression: return visit_binary_expression_e15(t, node, unused)
	case .Comma_List_Expression: return visit_comma_list_expression(t, node, unused)
	case .No_Substitution_Template_Literal, .Template_Head, .Template_Middle, .Template_Tail:
		return ef.set_text_range(ef.create_string_literal(node.data.(ast.Literal).text), node)
	case .String_Literal:
		if node.data.(ast.Literal).token_flags & u32(1 << 3) != 0 {
			return ef.set_text_range(ef.create_string_literal(node.data.(ast.Literal).text), node)
		}
		return node
	case .Numeric_Literal:
		if node.data.(ast.Literal).token_flags & (u32(1 << 7) | u32(1 << 8)) != 0 {
			return ef.set_text_range(ef.create_numeric_literal(node.data.(ast.Literal).text), node)
		}
		return node
	case .Tagged_Template_Expression:
		return process_tagged_template_expression(t.ctx, node, v15(t), t.current_source_file, record_tagged_template_string, t, .All)
	case .Template_Expression: return visit_template_expression(t, node)
	case .Yield_Expression: return visit_each_child(node, v15(t), t.ctx)
	case .Spread_Element: return visit_node(node.data.(ast.Single).child, v15(t))
	case .Super_Keyword: return visit_super_keyword(t, node, false)
	case .This_Keyword: return visit_this_keyword(t, node)
	case .Meta_Property: return visit_meta_property(t, node)
	case .Method_Declaration: return visit_method_declaration(t, node)
	case .Get_Accessor, .Set_Accessor: return visit_accessor_declaration(t, node)
	case .Variable_Statement: return visit_variable_statement(t, node)
	case .Return_Statement: return visit_return_statement(t, node)
	case .Void_Expression: return visit_each_child(node, vu15(t), t.ctx)
	}
	return visit_each_child(node, v15(t), t.ctx)
}

@(private = "file")
visit_source_file :: proc(t: ^T15, node: ^Node) -> ^Node {
	ancestor := enter_subtree(t, HF_SOURCE_FILE_EXCLUDES, HF_SOURCE_FILE_INCLUDES)
	prologue := make([dynamic]^Node)
	statements := make([dynamic]^Node)
	start_lexical_environment(t.ctx)
	src := node.data.(ast.Source_File_Data).statements
	offset := copy_prologue(list_nodes(src), &prologue, false, v15(t))
	append(&statements, ..list_nodes(visit_nodes(src, v15(t), offset)))
	if len(t.tagged_template_string_declarations) > 0 {
		append(&statements, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list_of(t.tagged_template_string_declarations))))
	}
	decls := end_lexical_environment(t.ctx)
	prologue = ef.merge_lexical_environment(prologue[:], decls[:])
	insert_capture_this_for_node_if_needed(t, &prologue, node)
	exit_subtree(t, ancestor, HF_NONE, HF_NONE)
	all := make([dynamic]^Node)
	append(&all, ..prologue[:])
	append(&all, ..statements[:])
	return ef.update_source_file_statements(node, ef.set_list_range(ef.list_of(all), src))
}

@(private = "file")
visit_switch_statement :: proc(t: ^T15, node: ^Node) -> ^Node {
	if t.converted_loop_state != nil {
		saved := t.converted_loop_state.allowed_non_labeled_jumps
		t.converted_loop_state.allowed_non_labeled_jumps |= JUMP_BREAK
		result := visit_each_child(node, v15(t), t.ctx)
		t.converted_loop_state.allowed_non_labeled_jumps = saved
		return result
	}
	return visit_each_child(node, v15(t), t.ctx)
}

@(private = "file")
create_captured_this :: proc() -> ^Node {
	return ef.create_unique_name("_this", {.Optimistic, .File_Level})
}

@(private = "file")
return_captured_this :: proc(node: ^Node) -> ^Node {
	return ast.set_original_node(ef.create_return(create_captured_this()), node)
}

@(private = "file")
visit_return_statement :: proc(t: ^T15, node_in: ^Node) -> ^Node {
	node := node_in
	if t.converted_loop_state != nil {
		t.converted_loop_state.non_local_jumps |= JUMP_RETURN
		if is_return_void_statement_in_constructor_with_captured_super(t, node) {
			node = return_captured_this(node)
		}
		e := node.data.(ast.Single).child
		value := e != nil ? visit_node(e, v15(t)) : ef.create_void_zero()
		return ef.create_return(ef.create_object_literal(ef.list1(ef.create_property_assignment(ef.create_identifier("value"), value))))
	} else if is_return_void_statement_in_constructor_with_captured_super(t, node) {
		return return_captured_this(node)
	}
	return visit_each_child(node, v15(t), t.ctx)
}

@(private = "file")
visit_this_keyword :: proc(t: ^T15, node: ^Node) -> ^Node {
	t.hierarchy_facts |= HF_LEXICAL_THIS
	if t.hierarchy_facts & HF_ARROW_FUNCTION != 0 && t.hierarchy_facts & HF_STATIC_INITIALIZER == 0 {
		t.hierarchy_facts |= HF_CAPTURED_LEXICAL_THIS
	}
	if s := t.converted_loop_state; s != nil {
		if t.hierarchy_facts & HF_ARROW_FUNCTION != 0 {
			s.contains_lexical_this = true
			return node
		}
		if s.this_name == nil { s.this_name = ef.create_unique_name("this") }
		return s.this_name
	}
	return node
}

@(private = "file")
visit_identifier :: proc(t: ^T15, node: ^Node) -> ^Node {
	if s := t.converted_loop_state; s != nil {
		if checker.resolver_is_arguments_local_binding(t.resolver, node) {
			if s.arguments_name == nil { s.arguments_name = ef.create_unique_name("arguments") }
			return s.arguments_name
		}
	}
	if .Contains_This in node.flags {
		return ast.set_original_node(ef.set_text_range(ef.create_identifier(ast.identifier_text(node)), node), node)
	}
	return node
}

@(private = "file")
visit_break_or_continue_statement :: proc(t: ^T15, node: ^Node) -> ^Node {
	if s := t.converted_loop_state; s != nil {
		jump := node.kind == .Break_Statement ? JUMP_BREAK : JUMP_CONTINUE
		label := node.data.(ast.Single).child
		can_use := label != nil ? (s.has_labels && s.labels[ast.identifier_text(label)]) : s.allowed_non_labeled_jumps & jump != 0
		if !can_use {
			label_marker: string
			if label == nil {
				if node.kind == .Break_Statement {
					s.non_local_jumps |= JUMP_BREAK
					label_marker = "break"
				} else {
					s.non_local_jumps |= JUMP_CONTINUE
					label_marker = "continue"
				}
			} else {
				text := ast.identifier_text(label)
				if node.kind == .Break_Statement {
					label_marker = strings.concatenate({"break-", text})
					set_labeled_jump(s, true, text, label_marker)
				} else {
					label_marker = strings.concatenate({"continue-", text})
					set_labeled_jump(s, false, text, label_marker)
				}
			}
			return_expression := ef.create_string_literal(label_marker)
			if len(s.loop_out_parameters) > 0 {
				expr: ^Node
				for p, i in s.loop_out_parameters {
					copy_expr := copy_out_parameter(p, false)
					expr = i == 0 ? copy_expr : ef.create_comma(expr, copy_expr)
				}
				return_expression = ef.create_comma(expr, return_expression)
			}
			return ef.create_return(return_expression)
		}
	}
	return visit_each_child(node, v15(t), t.ctx)
}

// ---------------------------------------------------------------------------
// Classes

@(private = "file")
visit_class_declaration :: proc(t: ^T15, node: ^Node) -> ^Node {
	variable := ef.create_variable_declaration(ef.get_local_name(node, true), nil, nil, transform_class_like_declaration_to_expression(t, node))
	ast.set_original_node(variable, node)
	statements := make([dynamic]^Node)
	statement := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(variable)))
	ast.set_original_node(statement, node)
	ef.set_text_range(statement, node)
	start_on_new_line(statement)
	append(&statements, statement)
	if ast.has_syntactic_modifier(node, .Export) {
		export_statement := ast.has_syntactic_modifier(node, .Default) ? ef.create_export_default(ef.get_local_name(node)) : ef.create_external_module_export(ef.get_local_name(node))
		ast.set_original_node(export_statement, statement)
		append(&statements, export_statement)
	}
	return many(statements)
}

@(private = "file")
create_synthetic_super :: proc() -> ^Node {
	return ef.create_unique_name("_super", {.Optimistic, .File_Level})
}

@(private = "file")
transform_class_like_declaration_to_expression :: proc(t: ^T15, node: ^Node) -> ^Node {
	d := node.data.(ast.Class_Like)
	if d.name != nil { enable_substitutions_for_block_scoped_bindings(t) }
	extends_clause_element := checker.get_class_extends_heritage_element(node)
	params := ef.create_node_array(nil)
	if extends_clause_element != nil { params = ef.list1(ef.create_parameter(nil, nil, create_synthetic_super())) }
	class_function := ef.create_function_expression(nil, nil, nil, nil, params, nil, transform_class_body(t, node, extends_clause_element))
	flags: ast.Emit_Flags = {.Reuse_Temp_Variable_Scope}
	if .Indented in ast.get_emit_flags(node) { flags += {.Indented} }
	ast.set_emit_flags(class_function, flags)
	inner := ef.create_partially_emitted_expression(class_function)
	inner.end = node.end
	ast.set_emit_flags(inner, ast.EF_NO_COMMENTS)
	outer := ef.create_partially_emitted_expression(inner)
	outer.end = scanner.skip_trivia(t.current_text, node.pos)
	ast.set_emit_flags(outer, ast.EF_NO_COMMENTS)
	args := ef.create_node_array(nil)
	if extends_clause_element != nil {
		args = ef.list1(visit_node(extends_clause_element.data.(ast.Type_Reference).name, v15(t)))
	}
	result := ef.create_parenthesized_expression(ef.create_call(outer, nil, args))
	ast.add_synthetic_leading_comment(result, .Multi_Line_Comment_Trivia, "* @class ")
	return result
}

@(private = "file")
is_identifier_a_non_contextual_keyword :: proc(n: ^Node) -> bool {
	if n.kind != .Identifier { return false }
	k := n.data.(ast.Identifier).original_keyword
	return k != .Unknown && ast.is_keyword(k) && !ast.is_contextual_keyword(k)
}

@(private = "file")
transform_class_body :: proc(t: ^T15, node: ^Node, extends_clause_element: ^Node) -> ^Node {
	statements := make([dynamic]^Node)
	name := ef.get_internal_name(node)
	constructor_like_name := is_identifier_a_non_contextual_keyword(name) ? ef.get_generated_name_for_node(name) : name
	start_lexical_environment(t.ctx)
	if extends_clause_element != nil {
		append(&statements, ef.set_text_range(ef.create_expression_statement(create_extends_helper(t.ctx, ef.get_internal_name(node))), extends_clause_element))
	}
	add_constructor(t, &statements, node, constructor_like_name, extends_clause_element)
	add_class_members(t, &statements, node)
	members := node.data.(ast.Class_Like).members
	close_pos := scanner.skip_trivia(t.current_text, members.end)
	outer := ef.create_partially_emitted_expression(constructor_like_name)
	outer.end = close_pos + 1
	ast.set_emit_flags(outer, ast.EF_NO_COMMENTS)
	statement := ef.create_return(outer)
	statement.pos = close_pos
	ast.set_emit_flags(statement, ast.EF_NO_COMMENTS + ast.EF_NO_TOKEN_SOURCE_MAPS)
	append(&statements, statement)
	insert_statements_after_standard_prologue(&statements, end_lexical_environment(t.ctx)[:])
	l := ef.list_of(statements)
	l.pos, l.end = members.pos, members.end
	block := ef.create_block(l, true)
	ast.set_emit_flags(block, ast.EF_NO_COMMENTS)
	return block
}

create_extends_helper :: proc(ctx: ^Context, name: ^Node) -> ^Node {
	request_emit_helper(ctx, &EXTENDS_HELPER)
	return ef.create_call(get_unscoped_helper_name("__extends"), nil, ef.lists(name, ef.create_unique_name("_super", {.Optimistic, .File_Level})))
}

create_values_helper :: proc(ctx: ^Context, expression: ^Node) -> ^Node {
	request_emit_helper(ctx, &VALUES_HELPER)
	return ef.create_call(get_unscoped_helper_name("__values"), nil, ef.list1(expression))
}

create_spread_array_helper :: proc(ctx: ^Context, to, from: ^Node, pack_from: bool) -> ^Node {
	request_emit_helper(ctx, &SPREAD_ARRAY_HELPER)
	b := pack_from ? ef.create_true() : ef.create_false()
	ast.add_internal_emit_flags(b, {.Immutable})
	return ef.create_call(get_unscoped_helper_name("__spreadArray"), nil, ef.lists(to, from, b))
}

@(private = "file")
add_constructor :: proc(t: ^T15, statements: ^[dynamic]^Node, node: ^Node, name: ^Node, extends_clause_element: ^Node) {
	saved_state := t.converted_loop_state
	t.converted_loop_state = nil
	ancestor := enter_subtree(t, HF_CONSTRUCTOR_EXCLUDES, HF_CONSTRUCTOR_INCLUDES)
	ctor := checker.get_first_constructor_with_body(node)
	has_synthesized_super := has_synthesized_default_super_call(ctor, extends_clause_element != nil)
	params := visit_parameter_list(ctor != nil && !has_synthesized_super ? ctor.data.(ast.Function_Like).parameters : nil, v15(t), t.ctx)
	if params == nil { params = ef.create_node_array(nil) }
	body := transform_constructor_body(t, ctor, node, extends_clause_element, has_synthesized_super)
	constructor_function := ef.create_function_declaration(nil, nil, name, nil, params, nil, body)
	ef.set_text_range(constructor_function, ctor != nil ? ctor : node)
	if extends_clause_element != nil { ast.set_emit_flags(constructor_function, {.Captures_This}) }
	append(statements, constructor_function)
	exit_subtree(t, ancestor, HF_FUNCTION_SUBTREE_EXCLUDES, HF_NONE)
	t.converted_loop_state = saved_state
}

@(private = "file")
create_default_constructor_body :: proc(t: ^T15, node: ^Node, is_derived_class: bool) -> ^Node {
	statements := make([dynamic]^Node)
	resume_lexical_environment(t.ctx)
	statements = ef.merge_lexical_environment(statements[:], end_lexical_environment(t.ctx)[:])
	if is_derived_class { append(&statements, ef.create_return(create_default_super_call_or_this())) }
	l := ef.set_list_range(ef.list_of(statements), node.data.(ast.Class_Like).members)
	block := ef.create_block(l, true)
	ef.set_text_range(block, node)
	ast.set_emit_flags(block, ast.EF_NO_COMMENTS)
	return block
}

@(private = "file")
is_uninitialized_variable_statement :: proc(node: ^Node) -> bool {
	if node.kind != .Variable_Statement { return false }
	for decl in list_nodes(node.data.(ast.Statement_Like).child.data.(ast.List_Node).list) {
		vd := decl.data.(ast.Variable_Like)
		if vd.name.kind != .Identifier || vd.initializer != nil { return false }
	}
	return true
}

@(private = "file")
contains_super_call :: proc(node: ^Node) -> bool {
	if checker.is_super_call(node) { return true }
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_LEXICAL_SUPER == 0 { return false }
	#partial switch node.kind {
	case .Arrow_Function, .Function_Expression, .Function_Declaration, .Constructor, .Class_Static_Block_Declaration:
		return false
	case .Get_Accessor, .Set_Accessor, .Method_Declaration, .Property_Declaration:
		name := ast.get_name_of_declaration(node)
		if name != nil && name.kind == .Computed_Property_Name {
			return contains_super_call_children(name)
		}
		return false
	}
	return contains_super_call_children(node)
}

@(private = "file")
contains_super_call_children :: proc(node: ^Node) -> bool {
	found := false
	cb :: proc(n: ^Node, user: rawptr) -> bool {
		if contains_super_call(n) {
			(^bool)(user)^ = true
			return true
		}
		return false
	}
	ast.for_each_child(node, cb, &found)
	return found
}

@(private = "file")
transform_constructor_body :: proc(t: ^T15, ctor: ^Node, node: ^Node, extends_clause_element: ^Node, has_synthesized_super: bool) -> ^Node {
	is_derived_class := extends_clause_element != nil && ef.skip_outer_expressions(extends_clause_element.data.(ast.Type_Reference).name).kind != .Null_Keyword
	if ctor == nil { return create_default_constructor_body(t, node, is_derived_class) }
	ctor_body := ctor.data.(ast.Function_Like).body
	body_statements := ctor_body.data.(ast.List_Node).list
	prologue := make([dynamic]^Node)
	statements := make([dynamic]^Node)
	resume_lexical_environment(t.ctx)
	standard_prologue_end := ef.copy_standard_prologue(list_nodes(body_statements), &prologue, 0)
	if has_synthesized_super || contains_super_call(ctor_body) {
		t.hierarchy_facts |= HF_CONSTRUCTOR_WITH_SUPER_CALL
	}
	append(&statements, ..list_nodes(visit_nodes(body_statements, v15(t), standard_prologue_end)))
	may_replace_this := is_derived_class || t.hierarchy_facts & HF_CONSTRUCTOR_WITH_SUPER_CALL != 0
	add_default_value_assignments_if_needed_e15(t, &prologue, ctor)
	add_rest_parameter_if_needed(t, &prologue, ctor, has_synthesized_super)
	insert_capture_new_target_if_needed(t, &prologue, ctor)
	if may_replace_this {
		insert_capture_this_for_node(t, &prologue, ctor, create_actual_this())
	} else {
		insert_capture_this_for_node_if_needed(t, &prologue, ctor)
	}
	prologue = ef.merge_lexical_environment(prologue[:], end_lexical_environment(t.ctx)[:])
	if may_replace_this && !is_sufficiently_covered_by_return_statements(ctor_body) {
		append(&statements, ef.create_return(create_captured_this()))
	}
	all := make([dynamic]^Node)
	append(&all, ..prologue[:])
	append(&all, ..statements[:])
	body := ef.create_block(ef.set_list_range(ef.list_of(all), body_statements), true)
	ef.set_text_range(body, ctor_body)
	return simplify_constructor(t, body, ctor_body, has_synthesized_super)
}

@(private = "file")
is_captured_this :: proc(node: ^Node) -> bool {
	return node != nil && ast.is_generated_identifier(node) && ast.identifier_text(node) == "_this"
}

@(private = "file")
is_synthetic_super :: proc(node: ^Node) -> bool {
	return node != nil && ast.is_generated_identifier(node) && ast.identifier_text(node) == "_super"
}

@(private = "file")
first_declaration_of_statement :: proc(node: ^Node) -> ^Node {
	decls := list_nodes(node.data.(ast.Statement_Like).child.data.(ast.List_Node).list)
	return len(decls) > 0 ? decls[0] : nil
}

@(private = "file")
is_this_capturing_variable_statement :: proc(node: ^Node) -> bool {
	if node.kind != .Variable_Statement { return false }
	decls := list_nodes(node.data.(ast.Statement_Like).child.data.(ast.List_Node).list)
	return len(decls) == 1 && is_this_capturing_variable_declaration(decls[0])
}

@(private = "file")
is_this_capturing_variable_declaration :: proc(node: ^Node) -> bool {
	if node.kind != .Variable_Declaration { return false }
	d := node.data.(ast.Variable_Like)
	return is_captured_this(d.name) && d.initializer != nil
}

@(private = "file")
is_this_capturing_assignment :: proc(node: ^Node) -> bool {
	return is_assignment_expression_eq(node) && is_captured_this(node.data.(ast.Binary).left)
}

@(private = "file")
is_transformed_super_call :: proc(node: ^Node) -> bool {
	if node.kind != .Call_Expression { return false }
	d := node.data.(ast.Call)
	if d.expression.kind != .Property_Access_Expression { return false }
	a := d.expression.data.(ast.Access)
	if !is_synthetic_super(a.expression) || a.name.kind != .Identifier { return false }
	n := ast.identifier_text(a.name)
	if n != "call" && n != "apply" { return false }
	args := list_nodes(d.arguments)
	return len(args) >= 1 && args[0].kind == .This_Keyword
}

@(private = "file")
binary_op :: proc(node: ^Node) -> Kind {
	if node.kind != .Binary_Expression { return .Unknown }
	return node.data.(ast.Binary).operator_token.kind
}

@(private = "file")
is_transformed_super_call_with_fallback :: proc(node: ^Node) -> bool {
	if binary_op(node) != .Bar_Bar_Token { return false }
	d := node.data.(ast.Binary)
	return d.right.kind == .This_Keyword && is_transformed_super_call(d.left)
}

@(private = "file")
is_implicit_super_call :: proc(node: ^Node) -> bool {
	if binary_op(node) != .Ampersand_Ampersand_Token { return false }
	d := node.data.(ast.Binary)
	if binary_op(d.left) != .Exclamation_Equals_Equals_Token { return false }
	l := d.left.data.(ast.Binary)
	if !is_synthetic_super(l.left) || l.right.kind != .Null_Keyword || !is_transformed_super_call(d.right) { return false }
	return ast.identifier_text(d.right.data.(ast.Call).expression.data.(ast.Access).name) == "apply"
}

@(private = "file")
is_implicit_super_call_with_fallback :: proc(node: ^Node) -> bool {
	if binary_op(node) != .Bar_Bar_Token { return false }
	d := node.data.(ast.Binary)
	return d.right.kind == .This_Keyword && is_implicit_super_call(d.left)
}

@(private = "file")
is_this_capturing_transformed_super_call_with_fallback :: proc(node: ^Node) -> bool {
	return is_this_capturing_assignment(node) && is_transformed_super_call_with_fallback(node.data.(ast.Binary).right)
}

@(private = "file")
is_this_capturing_implicit_super_call_with_fallback :: proc(node: ^Node) -> bool {
	return is_this_capturing_assignment(node) && is_implicit_super_call_with_fallback(node.data.(ast.Binary).right)
}

@(private = "file")
is_transformed_super_call_like :: proc(node: ^Node) -> bool {
	return is_transformed_super_call(node) || is_transformed_super_call_with_fallback(node) ||
		is_this_capturing_transformed_super_call_with_fallback(node) || is_implicit_super_call(node) ||
		is_implicit_super_call_with_fallback(node) || is_this_capturing_implicit_super_call_with_fallback(node)
}

@(private = "file")
update_var_statement_single :: proc(statement, var_decl, initializer: ^Node) -> ^Node {
	vd := var_decl.data.(ast.Variable_Like)
	nvd := vd
	nvd.exclamation_token = nil
	nvd.type = nil
	nvd.initializer = initializer
	new_var_decl := ef.update_node(var_decl, nvd)
	list := statement.data.(ast.Statement_Like).child
	ld := list.data.(ast.List_Node)
	nld := ld
	nld.list = ef.list1(new_var_decl)
	new_list := ef.update_node(list, nld)
	return ef.create_variable_statement(statement.data.(ast.Statement_Like).modifiers, new_list)
}

@(private = "file")
simplify_constructor_inline_super_in_this_capture_variable :: proc(body: ^Node) -> ^Node {
	stmts := list_nodes(body.data.(ast.List_Node).list)
	for i := 0; i < len(stmts) - 1; i += 1 {
		statement := stmts[i]
		if !is_this_capturing_variable_statement(statement) { continue }
		var_decl := first_declaration_of_statement(statement)
		if var_decl.data.(ast.Variable_Like).initializer.kind != .This_Keyword { continue }
		this_capture_index := i
		super_call_index := i + 1
		for super_call_index < len(stmts) {
			s := stmts[super_call_index]
			if s.kind == .Expression_Statement {
				if is_transformed_super_call_like(ef.skip_outer_expressions(s.data.(ast.Single).child)) { break }
			}
			if is_uninitialized_variable_statement(s) {
				super_call_index += 1
				continue
			}
			return body
		}
		if super_call_index >= len(stmts) { return body }
		following := stmts[super_call_index]
		expression := following.data.(ast.Single).child
		if is_this_capturing_assignment(expression) { expression = expression.data.(ast.Binary).right }
		new_var_statement := update_var_statement_single(statement, var_decl, expression)
		ast.set_original_node(new_var_statement, following)
		ef.set_text_range(new_var_statement, following)
		ns := make([dynamic]^Node)
		append(&ns, ..stmts[:this_capture_index])
		append(&ns, ..stmts[this_capture_index + 1:super_call_index])
		append(&ns, new_var_statement)
		append(&ns, ..stmts[super_call_index + 1:])
		return ef.update_block(body, ef.set_list_range(ef.list_of(ns), body.data.(ast.List_Node).list))
	}
	return body
}

@(private = "file")
simplify_constructor_inline_super_return :: proc(t: ^T15, body: ^Node, original: ^Node) -> ^Node {
	for statement in list_nodes(original.data.(ast.List_Node).list) {
		if ast.get_transform_flags(statement) & ast.TF_CONTAINS_LEXICAL_SUPER != 0 && get_super_call_from_statement(statement) == nil {
			return body
		}
	}
	can_elide := ast.get_transform_flags(original) & ast.TF_CONTAINS_LEXICAL_THIS == 0 &&
		t.hierarchy_facts & HF_LEXICAL_THIS == 0 && t.hierarchy_facts & HF_CAPTURED_LEXICAL_THIS == 0
	stmts := list_nodes(body.data.(ast.List_Node).list)
	for i := len(stmts) - 1; i > 0; i -= 1 {
		statement := stmts[i]
		if statement.kind == .Return_Statement && is_captured_this(statement.data.(ast.Single).child) {
			preceding := stmts[i - 1]
			expression: ^Node
			if preceding.kind == .Expression_Statement && is_this_capturing_transformed_super_call_with_fallback(ef.skip_outer_expressions(preceding.data.(ast.Single).child)) {
				expression = preceding.data.(ast.Single).child
			} else if can_elide && is_this_capturing_variable_statement(preceding) {
				var_decl := first_declaration_of_statement(preceding)
				init := var_decl.data.(ast.Variable_Like).initializer
				if is_transformed_super_call_like(ef.skip_outer_expressions(init)) {
					expression = ef.create_assignment(create_captured_this(), init)
				}
			}
			if expression == nil { break }
			new_return := ef.create_return(expression)
			ast.set_original_node(new_return, preceding)
			ef.set_text_range(new_return, preceding)
			ns := make([dynamic]^Node)
			append(&ns, ..stmts[:i - 1])
			append(&ns, new_return)
			append(&ns, ..stmts[i + 1:])
			return ef.update_block(body, ef.set_list_range(ef.list_of(ns), body.data.(ast.List_Node).list))
		}
	}
	return body
}

@(private = "file")
replace_property_name :: proc(node: ^Node, name: ^Node) -> ^Node {
	#partial switch d in node.data {
	case ast.Function_Like:
		nd := d
		nd.name = name
		return ef.update_node(node, nd)
	case ast.Variable_Like:
		nd := d
		nd.name = name
		return ef.update_node(node, nd)
	}
	return node
}

@(private = "file")
elide_unused_this_capture_worker :: proc(user: rawptr, node: ^Node) -> ^Node {
	if is_this_capturing_variable_statement(node) {
		var_decl := first_declaration_of_statement(node)
		if var_decl.data.(ast.Variable_Like).initializer.kind == .This_Keyword { return nil }
	} else if is_this_capturing_assignment(node) {
		return ef.create_partially_emitted_expression(node.data.(ast.Binary).right, node)
	}
	#partial switch node.kind {
	case .Arrow_Function, .Function_Expression, .Function_Declaration, .Constructor, .Class_Static_Block_Declaration:
		return node
	case .Get_Accessor, .Set_Accessor, .Method_Declaration, .Property_Declaration:
		name := ast.get_name_of_declaration(node)
		if name != nil && name.kind == .Computed_Property_Name {
			return replace_property_name(node, visit_each_child(name, Visitor{elide_unused_this_capture_worker, nil}, nil))
		}
		return node
	}
	return visit_each_child(node, Visitor{elide_unused_this_capture_worker, nil}, nil)
}

@(private = "file")
simplify_constructor_elide_unused_this_capture :: proc(t: ^T15, body: ^Node, original: ^Node) -> ^Node {
	if ast.get_transform_flags(original) & ast.TF_CONTAINS_LEXICAL_THIS != 0 || t.hierarchy_facts & (HF_LEXICAL_THIS | HF_CAPTURED_LEXICAL_THIS) != 0 {
		return body
	}
	for statement in list_nodes(original.data.(ast.List_Node).list) {
		if ast.get_transform_flags(statement) & ast.TF_CONTAINS_LEXICAL_SUPER != 0 && get_super_call_from_statement(statement) == nil {
			return body
		}
	}
	return ef.update_block(body, visit_nodes(body.data.(ast.List_Node).list, Visitor{elide_unused_this_capture_worker, nil}))
}

@(private = "file")
inject_super_presence_check_worker :: proc(user: rawptr, node: ^Node) -> ^Node {
	if is_transformed_super_call(node) {
		args := list_nodes(node.data.(ast.Call).arguments)
		if len(args) == 2 && args[1].kind == .Identifier && ast.identifier_text(args[1]) == "arguments" {
			return ef.create_logical_and(ef.create_strict_inequality(create_synthetic_super(), ef.create_null()), node)
		}
	}
	#partial switch node.kind {
	case .Arrow_Function, .Function_Expression, .Function_Declaration, .Constructor, .Class_Static_Block_Declaration:
		return node
	case .Get_Accessor, .Set_Accessor, .Method_Declaration, .Property_Declaration:
		name := ast.get_name_of_declaration(node)
		if name != nil && name.kind == .Computed_Property_Name {
			return replace_property_name(node, visit_each_child(name, Visitor{inject_super_presence_check_worker, nil}, nil))
		}
		return node
	}
	return visit_each_child(node, Visitor{inject_super_presence_check_worker, nil}, nil)
}

@(private = "file")
simplify_constructor :: proc(t: ^T15, body_in: ^Node, original: ^Node, has_synthesized_super: bool) -> ^Node {
	input_body := body_in
	body := simplify_constructor_inline_super_in_this_capture_variable(body_in)
	body = simplify_constructor_inline_super_return(t, body, original)
	if body != input_body {
		body = simplify_constructor_elide_unused_this_capture(t, body, original)
	}
	if has_synthesized_super {
		body = ef.update_block(body, visit_nodes(body.data.(ast.List_Node).list, Visitor{inject_super_presence_check_worker, nil}))
	}
	return body
}

@(private = "file")
is_sufficiently_covered_by_return_statements :: proc(statement: ^Node) -> bool {
	#partial switch statement.kind {
	case .Return_Statement: return true
	case .If_Statement:
		d := statement.data.(ast.Triple)
		if d.third != nil {
			return is_sufficiently_covered_by_return_statements(d.second) && is_sufficiently_covered_by_return_statements(d.third)
		}
	case .Block:
		stmts := list_nodes(statement.data.(ast.List_Node).list)
		if len(stmts) > 0 && is_sufficiently_covered_by_return_statements(stmts[len(stmts) - 1]) { return true }
	}
	return false
}

@(private = "file")
create_actual_this :: proc() -> ^Node {
	return ast.set_emit_flags(ef.create_this(), {.No_Substitution})
}

@(private = "file")
create_default_super_call_or_this :: proc() -> ^Node {
	return ef.create_logical_or(
		ef.create_logical_and(ef.create_strict_inequality(create_synthetic_super(), ef.create_null()),
			ef.create_function_apply_call(create_synthetic_super(), create_actual_this(), ef.create_identifier("arguments"))),
		create_actual_this())
}

// ---------------------------------------------------------------------------
// Parameters

@(private = "file")
visit_parameter :: proc(t: ^T15, node: ^Node) -> ^Node {
	d := node.data.(ast.Variable_Like)
	if d.dot_dot_dot_token != nil { return nil }
	if ast.is_binding_pattern(d.name) {
		return ast.set_original_node(ef.set_text_range(ef.create_parameter(nil, nil, ef.get_generated_name_for_node(node)), node), node)
	}
	if d.initializer != nil {
		return ast.set_original_node(ef.set_text_range(ef.create_parameter(nil, nil, d.name), node), node)
	}
	return node
}

@(private = "file")
insert_statement_after_custom_prologue :: proc(to: ^[dynamic]^Node, statement: ^Node) {
	i := 0
	for i < len(to) && (ast.is_prologue_directive(to[i]) || .Custom_Prologue in ast.get_emit_flags(to[i])) { i += 1 }
	inject_at(to, i, statement)
}

@(private = "file")
insert_statements_after_custom_prologue :: proc(to: ^[dynamic]^Node, from: []^Node) {
	if len(from) == 0 { return }
	i := 0
	for i < len(to) && (ast.is_prologue_directive(to[i]) || .Custom_Prologue in ast.get_emit_flags(to[i])) { i += 1 }
	inject_at_elems(to, i, ..from)
}

@(private = "file")
add_default_value_assignments_if_needed_e15 :: proc(t: ^T15, statements: ^[dynamic]^Node, node: ^Node) -> bool {
	params := list_nodes(node.data.(ast.Function_Like).parameters)
	any := false
	for p in params {
		d := p.data.(ast.Variable_Like)
		if d.initializer != nil || ast.is_binding_pattern(d.name) { any = true; break }
	}
	if !any { return false }
	added := false
	for parameter in params {
		d := parameter.data.(ast.Variable_Like)
		if d.dot_dot_dot_token != nil { continue }
		if ast.is_binding_pattern(d.name) {
			added = insert_default_value_assignment_for_binding_pattern(t, statements, parameter, d.name, d.initializer) || added
		} else if d.initializer != nil {
			insert_default_value_assignment_for_initializer(t, statements, parameter, d.name, d.initializer)
			added = true
		}
	}
	return added
}

@(private = "file")
insert_default_value_assignment_for_binding_pattern :: proc(t: ^T15, statements: ^[dynamic]^Node, parameter, name, initializer: ^Node) -> bool {
	if len(list_nodes(name.data.(ast.List_Node).list)) > 0 {
		decls := flatten_destructuring_binding(parameter, v15(t), t.ctx, .All, ef.get_generated_name_for_node(parameter))
		insert_statement_after_custom_prologue(statements, ast.set_emit_flags(ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list_of(decls))), {.Custom_Prologue}))
		return true
	} else if initializer != nil {
		insert_statement_after_custom_prologue(statements, ast.set_emit_flags(ef.create_expression_statement(ef.create_assignment(ef.get_generated_name_for_node(parameter), visit_node(initializer, v15(t)))), {.Custom_Prologue}))
		return true
	}
	return false
}

@(private = "file")
insert_default_value_assignment_for_initializer :: proc(t: ^T15, statements: ^[dynamic]^Node, parameter, name, initializer_in: ^Node) {
	initializer := visit_node(initializer_in, v15(t))
	target := ef.set_text_range(ef.clone_node(name), name)
	target.parent = name.parent
	ast.set_emit_flags(target, ast.EF_NO_SOURCE_MAP)
	ast.set_emit_flags(initializer, ast.EF_NO_SOURCE_MAP + ast.get_emit_flags(initializer) + ast.EF_NO_COMMENTS)
	assign := ast.set_emit_flags(ef.set_text_range(ef.create_assignment(target, initializer), parameter), ast.EF_NO_COMMENTS)
	block := ef.set_text_range(ef.create_block(ef.list1(ef.create_expression_statement(assign))), parameter)
	ast.set_emit_flags(block, {.Single_Line, .No_Trailing_Source_Map} + ast.EF_NO_TOKEN_SOURCE_MAPS + ast.EF_NO_COMMENTS)
	statement := ef.create_if(ef.create_type_check(ef.clone_node(name), "undefined"), block)
	start_on_new_line(statement)
	ef.set_text_range(statement, parameter)
	ast.set_emit_flags(statement, ast.EF_NO_TOKEN_SOURCE_MAPS + {.No_Trailing_Source_Map, .Custom_Prologue} + ast.EF_NO_COMMENTS)
	insert_statement_after_custom_prologue(statements, statement)
}

@(private = "file")
add_rest_parameter_if_needed :: proc(t: ^T15, statements: ^[dynamic]^Node, node: ^Node, in_constructor_with_synthesized_super: bool) -> bool {
	prologue_statements := make([dynamic]^Node)
	params := list_nodes(node.data.(ast.Function_Like).parameters)
	if len(params) == 0 { return false }
	parameter := params[len(params) - 1]
	pd := parameter.data.(ast.Variable_Like)
	if pd.dot_dot_dot_token == nil || in_constructor_with_synthesized_super { return false }
	declaration_name: ^Node
	if pd.name.kind == .Identifier {
		declaration_name = ef.set_text_range(ef.clone_node(pd.name), pd.name)
		declaration_name.parent = pd.name.parent
	} else {
		declaration_name = ef.create_temp_variable()
	}
	ast.set_emit_flags(declaration_name, ast.EF_NO_SOURCE_MAP)
	expression_name := pd.name.kind == .Identifier ? ef.clone_node(pd.name) : declaration_name
	rest_index := len(params) - 1
	temp := ef.create_loop_variable()
	append(&prologue_statements, ast.set_emit_flags(ef.set_text_range(ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(
		ef.create_variable_declaration(declaration_name, nil, nil, ef.create_array_literal(ef.create_node_array(nil)))))), parameter), {.Custom_Prologue}))
	index := rest_index == 0 ? temp : ef.create_binary(temp, .Minus_Token, ef.create_numeric_literal_f64(f64(rest_index)))
	body := ef.create_block(ef.list1(start_on_new_line(ef.set_text_range(ef.create_expression_statement(ef.create_assignment(
		ef.create_element_access(expression_name, index), ef.create_element_access(ef.create_identifier("arguments"), temp))), parameter))))
	for_statement := create_for_statement(
		ef.set_text_range(ef.create_variable_declaration_list(ef.list1(ef.create_variable_declaration(temp, nil, nil, ef.create_numeric_literal_f64(f64(rest_index))))), parameter),
		ef.set_text_range(ef.create_less_than(temp, ef.create_property_access_name(ef.create_identifier("arguments"), "length")), parameter),
		ef.set_text_range(ef.create_postfix_unary(temp, .Plus_Plus_Token), parameter),
		body)
	ast.set_emit_flags(for_statement, {.Custom_Prologue})
	start_on_new_line(for_statement)
	append(&prologue_statements, for_statement)
	if pd.name.kind != .Identifier {
		decls := flatten_destructuring_binding(parameter, v15(t), t.ctx, .All, expression_name)
		append(&prologue_statements, ast.set_emit_flags(ef.set_text_range(ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list_of(decls))), parameter), {.Custom_Prologue}))
	}
	insert_statements_after_custom_prologue(statements, prologue_statements[:])
	return true
}

@(private = "file")
insert_capture_this_for_node_if_needed :: proc(t: ^T15, statements: ^[dynamic]^Node, node: ^Node) -> bool {
	if t.hierarchy_facts & HF_CAPTURED_LEXICAL_THIS != 0 && node.kind != .Arrow_Function {
		insert_capture_this_for_node(t, statements, node, ef.create_this())
		return true
	}
	return false
}

@(private = "file")
insert_capture_this_for_node :: proc(t: ^T15, statements: ^[dynamic]^Node, node: ^Node, initializer: ^Node) {
	enable_substitutions_for_captured_this(t)
	capture := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(ef.create_variable_declaration(create_captured_this(), nil, nil, initializer))))
	ast.set_emit_flags(capture, ast.EF_NO_COMMENTS + {.Custom_Prologue})
	ast.set_source_map_range(capture, ast.Source_Map_Range{pos = node.pos, end = node.end})
	insert_statement_after_custom_prologue(statements, capture)
}

@(private = "file")
insert_capture_new_target_if_needed :: proc(t: ^T15, statements: ^[dynamic]^Node, node: ^Node) {
	if t.hierarchy_facts & HF_NEW_TARGET == 0 { return }
	new_target: ^Node
	#partial switch node.kind {
	case .Arrow_Function: return
	case .Method_Declaration, .Get_Accessor, .Set_Accessor:
		new_target = ef.create_void_zero()
	case .Constructor:
		new_target = ef.create_property_access_name(create_actual_this(), "constructor")
	case .Function_Declaration, .Function_Expression:
		new_target = ef.create_conditional(
			ef.create_logical_and(create_actual_this(), ef.create_binary(create_actual_this(), .Instance_Of_Keyword, ef.get_local_name(node))),
			ef.create_property_access_name(create_actual_this(), "constructor"),
			ef.create_void_zero())
	case: return
	}
	capture := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(
		ef.create_variable_declaration(ef.create_unique_name("_newTarget", {.Optimistic, .File_Level}), nil, nil, new_target))))
	ast.set_emit_flags(capture, ast.EF_NO_COMMENTS + {.Custom_Prologue})
	insert_statement_after_custom_prologue(statements, capture)
}

// ---------------------------------------------------------------------------
// Class members

@(private = "file")
Accessor_Pair :: struct { first, get, set: ^Node }

@(private = "file")
property_name_key :: proc(name: ^Node) -> (string, bool) {
	#partial switch name.kind {
	case .Identifier, .Private_Identifier: return ast.identifier_text(name), true
	case .String_Literal, .Numeric_Literal, .No_Substitution_Template_Literal: return name.data.(ast.Literal).text, true
	case .Computed_Property_Name:
		e := name.data.(ast.Single).child
		if e.kind == .String_Literal || e.kind == .Numeric_Literal { return e.data.(ast.Literal).text, true }
	}
	return "", false
}

@(private = "file")
get_all_accessor_declarations :: proc(members: []^Node, accessor: ^Node) -> Accessor_Pair {
	r: Accessor_Pair
	key, ok := property_name_key(ast.get_name_of_declaration(accessor))
	if !ok {
		r.first = accessor
		if accessor.kind == .Get_Accessor { r.get = accessor } else { r.set = accessor }
		return r
	}
	st := is_static(accessor)
	for m in members {
		if (m.kind == .Get_Accessor || m.kind == .Set_Accessor) && is_static(m) == st {
			k, ok2 := property_name_key(ast.get_name_of_declaration(m))
			if ok2 && k == key {
				if r.first == nil { r.first = m }
				if m.kind == .Get_Accessor && r.get == nil { r.get = m }
				if m.kind == .Set_Accessor && r.set == nil { r.set = m }
			}
		}
	}
	return r
}

@(private = "file")
get_class_member_prefix :: proc(node, member: ^Node) -> ^Node {
	return is_static(member) ? ef.get_internal_name(node) : ef.create_property_access_name(ef.get_internal_name(node), "prototype")
}

@(private = "file")
add_class_members :: proc(t: ^T15, statements: ^[dynamic]^Node, node: ^Node) {
	members := list_nodes(node.data.(ast.Class_Like).members)
	for member in members {
		#partial switch member.kind {
		case .Semicolon_Class_Element:
			append(statements, ef.set_text_range(ef.create_empty_statement(), member))
		case .Method_Declaration:
			append(statements, transform_class_method_declaration_to_statement(t, get_class_member_prefix(node, member), member, node))
		case .Get_Accessor, .Set_Accessor:
			accessors := get_all_accessor_declarations(members, member)
			if member == accessors.first {
				append(statements, transform_accessors_to_statement(t, get_class_member_prefix(node, member), accessors, node))
			}
		}
	}
}

@(private = "file")
create_define_property_descriptor :: proc(value: ^Node) -> ^Node {
	ps := make([dynamic]^Node)
	append(&ps, ef.create_property_assignment(ef.create_identifier("enumerable"), ef.create_false()))
	append(&ps, ef.create_property_assignment(ef.create_identifier("configurable"), ef.create_true()))
	append(&ps, ef.create_property_assignment(ef.create_identifier("writable"), ef.create_true()))
	append(&ps, ef.create_property_assignment(ef.create_identifier("value"), value))
	return ef.create_object_literal(ef.list_of(ps), true)
}

@(private = "file")
transform_class_method_declaration_to_statement :: proc(t: ^T15, receiver: ^Node, member: ^Node, container: ^Node) -> ^Node {
	comment_range := ast.get_comment_range(member)
	source_map_range := ast.get_source_map_range(member)
	member_function := transform_function_like_to_expression(t, member, member, nil, container)
	member_name := member.data.(ast.Function_Like).name
	property_name := visit_node(member_name, v15(t))
	e: ^Node
	if property_name.kind != .Private_Identifier && core.get_use_define_for_class_fields(t.options) {
		name := property_name
		if property_name.kind == .Computed_Property_Name {
			name = property_name.data.(ast.Single).child
		} else if property_name.kind == .Identifier {
			name = ef.create_string_literal(ast.identifier_text(property_name))
		}
		e = ef.create_object_define_property_call(receiver, name, create_define_property_descriptor(member_function))
	} else {
		member_access := create_member_access_for_property_name(receiver, property_name, member_name)
		e = ef.create_assignment(member_access, member_function)
	}
	ast.set_emit_flags(member_function, ast.EF_NO_COMMENTS)
	ast.set_source_map_range(member_function, source_map_range)
	statement := ef.set_text_range(ef.create_expression_statement(e), member)
	ast.set_original_node(statement, member)
	ast.set_comment_range(statement, comment_range)
	ast.set_emit_flags(statement, ast.EF_NO_SOURCE_MAP)
	return statement
}

@(private = "file")
transform_accessors_to_statement :: proc(t: ^T15, receiver: ^Node, accessors: Accessor_Pair, container: ^Node) -> ^Node {
	statement := ef.create_expression_statement(transform_accessors_to_expression(t, receiver, accessors, container, false))
	ast.set_emit_flags(statement, ast.EF_NO_COMMENTS)
	ast.set_source_map_range(statement, ast.get_source_map_range(accessors.first))
	return statement
}

@(private = "file")
create_expression_for_property_name :: proc(member_name: ^Node) -> ^Node {
	#partial switch member_name.kind {
	case .Identifier:
		return ast.set_original_node(ef.set_text_range(ef.create_string_literal(ast.identifier_text(member_name)), member_name), member_name)
	case .Computed_Property_Name:
		return member_name.data.(ast.Single).child
	}
	return ast.set_original_node(ef.set_text_range(ef.clone_node(member_name), member_name), member_name)
}

@(private = "file")
transform_accessors_to_expression :: proc(t: ^T15, receiver: ^Node, accessors: Accessor_Pair, container: ^Node, starts_on_new_line: bool) -> ^Node {
	target := ef.set_text_range(ef.clone_node(receiver), receiver)
	target.parent = receiver.parent
	ast.set_emit_flags(target, ast.EF_NO_COMMENTS + {.No_Trailing_Source_Map})
	first_name := ast.get_name_of_declaration(accessors.first)
	ast.set_source_map_range(target, ast.Source_Map_Range{pos = first_name.pos, end = first_name.end})
	visited_name := visit_node(first_name, v15(t))
	property_name := create_expression_for_property_name(visited_name)
	ast.set_emit_flags(property_name, ast.EF_NO_COMMENTS + {.No_Leading_Source_Map})
	ast.set_source_map_range(property_name, ast.Source_Map_Range{pos = first_name.pos, end = first_name.end})
	properties := make([dynamic]^Node)
	if accessors.get != nil {
		getter_function := transform_function_like_to_expression(t, accessors.get, nil, nil, container)
		ast.set_source_map_range(getter_function, ast.get_source_map_range(accessors.get))
		ast.set_emit_flags(getter_function, {.No_Leading_Comments})
		getter := ef.create_property_assignment(ef.create_identifier("get"), getter_function)
		ast.set_comment_range(getter, ast.get_comment_range(accessors.get))
		append(&properties, getter)
	}
	if accessors.set != nil {
		setter_function := transform_function_like_to_expression(t, accessors.set, nil, nil, container)
		ast.set_source_map_range(setter_function, ast.get_source_map_range(accessors.set))
		ast.set_emit_flags(setter_function, {.No_Leading_Comments})
		setter := ef.create_property_assignment(ef.create_identifier("set"), setter_function)
		ast.set_comment_range(setter, ast.get_comment_range(accessors.set))
		append(&properties, setter)
	}
	append(&properties, ef.create_property_assignment(ef.create_identifier("enumerable"), accessors.get != nil || accessors.set != nil ? ef.create_false() : ef.create_true()))
	append(&properties, ef.create_property_assignment(ef.create_identifier("configurable"), ef.create_true()))
	call := ef.create_call(ef.create_property_access_name(ef.create_identifier("Object"), "defineProperty"), nil, ef.lists(target, property_name, ef.create_object_literal(ef.list_of(properties), true)))
	if starts_on_new_line { start_on_new_line(call) }
	return call
}

// ---------------------------------------------------------------------------
// Functions

@(private = "file")
visit_arrow_function :: proc(t: ^T15, node: ^Node) -> ^Node {
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_LEXICAL_THIS != 0 && t.hierarchy_facts & HF_STATIC_INITIALIZER == 0 {
		t.hierarchy_facts |= HF_CAPTURED_LEXICAL_THIS
	}
	saved_state := t.converted_loop_state
	t.converted_loop_state = nil
	ancestor := enter_subtree(t, HF_ARROW_FUNCTION_EXCLUDES, HF_ARROW_FUNCTION_INCLUDES)
	params := visit_parameter_list(node.data.(ast.Function_Like).parameters, v15(t), t.ctx)
	fn := ef.create_function_expression(nil, nil, nil, nil, params, nil, transform_function_body(t, node))
	ef.set_text_range(fn, node)
	ast.set_original_node(fn, node)
	ast.set_emit_flags(fn, {.Captures_This})
	exit_subtree(t, ancestor, HF_ARROW_FUNCTION_SUBTREE_EXCLUDES, HF_NONE)
	t.converted_loop_state = saved_state
	return fn
}

@(private = "file")
visit_function_expression :: proc(t: ^T15, node: ^Node) -> ^Node {
	ancestor := .Async_Function_Body in ast.get_emit_flags(node) ? enter_subtree(t, HF_ASYNC_FUNCTION_BODY_EXCLUDES, HF_ASYNC_FUNCTION_BODY_INCLUDES) : enter_subtree(t, HF_FUNCTION_EXCLUDES, HF_FUNCTION_INCLUDES)
	saved_state := t.converted_loop_state
	t.converted_loop_state = nil
	d := node.data.(ast.Function_Like)
	parameters := visit_parameter_list(d.parameters, v15(t), t.ctx)
	body := transform_function_body(t, node)
	name := t.hierarchy_facts & HF_NEW_TARGET != 0 ? ef.get_local_name(node) : d.name
	exit_subtree(t, ancestor, HF_FUNCTION_SUBTREE_EXCLUDES, HF_NONE)
	t.converted_loop_state = saved_state
	nd := d
	nd.modifiers = nil
	nd.name = name
	nd.type_parameters = nil
	nd.parameters = parameters
	nd.type = nil
	nd.body = body
	return ef.update_node(node, nd)
}

@(private = "file")
visit_function_declaration :: proc(t: ^T15, node: ^Node) -> ^Node {
	saved_state := t.converted_loop_state
	t.converted_loop_state = nil
	ancestor := enter_subtree(t, HF_FUNCTION_EXCLUDES, HF_FUNCTION_INCLUDES)
	d := node.data.(ast.Function_Like)
	parameters := visit_parameter_list(d.parameters, v15(t), t.ctx)
	body := transform_function_body(t, node)
	name := t.hierarchy_facts & HF_NEW_TARGET != 0 ? ef.get_local_name(node) : d.name
	exit_subtree(t, ancestor, HF_FUNCTION_SUBTREE_EXCLUDES, HF_NONE)
	t.converted_loop_state = saved_state
	nd := d
	nd.modifiers = visit_nodes(d.modifiers, v15(t))
	nd.name = name
	nd.type_parameters = nil
	nd.parameters = parameters
	nd.type = nil
	nd.body = body
	return ef.update_node(node, nd)
}

@(private = "file")
transform_function_like_to_expression :: proc(t: ^T15, node: ^Node, location: ^Node, name_in: ^Node, container: ^Node) -> ^Node {
	name := name_in
	saved_state := t.converted_loop_state
	t.converted_loop_state = nil
	ancestor := container != nil && ast.is_class_like(container) && !is_static(node) ? enter_subtree(t, HF_FUNCTION_EXCLUDES, HF_FUNCTION_INCLUDES | HF_NON_STATIC_CLASS_ELEMENT) : enter_subtree(t, HF_FUNCTION_EXCLUDES, HF_FUNCTION_INCLUDES)
	d := node.data.(ast.Function_Like)
	parameters := visit_parameter_list(d.parameters, v15(t), t.ctx)
	body := transform_function_body(t, node)
	if t.hierarchy_facts & HF_NEW_TARGET != 0 && name == nil && (node.kind == .Function_Declaration || node.kind == .Function_Expression) {
		name = ef.get_generated_name_for_node(node)
	}
	exit_subtree(t, ancestor, HF_FUNCTION_SUBTREE_EXCLUDES, HF_NONE)
	t.converted_loop_state = saved_state
	fn := ef.create_function_expression(nil, d.asterisk_token, name, nil, parameters, nil, body)
	ef.set_text_range(fn, location)
	return ast.set_original_node(fn, node)
}

@(private = "file")
range_end_is_on_same_line_as_range_start :: proc(t: ^T15, r1, r2: ^Node) -> bool {
	text := t.current_text
	a := r1.end
	b := scanner.skip_trivia(text, r2.pos)
	if a > b { a, b = b, a }
	for i in a ..< min(b, len(text)) {
		if text[i] == '\n' || text[i] == '\r' { return false }
	}
	return true
}

@(private = "file")
copy_custom_prologue_filtered :: proc(source: []^Node, target: ^[dynamic]^Node, statement_offset: int, v: Visitor, filter: proc(n: ^Node) -> bool) -> int {
	offset := statement_offset
	for offset < len(source) {
		s := source[offset]
		if .Custom_Prologue not_in ast.get_emit_flags(s) || !filter(s) { break }
		r := visit_node(s, v)
		if r != nil { append(target, r) }
		offset += 1
	}
	return offset
}

@(private = "file")
move_synthetic_comments :: proc(node, original: ^Node) {
	if original.emit_node == nil { return }
	lead := original.emit_node.leading_comments
	trail := original.emit_node.trailing_comments
	if len(lead) == 0 && len(trail) == 0 { return }
	e := ast.get_or_create_emit_node(node)
	for c in lead { append(&e.leading_comments, c) }
	for c in trail { append(&e.trailing_comments, c) }
	original.emit_node.leading_comments = nil
	original.emit_node.trailing_comments = nil
}

@(private = "file")
transform_function_body :: proc(t: ^T15, node: ^Node) -> ^Node {
	multi_line := false
	single_line := false
	statements_location_pos, statements_location_end := -1, -1
	close_brace_location: ^Node
	prologue := make([dynamic]^Node)
	statements := make([dynamic]^Node)
	d := node.data.(ast.Function_Like)
	body := d.body
	statement_offset := 0
	resume_lexical_environment(t.ctx)
	if body.kind == .Block {
		src := list_nodes(body.data.(ast.List_Node).list)
		statement_offset = ef.copy_standard_prologue(src, &prologue, 0, false)
		statement_offset = copy_custom_prologue_filtered(src, &statements, statement_offset, v15(t), ef.is_hoisted_function)
		statement_offset = copy_custom_prologue_filtered(src, &statements, statement_offset, v15(t), ef.is_hoisted_variable_statement)
	}
	multi_line = add_default_value_assignments_if_needed_e15(t, &statements, node) || multi_line
	multi_line = add_rest_parameter_if_needed(t, &statements, node, false) || multi_line
	if body.kind == .Block {
		bl := body.data.(ast.List_Node)
		statement_offset = copy_custom_prologue(list_nodes(bl.list), &statements, statement_offset, v15(t))
		statements_location_pos, statements_location_end = bl.list.pos, bl.list.end
		append(&statements, ..list_nodes(visit_nodes(bl.list, v15(t), statement_offset)))
		if !multi_line && bl.multiline { multi_line = true }
	} else {
		statements_location_pos, statements_location_end = body.pos, body.end - 1 // TS moveRangeEnd(body, -1)
		egt := d.equals_greater_than_token
		if egt != nil && egt.pos >= 0 && body.pos >= 0 {
			if range_end_is_on_same_line_as_range_start(t, egt, body) {
				single_line = true
			} else {
				multi_line = true
			}
		}
		expression := visit_node(body, v15(t))
		return_statement := ef.create_return(expression)
		ef.set_text_range(return_statement, body)
		move_synthetic_comments(return_statement, body)
		ast.set_emit_flags(return_statement, ast.EF_NO_TOKEN_SOURCE_MAPS + {.No_Trailing_Source_Map, .No_Trailing_Comments})
		append(&statements, return_statement)
		close_brace_location = body
	}
	prologue = ef.merge_lexical_environment(prologue[:], end_lexical_environment(t.ctx)[:])
	insert_capture_new_target_if_needed(t, &prologue, node)
	insert_capture_this_for_node_if_needed(t, &prologue, node)
	if len(prologue) > 0 { multi_line = true }
	inject_at_elems(&statements, 0, ..prologue[:])
	if body.kind == .Block {
		orig := list_nodes(body.data.(ast.List_Node).list)
		if len(orig) == len(statements) {
			same := true
			for s, i in statements { if s != orig[i] { same = false; break } }
			if same { return body }
		}
	}
	l := ef.list_of(statements)
	l.pos, l.end = statements_location_pos, statements_location_end
	block := ef.create_block(l, multi_line)
	ef.set_text_range(block, body)
	if !multi_line && single_line { ast.add_emit_flags(block, {.Single_Line}) }
	if close_brace_location != nil {
		ast.set_token_source_map_range(block, .Close_Brace_Token, ast.Source_Map_Range{pos = close_brace_location.pos, end = close_brace_location.end})
	}
	ast.set_original_node(block, body)
	return block
}

@(private = "file")
visit_block :: proc(t: ^T15, node: ^Node, is_function_body: bool) -> ^Node {
	if is_function_body { return visit_each_child(node, v15(t), t.ctx) }
	ancestor := t.hierarchy_facts & HF_ITERATION_STATEMENT != 0 ? enter_subtree(t, HF_ITERATION_BLOCK_EXCLUDES, HF_ITERATION_BLOCK_INCLUDES) : enter_subtree(t, HF_BLOCK_EXCLUDES, HF_BLOCK_INCLUDES)
	updated := visit_each_child(node, v15(t), t.ctx)
	exit_subtree(t, ancestor, HF_NONE, HF_NONE)
	return updated
}

@(private = "file")
visit_binary_expression_e15 :: proc(t: ^T15, node: ^Node, unused: bool) -> ^Node {
	if is_destructuring_assignment(node) {
		return flatten_destructuring_assignment(node, v15(t), t.ctx, .All, !unused)
	}
	d := node.data.(ast.Binary)
	if d.operator_token.kind == .Comma_Token {
		nd := d
		nd.left = visit_node(d.left, vu15(t))
		nd.right = visit_node(d.right, unused ? vu15(t) : v15(t))
		return ef.update_node(node, nd)
	}
	return visit_each_child(node, v15(t), t.ctx)
}

@(private = "file")
visit_comma_list_expression :: proc(t: ^T15, node: ^Node, unused: bool) -> ^Node {
	if unused { return visit_each_child(node, vu15(t), t.ctx) }
	d := node.data.(ast.List_Node)
	elements := list_nodes(d.list)
	result: [dynamic]^Node
	have := false
	for element, i in elements {
		visited := visit_node(element, i < len(elements) - 1 ? vu15(t) : v15(t))
		if have || visited != element {
			if !have { append(&result, ..elements[:i]); have = true }
			append(&result, visited)
		}
	}
	if !have { return node }
	nd := d
	nd.list = ef.set_list_range(ef.list_of(result), d.list)
	return ef.update_node(node, nd)
}

@(private = "file")
is_variable_statement_of_typescript_class_wrapper :: proc(node: ^Node) -> bool {
	decls := list_nodes(node.data.(ast.Statement_Like).child.data.(ast.List_Node).list)
	if len(decls) != 1 { return false }
	init := decls[0].data.(ast.Variable_Like).initializer
	return init != nil && .TypeScript_Class_Wrapper in ast.get_internal_emit_flags(init)
}

@(private = "file")
visit_variable_statement :: proc(t: ^T15, node: ^Node) -> ^Node {
	ancestor := enter_subtree(t, HF_NONE, ast.has_syntactic_modifier(node, .Export) ? HF_EXPORTED_VARIABLE_STATEMENT : HF_NONE)
	updated: ^Node
	list := node.data.(ast.Statement_Like).child
	if t.converted_loop_state != nil && list.flags & ast.BLOCK_SCOPED_FLAGS == {} && !is_variable_statement_of_typescript_class_wrapper(node) {
		assignments := make([dynamic]^Node)
		for decl in list_nodes(list.data.(ast.List_Node).list) {
			hoist_variable_declaration_declared_in_converted_loop(t.converted_loop_state, decl)
			vd := decl.data.(ast.Variable_Like)
			if vd.initializer != nil {
				assignment: ^Node
				if ast.is_binding_pattern(vd.name) {
					assignment = flatten_destructuring_assignment(decl, v15(t), t.ctx, .All, true)
				} else {
					assignment = ef.create_binary(vd.name, .Equals_Token, visit_node(vd.initializer, v15(t)))
					ef.set_text_range(assignment, decl)
				}
				append(&assignments, assignment)
			}
		}
		if len(assignments) > 0 {
			updated = ef.set_text_range(ef.create_expression_statement(ef.inline_expressions(assignments[:])), node)
		}
	} else {
		updated = visit_each_child(node, v15(t), t.ctx)
	}
	exit_subtree(t, ancestor, HF_NONE, HF_NONE)
	return updated
}

@(private = "file")
e15_let_decl_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return visit_variable_declaration_in_let_declaration_list(cast(^T15)user, node)
}

@(private = "file")
e15_var_decl_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	return visit_variable_declaration(cast(^T15)user, node)
}

@(private = "file")
visit_variable_declaration_list :: proc(t: ^T15, node: ^Node) -> ^Node {
	block_scoped := node.flags & ast.BLOCK_SCOPED_FLAGS != {}
	if block_scoped || ast.get_transform_flags(node) & ast.TF_CONTAINS_BINDING_PATTERN != 0 {
		if block_scoped { enable_substitutions_for_block_scoped_bindings(t) }
		d := node.data.(ast.List_Node)
		v := .Let in node.flags ? Visitor{e15_let_decl_visitor, t} : Visitor{e15_var_decl_visitor, t}
		declarations := visit_nodes(d.list, v)
		declaration_list := ef.create_variable_declaration_list(declarations)
		ast.set_original_node(declaration_list, node)
		ef.set_text_range(declaration_list, node)
		ast.set_comment_range(declaration_list, ast.Text_Range{node.pos, node.end})
		src := list_nodes(d.list)
		if ast.get_transform_flags(node) & ast.TF_CONTAINS_BINDING_PATTERN != 0 && len(src) > 0 &&
		   (ast.is_binding_pattern(src[0].data.(ast.Variable_Like).name) || ast.is_binding_pattern(src[len(src) - 1].data.(ast.Variable_Like).name)) {
			pos, end := -1, -1
			for n in list_nodes(declarations) {
				pos = pos == -1 ? n.pos : (n.pos == -1 ? pos : min(pos, n.pos))
				end = max(end, n.end)
			}
			ast.set_source_map_range(declaration_list, ast.Source_Map_Range{pos = pos, end = end})
		}
		return declaration_list
	}
	return visit_each_child(node, v15(t), t.ctx)
}

@(private = "file")
should_emit_explicit_initializer_for_let_declaration :: proc(t: ^T15, node: ^Node) -> bool {
	is_captured_in_function := checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Captured_Block_Scoped_Binding)
	is_declared_in_loop := checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Block_Scoped_Binding_In_Loop)
	emitted_as_top_level := t.hierarchy_facts & HF_TOP_LEVEL != 0 ||
		(is_captured_in_function && is_declared_in_loop && t.hierarchy_facts & HF_ITERATION_STATEMENT_BLOCK != 0)
	return !emitted_as_top_level && t.hierarchy_facts & HF_FOR_IN_OR_FOR_OF_STATEMENT == 0 &&
		(!checker.resolver_is_declaration_with_colliding_name(t.resolver, node) ||
			(is_declared_in_loop && !is_captured_in_function && t.hierarchy_facts & (HF_FOR_STATEMENT | HF_FOR_IN_OR_FOR_OF_STATEMENT) == 0))
}

@(private = "file")
visit_variable_declaration_in_let_declaration_list :: proc(t: ^T15, node: ^Node) -> ^Node {
	d := node.data.(ast.Variable_Like)
	if ast.is_binding_pattern(d.name) { return visit_variable_declaration(t, node) }
	if d.initializer == nil && should_emit_explicit_initializer_for_let_declaration(t, node) {
		nd := d
		nd.exclamation_token = nil
		nd.type = nil
		nd.initializer = ef.create_void_zero()
		return ef.update_node(node, nd)
	}
	return visit_each_child(node, v15(t), t.ctx)
}

@(private = "file")
visit_variable_declaration :: proc(t: ^T15, node: ^Node) -> ^Node {
	ancestor := enter_subtree(t, HF_EXPORTED_VARIABLE_STATEMENT, HF_NONE)
	updated: ^Node
	d := node.data.(ast.Variable_Like)
	if ast.is_binding_pattern(d.name) {
		updated = many(flatten_destructuring_binding(node, v15(t), t.ctx, .All, nil, ancestor & HF_EXPORTED_VARIABLE_STATEMENT != 0))
	} else {
		updated = visit_each_child(node, v15(t), t.ctx)
	}
	exit_subtree(t, ancestor, HF_NONE, HF_NONE)
	return updated
}

// ---------------------------------------------------------------------------
// Labels and loops

@(private = "file")
visit_labeled_statement :: proc(t: ^T15, node: ^Node) -> ^Node {
	s := t.converted_loop_state
	if s != nil && !s.has_labels {
		s.has_labels = true
		s.labels = make(map[string]bool)
	}
	// unwrapInnermostStatementOfLabel with recordLabel
	statement := node
	for {
		d := statement.data.(ast.Pair)
		if s != nil { s.labels[ast.identifier_text(d.first)] = true }
		statement = d.second
		if statement.kind != .Labeled_Statement { break }
	}
	if checker.is_iteration_statement(statement, false) {
		return visit_iteration_statement(t, statement, node)
	}
	visited := visit_node(statement, v15(t), .Block)
	if visited == nil { visited = ef.set_text_range(ef.create_empty_statement(), statement) }
	return restore_label_e15(t, visited, node)
}

// restore_label_e15: restoreEnclosingLabel with resetLabel as the callback.
@(private = "file")
restore_label_e15 :: proc(t: ^T15, node: ^Node, outermost: ^Node) -> ^Node {
	if outermost == nil { return node }
	updated := restore_enclosing_label(node, outermost)
	if s := t.converted_loop_state; s != nil && s.has_labels {
		s.labels[ast.identifier_text(outermost.data.(ast.Pair).first)] = false
	}
	return updated
}

@(private = "file")
Loop_Converter :: enum u8 { None, For_Of_Array, For_Of_Iterable }

@(private = "file")
visit_iteration_statement :: proc(t: ^T15, node: ^Node, outermost: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Do_Statement, .While_Statement:
		return visit_iteration_statement_with_facts(t, HF_DO_OR_WHILE_EXCLUDES, HF_DO_OR_WHILE_INCLUDES, node, outermost, .None)
	case .For_Statement:
		return visit_iteration_statement_with_facts(t, HF_FOR_EXCLUDES, HF_FOR_INCLUDES, node, outermost, .None)
	case .For_In_Statement:
		return visit_iteration_statement_with_facts(t, HF_FOR_IN_OF_EXCLUDES, HF_FOR_IN_OF_INCLUDES, node, outermost, .None)
	case .For_Of_Statement:
		return visit_for_of_statement_e15(t, node, outermost)
	}
	return node
}

@(private = "file")
visit_for_of_statement_e15 :: proc(t: ^T15, node: ^Node, outermost: ^Node) -> ^Node {
	conv := core.is_true(t.options.downlevel_iteration) ? Loop_Converter.For_Of_Iterable : Loop_Converter.For_Of_Array
	return visit_iteration_statement_with_facts(t, HF_FOR_IN_OF_EXCLUDES, HF_FOR_IN_OF_INCLUDES, node, outermost, conv)
}

@(private = "file")
visit_iteration_statement_with_facts :: proc(t: ^T15, exclude, include: u32, node: ^Node, outermost: ^Node, convert: Loop_Converter) -> ^Node {
	ancestor := enter_subtree(t, exclude, include)
	updated := convert_iteration_statement_body_if_necessary(t, node, outermost, ancestor, convert)
	exit_subtree(t, ancestor, HF_NONE, HF_NONE)
	return updated
}

@(private = "file")
run_converter :: proc(t: ^T15, convert: Loop_Converter, node, outermost: ^Node, body_statements: []^Node, has_body: bool, ancestor: u32) -> ^Node {
	switch convert {
	case .For_Of_Array: return convert_for_of_statement_for_array(t, node, outermost, body_statements, has_body)
	case .For_Of_Iterable: return convert_for_of_statement_for_iterable(t, node, outermost, body_statements, has_body, ancestor)
	case .None:
	}
	return nil
}

@(private = "file")
visit_each_child_of_for_statement :: proc(t: ^T15, node: ^Node) -> ^Node {
	d := node.data.(ast.For_Like)
	nd := d
	nd.initializer = visit_node(d.initializer, vu15(t))
	nd.condition = visit_node(d.condition, v15(t))
	nd.incrementor = visit_node(d.incrementor, vu15(t))
	nd.statement = visit_node(d.statement, v15(t), .Block)
	return ef.update_node(node, nd)
}

@(private = "file")
convert_for_of_statement_head :: proc(t: ^T15, node: ^Node, bound_value: ^Node, converted_body: []^Node, has_converted_body: bool) -> ^Node {
	statements := make([dynamic]^Node)
	d := node.data.(ast.For_Like)
	initializer := d.initializer
	if initializer.kind == .Variable_Declaration_List {
		if initializer.flags & ast.BLOCK_SCOPED_FLAGS != {} { enable_substitutions_for_block_scoped_bindings(t) }
		decls := list_nodes(initializer.data.(ast.List_Node).list)
		first: ^Node = len(decls) > 0 ? decls[0] : nil
		if first != nil && ast.is_binding_pattern(first.data.(ast.Variable_Like).name) {
			declarations := flatten_destructuring_binding(first, v15(t), t.ctx, .All, bound_value)
			declaration_list := ef.set_text_range(ef.create_variable_declaration_list(ef.list_of(declarations)), initializer)
			ast.set_original_node(declaration_list, initializer)
			ast.set_source_map_range(declaration_list, ast.Source_Map_Range{pos = declarations[0].pos, end = declarations[len(declarations) - 1].end})
			append(&statements, ef.create_variable_statement(nil, declaration_list))
		} else {
			name := first != nil ? first.data.(ast.Variable_Like).name : ef.create_temp_variable()
			list := ef.create_variable_declaration_list(ef.list1(ef.create_variable_declaration(name, nil, nil, bound_value)))
			ef.set_text_range_pos_end(list, -1, initializer.end)
			ast.set_original_node(list, initializer)
			stmt := ef.create_variable_statement(nil, list)
			ef.set_text_range_pos_end(stmt, initializer.pos, -1)
			append(&statements, stmt)
		}
	} else {
		assignment := ef.create_assignment(initializer, bound_value)
		if is_destructuring_assignment(assignment) {
			append(&statements, ef.create_expression_statement(visit_binary_expression_e15(t, assignment, true)))
		} else {
			assignment.end = initializer.end
			stmt := ef.create_expression_statement(visit_node(assignment, v15(t)))
			ef.set_text_range_pos_end(stmt, initializer.pos, -1)
			append(&statements, stmt)
		}
	}
	if has_converted_body {
		append(&statements, ..converted_body)
		return create_synthetic_block_for_converted_statements(statements)
	}
	statement := visit_node(d.statement, v15(t), .Block)
	if statement.kind == .Block {
		bl := statement.data.(ast.List_Node).list
		append(&statements, ..list_nodes(bl))
		return ef.update_block(statement, ef.set_list_range(ef.list_of(statements), bl))
	}
	append(&statements, statement)
	return create_synthetic_block_for_converted_statements(statements)
}

@(private = "file")
create_synthetic_block_for_converted_statements :: proc(statements: [dynamic]^Node) -> ^Node {
	return ast.set_emit_flags(ef.create_block(ef.list_of(statements), true), ast.EF_NO_SOURCE_MAP + ast.EF_NO_TOKEN_SOURCE_MAPS)
}

@(private = "file")
convert_for_of_statement_for_array :: proc(t: ^T15, node, outermost: ^Node, converted_body: []^Node, has_converted_body: bool) -> ^Node {
	d := node.data.(ast.For_Like)
	expression := visit_node(d.condition, v15(t))
	counter := ef.create_loop_variable()
	rhs_reference := expression.kind == .Identifier ? ef.get_generated_name_for_node(expression) : ef.create_temp_variable()
	ast.set_emit_flags(expression, ast.EF_NO_SOURCE_MAP + ast.get_emit_flags(expression))
	ne := d.condition
	decl1 := ef.set_text_range_pos_end(ef.create_variable_declaration(counter, nil, nil, ef.create_numeric_literal("0")), -1, ne.end)
	decl2 := ef.set_text_range(ef.create_variable_declaration(rhs_reference, nil, nil, expression), ne)
	init_list := ast.set_emit_flags(ef.set_text_range(ef.create_variable_declaration_list(ef.lists(decl1, decl2)), ne), {.No_Hoisting})
	for_statement := create_for_statement(init_list,
		ef.set_text_range(ef.create_less_than(counter, ef.create_property_access_name(rhs_reference, "length")), ne),
		ef.set_text_range(ef.create_postfix_unary(counter, .Plus_Plus_Token), ne),
		convert_for_of_statement_head(t, node, ef.create_element_access(rhs_reference, counter), converted_body, has_converted_body))
	ef.set_text_range(for_statement, node)
	ast.set_emit_flags(for_statement, {.No_Token_Trailing_Source_Maps})
	ef.set_text_range(for_statement, node)
	return restore_label_e15(t, for_statement, outermost)
}

@(private = "file")
convert_for_of_statement_for_iterable :: proc(t: ^T15, node, outermost: ^Node, converted_body: []^Node, has_converted_body: bool, ancestor: u32) -> ^Node {
	d := node.data.(ast.For_Like)
	expression := visit_node(d.condition, v15(t))
	iterator := expression.kind == .Identifier ? ef.get_generated_name_for_node(expression) : ef.create_temp_variable()
	result := expression.kind == .Identifier ? ef.get_generated_name_for_node(iterator) : ef.create_temp_variable()
	error_record := ef.create_unique_name("e")
	catch_variable := ef.get_generated_name_for_node(error_record)
	return_method := ef.create_temp_variable()
	values := ef.set_text_range(create_values_helper(t.ctx, expression), d.condition)
	next := ef.create_call(ef.create_property_access_name(iterator, "next"), nil, ef.create_node_array(nil))
	hoist_variable_declaration(t.ctx, error_record)
	hoist_variable_declaration(t.ctx, return_method)
	initializer := ancestor & HF_ITERATION_CONTAINER != 0 ? ef.inline_expressions({ef.create_assignment(error_record, ef.create_void_zero()), values}) : values
	init_list := ef.create_variable_declaration_list(ef.lists(
		ef.set_text_range(ef.create_variable_declaration(iterator, nil, nil, initializer), d.condition),
		ef.create_variable_declaration(result, nil, nil, next)))
	ef.set_text_range(init_list, d.condition)
	ast.set_emit_flags(init_list, {.No_Hoisting})
	for_statement := create_for_statement(init_list,
		ef.create_logical_not(ef.create_property_access_name(result, "done")),
		ef.create_assignment(result, next),
		convert_for_of_statement_head(t, node, ef.create_property_access_name(result, "value"), converted_body, has_converted_body))
	ef.set_text_range(for_statement, node)
	ast.set_emit_flags(for_statement, {.No_Token_Trailing_Source_Maps})
	catch_block := ast.set_emit_flags(ef.create_block(ef.list1(ef.create_expression_statement(ef.create_assignment(error_record,
		ef.create_object_literal(ef.list1(ef.create_property_assignment(ef.create_identifier("error"), catch_variable))))))), {.Single_Line})
	inner_try := create_try_statement(
		ef.create_block(ef.list1(ast.set_emit_flags(ef.create_if(
			ef.create_logical_and(ef.create_logical_and(result, ef.create_logical_not(ef.create_property_access_name(result, "done"))),
				ef.create_assignment(return_method, ef.create_property_access_name(iterator, "return"))),
			ef.create_expression_statement(ef.create_function_call_call(return_method, iterator, nil))), {.Single_Line}))),
		nil,
		ast.set_emit_flags(ef.create_block(ef.list1(ast.set_emit_flags(ef.create_if(error_record, ef.create_throw(ef.create_property_access_name(error_record, "error"))), {.Single_Line}))), {.Single_Line}))
	return create_try_statement(
		ef.create_block(ef.list1(restore_label_e15(t, for_statement, outermost))),
		create_catch_clause(ef.create_variable_declaration(catch_variable), catch_block),
		ef.create_block(ef.list1(inner_try)))
}

@(private = "file")
should_convert_part_of_iteration_statement :: proc(t: ^T15, node: ^Node) -> bool {
	return checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Contains_Captured_Block_Scope_Binding)
}

@(private = "file")
should_convert_initializer_of_for_statement :: proc(t: ^T15, node: ^Node) -> bool {
	if node.kind != .For_Statement { return false }
	i := node.data.(ast.For_Like).initializer
	return i != nil && should_convert_part_of_iteration_statement(t, i)
}

@(private = "file")
should_convert_condition_of_for_statement :: proc(t: ^T15, node: ^Node) -> bool {
	if node.kind != .For_Statement { return false }
	c := node.data.(ast.For_Like).condition
	return c != nil && should_convert_part_of_iteration_statement(t, c)
}

@(private = "file")
should_convert_incrementor_of_for_statement :: proc(t: ^T15, node: ^Node) -> bool {
	if node.kind != .For_Statement { return false }
	c := node.data.(ast.For_Like).incrementor
	return c != nil && should_convert_part_of_iteration_statement(t, c)
}

@(private = "file")
should_convert_iteration_statement :: proc(t: ^T15, node: ^Node) -> bool {
	return should_convert_body_of_iteration_statement(t, node) || should_convert_initializer_of_for_statement(t, node)
}

@(private = "file")
should_convert_body_of_iteration_statement :: proc(t: ^T15, node: ^Node) -> bool {
	return checker.resolver_has_node_check_flag(t.resolver, node, checker.NCF_Loop_With_Captured_Block_Scoped_Binding)
}

@(private = "file")
hoist_variable_declaration_declared_in_converted_loop :: proc(state: ^Converted_Loop_State, node: ^Node) {
	if state.hoisted_local_variables == nil { state.hoisted_local_variables = new([dynamic]^Node) }
	visit_name :: proc(state: ^Converted_Loop_State, n: ^Node) {
		if n.kind == .Identifier {
			append(state.hoisted_local_variables, n)
		} else {
			for element in list_nodes(n.data.(ast.List_Node).list) {
				if element.kind != .Omitted_Expression { visit_name(state, element.data.(ast.Variable_Like).name) }
			}
		}
	}
	visit_name(state, node.data.(ast.Variable_Like).name)
}

@(private = "file")
Part_Function :: struct {
	function_name:        ^Node,
	function_declaration: ^Node,
	contains_yield:       bool,
	part:                 ^Node,        // initializer: variable declaration list
	body_part:            [dynamic]^Node, // body: statements
}

@(private = "file")
convert_iteration_statement_body_if_necessary :: proc(t: ^T15, node, outermost: ^Node, ancestor: u32, convert: Loop_Converter) -> ^Node {
	if !should_convert_iteration_statement(t, node) {
		saved: u8
		if t.converted_loop_state != nil {
			saved = t.converted_loop_state.allowed_non_labeled_jumps
			t.converted_loop_state.allowed_non_labeled_jumps = JUMP_BREAK | JUMP_CONTINUE
		}
		result: ^Node
		if convert != .None {
			result = run_converter(t, convert, node, outermost, nil, false, ancestor)
		} else {
			result = restore_label_e15(t, node.kind == .For_Statement ? visit_each_child_of_for_statement(t, node) : visit_each_child(node, v15(t), t.ctx), outermost)
		}
		if t.converted_loop_state != nil { t.converted_loop_state.allowed_non_labeled_jumps = saved }
		return result
	}
	current_state := create_converted_loop_state(t, node)
	statements := make([dynamic]^Node)
	outer_state := t.converted_loop_state
	t.converted_loop_state = current_state
	initializer_function: Maybe(Part_Function)
	body_function: Maybe(Part_Function)
	if should_convert_initializer_of_for_statement(t, node) { initializer_function = create_function_for_initializer_of_for_statement(t, node, current_state) }
	if should_convert_body_of_iteration_statement(t, node) { body_function = create_function_for_body_of_iteration_statement(t, node, current_state, outer_state) }
	t.converted_loop_state = outer_state
	if f, ok := initializer_function.?; ok { append(&statements, f.function_declaration) }
	if f, ok := body_function.?; ok { append(&statements, f.function_declaration) }
	add_extra_declarations_for_converted_loop(&statements, current_state, outer_state)
	if f, ok := initializer_function.?; ok {
		append(&statements, generate_call_to_converted_loop_initializer(f.function_name, f.contains_yield))
	}
	loop: ^Node
	if f, ok := body_function.?; ok {
		if convert != .None {
			loop = run_converter(t, convert, node, outermost, f.body_part[:], true, ancestor)
		} else {
			clone := convert_iteration_statement_core(t, node, initializer_function, ef.create_block(ef.list_of(f.body_part), true))
			loop = restore_label_e15(t, clone, outermost)
		}
	} else {
		clone := convert_iteration_statement_core(t, node, initializer_function, visit_node(node_statement_of(node), v15(t), .Block))
		loop = restore_label_e15(t, clone, outermost)
	}
	append(&statements, loop)
	return many(statements)
}

@(private = "file")
node_statement_of :: proc(node: ^Node) -> ^Node {
	#partial switch d in node.data {
	case ast.For_Like: return d.statement
	case ast.Pair: return node.kind == .Do_Statement ? d.first : d.second
	}
	return nil
}

@(private = "file")
convert_iteration_statement_core :: proc(t: ^T15, node: ^Node, initializer_function: Maybe(Part_Function), converted_loop_body: ^Node) -> ^Node {
	#partial switch node.kind {
	case .For_Statement:
		d := node.data.(ast.For_Like)
		should_convert_condition := d.condition != nil && should_convert_part_of_iteration_statement(t, d.condition)
		should_convert_incrementor := should_convert_condition || (d.incrementor != nil && should_convert_part_of_iteration_statement(t, d.incrementor))
		nd := d
		init := d.initializer
		if f, ok := initializer_function.?; ok { init = f.part }
		nd.initializer = visit_node(init, vu15(t))
		nd.condition = should_convert_condition ? nil : visit_node(d.condition, v15(t))
		nd.incrementor = should_convert_incrementor ? nil : visit_node(d.incrementor, vu15(t))
		nd.statement = converted_loop_body
		return ef.update_node(node, nd)
	case .For_In_Statement, .For_Of_Statement:
		d := node.data.(ast.For_Like)
		nd := d
		nd.await_modifier = nil
		nd.initializer = visit_node(d.initializer, v15(t))
		nd.condition = visit_node(d.condition, v15(t))
		nd.statement = converted_loop_body
		return ef.update_node(node, nd)
	case .Do_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.first = converted_loop_body
		nd.second = visit_node(d.second, v15(t))
		return ef.update_node(node, nd)
	case .While_Statement:
		d := node.data.(ast.Pair)
		nd := d
		nd.first = visit_node(d.first, v15(t))
		nd.second = converted_loop_body
		return ef.update_node(node, nd)
	}
	return node
}

@(private = "file")
create_converted_loop_state :: proc(t: ^T15, node: ^Node) -> ^Converted_Loop_State {
	loop_initializer: ^Node
	#partial switch node.kind {
	case .For_Statement, .For_In_Statement, .For_Of_Statement:
		init := node.data.(ast.For_Like).initializer
		if init != nil && init.kind == .Variable_Declaration_List { loop_initializer = init }
	}
	state := new(Converted_Loop_State)
	state.loop_parameters = make([dynamic]^Node)
	state.loop_out_parameters = make([dynamic]Loop_Out_Parameter)
	if loop_initializer != nil && ast.get_combined_node_flags(loop_initializer) & ast.BLOCK_SCOPED_FLAGS != {} {
		has_captured := should_convert_initializer_of_for_statement(t, node) || should_convert_condition_of_for_statement(t, node) || should_convert_incrementor_of_for_statement(t, node)
		for decl in list_nodes(loop_initializer.data.(ast.List_Node).list) {
			process_loop_variable_declaration(t, node, decl, &state.loop_parameters, &state.loop_out_parameters, has_captured)
		}
	}
	if outer := t.converted_loop_state; outer != nil {
		if outer.arguments_name != nil { state.arguments_name = outer.arguments_name }
		if outer.this_name != nil { state.this_name = outer.this_name }
		if outer.hoisted_local_variables != nil { state.hoisted_local_variables = outer.hoisted_local_variables }
	}
	return state
}

@(private = "file")
add_extra_declarations_for_converted_loop :: proc(statements: ^[dynamic]^Node, state: ^Converted_Loop_State, outer_state: ^Converted_Loop_State) {
	extra := make([dynamic]^Node)
	if state.arguments_name != nil {
		if outer_state != nil {
			outer_state.arguments_name = state.arguments_name
		} else {
			append(&extra, ef.create_variable_declaration(state.arguments_name, nil, nil, ef.create_identifier("arguments")))
		}
	}
	if state.this_name != nil {
		if outer_state != nil {
			outer_state.this_name = state.this_name
		} else {
			append(&extra, ef.create_variable_declaration(state.this_name, nil, nil, ef.create_identifier("this")))
		}
	}
	if state.hoisted_local_variables != nil {
		if outer_state != nil {
			outer_state.hoisted_local_variables = state.hoisted_local_variables
		} else {
			for identifier in state.hoisted_local_variables { append(&extra, ef.create_variable_declaration(identifier)) }
		}
	}
	for p in state.loop_out_parameters { append(&extra, ef.create_variable_declaration(p.out_param_name)) }
	if state.condition_variable != nil {
		append(&extra, ef.create_variable_declaration(state.condition_variable, nil, nil, ef.create_false()))
	}
	has := state.arguments_name != nil && outer_state == nil || state.this_name != nil && outer_state == nil ||
		state.hoisted_local_variables != nil && outer_state == nil || len(state.loop_out_parameters) > 0 || state.condition_variable != nil
	if has {
		append(statements, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list_of(extra))))
	}
}

@(private = "file")
create_out_variable :: proc(p: Loop_Out_Parameter) -> ^Node {
	return ef.create_variable_declaration(p.original_name, nil, nil, p.out_param_name)
}

@(private = "file")
create_function_for_initializer_of_for_statement :: proc(t: ^T15, node: ^Node, current_state: ^Converted_Loop_State) -> Part_Function {
	function_name := ef.create_unique_name("_loop_init")
	initializer := node.data.(ast.For_Like).initializer
	contains_yield := ast.get_transform_flags(initializer) & ast.TF_CONTAINS_YIELD != 0
	emit_flags: ast.Emit_Flags
	if current_state.contains_lexical_this { emit_flags += {.Captures_This} }
	if contains_yield && t.hierarchy_facts & HF_ASYNC_FUNCTION_BODY != 0 { emit_flags += {.Async_Function_Body} }
	statements := make([dynamic]^Node)
	append(&statements, ef.create_variable_statement(nil, initializer))
	copy_out_parameters(current_state.loop_out_parameters[:], OUT_INITIALIZER, false, &statements)
	fn := ast.set_emit_flags(ef.create_function_expression(nil, contains_yield ? ef.create_token(.Asterisk_Token) : nil, nil, nil, nil, nil,
		visit_node(ef.create_block(ef.list_of(statements), true), v15(t))), emit_flags)
	function_declaration := ef.create_variable_statement(nil, ast.set_emit_flags(ef.create_variable_declaration_list(ef.list1(
		ef.create_variable_declaration(function_name, nil, nil, fn))), {.No_Hoisting}))
	parts := make([dynamic]^Node)
	for p in current_state.loop_out_parameters { append(&parts, create_out_variable(p)) }
	part := ef.create_variable_declaration_list(ef.list_of(parts))
	return Part_Function{function_name = function_name, contains_yield = contains_yield, function_declaration = function_declaration, part = part}
}

@(private = "file")
create_function_for_body_of_iteration_statement :: proc(t: ^T15, node: ^Node, current_state: ^Converted_Loop_State, outer_state: ^Converted_Loop_State) -> Part_Function {
	function_name := ef.create_unique_name("_loop")
	start_lexical_environment(t.ctx)
	node_stmt := node_statement_of(node)
	statement := visit_node(node_stmt, v15(t), .Block)
	lexical_environment := end_lexical_environment(t.ctx)
	statements := make([dynamic]^Node)
	if should_convert_condition_of_for_statement(t, node) || should_convert_incrementor_of_for_statement(t, node) {
		d := node.data.(ast.For_Like)
		current_state.condition_variable = ef.create_unique_name("inc")
		if d.incrementor != nil {
			append(&statements, ef.create_if(current_state.condition_variable,
				ef.create_expression_statement(visit_node(d.incrementor, v15(t))),
				ef.create_expression_statement(ef.create_assignment(current_state.condition_variable, ef.create_true()))))
		} else {
			append(&statements, ef.create_if(ef.create_logical_not(current_state.condition_variable),
				ef.create_expression_statement(ef.create_assignment(current_state.condition_variable, ef.create_true()))))
		}
		if should_convert_condition_of_for_statement(t, node) {
			append(&statements, ef.create_if(ef.create_prefix_unary(.Exclamation_Token, visit_node(d.condition, v15(t))),
				visit_node(ef.create_node(.Break_Statement, ast.Single{}), v15(t))))
		}
	}
	if statement.kind == .Block {
		append(&statements, ..list_nodes(statement.data.(ast.List_Node).list))
	} else {
		append(&statements, statement)
	}
	copy_out_parameters(current_state.loop_out_parameters[:], OUT_BODY, false, &statements)
	insert_statements_after_standard_prologue(&statements, lexical_environment[:])
	loop_body := ef.create_block(ef.list_of(statements), true)
	if statement.kind == .Block { ast.set_original_node(loop_body, statement) }
	contains_yield := ast.get_transform_flags(node_stmt) & ast.TF_CONTAINS_YIELD != 0
	emit_flags: ast.Emit_Flags = {.Reuse_Temp_Variable_Scope}
	if current_state.contains_lexical_this { emit_flags += {.Captures_This} }
	if contains_yield && t.hierarchy_facts & HF_ASYNC_FUNCTION_BODY != 0 { emit_flags += {.Async_Function_Body} }
	fn := ast.set_emit_flags(ef.create_function_expression(nil, contains_yield ? ef.create_token(.Asterisk_Token) : nil, nil, nil,
		ef.list_of(current_state.loop_parameters), nil, loop_body), emit_flags)
	function_declaration := ef.create_variable_statement(nil, ast.set_emit_flags(ef.create_variable_declaration_list(ef.list1(
		ef.create_variable_declaration(function_name, nil, nil, fn))), {.No_Hoisting}))
	part := generate_call_to_converted_loop(t, function_name, current_state, outer_state, contains_yield)
	return Part_Function{function_name = function_name, contains_yield = contains_yield, function_declaration = function_declaration, body_part = part}
}

@(private = "file")
copy_out_parameter :: proc(p: Loop_Out_Parameter, to_original: bool) -> ^Node {
	source := to_original ? p.out_param_name : p.original_name
	target := to_original ? p.original_name : p.out_param_name
	return ef.create_binary(target, .Equals_Token, source)
}

@(private = "file")
copy_out_parameters :: proc(out_params: []Loop_Out_Parameter, part_flags: u8, to_original: bool, statements: ^[dynamic]^Node) {
	for p in out_params {
		if p.flags & part_flags != 0 { append(statements, ef.create_expression_statement(copy_out_parameter(p, to_original))) }
	}
}

@(private = "file")
generate_call_to_converted_loop_initializer :: proc(name: ^Node, contains_yield: bool) -> ^Node {
	call := ef.create_call(name, nil, ef.create_node_array(nil))
	result := contains_yield ? ef.create_yield(ef.create_token(.Asterisk_Token), ast.set_emit_flags(call, {.Iterator})) : call
	return ef.create_expression_statement(result)
}

@(private = "file")
generate_call_to_converted_loop :: proc(t: ^T15, name: ^Node, state: ^Converted_Loop_State, outer_state: ^Converted_Loop_State, contains_yield: bool) -> [dynamic]^Node {
	statements := make([dynamic]^Node)
	is_simple_loop := state.non_local_jumps & ~JUMP_CONTINUE == 0 && len(state.labeled_non_local_breaks) == 0 && len(state.labeled_non_local_continues) == 0
	args := make([dynamic]^Node)
	for p in state.loop_parameters { append(&args, p.data.(ast.Variable_Like).name) }
	call := ef.create_call(name, nil, ef.list_of(args))
	call_result := contains_yield ? ef.create_yield(ef.create_token(.Asterisk_Token), ast.set_emit_flags(call, {.Iterator})) : call
	if is_simple_loop {
		append(&statements, ef.create_expression_statement(call_result))
		copy_out_parameters(state.loop_out_parameters[:], OUT_BODY, true, &statements)
	} else {
		loop_result_name := ef.create_unique_name("state")
		append(&statements, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(ef.create_variable_declaration(loop_result_name, nil, nil, call_result)))))
		copy_out_parameters(state.loop_out_parameters[:], OUT_BODY, true, &statements)
		if state.non_local_jumps & JUMP_RETURN != 0 {
			return_statement: ^Node
			if outer_state != nil {
				outer_state.non_local_jumps |= JUMP_RETURN
				return_statement = ef.create_return(loop_result_name)
			} else {
				return_statement = ef.create_return(ef.create_property_access_name(loop_result_name, "value"))
			}
			append(&statements, ef.create_if(ef.create_type_check(loop_result_name, "object"), return_statement))
		}
		if state.non_local_jumps & JUMP_BREAK != 0 {
			append(&statements, ef.create_if(ef.create_strict_equality(loop_result_name, ef.create_string_literal("break")), ef.create_node(.Break_Statement, ast.Single{})))
		}
		if len(state.labeled_non_local_breaks) > 0 || len(state.labeled_non_local_continues) > 0 {
			case_clauses := make([dynamic]^Node)
			process_labeled_jumps(state.labeled_non_local_breaks[:], true, loop_result_name, outer_state, &case_clauses)
			process_labeled_jumps(state.labeled_non_local_continues[:], false, loop_result_name, outer_state, &case_clauses)
			append(&statements, ef.create_node(.Switch_Statement, ast.Pair{first = loop_result_name, second = ef.create_node(.Case_Block, ast.List_Node{list = ef.list_of(case_clauses)})}))
		}
	}
	return statements
}

@(private = "file")
set_labeled_jump :: proc(state: ^Converted_Loop_State, is_break: bool, label_text, label_marker: string) {
	table := is_break ? &state.labeled_non_local_breaks : &state.labeled_non_local_continues
	for &e in table {
		if e.label == label_text { e.marker = label_marker; return }
	}
	append(table, Label_Entry{label_text, label_marker})
}

@(private = "file")
process_labeled_jumps :: proc(table: []Label_Entry, is_break: bool, loop_result_name: ^Node, outer_loop: ^Converted_Loop_State, case_clauses: ^[dynamic]^Node) {
	for e in table {
		statements := make([dynamic]^Node)
		if outer_loop == nil || (outer_loop.has_labels && outer_loop.labels[e.label]) {
			label := ef.create_identifier(e.label)
			append(&statements, ef.create_node(is_break ? .Break_Statement : .Continue_Statement, ast.Single{child = label}))
		} else {
			set_labeled_jump(outer_loop, is_break, e.label, e.marker)
			append(&statements, ef.create_return(loop_result_name))
		}
		append(case_clauses, ef.create_node(.Case_Clause, ast.Case_Clause{expression = ef.create_string_literal(e.marker), statements = ef.list_of(statements)}))
	}
}

@(private = "file")
process_loop_variable_declaration :: proc(t: ^T15, container: ^Node, decl: ^Node, loop_parameters: ^[dynamic]^Node, loop_out_parameters: ^[dynamic]Loop_Out_Parameter, has_captured_bindings_in_for_head: bool) {
	name := decl.data.(ast.Variable_Like).name
	if ast.is_binding_pattern(name) {
		for element in list_nodes(name.data.(ast.List_Node).list) {
			if element.kind != .Omitted_Expression {
				process_loop_variable_declaration(t, container, element, loop_parameters, loop_out_parameters, has_captured_bindings_in_for_head)
			}
		}
		return
	}
	append(loop_parameters, ef.create_parameter(nil, nil, name))
	needs_out_param := checker.resolver_has_node_check_flag(t.resolver, decl, checker.NCF_Needs_Loop_Out_Parameter)
	if needs_out_param || has_captured_bindings_in_for_head {
		out_param_name := ef.create_unique_name(strings.concatenate({"out_", ast.identifier_text(name)}))
		flags: u8
		if needs_out_param { flags |= OUT_BODY }
		if container.kind == .For_Statement {
			cd := container.data.(ast.For_Like)
			if cd.initializer != nil && checker.resolver_is_binding_captured_by_node(t.resolver, cd.initializer, decl) {
				flags |= OUT_INITIALIZER
			}
			if (cd.condition != nil && checker.resolver_is_binding_captured_by_node(t.resolver, cd.condition, decl)) ||
			   (cd.incrementor != nil && checker.resolver_is_binding_captured_by_node(t.resolver, cd.incrementor, decl)) {
				flags |= OUT_BODY
			}
		}
		append(loop_out_parameters, Loop_Out_Parameter{flags = flags, original_name = name, out_param_name = out_param_name})
	}
}

// ---------------------------------------------------------------------------
// Object literals

@(private = "file")
visit_object_literal_expression_e15 :: proc(t: ^T15, node: ^Node) -> ^Node {
	d := node.data.(ast.List_Node)
	properties := list_nodes(d.list)
	num_initial_properties := -1
	has_computed := false
	for property, i in properties {
		if ast.get_transform_flags(property) & ast.TF_CONTAINS_YIELD != 0 && t.hierarchy_facts & HF_ASYNC_FUNCTION_BODY != 0 {
			num_initial_properties = i
			break
		}
		name := ast.get_name_of_declaration(property)
		has_computed = name != nil && name.kind == .Computed_Property_Name
		if has_computed {
			num_initial_properties = i
			break
		}
	}
	if num_initial_properties < 0 { return visit_each_child(node, v15(t), t.ctx) }
	temp := create_temp_variable(t.ctx)
	expressions := make([dynamic]^Node)
	initial := ef.create_object_literal(visit_nodes(d.list, v15(t), 0, num_initial_properties), d.multiline)
	if has_computed { ast.set_emit_flags(initial, {.Indented}) }
	assignment := ef.create_assignment(temp, initial)
	if d.multiline { start_on_new_line(assignment) }
	append(&expressions, assignment)
	add_object_literal_members(t, &expressions, node, temp, num_initial_properties)
	if d.multiline {
		c := ef.set_text_range(ef.clone_node(temp), temp)
		c.parent = temp.parent
		append(&expressions, start_on_new_line(c))
	} else {
		append(&expressions, temp)
	}
	return ef.inline_expressions(expressions[:])
}

@(private = "file")
add_object_literal_members :: proc(t: ^T15, expressions: ^[dynamic]^Node, node: ^Node, receiver: ^Node, start: int) {
	d := node.data.(ast.List_Node)
	properties := list_nodes(d.list)
	for i in start ..< len(properties) {
		property := properties[i]
		#partial switch property.kind {
		case .Get_Accessor, .Set_Accessor:
			accessors := get_all_accessor_declarations(properties, property)
			if property == accessors.first {
				append(expressions, transform_accessors_to_expression(t, receiver, accessors, node, d.multiline))
			}
		case .Method_Declaration:
			name := property.data.(ast.Function_Like).name
			expression := ef.create_assignment(create_member_access_for_property_name(receiver, visit_node(name, v15(t))), transform_function_like_to_expression(t, property, property, nil, node))
			ef.set_text_range(expression, property)
			if d.multiline { start_on_new_line(expression) }
			append(expressions, expression)
		case .Property_Assignment:
			pd := property.data.(ast.Variable_Like)
			expression := ef.create_assignment(create_member_access_for_property_name(receiver, visit_node(pd.name, v15(t))), visit_node(pd.initializer, v15(t)))
			ef.set_text_range(expression, property)
			if d.multiline { start_on_new_line(expression) }
			append(expressions, expression)
		case .Shorthand_Property_Assignment:
			pd := property.data.(ast.Variable_Like)
			expression := ef.create_assignment(create_member_access_for_property_name(receiver, visit_node(pd.name, v15(t))), ef.clone_node(pd.name))
			ef.set_text_range(expression, property)
			if d.multiline { start_on_new_line(expression) }
			append(expressions, expression)
		}
	}
}

@(private = "file")
visit_catch_clause_e15 :: proc(t: ^T15, node: ^Node) -> ^Node {
	ancestor := enter_subtree(t, HF_BLOCK_SCOPE_EXCLUDES, HF_BLOCK_SCOPE_INCLUDES)
	updated: ^Node
	d := node.data.(ast.Pair)
	if d.first != nil && ast.is_binding_pattern(d.first.data.(ast.Variable_Like).name) {
		temp := ef.create_temp_variable()
		new_variable_declaration := ef.create_variable_declaration(temp)
		ef.set_text_range(new_variable_declaration, d.first)
		vars := flatten_destructuring_binding(d.first, v15(t), t.ctx, .All, temp)
		list := ef.create_variable_declaration_list(ef.list_of(vars))
		ef.set_text_range(list, d.first)
		destructure := ef.create_variable_statement(nil, list)
		block := d.second
		transformed := visit_nodes(block.data.(ast.List_Node).list, v15(t))
		ss := make([dynamic]^Node)
		append(&ss, destructure)
		append(&ss, ..list_nodes(transformed))
		nd := d
		nd.first = new_variable_declaration
		nd.second = ef.update_block(block, ef.list_of(ss))
		updated = ef.update_node(node, nd)
	} else {
		updated = visit_each_child(node, v15(t), t.ctx)
	}
	exit_subtree(t, ancestor, HF_NONE, HF_NONE)
	return updated
}

@(private = "file")
visit_method_declaration :: proc(t: ^T15, node: ^Node) -> ^Node {
	fn := transform_function_like_to_expression(t, node, nil, nil, nil)
	ef.set_text_range_pos_end(fn, -1, node.end)
	ast.set_emit_flags(fn, {.No_Leading_Comments} + ast.get_emit_flags(fn))
	return ef.set_text_range(ef.create_property_assignment(node.data.(ast.Function_Like).name, fn), node)
}

@(private = "file")
visit_accessor_declaration :: proc(t: ^T15, node: ^Node) -> ^Node {
	saved_state := t.converted_loop_state
	t.converted_loop_state = nil
	ancestor := enter_subtree(t, HF_FUNCTION_EXCLUDES, HF_FUNCTION_INCLUDES)
	d := node.data.(ast.Function_Like)
	parameters := visit_parameter_list(d.parameters, v15(t), t.ctx)
	body := transform_function_body(t, node)
	nd := d
	nd.parameters = parameters
	nd.body = body
	if node.kind == .Set_Accessor { nd.type = nil }
	updated := ef.update_node(node, nd)
	exit_subtree(t, ancestor, HF_FUNCTION_SUBTREE_EXCLUDES, HF_NONE)
	t.converted_loop_state = saved_state
	return updated
}

// ---------------------------------------------------------------------------
// Calls, spread, templates, super

@(private = "file")
visit_call_expression :: proc(t: ^T15, node: ^Node) -> ^Node {
	if .TypeScript_Class_Wrapper in ast.get_internal_emit_flags(node) {
		return visit_typescript_class_wrapper(t, node)
	}
	d := node.data.(ast.Call)
	expression := ef.skip_outer_expressions(d.expression)
	has_spread := false
	for a in list_nodes(d.arguments) { if a.kind == .Spread_Element { has_spread = true; break } }
	if expression.kind == .Super_Keyword || is_super_property_node(expression) || has_spread {
		return visit_call_expression_with_potential_captured_this_assignment(t, node, true)
	}
	nd := d
	nd.expression = visit_node(d.expression, Visitor{call_expression_visitor, t})
	nd.type_arguments = nil
	nd.arguments = visit_nodes(d.arguments, v15(t))
	return ef.update_node(node, nd)
}

@(private = "file")
is_variable_statement_with_initializer :: proc(stmt: ^Node) -> bool {
	if stmt.kind != .Variable_Statement { return false }
	decls := list_nodes(stmt.data.(ast.Statement_Like).child.data.(ast.List_Node).list)
	return len(decls) > 0 && decls[0].data.(ast.Variable_Like).initializer != nil
}

@(private = "file")
visit_typescript_class_wrapper :: proc(t: ^T15, node: ^Node) -> ^Node {
	cd := node.data.(ast.Call)
	arrow := ef.skip_outer_expressions(cd.expression)
	body := arrow.data.(ast.Function_Like).body
	saved_state := t.converted_loop_state
	t.converted_loop_state = nil
	body_statements := visit_nodes(body.data.(ast.List_Node).list, Visitor{class_wrapper_statement_visitor, t})
	t.converted_loop_state = saved_state
	class_statements := make([dynamic]^Node)
	remaining_statements := make([dynamic]^Node)
	for s in list_nodes(body_statements) {
		if is_variable_statement_with_initializer(s) { append(&class_statements, s) } else { append(&remaining_statements, s) }
	}
	var_statement := class_statements[0]
	variable := first_declaration_of_statement(var_statement)
	vinit := variable.data.(ast.Variable_Like).initializer
	initializer := ef.skip_outer_expressions(vinit)
	alias_assignment: ^Node = is_assignment_expression_eq(initializer) ? initializer : nil
	if alias_assignment == nil && binary_op(initializer) == .Comma_Token {
		l := initializer.data.(ast.Binary).left
		if is_assignment_expression_eq(l) { alias_assignment = l }
	}
	call := alias_assignment != nil ? ef.skip_outer_expressions(alias_assignment.data.(ast.Binary).right) : initializer
	calld := call.data.(ast.Call)
	func := ef.skip_outer_expressions(calld.expression)
	fd := func.data.(ast.Function_Like)
	func_statements := list_nodes(fd.body.data.(ast.List_Node).list)
	class_body_start := 0
	class_body_end := -1
	statements := make([dynamic]^Node)
	if alias_assignment != nil {
		if class_body_start < len(func_statements) && func_statements[class_body_start].kind == .Expression_Statement {
			append(&statements, func_statements[class_body_start])
			class_body_start += 1
		}
		append(&statements, func_statements[class_body_start])
		class_body_start += 1
		append(&statements, ef.create_expression_statement(ef.create_assignment(alias_assignment.data.(ast.Binary).left, variable.data.(ast.Variable_Like).name)))
	}
	n := len(func_statements)
	for func_statements[n + class_body_end].kind != .Return_Statement { class_body_end -= 1 }
	append(&statements, ..func_statements[class_body_start:n + class_body_end])
	if class_body_end < -1 { append(&statements, ..func_statements[n + class_body_end + 1:]) }
	return_statement := func_statements[n + class_body_end]
	for statement in remaining_statements {
		re := return_statement.data.(ast.Single).child
		if statement.kind == .Return_Statement && re != nil && re.kind != .Identifier {
			append(&statements, return_statement)
		} else {
			append(&statements, statement)
		}
	}
	append(&statements, ..class_statements[1:])
	nfd := fd
	nfd.modifiers = nil
	nfd.asterisk_token = nil
	nfd.name = nil
	nfd.type_parameters = nil
	nfd.type = nil
	nfd.body = ef.update_block(fd.body, ef.list_of(statements))
	new_func := ef.update_node(func, nfd)
	ncd := calld
	ncd.expression = ef.restore_outer_expressions(calld.expression, new_func)
	new_call := ef.update_node(call, ncd)
	r := new_call
	if alias_assignment != nil { r = ef.restore_outer_expressions(alias_assignment.data.(ast.Binary).right, r) }
	r = ef.restore_outer_expressions(vinit, r)
	return ef.restore_outer_expressions(cd.expression, r)
}

@(private = "file")
visit_call_expression_with_potential_captured_this_assignment :: proc(t: ^T15, node: ^Node, assign_to_captured_this: bool) -> ^Node {
	d := node.data.(ast.Call)
	contains_spread := ast.get_transform_flags(node) & ast.TF_CONTAINS_REST_OR_SPREAD != 0
	if contains_spread || d.expression.kind == .Super_Keyword || is_super_property_node(ef.skip_outer_expressions(d.expression)) {
		this_arg, target := create_call_binding(t.ctx, d.expression, .ESNext)
		if d.expression.kind == .Super_Keyword { ast.add_emit_flags(this_arg, {.No_Substitution}) }
		resulting_call: ^Node
		visited_target := visit_node(target, Visitor{call_expression_visitor, t})
		visited_this := d.expression.kind == .Super_Keyword ? this_arg : visit_node(this_arg, v15(t))
		if contains_spread {
			resulting_call = ef.create_function_apply_call(visited_target, visited_this, transform_and_spread_elements(t, list_nodes(d.arguments), true, false, false))
		} else {
			resulting_call = ef.set_text_range(ef.create_function_call_call(visited_target, visited_this, list_nodes(visit_nodes(d.arguments, v15(t)))), node)
		}
		if d.expression.kind == .Super_Keyword {
			initializer := ef.create_logical_or(resulting_call, create_actual_this())
			resulting_call = assign_to_captured_this ? ef.create_assignment(create_captured_this(), initializer) : initializer
		}
		return ast.set_original_node(resulting_call, node)
	}
	if checker.is_super_call(node) { t.hierarchy_facts |= HF_CAPTURED_LEXICAL_THIS }
	return visit_each_child(node, v15(t), t.ctx)
}

@(private = "file")
visit_new_expression :: proc(t: ^T15, node: ^Node) -> ^Node {
	d := node.data.(ast.Call)
	for a in list_nodes(d.arguments) {
		if a.kind == .Spread_Element {
			this_arg, target := create_call_binding(t.ctx, ef.create_property_access_name(d.expression, "bind"), .ESNext)
			args := make([dynamic]^Node)
			append(&args, ef.create_void_zero())
			append(&args, ..list_nodes(d.arguments))
			return ef.create_new(ef.create_function_apply_call(visit_node(target, v15(t)), this_arg, transform_and_spread_elements(t, args[:], true, false, false)), nil, ef.create_node_array(nil))
		}
	}
	return visit_each_child(node, v15(t), t.ctx)
}

@(private = "file")
Spread_Segment :: struct { kind: u8, expression: ^Node } // 0 none, 1 unpacked, 2 packed

@(private = "file")
is_packed_array_literal :: proc(n: ^Node) -> bool {
	if n.kind != .Array_Literal_Expression { return false }
	for e in list_nodes(n.data.(ast.List_Node).list) { if e.kind == .Omitted_Expression { return false } }
	return true
}

@(private = "file")
transform_and_spread_elements :: proc(t: ^T15, elements: []^Node, is_argument_list: bool, multi_line: bool, has_trailing_comma: bool) -> ^Node {
	segments := make([dynamic]Spread_Segment)
	i := 0
	for i < len(elements) {
		if elements[i].kind == .Spread_Element {
			for i < len(elements) && elements[i].kind == .Spread_Element {
				append(&segments, visit_expression_of_spread(t, elements[i]))
				i += 1
			}
		} else {
			start := i
			for i < len(elements) && elements[i].kind != .Spread_Element { i += 1 }
			chunk := make([dynamic]^Node)
			append(&chunk, ..elements[start:i])
			l := ef.list_of(chunk, has_trailing_comma && i == len(elements))
			append(&segments, Spread_Segment{0, ef.create_array_literal(visit_nodes(l, v15(t)), multi_line)})
		}
	}
	if len(segments) == 1 {
		first := segments[0]
		if is_argument_list && !core.is_true(t.options.downlevel_iteration) || is_packed_array_literal(first.expression) || is_call_to_helper(first.expression, "__spreadArray") {
			return first.expression
		}
	}
	starts_with_spread := segments[0].kind != 0
	expression := starts_with_spread ? ef.create_array_literal(ef.create_node_array(nil)) : segments[0].expression
	for j := starts_with_spread ? 0 : 1; j < len(segments); j += 1 {
		segment := segments[j]
		expression = create_spread_array_helper(t.ctx, expression, segment.expression, segment.kind == 1 && !is_argument_list)
	}
	return expression
}

@(private = "file")
visit_expression_of_spread :: proc(t: ^T15, node: ^Node) -> Spread_Segment {
	expression := visit_node(node.data.(ast.Single).child, v15(t))
	is_call_to_read_helper := is_call_to_helper(expression, "__read")
	kind: u8 = is_call_to_read_helper || is_packed_array_literal(expression) ? 2 : 1
	if core.is_true(t.options.downlevel_iteration) && kind == 1 && expression.kind != .Array_Literal_Expression && !is_call_to_read_helper {
		expression = create_read_helper(t.ctx, expression, -1)
		kind = 2
	}
	return Spread_Segment{kind, expression}
}

@(private = "file")
visit_template_expression :: proc(t: ^T15, node: ^Node) -> ^Node {
	d := node.data.(ast.Template)
	expression := ef.create_string_literal(d.head.data.(ast.Literal).text)
	for span in list_nodes(d.spans) {
		sd := span.data.(ast.Pair)
		args := make([dynamic]^Node)
		append(&args, visit_node(sd.first, v15(t)))
		lit := sd.second.data.(ast.Literal).text
		if len(lit) > 0 { append(&args, ef.create_string_literal(lit)) }
		expression = ef.create_call(ef.create_property_access_name(expression, "concat"), nil, ef.list_of(args))
	}
	return ef.set_text_range(expression, node)
}

@(private = "file")
visit_super_keyword :: proc(t: ^T15, node: ^Node, is_expression_of_call: bool) -> ^Node {
	expression: ^Node
	if t.hierarchy_facts & HF_NON_STATIC_CLASS_ELEMENT != 0 && !is_expression_of_call {
		expression = ef.create_property_access_name(ast.set_original_node(create_synthetic_super(), node), "prototype")
	} else {
		expression = create_synthetic_super()
	}
	ast.set_original_node(expression, node)
	ast.set_comment_range(expression, ast.Text_Range{node.pos, node.end})
	ast.set_source_map_range(expression, ast.Source_Map_Range{pos = node.pos, end = node.end})
	return expression
}

@(private = "file")
visit_meta_property :: proc(t: ^T15, node: ^Node) -> ^Node {
	d := node.data.(ast.Single)
	if d.op == .New_Keyword && ast.identifier_text(d.child) == "target" {
		t.hierarchy_facts |= HF_NEW_TARGET
		return ef.create_unique_name("_newTarget", {.Optimistic, .File_Level})
	}
	return node
}

// ---------------------------------------------------------------------------
// Emit notification and substitution

@(private = "file")
enable_substitutions_for_block_scoped_bindings :: proc(t: ^T15) {
	if !t.subst_block_scoped {
		t.subst_block_scoped = true
		enable_substitution(t.ctx, .Identifier)
	}
}

@(private = "file")
enable_substitutions_for_captured_this :: proc(t: ^T15) {
	if !t.subst_captured_this {
		t.subst_captured_this = true
		enable_substitution(t.ctx, .This_Keyword)
		for k in ([]Kind{.Constructor, .Method_Declaration, .Get_Accessor, .Set_Accessor, .Arrow_Function, .Function_Expression, .Function_Declaration}) {
			enable_emit_notification(t.ctx, k)
		}
	}
}

@(private = "file")
es2015_on_emit_node :: proc(user: rawptr, ctx: ^Context, prev: int, p: ^ef.Printer, hint: Emit_Hint, node: ^Node) {
	t := cast(^T15)user
	if t.subst_captured_this && ast.is_function_like(node) {
		include := HF_FUNCTION_INCLUDES
		if .Captures_This in ast.get_emit_flags(node) { include |= HF_CAPTURES_THIS }
		ancestor := enter_subtree(t, HF_FUNCTION_EXCLUDES, include)
		ctx_emit_prev(ctx, prev, p, hint, node)
		exit_subtree(t, ancestor, HF_NONE, HF_NONE)
		return
	}
	ctx_emit_prev(ctx, prev, p, hint, node)
}

@(private = "file")
es2015_on_substitute_node :: proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node_in: ^Node) -> ^Node {
	t := cast(^T15)user
	node := ctx_substitute_prev(ctx, prev, hint, node_in)
	if hint == .Expression {
		#partial switch node.kind {
		case .Identifier: return substitute_expression_identifier(t, node)
		case .This_Keyword:
			if t.subst_captured_this && t.hierarchy_facts & HF_CAPTURES_THIS != 0 {
				return ef.set_text_range(create_captured_this(), node)
			}
		}
		return node
	}
	if node.kind == .Identifier { return substitute_identifier(t, node) }
	return node
}

@(private = "file")
is_internal_name :: proc(node: ^Node) -> bool { return .Internal_Name in ast.get_emit_flags(node) }

@(private = "file")
substitute_identifier :: proc(t: ^T15, node: ^Node) -> ^Node {
	if t.subst_block_scoped && !is_internal_name(node) {
		original := ast.get_parse_tree_node(node)
		if original != nil && original.kind == .Identifier && is_name_of_declaration_with_colliding_name(t, original) {
			return ef.set_text_range(ef.get_generated_name_for_node(original), node)
		}
	}
	return node
}

@(private = "file")
is_name_of_declaration_with_colliding_name :: proc(t: ^T15, node: ^Node) -> bool {
	parent := node.parent
	if parent == nil { return false }
	#partial switch parent.kind {
	case .Binding_Element, .Class_Declaration, .Enum_Declaration, .Variable_Declaration:
		return ast.get_name_of_declaration(parent) == node && checker.resolver_is_declaration_with_colliding_name(t.resolver, parent)
	}
	return false
}

@(private = "file")
substitute_expression_identifier :: proc(t: ^T15, node: ^Node) -> ^Node {
	if t.subst_block_scoped && !is_internal_name(node) {
		declaration := checker.resolver_get_referenced_declaration_with_colliding_name(t.resolver, node)
		if declaration != nil && !(ast.is_class_like(declaration) && is_part_of_class_body(declaration, node)) {
			return ef.set_text_range(ef.get_generated_name_for_node(ast.get_name_of_declaration(declaration)), node)
		}
	}
	return node
}

@(private = "file")
is_part_of_class_body :: proc(declaration: ^Node, node: ^Node) -> bool {
	current := ast.get_parse_tree_node(node)
	if current == nil || current == declaration || current.end <= declaration.pos || current.pos >= declaration.end { return false }
	block_scope := checker.get_enclosing_block_scope_container(declaration)
	for current != nil {
		if current == block_scope || current == declaration { return false }
		if ast.is_class_element(current) && current.parent == declaration { return true }
		current = current.parent
	}
	return false
}

@(private = "file")
has_synthesized_default_super_call :: proc(ctor: ^Node, has_extends_clause: bool) -> bool {
	if ctor == nil || !has_extends_clause { return false }
	d := ctor.data.(ast.Function_Like)
	if len(list_nodes(d.parameters)) > 0 { return false }
	stmts := list_nodes(d.body.data.(ast.List_Node).list)
	if len(stmts) == 0 { return false }
	statement := stmts[0]
	if statement.pos >= 0 || statement.kind != .Expression_Statement { return false }
	e := statement.data.(ast.Single).child
	if e.pos >= 0 || e.kind != .Call_Expression { return false }
	cd := e.data.(ast.Call)
	if cd.expression.pos >= 0 || cd.expression.kind != .Super_Keyword { return false }
	args := list_nodes(cd.arguments)
	if len(args) != 1 || args[0].pos >= 0 || args[0].kind != .Spread_Element { return false }
	inner := args[0].data.(ast.Single).child
	return inner.kind == .Identifier && ast.identifier_text(inner) == "arguments"
}
