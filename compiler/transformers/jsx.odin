package transformers

// JSX → JavaScript (TS transformers/jsx.ts transformJsx).

import "core:strconv"
import "core:strings"
import "core:unicode/utf8"

import "../ast"
import "../checker"
import "../core"
import ef "../emitter"
import "../scanner"

JSX_Transformer :: struct {
	ctx:                 ^Context,
	current_source_file: ^Node,
	sf:                  ^ast.Source_File,
	import_specifier:    string,
	has_import_specifier: bool,
	filename_declaration: ^Node,
	// import source -> (name -> specifier), in insertion order
	runtime_import_sources: [dynamic]string,
	runtime_imports:        map[string]^Runtime_Import_Map,
}

@(private = "file")
Runtime_Import_Map :: struct {
	names:      [dynamic]string,
	specifiers: map[string]^Node,
}

@(private = "file")
TJ :: JSX_Transformer

transform_jsx_create :: proc(ctx: ^Context) -> ^JSX_Transformer {
	t := new(JSX_Transformer)
	t.ctx = ctx
	return t
}

@(private = "file") vj :: proc(t: ^TJ) -> Visitor { return Visitor{jsx_visitor, t} }

@(private = "file")
jsx_mode :: proc(t: ^TJ) -> core.Jsx_Emit { return t.ctx.options.jsx.? or_else .None }

@(private = "file")
get_current_file_name_expression :: proc(t: ^TJ) -> ^Node {
	if t.filename_declaration != nil { return t.filename_declaration.data.(ast.Variable_Like).name }
	t.filename_declaration = ef.create_variable_declaration(ef.create_unique_name("_jsxFileName", {.Optimistic, .File_Level}), nil, nil, ef.create_string_literal(t.sf.file_name))
	return t.filename_declaration.data.(ast.Variable_Like).name
}

@(private = "file")
get_jsx_factory_callee :: proc(t: ^TJ, is_static_children: bool) -> ^Node {
	name := jsx_mode(t) == .React_JSXDev ? "jsxDEV" : is_static_children ? "jsxs" : "jsx"
	return get_implicit_import_for_name(t, name)
}

@(private = "file")
get_implicit_import_for_name :: proc(t: ^TJ, name: string) -> ^Node {
	import_source := name == "createElement" ? t.import_specifier : checker.get_jsx_runtime_import(t.import_specifier, t.ctx.options)
	m, ok := t.runtime_imports[import_source]
	if ok {
		if existing, ok2 := m.specifiers[name]; ok2 { return existing.data.(ast.Pair).second }
	} else {
		m = new(Runtime_Import_Map)
		t.runtime_imports[import_source] = m
		append(&t.runtime_import_sources, import_source)
	}
	generated_name := ef.create_unique_name(strings.concatenate({"_", name}), {.Optimistic, .File_Level, .Allow_Name_Substitution})
	specifier := ef.create_import_specifier(false, ef.create_identifier(name), generated_name)
	ast.get_or_create_emit_node(generated_name).generated_import_reference = specifier
	append(&m.names, name)
	m.specifiers[name] = specifier
	return generated_name
}

@(private = "file")
insert_after_custom_prologue :: proc(to: ^[dynamic]^Node, statement: ^Node) {
	i := 0
	for i < len(to) && (ast.is_prologue_directive(to[i]) || .Custom_Prologue in ast.get_emit_flags(to[i])) { i += 1 }
	inject_at(to, i, statement)
}

@(private = "file")
set_parent_recursive :: proc(node: ^Node) {
	Walk :: struct { parent: ^Node }
	walk :: proc(child: ^Node, user: rawptr) -> bool {
		w := cast(^Walk)user
		child.parent = w.parent
		inner := Walk{child}
		ast.for_each_child(child, walk, &inner)
		return false
	}
	w := Walk{node}
	ast.for_each_child(node, walk, &w)
}

transform_jsx_source_file :: proc(t: ^TJ, node: ^Node) -> ^Node {
	sf := node.data.(ast.Source_File_Data).file
	if sf.is_declaration_file { return node }
	t.current_source_file = node
	t.sf = sf
	t.filename_declaration = nil
	t.runtime_import_sources = nil
	t.runtime_imports = make(map[string]^Runtime_Import_Map)
	t.import_specifier, t.has_import_specifier = checker.get_jsx_implicit_import_base(t.ctx.options, sf)
	visited := visit_each_child(node, vj(t), t.ctx)
	ast.add_emit_helpers(visited, read_emit_helpers(t.ctx)[:])
	statements := make([dynamic]^Node)
	append(&statements, ..list_nodes(visited.data.(ast.Source_File_Data).statements))
	changed := false
	if t.filename_declaration != nil {
		insert_after_custom_prologue(&statements, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(t.filename_declaration), {.Const})))
		changed = true
	}
	for import_source in t.runtime_import_sources {
		m := t.runtime_imports[import_source]
		if ast.is_external_module(sf) {
			specs := make([dynamic]^Node)
			for name in m.names { append(&specs, m.specifiers[name]) }
			import_statement := ef.create_import_declaration(nil, ef.create_import_clause(false, nil, ef.create_named_imports(ef.list_of(specs))), ef.create_string_literal(import_source))
			set_parent_recursive(import_statement)
			insert_after_custom_prologue(&statements, import_statement)
			changed = true
		} else if ast.is_external_or_common_js_module(sf) {
			elems := make([dynamic]^Node)
			for name in m.names {
				s := m.specifiers[name].data.(ast.Pair)
				append(&elems, create_binding_element(nil, s.first, s.second))
			}
			pattern := ef.create_node(.Object_Binding_Pattern, ast.List_Node{list = ef.list_of(elems)})
			require_statement := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list1(
				ef.create_variable_declaration(pattern, nil, nil, ef.create_call(ef.create_identifier("require"), nil, ef.list1(ef.create_string_literal(import_source))))), {.Const}))
			set_parent_recursive(require_statement)
			insert_after_custom_prologue(&statements, require_statement)
			changed = true
		}
	}
	if changed {
		visited = ef.update_source_file_statements(visited, ef.list_of(statements)) // TS: a fresh, rangeless array
	}
	return visited
}

@(private = "file")
jsx_visitor :: proc(user: rawptr, node: ^Node) -> ^Node {
	t := cast(^TJ)user
	if ast.get_transform_flags(node) & ast.TF_CONTAINS_JSX == 0 { return node }
	#partial switch node.kind {
	case .Jsx_Element:             return visit_jsx_element(t, node, false)
	case .Jsx_Self_Closing_Element: return visit_jsx_self_closing_element(t, node, false)
	case .Jsx_Fragment:            return visit_jsx_fragment(t, node, false)
	case .Jsx_Expression:          return visit_jsx_expression(t, node)
	}
	return visit_each_child(node, vj(t), t.ctx)
}

@(private = "file")
transform_jsx_child_to_expression :: proc(t: ^TJ, node: ^Node) -> ^Node {
	#partial switch node.kind {
	case .Jsx_Text:                 return visit_jsx_text(t, node)
	case .Jsx_Expression:           return visit_jsx_expression(t, node)
	case .Jsx_Element:              return visit_jsx_element(t, node, true)
	case .Jsx_Self_Closing_Element: return visit_jsx_self_closing_element(t, node, true)
	case .Jsx_Fragment:             return visit_jsx_fragment(t, node, true)
	}
	return nil
}

@(private = "file")
name_is :: proc(n: ^Node, text: string) -> bool {
	if n == nil { return false }
	if n.kind == .Identifier { return ast.identifier_text(n) == text }
	if n.kind == .String_Literal { return n.data.(ast.Literal).text == text }
	return false
}

@(private = "file")
has_proto :: proc(obj: ^Node) -> bool {
	for p in list_nodes(obj.data.(ast.List_Node).list) {
		if p.kind == .Property_Assignment && name_is(p.data.(ast.Variable_Like).name, "__proto__") { return true }
	}
	return false
}

@(private = "file")
attributes_of :: proc(node: ^Node) -> []^Node {
	a := node.data.(ast.Jsx_Opening).attributes
	if a == nil { return nil }
	return list_nodes(a.data.(ast.List_Node).list)
}

@(private = "file")
has_key_after_props_spread :: proc(node: ^Node) -> bool {
	spread := false
	for elem in attributes_of(node) {
		if elem.kind == .Jsx_Spread_Attribute {
			e := elem.data.(ast.Single).child
			if e.kind != .Object_Literal_Expression {
				spread = true
			} else {
				for p in list_nodes(e.data.(ast.List_Node).list) { if p.kind == .Spread_Assignment { spread = true; break } }
			}
		} else if spread && elem.kind == .Jsx_Attribute {
			name := elem.data.(ast.Pair).first
			if name.kind == .Identifier && ast.identifier_text(name) == "key" { return true }
		}
	}
	return false
}

@(private = "file")
should_use_create_element :: proc(t: ^TJ, node: ^Node) -> bool {
	return !t.has_import_specifier || has_key_after_props_spread(node)
}

@(private = "file")
visit_jsx_element :: proc(t: ^TJ, node: ^Node, is_child: bool) -> ^Node {
	d := node.data.(ast.Jsx_Element)
	children := list_nodes(d.children)
	if should_use_create_element(t, d.opening) {
		return visit_jsx_opening_like_element_create_element(t, d.opening, children, true, is_child, node)
	}
	return visit_jsx_opening_like_element_jsx(t, d.opening, children, true, is_child, node)
}

@(private = "file")
visit_jsx_self_closing_element :: proc(t: ^TJ, node: ^Node, is_child: bool) -> ^Node {
	if should_use_create_element(t, node) {
		return visit_jsx_opening_like_element_create_element(t, node, nil, false, is_child, node)
	}
	return visit_jsx_opening_like_element_jsx(t, node, nil, false, is_child, node)
}

@(private = "file")
visit_jsx_fragment :: proc(t: ^TJ, node: ^Node, is_child: bool) -> ^Node {
	d := node.data.(ast.Jsx_Element)
	children := list_nodes(d.children)
	if !t.has_import_specifier {
		return visit_jsx_opening_fragment_create_element(t, d.opening, children, is_child, node)
	}
	return visit_jsx_opening_fragment_jsx(t, d.opening, children, is_child, node)
}

@(private = "file")
get_semantic_jsx_children :: proc(children: []^Node) -> [dynamic]^Node {
	out := make([dynamic]^Node)
	for c in children {
		#partial switch c.kind {
		case .Jsx_Expression:
			if c.data.(ast.Pair).second != nil { append(&out, c) }
		case .Jsx_Text:
			if c.data.(ast.Literal).token_flags & ast.JSX_TEXT_ALL_WHITE_SPACES == 0 { append(&out, c) }
		case:
			append(&out, c)
		}
	}
	return out
}

@(private = "file")
is_spread_jsx_expression :: proc(n: ^Node) -> bool {
	return n.kind == .Jsx_Expression && n.data.(ast.Pair).first != nil
}

@(private = "file")
map_children :: proc(t: ^TJ, children: []^Node) -> [dynamic]^Node {
	out := make([dynamic]^Node)
	for c in children {
		if r := transform_jsx_child_to_expression(t, c); r != nil { append(&out, r) }
	}
	return out
}

@(private = "file")
convert_jsx_children_to_children_prop_assignment :: proc(t: ^TJ, children: []^Node) -> ^Node {
	non_whitespace := get_semantic_jsx_children(children)
	if len(non_whitespace) == 1 && !is_spread_jsx_expression(non_whitespace[0]) {
		result := transform_jsx_child_to_expression(t, non_whitespace[0])
		if result == nil { return nil }
		return ef.create_property_assignment(ef.create_identifier("children"), result)
	}
	result := map_children(t, children)
	if len(result) == 0 { return nil }
	return ef.create_property_assignment(ef.create_identifier("children"), ef.create_array_literal(ef.list_of(result)))
}

@(private = "file")
visit_jsx_opening_like_element_jsx :: proc(t: ^TJ, node: ^Node, children: []^Node, has_children: bool, is_child: bool, location: ^Node) -> ^Node {
	tag_name := get_tag_name(t, node)
	children_prop: ^Node
	if len(children) > 0 { children_prop = convert_jsx_children_to_children_prop_assignment(t, children) }
	key_attr: ^Node
	all := attributes_of(node)
	for p in all {
		if p.kind == .Jsx_Attribute {
			name := p.data.(ast.Pair).first
			if name.kind == .Identifier && ast.identifier_text(name) == "key" { key_attr = p; break }
		}
	}
	attrs := make([dynamic]^Node)
	for p in all { if p != key_attr { append(&attrs, p) } }
	object_properties: ^Node
	if len(attrs) > 0 {
		object_properties = transform_jsx_attributes_to_object_props(t, attrs[:], children_prop)
	} else {
		object_properties = ef.create_object_literal(children_prop != nil ? ef.list1(children_prop) : ef.create_node_array(nil))
	}
	return visit_jsx_opening_like_element_or_fragment_jsx(t, tag_name, object_properties, key_attr, children, is_child, location)
}

@(private = "file")
visit_jsx_opening_like_element_or_fragment_jsx :: proc(t: ^TJ, tag_name, object_properties, key_attr: ^Node, children: []^Node, is_child: bool, location: ^Node) -> ^Node {
	non_whitespace := get_semantic_jsx_children(children)
	is_static_children := len(non_whitespace) > 1 || len(non_whitespace) == 1 && is_spread_jsx_expression(non_whitespace[0])
	args := make([dynamic]^Node)
	append(&args, tag_name, object_properties)
	if key_attr != nil {
		append(&args, transform_jsx_attribute_initializer(t, key_attr.data.(ast.Pair).second))
	}
	if jsx_mode(t) == .React_JSXDev {
		original_file := ast.get_original_node(t.current_source_file)
		if original_file != nil && original_file.kind == .Source_File {
			if key_attr == nil { append(&args, ef.create_void_zero()) }
			append(&args, is_static_children ? ef.create_true() : ef.create_false())
			line, character := line_and_character_of(t.sf, location.pos)
			append(&args, ef.create_object_literal(ef.lists(
				ef.create_property_assignment(ef.create_identifier("fileName"), get_current_file_name_expression(t)),
				ef.create_property_assignment(ef.create_identifier("lineNumber"), ef.create_numeric_literal(int_text(line + 1))),
				ef.create_property_assignment(ef.create_identifier("columnNumber"), ef.create_numeric_literal(int_text(character + 1))))))
			append(&args, ef.create_this())
		}
	}
	element := ef.create_call(get_jsx_factory_callee(t, is_static_children), nil, ef.list_of(args))
	ef.set_text_range(element, location)
	if is_child { ast.set_starts_on_new_line(element, true) }
	return element
}

@(private = "file")
int_text :: proc(v: int) -> string {
	buf: [32]u8
	return strings.clone(strconv.write_int(buf[:], i64(v), 10))
}

// line_and_character_of: 0-based line and UTF-16 column of a byte position.
@(private = "file")
line_and_character_of :: proc(sf: ^ast.Source_File, pos: int) -> (int, int) {
	text := sf.text
	p := min(max(pos, 0), len(text))
	line := 0
	line_start := 0
	i := 0
	for i < p {
		c := text[i]
		if c == '\r' {
			if i + 1 < len(text) && text[i + 1] == '\n' { i += 1 }
			line += 1
			line_start = i + 1
		} else if c == '\n' {
			line += 1
			line_start = i + 1
		} else if c == 0xE2 && i + 2 < len(text) && text[i + 1] == 0x80 && (text[i + 2] == 0xA8 || text[i + 2] == 0xA9) {
			line += 1
			line_start = i + 3
			i += 2
		}
		i += 1
	}
	col := 0
	for r in text[line_start:p] { col += r >= 0x10000 ? 2 : 1 }
	return line, col
}

@(private = "file")
visit_jsx_opening_like_element_create_element :: proc(t: ^TJ, node: ^Node, children: []^Node, has_children: bool, is_child: bool, location: ^Node) -> ^Node {
	tag_name := get_tag_name(t, node)
	attrs := attributes_of(node)
	object_properties := len(attrs) > 0 ? transform_jsx_attributes_to_object_props(t, attrs, nil) : ef.create_null()
	callee: ^Node
	if !t.has_import_specifier {
		callee = create_jsx_factory_expression(checker.get_jsx_factory_entity(t.ctx.resolver, t.current_source_file), react_namespace(t), node)
	} else {
		callee = get_implicit_import_for_name(t, "createElement")
	}
	element := create_expression_for_jsx_element(callee, tag_name, object_properties, map_children(t, children), location)
	if is_child { ast.set_starts_on_new_line(element, true) }
	return element
}

@(private = "file")
react_namespace :: proc(t: ^TJ) -> string { return t.ctx.options.react_namespace.? or_else "" }

@(private = "file")
visit_jsx_opening_fragment_jsx :: proc(t: ^TJ, node: ^Node, children: []^Node, is_child: bool, location: ^Node) -> ^Node {
	children_props: ^Node
	if len(children) > 0 {
		if prop := convert_jsx_children_to_children_prop_assignment(t, children); prop != nil {
			children_props = ef.create_object_literal(ef.list1(prop))
		}
	}
	if children_props == nil { children_props = ef.create_object_literal(ef.create_node_array(nil)) }
	return visit_jsx_opening_like_element_or_fragment_jsx(t, get_implicit_import_for_name(t, "Fragment"), children_props, nil, children, is_child, location)
}

@(private = "file")
visit_jsx_opening_fragment_create_element :: proc(t: ^TJ, node: ^Node, children: []^Node, is_child: bool, location: ^Node) -> ^Node {
	element := create_expression_for_jsx_fragment(
		checker.get_jsx_factory_entity(t.ctx.resolver, t.current_source_file),
		checker.get_jsx_fragment_factory_entity(t.ctx.resolver, t.current_source_file),
		react_namespace(t), map_children(t, children), node, location)
	if is_child { ast.set_starts_on_new_line(element, true) }
	return element
}

// --- factory utilities (TS factory/utilities.ts) ---

@(private = "file")
create_react_namespace :: proc(namespace: string, parent: ^Node) -> ^Node {
	// a parse-tree-like identifier (not Synthesized) so the emit resolver resolves it
	react := ef.create_identifier(namespace != "" ? namespace : "React")
	react.flags -= {.Synthesized}
	react.parent = ast.get_parse_tree_node(parent)
	return react
}

@(private = "file")
create_jsx_factory_expression_from_entity_name :: proc(entity: ^Node, parent: ^Node) -> ^Node {
	if entity.kind == .Qualified_Name {
		q := entity.data.(ast.Pair)
		left := create_jsx_factory_expression_from_entity_name(q.first, parent)
		right := ef.create_identifier(ast.identifier_text(q.second))
		return ef.create_property_access(left, right)
	}
	return create_react_namespace(ast.identifier_text(entity), parent)
}

@(private = "file")
create_jsx_factory_expression :: proc(entity: ^Node, namespace: string, parent: ^Node) -> ^Node {
	if entity != nil { return create_jsx_factory_expression_from_entity_name(entity, parent) }
	return ef.create_property_access_name(create_react_namespace(namespace, parent), "createElement")
}

@(private = "file")
create_jsx_fragment_factory_expression :: proc(entity: ^Node, namespace: string, parent: ^Node) -> ^Node {
	if entity != nil { return create_jsx_factory_expression_from_entity_name(entity, parent) }
	return ef.create_property_access_name(create_react_namespace(namespace, parent), "Fragment")
}

@(private = "file")
create_expression_for_jsx_element :: proc(callee, tag_name, props: ^Node, children: [dynamic]^Node, location: ^Node) -> ^Node {
	args := make([dynamic]^Node)
	append(&args, tag_name)
	if props != nil { append(&args, props) }
	if len(children) > 0 {
		if props == nil { append(&args, ef.create_null()) }
		if len(children) > 1 {
			for child in children {
				ast.set_starts_on_new_line(child, true)
				append(&args, child)
			}
		} else {
			append(&args, children[0])
		}
	}
	return ef.set_text_range(ef.create_call(callee, nil, ef.list_of(args)), location)
}

@(private = "file")
create_expression_for_jsx_fragment :: proc(factory_entity, fragment_factory_entity: ^Node, namespace: string, children: [dynamic]^Node, parent: ^Node, location: ^Node) -> ^Node {
	tag_name := create_jsx_fragment_factory_expression(fragment_factory_entity, namespace, parent)
	args := make([dynamic]^Node)
	append(&args, tag_name, ef.create_null())
	if len(children) > 0 {
		if len(children) > 1 {
			for child in children {
				ast.set_starts_on_new_line(child, true)
				append(&args, child)
			}
		} else {
			append(&args, children[0])
		}
	}
	return ef.set_text_range(ef.create_call(create_jsx_factory_expression(factory_entity, namespace, parent), nil, ef.list_of(args)), location)
}

// --- attributes ---

@(private = "file")
transform_jsx_spread_attribute_to_props :: proc(t: ^TJ, node: ^Node, out: ^[dynamic]^Node) {
	e := node.data.(ast.Single).child
	if e.kind == .Object_Literal_Expression && !has_proto(e) {
		for p in list_nodes(e.data.(ast.List_Node).list) { append(out, visit_node(p, vj(t))) }
		return
	}
	append(out, ef.create_spread_assignment(visit_node(e, vj(t))))
}

@(private = "file")
transform_jsx_attributes_to_object_props :: proc(t: ^TJ, attrs: []^Node, children: ^Node) -> ^Node {
	if t.ctx.target >= .ES2018 {
		props := make([dynamic]^Node)
		for attr in attrs {
			if attr.kind == .Jsx_Spread_Attribute {
				transform_jsx_spread_attribute_to_props(t, attr, &props)
			} else {
				append(&props, transform_jsx_attribute_to_object_literal_element(t, attr))
			}
		}
		if children != nil { append(&props, children) }
		return ef.create_object_literal(ef.list_of(props))
	}
	return transform_jsx_attributes_to_expression(t, attrs, children)
}

@(private = "file")
transform_jsx_attributes_to_expression :: proc(t: ^TJ, attrs: []^Node, children: ^Node) -> ^Node {
	expressions := make([dynamic]^Node)
	properties := make([dynamic]^Node)
	finish :: proc(expressions, properties: ^[dynamic]^Node) {
		if len(properties) > 0 {
			append(expressions, ef.create_object_literal(ef.list_of(properties^)))
			properties^ = make([dynamic]^Node)
		}
	}
	for attr in attrs {
		if attr.kind == .Jsx_Spread_Attribute {
			e := attr.data.(ast.Single).child
			if e.kind == .Object_Literal_Expression && !has_proto(e) {
				for prop in list_nodes(e.data.(ast.List_Node).list) {
					if prop.kind == .Spread_Assignment {
						finish(&expressions, &properties)
						append(&expressions, visit_node(prop.data.(ast.Single).child, vj(t)))
						continue
					}
					append(&properties, visit_node(prop, vj(t)))
				}
				continue
			}
			finish(&expressions, &properties)
			append(&expressions, visit_node(e, vj(t)))
			continue
		}
		append(&properties, transform_jsx_attribute_to_object_literal_element(t, attr))
	}
	if children != nil { append(&properties, children) }
	finish(&expressions, &properties)
	if len(expressions) > 0 && expressions[0].kind != .Object_Literal_Expression {
		inject_at(&expressions, 0, ef.create_object_literal(ef.create_node_array(nil)))
	}
	if len(expressions) == 1 { return expressions[0] }
	return create_assign_helper(t.ctx, expressions[:])
}

@(private = "file")
transform_jsx_attribute_to_object_literal_element :: proc(t: ^TJ, node: ^Node) -> ^Node {
	d := node.data.(ast.Pair)
	name := get_attribute_name(d.first)
	expression := transform_jsx_attribute_initializer(t, d.second)
	return ef.create_property_assignment(name, expression)
}

@(private = "file")
is_string_double_quoted :: proc(node: ^Node, sf: ^ast.Source_File) -> bool {
	if node.pos < 0 { return false }
	p := scanner.skip_trivia(sf.text, node.pos)
	return p < len(sf.text) && sf.text[p] == '"'
}

@(private = "file")
transform_jsx_attribute_initializer :: proc(t: ^TJ, node: ^Node) -> ^Node {
	if node == nil { return ef.create_true() }
	#partial switch node.kind {
	case .String_Literal:
		lit := node.data.(ast.Literal)
		single_quote := lit.single_quote
		if node.pos >= 0 && .Synthesized not_in node.flags { single_quote = !is_string_double_quoted(node, t.sf) }
		decoded, changed := decode_entities(lit.text)
		literal := ef.create_string_literal(changed ? decoded : lit.text, single_quote)
		return ef.set_text_range(literal, node)
	case .Jsx_Expression:
		e := node.data.(ast.Pair).second
		if e == nil { return ef.create_true() }
		return visit_node(e, vj(t))
	case .Jsx_Element:              return visit_jsx_element(t, node, false)
	case .Jsx_Self_Closing_Element: return visit_jsx_self_closing_element(t, node, false)
	case .Jsx_Fragment:             return visit_jsx_fragment(t, node, false)
	}
	return node
}

@(private = "file")
visit_jsx_text :: proc(t: ^TJ, node: ^Node) -> ^Node {
	fixed, ok := fixup_whitespace_and_decode_entities(node.data.(ast.Literal).text)
	if !ok { return nil }
	return ef.create_string_literal(fixed)
}

@(private = "file")
is_line_break_rune :: proc(c: rune) -> bool {
	return c == '\n' || c == '\r' || c == 0x2028 || c == 0x2029
}

@(private = "file")
is_white_space_single_line_rune :: proc(c: rune) -> bool {
	switch c {
	case ' ', '\t', 0x0B, 0x0C, 0xA0, 0x85, 0x1680, 0x2000 ..= 0x200B, 0x202F, 0x205F, 0x3000, 0xFEFF: return true
	}
	return false
}

@(private = "file")
fixup_whitespace_and_decode_entities :: proc(text: string) -> (string, bool) {
	acc: strings.Builder
	has_acc := false
	first_non_whitespace := 0
	last_non_whitespace := -1 // byte index of the end of the last non-whitespace rune
	for c, i in text {
		if is_line_break_rune(c) {
			if first_non_whitespace != -1 && last_non_whitespace != -1 {
				add_line_of_jsx_text(&acc, &has_acc, text[first_non_whitespace:last_non_whitespace])
			}
			first_non_whitespace = -1
		} else if !is_white_space_single_line_rune(c) {
			last_non_whitespace = i + utf8.rune_size(c)
			if first_non_whitespace == -1 { first_non_whitespace = i }
		}
	}
	if first_non_whitespace != -1 {
		add_line_of_jsx_text(&acc, &has_acc, text[first_non_whitespace:])
	}
	if !has_acc { return "", false }
	return strings.to_string(acc), true
}

@(private = "file")
add_line_of_jsx_text :: proc(acc: ^strings.Builder, has_acc: ^bool, trimmed_line: string) {
	decoded, _ := decode_entities(trimmed_line)
	if has_acc^ {
		strings.write_byte(acc, ' ')
	} else {
		has_acc^ = true
	}
	strings.write_string(acc, decoded)
}

@(private = "file")
write_code_point_wtf8 :: proc(b: ^strings.Builder, cp: int) {
	if cp >= 0xD800 && cp <= 0xDFFF {
		strings.write_byte(b, u8(0xE0 | (cp >> 12)))
		strings.write_byte(b, u8(0x80 | ((cp >> 6) & 0x3F)))
		strings.write_byte(b, u8(0x80 | (cp & 0x3F)))
		return
	}
	strings.write_rune(b, rune(cp))
}

// decode_entities replaces &#NNN; &#xHHH; and named HTML entities.
decode_entities :: proc(text: string) -> (string, bool) {
	if strings.index_byte(text, '&') < 0 { return text, false }
	b: strings.Builder
	changed := false
	i := 0
	for i < len(text) {
		if text[i] == '&' {
			j := i + 1
			cp := -1
			if j < len(text) && text[j] == '#' {
				j += 1
				if j < len(text) && text[j] == 'x' {
					j += 1
					start := j
					for j < len(text) && is_hex(text[j]) { j += 1 }
					if j > start && j < len(text) && text[j] == ';' {
						v, _ := strconv.parse_int(text[start:j], 16)
						cp = v
					}
				} else {
					start := j
					for j < len(text) && text[j] >= '0' && text[j] <= '9' { j += 1 }
					if j > start && j < len(text) && text[j] == ';' {
						v, _ := strconv.parse_int(text[start:j], 10)
						cp = v
					}
				}
				if cp >= 0 && cp <= 0x10FFFF {
					write_code_point_wtf8(&b, cp)
					changed = true
					i = j + 1
					continue
				}
			} else {
				start := j
				for j < len(text) && is_word_char(text[j]) { j += 1 }
				if j > start && j < len(text) && text[j] == ';' {
					if v, ok := jsx_entity(text[start:j]); ok {
						write_code_point_wtf8(&b, int(v))
						changed = true
						i = j + 1
						continue
					}
				}
			}
		}
		strings.write_byte(&b, text[i])
		i += 1
	}
	if !changed { return text, false }
	return strings.to_string(b), true
}

@(private = "file")
is_hex :: proc(c: u8) -> bool { return c >= '0' && c <= '9' || c >= 'a' && c <= 'f' || c >= 'A' && c <= 'F' }

@(private = "file")
is_word_char :: proc(c: u8) -> bool { return c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c == '_' }

@(private = "file")
get_tag_name :: proc(t: ^TJ, node: ^Node) -> ^Node {
	if node.kind == .Jsx_Element { return get_tag_name(t, node.data.(ast.Jsx_Element).opening) }
	tag_name := node.data.(ast.Jsx_Opening).tag_name
	if tag_name.kind == .Identifier && checker.is_intrinsic_jsx_name(ast.identifier_text(tag_name)) {
		return ef.create_string_literal(ast.identifier_text(tag_name))
	}
	if tag_name.kind == .Jsx_Namespaced_Name {
		d := tag_name.data.(ast.Pair)
		return ef.create_string_literal(strings.concatenate({ast.identifier_text(d.first), ":", ast.identifier_text(d.second)}))
	}
	return create_expression_from_entity_name(tag_name)
}

@(private = "file")
create_expression_from_entity_name :: proc(node: ^Node) -> ^Node {
	if node.kind == .Qualified_Name {
		q := node.data.(ast.Pair)
		left := create_expression_from_entity_name(q.first)
		right := ef.clone_node(q.second)
		ast.set_original_node(right, q.second)
		ef.set_text_range(right, q.second)
		right.parent = q.second.parent
		return ef.set_text_range(ef.create_property_access(left, right), node)
	}
	clone := ef.clone_node(node)
	ast.set_original_node(clone, node)
	ef.set_text_range(clone, node)
	clone.parent = node.parent
	return clone
}

@(private = "file")
get_attribute_name :: proc(name: ^Node) -> ^Node {
	if name.kind == .Identifier {
		text := ast.identifier_text(name)
		ok := len(text) > 0 && (text[0] >= 'a' && text[0] <= 'z' || text[0] >= 'A' && text[0] <= 'Z' || text[0] == '_')
		for i in 1 ..< len(text) {
			if !is_word_char(text[i]) { ok = false; break }
		}
		return ok ? name : ef.create_string_literal(text)
	}
	d := name.data.(ast.Pair)
	return ef.create_string_literal(strings.concatenate({ast.identifier_text(d.first), ":", ast.identifier_text(d.second)}))
}

@(private = "file")
visit_jsx_expression :: proc(t: ^TJ, node: ^Node) -> ^Node {
	d := node.data.(ast.Pair)
	expression := visit_node(d.second, vj(t))
	if d.first != nil { return ef.create_spread_element(expression) }
	return expression
}
