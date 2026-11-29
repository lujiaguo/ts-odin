package binder

// JSDoc binding (binder.ts): typedef/callback/enum type aliases, @import
// tags, JSDoc type literals and signatures, template type parameters.

import "../ast"

// bind_jsdoc: TS bindJSDoc. JSDoc nodes only exist in JS files.
@(private)
bind_jsdoc :: proc(b: ^Binder, node: ^Node) {
	if len(node.jsdoc) == 0 || !ast.is_in_js_file(node) { return }
	for j in node.jsdoc { bind(b, j) }
}

@(private)
bind_jsdoc_type_alias :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.JSDoc_Tag)
	bind(b, d.tag_name)
	if node.kind != .JSDoc_Enum_Tag && d.full_name != nil {
		// don't bind the type name yet; that's delayed until delayed_bind_jsdoc_typedef_tag
		d.full_name.parent = node
		ast.set_parent_pointers(d.full_name)
	}
}

@(private)
bind_jsdoc_import_tag :: proc(b: ^Binder, node: ^Node) {
	// don't bind the import clause yet; that's delayed until bind_jsdoc_imports
	d := node.data.(ast.JSDoc_Tag)
	bind(b, d.tag_name)
	bind(b, d.module_specifier)
	bind(b, d.attributes)
}

@(private)
bind_jsdoc_class_tag :: proc(b: ^Binder, node: ^Node) {
	bind_each_child(b, node)
	host := ast.get_host_signature_from_jsdoc(node)
	if host != nil && host.kind != .Method_Declaration && host.symbol != nil {
		add_declaration_to_symbol(b, host.symbol, host, {.Class})
	}
}

// bind_jsdoc_worker: the JSDoc cases of TS bindWorker. Returns true when
// the node was handled.
@(private)
bind_jsdoc_worker :: proc(b: ^Binder, node: ^Node) -> bool {
	#partial switch node.kind {
	case .JSDoc_Signature:
		bind_function_or_constructor_type(b, node)
	case .JSDoc_Type_Literal:
		bind_anonymous_declaration(b, node, {.Type_Literal}, ast.NAME_TYPE)
	case .JSDoc_Class_Tag:
		bind_jsdoc_class_tag(b, node)
	case .JSDoc_Parameter_Tag:
		if node.parent.kind == .JSDoc_Signature {
			bind_jsdoc_parameter(b, node)
			return true
		}
		if node.parent.kind != .JSDoc_Type_Literal { return true }
		bind_jsdoc_property_tag(b, node)
	case .JSDoc_Property_Tag:
		bind_jsdoc_property_tag(b, node)
	case .JSDoc_Typedef_Tag, .JSDoc_Callback_Tag, .JSDoc_Enum_Tag:
		append(&b.delayed_type_aliases, node)
	case .JSDoc_Overload_Tag:
		bind(b, node.data.(ast.JSDoc_Tag).type_expression)
	case .JSDoc_Import_Tag:
		append(&b.jsdoc_imports, node)
	case:
		return false
	}
	return true
}

@(private)
bind_jsdoc_property_tag :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.JSDoc_Tag)
	optional := d.is_bracketed
	if t := ast.type_of_type_expression(d.type_expression); t != nil && t.kind == .JSDoc_Optional_Type { optional = true }
	flags := Symbol_Flags{.Property}
	if optional { flags += {.Optional} }
	declare_symbol_and_add_to_symbol_table(b, node, flags, ast.PROPERTY_EXCLUDES)
}

@(private)
bind_jsdoc_parameter :: proc(b: ^Binder, node: ^Node) {
	if b.container.kind != .JSDoc_Signature { return }
	name := node.data.(ast.JSDoc_Tag).name
	if b.in_strict_mode && !(.Ambient in node.flags) {
		check_strict_mode_eval_or_arguments(b, node, name)
	}
	declare_symbol_and_add_to_symbol_table(b, node, {.Function_Scoped_Variable}, ast.PARAMETER_EXCLUDES)
}

// bind_jsdoc_template_type_parameter: a type parameter of a @template tag
// goes into the locals of the declaration it belongs to.
@(private)
bind_jsdoc_template_type_parameter :: proc(b: ^Binder, node: ^Node) {
	container := ast.get_effective_container_for_jsdoc_template_tag(node.parent)
	if container != nil {
		if container.locals == nil { container.locals = table(b) }
		declare_symbol(b, container.locals, nil, node, {.Type_Parameter}, ast.TYPE_PARAMETER_EXCLUDES)
	} else {
		declare_symbol_and_add_to_symbol_table(b, node, {.Type_Parameter}, ast.TYPE_PARAMETER_EXCLUDES)
	}
}

@(private)
get_enclosing_container :: proc(node: ^Node) -> ^Node {
	for n := node.parent; n != nil; n = n.parent {
		if .Is_Container in get_container_flags(n) { return n }
	}
	return nil
}

@(private)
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

@(private)
get_enclosing_block_scope_container :: proc(node: ^Node) -> ^Node {
	for n := node.parent; n != nil; n = n.parent {
		if is_block_scope(n, n.parent) { return n }
	}
	return nil
}

// delayed_bind_jsdoc_typedef_tag: TS delayedBindJSDocTypedefTag.
@(private)
delayed_bind_jsdoc_typedef_tag :: proc(b: ^Binder) {
	if len(b.delayed_type_aliases) == 0 { return }
	save_container := b.container
	save_last_container := b.last_container
	save_block_scope_container := b.block_scope_container
	save_parent := b.parent
	save_current_flow := b.current_flow
	for type_alias in b.delayed_type_aliases {
		d := type_alias.data.(ast.JSDoc_Tag)
		host := type_alias.parent.parent
		b.container = get_enclosing_container(host)
		if b.container == nil { b.container = b.file.root }
		b.block_scope_container = get_enclosing_block_scope_container(host)
		if b.block_scope_container == nil { b.block_scope_container = b.file.root }
		b.current_flow = create_flow_node(b, {.Start}, nil, nil)
		b.parent = type_alias
		bind(b, d.type_expression)
		decl_name := ast.get_name_of_declaration(type_alias)
		if (type_alias.kind == .JSDoc_Enum_Tag || d.full_name == nil) && decl_name != nil && decl_name.parent != nil &&
		   ast.is_property_access_entity_name_expression(decl_name.parent) {
			// typedef anchored to an A.B.C assignment - we need to bind into B's namespace under name C
			pa := decl_name.parent
			is_top_level := is_top_level_namespace_assignment(pa)
			if is_top_level {
				is_prototype := false
				for n := decl_name; n != nil; n = n.parent {
					if n.kind == .Property_Access_Expression && ast.identifier_text(n.data.(ast.Access).name) == "prototype" {
						is_prototype = true
						break
					}
				}
				bind_potentially_missing_namespaces(b, b.file.root.symbol, pa, is_top_level, is_prototype, false)
				old_container := b.container
				expression := pa.data.(ast.Access).expression
				#partial switch ast.get_assignment_declaration_property_access_kind(pa) {
				case .Exports_Property, .Module_Exports:
					b.container = ast.is_external_or_common_js_module(b.file) ? b.file.root : nil
				case .This_Property:
					b.container = expression
				case .Prototype_Property:
					b.container = expression.data.(ast.Access).name
				case .Property:
					if is_exports_or_module_exports_or_alias(b.file, expression) {
						b.container = b.file.root
					} else if expression.kind == .Property_Access_Expression {
						b.container = expression.data.(ast.Access).name
					} else {
						b.container = expression
					}
				}
				if b.container != nil && b.container.symbol != nil {
					declare_module_member(b, type_alias, {.Type_Alias}, ast.TYPE_ALIAS_EXCLUDES)
				}
				b.container = old_container
			}
		} else if type_alias.kind == .JSDoc_Enum_Tag || d.full_name == nil || d.full_name.kind == .Identifier {
			b.parent = type_alias.parent
			bind_block_scoped_declaration(b, type_alias, {.Type_Alias}, ast.TYPE_ALIAS_EXCLUDES)
		} else {
			bind(b, d.full_name)
		}
	}
	b.container = save_container
	b.last_container = save_last_container
	b.block_scope_container = save_block_scope_container
	b.parent = save_parent
	b.current_flow = save_current_flow
}

// bind_jsdoc_imports: TS bindJSDocImports.
@(private)
bind_jsdoc_imports :: proc(b: ^Binder) {
	if len(b.jsdoc_imports) == 0 { return }
	save_container := b.container
	save_last_container := b.last_container
	save_block_scope_container := b.block_scope_container
	save_parent := b.parent
	save_current_flow := b.current_flow
	for tag in b.jsdoc_imports {
		host := ast.get_jsdoc_host(tag)
		enclosing_container := host != nil ? get_enclosing_container(host) : nil
		enclosing_block := host != nil ? get_enclosing_block_scope_container(host) : nil
		b.container = enclosing_container != nil ? enclosing_container : b.file.root
		b.block_scope_container = enclosing_block != nil ? enclosing_block : b.file.root
		b.current_flow = create_flow_node(b, {.Start}, nil, nil)
		b.parent = tag
		bind(b, tag.data.(ast.JSDoc_Tag).import_clause)
	}
	b.container = save_container
	b.last_container = save_last_container
	b.block_scope_container = save_block_scope_container
	b.parent = save_parent
	b.current_flow = save_current_flow
}
