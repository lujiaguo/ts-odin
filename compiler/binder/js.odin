package binder

// JavaScript assignment declarations: CommonJS exports, `this.x = ...`,
// prototype assignments and expando properties (`f.x = ...`, also in TS).

import "../ast"

@(private)
set_common_js_module_indicator :: proc(b: ^Binder, node: ^Node) -> bool {
	// a forced (format-implied) indicator is TS `true`, which still allows CommonJS
	if b.file.external_module_indicator != nil && b.file.external_module_indicator != b.file.root { return false }
	if b.file.common_js_module_indicator == nil {
		b.file.common_js_module_indicator = node
		bind_source_file_as_external_module(b)
	}
	return true
}

Entity_Name_Action :: #type proc(b: ^Binder, e: ^Node, symbol: ^Symbol, parent: ^Symbol, user: rawptr) -> ^Symbol

@(private)
for_each_identifier_in_entity_name :: proc(b: ^Binder, e: ^Node, parent: ^Symbol, action: Entity_Name_Action, user: rawptr) -> ^Symbol {
	if is_exports_or_module_exports_or_alias(b.file, e) {
		return b.file.root.symbol
	}
	if e.kind == .Identifier {
		return action(b, e, lookup_symbol_for_property_access(b, e, b.container), parent, user)
	}
	s := for_each_identifier_in_entity_name(b, e.data.(ast.Access).expression, parent, action, user)
	name := e.kind == .Property_Access_Expression ? e.data.(ast.Access).name : e.data.(ast.Access).name
	member: ^Symbol
	if s != nil && s.exports != nil {
		if n, ok := ast.get_element_or_property_access_name(e, b.allocator); ok { member = ast.symbol_table_get(s.exports, n) }
	}
	return action(b, name, member, s, user)
}

@(private)
add_module_assignment_action :: proc(b: ^Binder, id: ^Node, symbol: ^Symbol, parent: ^Symbol, user: rawptr) -> ^Symbol {
	if symbol != nil { add_declaration_to_symbol(b, symbol, id, {.Value_Module, .Namespace_Module, .Assignment}) }
	return symbol
}

@(private)
bind_object_define_property_export :: proc(b: ^Binder, node: ^Node) {
	if !set_common_js_module_indicator(b, node) { return }
	symbol := for_each_identifier_in_entity_name(b, node.data.(ast.Call).arguments.nodes[0], nil, add_module_assignment_action, nil)
	if symbol != nil {
		declare_symbol(b, symbol.exports, symbol, node, {.Property, .Export_Value}, {})
	}
}

@(private)
bind_exports_property_assignment :: proc(b: ^Binder, node: ^Node) {
	// When we create a property via 'exports.foo = bar', the 'exports.foo' property access
	// expression is the declaration
	if !set_common_js_module_indicator(b, node) { return }
	d := node.data.(ast.Binary)
	lhs_expr := d.left.data.(ast.Access).expression
	symbol := for_each_identifier_in_entity_name(b, lhs_expr, nil, add_module_assignment_action, nil)
	if symbol != nil {
		is_alias := ast.is_aliasable_expression(d.right) && (ast.is_exports_identifier(lhs_expr) || ast.is_module_exports_access_expression(lhs_expr))
		flags := is_alias ? Symbol_Flags{.Alias} : Symbol_Flags{.Property, .Export_Value}
		d.left.parent = node
		declare_symbol(b, symbol.exports, symbol, d.left, flags, {})
	}
}

@(private)
bind_module_exports_assignment :: proc(b: ^Binder, node: ^Node) {
	// A common practice in node modules is to set 'export = module.exports = {}', this ensures that 'exports'
	// is still pointing to 'module.exports'.
	if !set_common_js_module_indicator(b, node) { return }
	d := node.data.(ast.Binary)
	assigned_expression := ast.get_right_most_assigned_expression(d.right)
	if ast.is_empty_object_literal(assigned_expression) ||
	   b.container == b.file.root && is_exports_or_module_exports_or_alias(b.file, assigned_expression) {
		return
	}
	if assigned_expression.kind == .Object_Literal_Expression {
		props := ast.list_of(assigned_expression).nodes
		all_shorthand := true
		for p in props { if p.kind != .Shorthand_Property_Assignment { all_shorthand = false; break } }
		if all_shorthand {
			fs := b.file.root.symbol
			for p in props { declare_symbol(b, fs.exports, fs, p, {.Alias, .Assignment}, {}) }
			return
		}
	}
	// 'module.exports = expr' assignment
	flags := ast.export_assignment_is_alias(node) ? Symbol_Flags{.Alias} : Symbol_Flags{.Property, .Export_Value, .Value_Module}
	fs := b.file.root.symbol
	symbol := declare_symbol(b, fs.exports, fs, node, flags + {.Assignment}, {})
	ast.set_value_declaration(symbol, node)
}

@(private)
bind_this_property_assignment :: proc(b: ^Binder, node: ^Node) {
	// private identifiers *must* be declared (even in JS files)
	if node.kind == .Binary_Expression {
		l := node.data.(ast.Binary).left
		if l.kind == .Property_Access_Expression && l.data.(ast.Access).name.kind == .Private_Identifier { return }
	} else if node.kind == .Property_Access_Expression && node.data.(ast.Access).name.kind == .Private_Identifier {
		return
	}
	this_container := ast.get_this_container(node, false, false)
	#partial switch this_container.kind {
	case .Function_Declaration, .Function_Expression:
		constructor_symbol := this_container.symbol
		// For `f.prototype.m = function() { this.x = 0; }`, `this.x = 0` should modify `f`'s members, not the function expression.
		tp := this_container.parent
		if tp.kind == .Binary_Expression && tp.data.(ast.Binary).operator_token.kind == .Equals_Token {
			l := tp.data.(ast.Binary).left
			if ast.is_bindable_static_access_expression(l) && ast.is_prototype_access(l.data.(ast.Access).expression) {
				constructor_symbol = lookup_symbol_for_property_access(b, l.data.(ast.Access).expression.data.(ast.Access).expression, b.this_parent_container)
			}
		}
		if constructor_symbol != nil && constructor_symbol.value_declaration != nil {
			// Declare a 'member' if the container is an ES5 class or ES6 constructor
			if constructor_symbol.members == nil { constructor_symbol.members = table(b) }
			if ast.has_dynamic_name(node) {
				bind_dynamically_named_this_property_assignment(b, node, constructor_symbol, constructor_symbol.members)
			} else {
				declare_symbol(b, constructor_symbol.members, constructor_symbol, node, {.Property, .Assignment}, Symbol_Flags{}) // PropertyExcludes & ~Property; Odin folds `EMPTY - {.Property}` to {.Property}
			}
			add_declaration_to_symbol(b, constructor_symbol, constructor_symbol.value_declaration, {.Class})
		}
	case .Constructor, .Property_Declaration, .Method_Declaration, .Get_Accessor, .Set_Accessor, .Class_Static_Block_Declaration:
		// this.foo assignment in a JavaScript class; bind this property to the containing class
		containing_class := this_container.parent
		symbol_table := ast.is_static(this_container) ? containing_class.symbol.exports : containing_class.symbol.members
		if ast.has_dynamic_name(node) {
			bind_dynamically_named_this_property_assignment(b, node, containing_class.symbol, symbol_table)
		} else {
			declare_symbol(b, symbol_table, containing_class.symbol, node, {.Property, .Assignment}, {}, true)
		}
	case .Source_File:
		// this.property = assignment in a source file -- declare symbol in exports for a module, in locals for a script
		if ast.has_dynamic_name(node) { break }
		if b.file.common_js_module_indicator != nil {
			fs := this_container.symbol
			declare_symbol(b, fs.exports, fs, node, {.Property, .Export_Value}, {})
		} else {
			declare_symbol_and_add_to_symbol_table(b, node, {.Function_Scoped_Variable}, ast.FUNCTION_SCOPED_VARIABLE_EXCLUDES)
		}
	}
}

@(private)
bind_dynamically_named_this_property_assignment :: proc(b: ^Binder, node: ^Node, symbol: ^Symbol, symbol_table: ^Symbol_Table) {
	declare_symbol(b, symbol_table, symbol, node, {.Property}, {}, true, true)
	add_late_bound_assignment_declaration_to_symbol(b, node, symbol)
}

@(private)
add_late_bound_assignment_declaration_to_symbol :: proc(b: ^Binder, node: ^Node, symbol: ^Symbol) {
	if symbol == nil { return }
	if symbol.assignment_declaration_members == nil {
		symbol.assignment_declaration_members = new(map[u32]^Node, b.allocator)
		symbol.assignment_declaration_members^ = make(map[u32]^Node, b.allocator)
	}
	symbol.assignment_declaration_members[get_node_id(node)] = node
}

@(private)
bind_prototype_assignment :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Binary)
	d.left.parent = node
	d.right.parent = node
	bind_property_assignment(b, d.left.data.(ast.Access).expression, d.left, false, true)
}

@(private)
bind_object_define_prototype_property :: proc(b: ^Binder, node: ^Node) {
	arg0 := node.data.(ast.Call).arguments.nodes[0]
	namespace_symbol := lookup_symbol_for_property_access(b, arg0.data.(ast.Access).expression, b.container)
	if namespace_symbol != nil && namespace_symbol.value_declaration != nil {
		// Ensure the namespace symbol becomes class-like
		add_declaration_to_symbol(b, namespace_symbol, namespace_symbol.value_declaration, {.Class})
	}
	bind_potentially_new_expando_member_to_namespace(b, node, namespace_symbol, true)
}

// For `x.prototype.y = z`, declare a member `y` on `x` if `x` is a function or class, or not declared.
@(private)
bind_prototype_property_assignment :: proc(b: ^Binder, lhs: ^Node, parent: ^Node) {
	class_prototype := lhs.data.(ast.Access).expression
	constructor_function := class_prototype.data.(ast.Access).expression
	constructor_function.parent = class_prototype
	class_prototype.parent = lhs
	lhs.parent = parent
	bind_property_assignment(b, constructor_function, lhs, true, true)
}

@(private)
bind_object_define_property_assignment :: proc(b: ^Binder, node: ^Node) {
	arg0 := node.data.(ast.Call).arguments.nodes[0]
	namespace_symbol := lookup_symbol_for_property_access(b, arg0, b.container)
	is_toplevel := node.parent.parent.kind == .Source_File
	namespace_symbol = bind_potentially_missing_namespaces(b, namespace_symbol, arg0, is_toplevel, false, false)
	bind_potentially_new_expando_member_to_namespace(b, node, namespace_symbol, false)
}

@(private)
is_function_symbol :: proc(symbol: ^Symbol) -> bool {
	if symbol == nil || symbol.value_declaration == nil { return false }
	decl := symbol.value_declaration
	if decl.kind == .Function_Declaration { return true }
	if decl.kind == .Variable_Declaration {
		init := decl.data.(ast.Variable_Like).initializer
		return init != nil && ast.is_function_like(init)
	}
	return false
}

@(private)
bind_special_property_assignment :: proc(b: ^Binder, node: ^Node) {
	d := node.data.(ast.Binary)
	lhs_expr := d.left.data.(ast.Access).expression
	// Class declarations in Typescript do not allow property declarations
	parent_symbol := lookup_symbol_for_property_access(b, lhs_expr, b.block_scope_container)
	if parent_symbol == nil { parent_symbol = lookup_symbol_for_property_access(b, lhs_expr, b.container) }
	if !ast.is_in_js_file(node) && !is_function_symbol(parent_symbol) { return }
	root_expr := ast.get_leftmost_access_expression(d.left)
	if root_expr.kind == .Identifier {
		if s := lookup_symbol_for_name(b.file, b.container, escaped_text(b, root_expr)); s != nil && .Alias in s.flags { return }
	}
	// Fix up parent pointers since we're going to use these nodes before we bind into them
	d.left.parent = node
	d.right.parent = node
	if lhs_expr.kind == .Identifier && b.container == b.file.root && is_exports_or_module_exports_or_alias(b.file, lhs_expr) {
		// This can be an alias for the 'exports' or 'module.exports' names, e.g.
		//    var util = module.exports;
		//    util.property = function ...
		bind_exports_property_assignment(b, node)
	} else if ast.has_dynamic_name(node) {
		bind_anonymous_declaration(b, node, {.Property, .Assignment}, ast.NAME_COMPUTED)
		sym := bind_potentially_missing_namespaces(b, parent_symbol, lhs_expr, is_top_level_namespace_assignment(d.left), false, false)
		add_late_bound_assignment_declaration_to_symbol(b, node, sym)
	} else {
		bind_static_property_assignment(b, d.left)
	}
}

// For nodes like `x.y = z`, declare a member 'y' on 'x' if x is a function (or IIFE) or class or {}, or not declared.
@(private)
bind_static_property_assignment :: proc(b: ^Binder, node: ^Node) {
	e := node.data.(ast.Access).expression
	e.parent = node
	bind_property_assignment(b, e, node, false, false)
}

@(private)
declare_missing_namespace_action :: proc(b: ^Binder, id: ^Node, symbol: ^Symbol, parent: ^Symbol, user: rawptr) -> ^Symbol {
	flags := Symbol_Flags{.Value_Module, .Namespace_Module, .Assignment}
	if symbol != nil {
		add_declaration_to_symbol(b, symbol, id, flags)
		return symbol
	}
	tbl: ^Symbol_Table
	if parent != nil {
		tbl = parent.exports
	} else {
		if b.file.js_global_augmentations == nil { b.file.js_global_augmentations = table(b) }
		tbl = b.file.js_global_augmentations
	}
	return declare_symbol(b, tbl, parent, id, flags, ast.VALUE_MODULE_EXCLUDES - {.Assignment})
}

@(private)
bind_potentially_missing_namespaces :: proc(b: ^Binder, namespace_symbol: ^Symbol, entity_name: ^Node, is_toplevel, is_prototype_property, container_is_class: bool) -> ^Symbol {
	namespace_symbol := namespace_symbol
	if namespace_symbol != nil && .Alias in namespace_symbol.flags { return namespace_symbol }
	if is_toplevel && !is_prototype_property {
		// make symbols or add declarations for intermediate containers
		namespace_symbol = for_each_identifier_in_entity_name(b, entity_name, namespace_symbol, declare_missing_namespace_action, nil)
	}
	if container_is_class && namespace_symbol != nil && namespace_symbol.value_declaration != nil {
		add_declaration_to_symbol(b, namespace_symbol, namespace_symbol.value_declaration, {.Class})
	}
	return namespace_symbol
}

@(private)
get_expando_initializer :: proc(initializer: ^Node, is_prototype_assignment: bool) -> ^Node {
	if initializer.kind == .Call_Expression {
		e := ast.skip_parentheses(initializer.data.(ast.Call).expression)
		return e.kind == .Function_Expression || e.kind == .Arrow_Function ? initializer : nil
	}
	if initializer.kind == .Function_Expression || initializer.kind == .Class_Expression || initializer.kind == .Arrow_Function {
		return initializer
	}
	if initializer.kind == .Object_Literal_Expression && (ast.list_len(ast.list_of(initializer)) == 0 || is_prototype_assignment) {
		return initializer
	}
	return nil
}

@(private)
is_same_entity_name :: proc(name, initializer: ^Node) -> bool {
	if ast.is_property_name_literal(name) && ast.is_property_name_literal(initializer) {
		return ast.identifier_text(name) == ast.identifier_text(initializer)
	}
	if (name.kind == .Identifier || name.kind == .Private_Identifier) && ast.is_literal_like_access(initializer) {
		e := initializer.data.(ast.Access).expression
		t := ast.identifier_text(e)
		if e.kind == .This_Keyword || e.kind == .Identifier && (t == "window" || t == "self" || t == "global") {
			return is_same_entity_name(name, initializer.data.(ast.Access).name)
		}
	}
	if ast.is_literal_like_access(name) && ast.is_literal_like_access(initializer) {
		n1, _ := ast.get_element_or_property_access_name(name, context.temp_allocator)
		n2, _ := ast.get_element_or_property_access_name(initializer, context.temp_allocator)
		return n1 == n2 && is_same_entity_name(name.data.(ast.Access).expression, initializer.data.(ast.Access).expression)
	}
	return false
}

get_assigned_expando_initializer :: proc(node: ^Node) -> ^Node {
	if node != nil && node.parent != nil && node.parent.kind == .Binary_Expression {
		pd := node.parent.data.(ast.Binary)
		if pd.operator_token.kind == .Equals_Token {
			is_prototype_assignment := ast.is_prototype_access(pd.left)
			if e := get_expando_initializer(pd.right, is_prototype_assignment); e != nil { return e }
			// defaulted: Lhs = Lhs || ExpandoInitializer
			if pd.right.kind == .Binary_Expression {
				rd := pd.right.data.(ast.Binary)
				if rd.operator_token.kind == .Bar_Bar_Token || rd.operator_token.kind == .Question_Question_Token {
					if e := get_expando_initializer(rd.right, is_prototype_assignment); e != nil && is_same_entity_name(pd.left, rd.left) {
						return e
					}
				}
			}
			return nil
		}
	}
	if node != nil && node.kind == .Call_Expression && ast.is_bindable_object_define_property_call(node) {
		args := node.data.(ast.Call).arguments.nodes
		is_proto := ast.identifier_text(args[1]) == "prototype"
		if args[2].kind == .Object_Literal_Expression {
			for p in ast.list_of(args[2]).nodes {
				if p.kind == .Property_Assignment {
					pd := p.data.(ast.Variable_Like)
					if pd.name.kind == .Identifier && ast.identifier_text(pd.name) == "value" && pd.initializer != nil {
						if e := get_expando_initializer(pd.initializer, is_proto); e != nil { return e }
					}
				}
			}
		}
	}
	return nil
}

@(private)
bind_potentially_new_expando_member_to_namespace :: proc(b: ^Binder, declaration: ^Node, namespace_symbol: ^Symbol, is_prototype_property: bool) {
	if namespace_symbol == nil || !is_expando_symbol(namespace_symbol) { return }
	// Set up the members collection if it doesn't exist already
	symbol_table: ^Symbol_Table
	if is_prototype_property {
		if namespace_symbol.members == nil { namespace_symbol.members = table(b) }
		symbol_table = namespace_symbol.members
	} else {
		if namespace_symbol.exports == nil { namespace_symbol.exports = table(b) }
		symbol_table = namespace_symbol.exports
	}
	includes, excludes: Symbol_Flags
	init := get_assigned_expando_initializer(declaration)
	if init != nil && ast.is_function_like_declaration_kind(init.kind) {
		// Method-like
		includes = {.Method}
		excludes = ast.METHOD_EXCLUDES
	} else if declaration.kind == .Call_Expression && ast.is_bindable_object_define_property_call(declaration) {
		// Maybe accessor-like
		desc := declaration.data.(ast.Call).arguments.nodes[2]
		has_prop :: proc(desc: ^Node, name: string) -> bool {
			if desc.kind != .Object_Literal_Expression { return false }
			for p in ast.list_of(desc).nodes {
				id := ast.get_name_of_declaration(p)
				if id != nil && id.kind == .Identifier && ast.identifier_text(id) == name { return true }
			}
			return false
		}
		if has_prop(desc, "set") {
			includes += {.Set_Accessor, .Property}
			excludes += ast.SET_ACCESSOR_EXCLUDES
		}
		if has_prop(desc, "get") {
			includes += {.Get_Accessor, .Property}
			excludes += ast.GET_ACCESSOR_EXCLUDES
		}
	}
	if includes == {} {
		includes = {.Property}
		excludes = ast.PROPERTY_EXCLUDES
	}
	declare_symbol(b, symbol_table, namespace_symbol, declaration, includes + {.Assignment}, excludes - {.Assignment})
}

@(private)
get_parent_of_binary_expression :: proc(expr: ^Node) -> ^Node {
	expr := expr
	for expr.parent.kind == .Binary_Expression { expr = expr.parent }
	return expr.parent
}

@(private)
is_top_level_namespace_assignment :: proc(property_access: ^Node) -> bool {
	if property_access.parent.kind == .Binary_Expression {
		return get_parent_of_binary_expression(property_access.parent).parent.kind == .Source_File
	}
	return property_access.parent.parent.kind == .Source_File
}

@(private)
bind_property_assignment :: proc(b: ^Binder, name: ^Node, property_access: ^Node, is_prototype_property, container_is_class: bool) {
	namespace_symbol := lookup_symbol_for_property_access(b, name, b.block_scope_container)
	if namespace_symbol == nil { namespace_symbol = lookup_symbol_for_property_access(b, name, b.container) }
	is_toplevel := is_top_level_namespace_assignment(property_access)
	namespace_symbol = bind_potentially_missing_namespaces(b, namespace_symbol, property_access.data.(ast.Access).expression, is_toplevel, is_prototype_property, container_is_class)
	bind_potentially_new_expando_member_to_namespace(b, property_access, namespace_symbol, is_prototype_property)
}

// JavaScript expando values are functions, classes, namespaces and
// variables initialized with function/class expressions or object literals.
@(private)
is_expando_symbol :: proc(symbol: ^Symbol) -> bool {
	if symbol.flags & {.Function, .Class, .Namespace_Module} != {} { return true }
	node := symbol.value_declaration
	if node != nil && node.kind == .Call_Expression {
		return get_assigned_expando_initializer(node) != nil
	}
	init: ^Node
	if node != nil {
		#partial switch node.kind {
		case .Variable_Declaration: init = node.data.(ast.Variable_Like).initializer
		case .Binary_Expression:    init = node.data.(ast.Binary).right
		case .Property_Access_Expression:
			if node.parent.kind == .Binary_Expression { init = node.parent.data.(ast.Binary).right }
		}
	}
	if init != nil { init = ast.get_right_most_assigned_expression(init) }
	if init != nil {
		target := node
		if node.kind == .Variable_Declaration { target = node.data.(ast.Variable_Like).name }
		else if node.kind == .Binary_Expression { target = node.data.(ast.Binary).left }
		is_prototype_assignment := ast.is_prototype_access(target)
		e := init
		if init.kind == .Binary_Expression {
			op := init.data.(ast.Binary).operator_token.kind
			if op == .Bar_Bar_Token || op == .Question_Question_Token { e = init.data.(ast.Binary).right }
		}
		return get_expando_initializer(e, is_prototype_assignment) != nil
	}
	return false
}

@(private)
lookup_symbol_for_property_access :: proc(b: ^Binder, node: ^Node, lookup_container: ^Node) -> ^Symbol {
	if node.kind == .Identifier {
		return lookup_symbol_for_name(b.file, lookup_container, escaped_text(b, node))
	}
	if !ast.is_access_expression(node) { return nil }
	symbol := lookup_symbol_for_property_access(b, node.data.(ast.Access).expression, b.container)
	if symbol == nil || symbol.exports == nil { return nil }
	name, ok := ast.get_element_or_property_access_name(node, b.allocator)
	if !ok { return nil }
	return ast.symbol_table_get(symbol.exports, name)
}

@(private)
bind_call_expression :: proc(b: ^Binder, node: ^Node) {
	// We're only inspecting call expressions to detect CommonJS modules, so we can skip
	// this check if we've already seen the module indicator
	if b.file.common_js_module_indicator == nil && ast.is_require_call(node, false) {
		set_common_js_module_indicator(b, node)
	}
}

is_exports_or_module_exports_or_alias :: proc(file: ^ast.Source_File, node: ^Node) -> bool {
	queue := make([dynamic]^Node, 0, 4, context.temp_allocator)
	append(&queue, node)
	head := 0
	i := 0
	for head < len(queue) && i < 100 {
		i += 1
		n := queue[head]
		head += 1
		if ast.is_exports_identifier(n) || ast.is_module_exports_access_expression(n) { return true }
		if n.kind == .Identifier {
			name := ast.escape_leading_underscores(ast.identifier_text(n), context.temp_allocator)
			symbol := lookup_symbol_for_name(file, file.root, name)
			if symbol != nil && symbol.value_declaration != nil && symbol.value_declaration.kind == .Variable_Declaration {
				init := symbol.value_declaration.data.(ast.Variable_Like).initializer
				if init != nil {
					append(&queue, init)
					if ast.is_assignment_expression(init, true) {
						append(&queue, init.data.(ast.Binary).left)
						append(&queue, init.data.(ast.Binary).right)
					}
				}
			}
		}
	}
	return false
}
