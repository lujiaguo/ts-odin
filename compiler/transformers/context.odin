package transformers

// Transformation context (TS transformer.ts transformNodes) and the chained
// substitution / emit-notification hooks the printer calls.

import "../ast"
import "../checker"
import "../core"
import ef "../emitter"

Node :: ast.Node
Kind :: ast.Kind
List :: ast.Node_List
Emit_Hint :: ef.Emit_Hint

Lexical_Environment_Flag :: enum u8 { In_Parameters, Variables_Hoisted_In_Parameters }
Lexical_Environment_Flags :: bit_set[Lexical_Environment_Flag; u8]

// Substitute_Hook: one transformer's onSubstituteNode; `prev` continues the
// chain (call ctx_substitute_prev(ctx, prev, hint, node)).
Substitute_Hook :: struct {
	fn:   proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node: ^Node) -> ^Node,
	user: rawptr,
}

// Emit_Hook: one transformer's onEmitNode; it must eventually call
// ctx_emit_prev(ctx, prev, printer, hint, node).
Emit_Hook :: struct {
	fn:   proc(user: rawptr, ctx: ^Context, prev: int, p: ^ef.Printer, hint: Emit_Hint, node: ^Node),
	user: rawptr,
}

Lexical_Environment :: struct {
	variable_declarations: [dynamic]^Node,
	function_declarations: [dynamic]^Node,
	statements:            [dynamic]^Node,
	flags:                 Lexical_Environment_Flags,
}

Context :: struct {
	options:  ^core.Compiler_Options,
	resolver: ^checker.Checker,
	target:   core.Script_Target,
	module_kind: core.Module_Kind,

	env:            Lexical_Environment,
	env_stack:      [dynamic]Lexical_Environment,
	env_suspended:  bool,
	block_scoped:   [dynamic]^Node,
	block_stack:    [dynamic][dynamic]^Node,
	block_depth:    int,
	emit_helpers:   [dynamic]^ast.Emit_Helper,

	substitution_enabled: map[Kind]bool,
	notification_enabled: map[Kind]bool,
	substitute_hooks: [dynamic]Substitute_Hook,
	emit_hooks:       [dynamic]Emit_Hook,
	initialized:      bool,
	diagnostics:      [dynamic]^checker.Diagnostic,
}

context_make :: proc(options: ^core.Compiler_Options, resolver: ^checker.Checker) -> ^Context {
	ctx := new(Context)
	ctx.options = options
	ctx.resolver = resolver
	ctx.target = core.get_emit_script_target(options)
	ctx.module_kind = core.get_emit_module_kind(options)
	return ctx
}

// ---------------------------------------------------------------------------
// Hooks

enable_substitution :: proc(ctx: ^Context, kind: Kind) { ctx.substitution_enabled[kind] = true }
enable_emit_notification :: proc(ctx: ^Context, kind: Kind) { ctx.notification_enabled[kind] = true }

is_substitution_enabled :: proc(ctx: ^Context, node: ^Node) -> bool {
	return ctx.substitution_enabled[node.kind] && .No_Substitution not_in ast.get_emit_flags(node)
}

is_emit_notification_enabled :: proc(ctx: ^Context, node: ^Node) -> bool {
	return ctx.notification_enabled[node.kind] || .Advise_On_Emit_Node in ast.get_emit_flags(node)
}

add_substitute_hook :: proc(ctx: ^Context, fn: proc(user: rawptr, ctx: ^Context, prev: int, hint: Emit_Hint, node: ^Node) -> ^Node, user: rawptr) {
	append(&ctx.substitute_hooks, Substitute_Hook{fn, user})
}

add_emit_hook :: proc(ctx: ^Context, fn: proc(user: rawptr, ctx: ^Context, prev: int, p: ^ef.Printer, hint: Emit_Hint, node: ^Node), user: rawptr) {
	append(&ctx.emit_hooks, Emit_Hook{fn, user})
}

// ctx_substitute_prev runs the hooks registered before hook `index`.
ctx_substitute_prev :: proc(ctx: ^Context, index: int, hint: Emit_Hint, node: ^Node) -> ^Node {
	if index <= 0 { return node }
	h := ctx.substitute_hooks[index - 1]
	return h.fn(h.user, ctx, index - 1, hint, node)
}

ctx_emit_prev :: proc(ctx: ^Context, index: int, p: ^ef.Printer, hint: Emit_Hint, node: ^Node) {
	if index <= 0 {
		ef.printer_emit_next(p, hint, node)
		return
	}
	h := ctx.emit_hooks[index - 1]
	h.fn(h.user, ctx, index - 1, p, hint, node)
}

// Print_Handlers callbacks for the printer.
@(private)
handler_substitute :: proc(user: rawptr, hint: Emit_Hint, node: ^Node) -> ^Node {
	ctx := cast(^Context)user
	if node == nil || !is_substitution_enabled(ctx, node) { return node }
	r := ctx_substitute_prev(ctx, len(ctx.substitute_hooks), hint, node)
	return r != nil ? r : node
}

@(private)
handler_on_emit_node :: proc(user: rawptr, p: ^ef.Printer, hint: Emit_Hint, node: ^Node) {
	ctx := cast(^Context)user
	ctx_emit_prev(ctx, len(ctx.emit_hooks), p, hint, node)
}

@(private)
handler_is_emit_notification_enabled :: proc(user: rawptr, node: ^Node) -> bool {
	return is_emit_notification_enabled(cast(^Context)user, node)
}

@(private = "file")
handler_has_recorded_external_helpers :: proc(user: rawptr, sf: ^ast.Source_File) -> bool {
	return sf.root != nil && has_recorded_external_helpers(sf.root)
}

print_handlers :: proc(ctx: ^Context) -> ef.Print_Handlers {
	return ef.Print_Handlers{
		user = ctx,
		on_emit_node = handler_on_emit_node,
		is_emit_notification_enabled = handler_is_emit_notification_enabled,
		substitute_node = handler_substitute,
		has_recorded_external_helpers = handler_has_recorded_external_helpers,
	}
}

// ---------------------------------------------------------------------------
// Lexical environment

hoist_variable_declaration :: proc(ctx: ^Context, name: ^Node) {
	decl := ast.set_emit_flags(ef.create_variable_declaration(name), {.No_Nested_Source_Maps})
	append(&ctx.env.variable_declarations, decl)
	if .In_Parameters in ctx.env.flags { ctx.env.flags += {.Variables_Hoisted_In_Parameters} }
}

hoist_function_declaration :: proc(ctx: ^Context, fn: ^Node) {
	ast.add_emit_flags(fn, {.Custom_Prologue})
	append(&ctx.env.function_declarations, fn)
}

add_initialization_statement :: proc(ctx: ^Context, node: ^Node) {
	ast.add_emit_flags(node, {.Custom_Prologue})
	append(&ctx.env.statements, node)
}

start_lexical_environment :: proc(ctx: ^Context) {
	assert(!ctx.env_suspended, "Lexical environment is suspended.")
	append(&ctx.env_stack, ctx.env)
	ctx.env = {}
}

suspend_lexical_environment :: proc(ctx: ^Context) {
	assert(!ctx.env_suspended, "Lexical environment is already suspended.")
	ctx.env_suspended = true
}

resume_lexical_environment :: proc(ctx: ^Context) {
	assert(ctx.env_suspended, "Lexical environment is not suspended.")
	ctx.env_suspended = false
}

end_lexical_environment :: proc(ctx: ^Context) -> [dynamic]^Node {
	assert(!ctx.env_suspended, "Lexical environment is suspended.")
	statements: [dynamic]^Node
	e := &ctx.env
	if len(e.variable_declarations) > 0 || len(e.function_declarations) > 0 || len(e.statements) > 0 {
		append(&statements, ..e.function_declarations[:])
		if len(e.variable_declarations) > 0 {
			stmt := ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list_of(e.variable_declarations)))
			ast.add_emit_flags(stmt, {.Custom_Prologue})
			append(&statements, stmt)
		}
		append(&statements, ..e.statements[:])
	}
	ctx.env = pop(&ctx.env_stack)
	return statements
}

set_lexical_environment_flags :: proc(ctx: ^Context, flags: Lexical_Environment_Flags, value: bool) {
	if value { ctx.env.flags += flags } else { ctx.env.flags -= flags }
}

get_lexical_environment_flags :: proc(ctx: ^Context) -> Lexical_Environment_Flags { return ctx.env.flags }

start_block_scope :: proc(ctx: ^Context) {
	append(&ctx.block_stack, ctx.block_scoped)
	ctx.block_scoped = nil
	ctx.block_depth += 1
}

end_block_scope :: proc(ctx: ^Context) -> [dynamic]^Node {
	statements: [dynamic]^Node
	if len(ctx.block_scoped) > 0 {
		decls := make([dynamic]^Node)
		for id in ctx.block_scoped { append(&decls, ef.create_variable_declaration(id)) }
		append(&statements, ef.create_variable_statement(nil, ef.create_variable_declaration_list(ef.list_of(decls), {.Let})))
	}
	ctx.block_scoped = pop(&ctx.block_stack)
	ctx.block_depth -= 1
	return statements
}

add_block_scoped_variable :: proc(ctx: ^Context, name: ^Node) {
	assert(ctx.block_depth > 0, "Cannot add a block scoped variable outside of an iteration body.")
	append(&ctx.block_scoped, name)
}

request_emit_helper :: proc(ctx: ^Context, helper: ^ast.Emit_Helper) {
	assert(!helper.scoped, "Cannot request a scoped emit helper.")
	for h in helper.dependencies { request_emit_helper(ctx, h) }
	append(&ctx.emit_helpers, helper)
}

read_emit_helpers :: proc(ctx: ^Context) -> [dynamic]^ast.Emit_Helper {
	h := ctx.emit_helpers
	ctx.emit_helpers = nil
	return h
}

// hoist_temp: a record callback for create_temp_variable.
hoist_temp :: proc(user: rawptr, name: ^Node) {
	hoist_variable_declaration(cast(^Context)user, name)
}

create_temp_variable :: proc(ctx: ^Context, hoist := true, reserved_in_nested_scopes := false) -> ^Node {
	return ef.create_temp_variable(hoist ? hoist_temp : nil, ctx, reserved_in_nested_scopes)
}
