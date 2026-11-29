package transformers

import "core:strings"
import "../ast"
import "../core"
import ef "../emitter"

// should_rewrite_module_specifier: TS shouldRewriteModuleSpecifier.
should_rewrite_module_specifier :: proc(specifier: string, options: ^core.Compiler_Options) -> bool {
	if !core.is_true(options.rewrite_relative_import_extensions) { return false }
	if !(strings.has_prefix(specifier, "./") || strings.has_prefix(specifier, "../") || specifier == "." || specifier == "..") { return false }
	for d in ([]string{".d.ts", ".d.mts", ".d.cts"}) { if strings.has_suffix(specifier, d) { return false } }
	// foo.d.json.ts and the like are declaration files too
	if strings.has_suffix(specifier, ".ts") {
		base := specifier[strings.last_index_byte(specifier, '/') + 1:]
		if strings.contains(base, ".d.") { return false }
	}
	for e in ([]string{".ts", ".tsx", ".mts", ".cts"}) { if strings.has_suffix(specifier, e) { return true } }
	return false
}

// rewrite_module_specifier: TS rewriteModuleSpecifier.
rewrite_module_specifier :: proc(node: ^Node, options: ^core.Compiler_Options) -> ^Node {
	if node == nil || node.kind != .String_Literal { return node }
	lit := node.data.(ast.Literal)
	if !should_rewrite_module_specifier(lit.text, options) { return node }
	text := lit.text
	updated := text
	pairs := [][2]string{{".mts", ".mjs"}, {".cts", ".cjs"}, {".tsx", ""}, {".ts", ".js"}}
	for pr in pairs {
		if strings.has_suffix(text, pr[0]) {
			out := pr[1]
			if pr[0] == ".tsx" { out = (options.jsx.? or_else .None) == .Preserve ? ".jsx" : ".js" }
			updated = strings.concatenate({text[:len(text) - len(pr[0])], out})
			break
		}
	}
	if updated == text { return node }
	n := ef.create_string_literal(updated, lit.single_quote)
	ast.set_original_node(ef.set_text_range(n, node), node)
	return n
}

create_rewrite_relative_import_extensions_helper :: proc(ctx: ^Context, expression: ^Node) -> ^Node {
	request_emit_helper(ctx, &REWRITE_RELATIVE_IMPORT_EXTENSIONS_HELPER)
	args := (ctx.options.jsx.? or_else .None) == .Preserve ? ef.lists(expression, ef.create_true()) : ef.list1(expression)
	return ef.create_call(get_unscoped_helper_name("__rewriteRelativeImportExtension"), nil, args)
}

// should_rewrite_or_shim_call: the calls TS collects into importsAndRequiresToRewriteOrShim.
should_rewrite_or_shim_call :: proc(node: ^Node, options: ^core.Compiler_Options) -> bool {
	if !core.is_true(options.rewrite_relative_import_extensions) { return false }
	args := node.data.(ast.Call).arguments
	if args == nil || len(args.nodes) == 0 { return false }
	arg := args.nodes[0]
	if arg.kind != .String_Literal && arg.kind != .No_Substitution_Template_Literal { return true }
	return should_rewrite_module_specifier(arg.data.(ast.Literal).text, options)
}

// rewrite_or_shim_argument: rewriteModuleSpecifier for a string, else the runtime helper.
rewrite_or_shim_argument :: proc(ctx: ^Context, arg: ^Node, options: ^core.Compiler_Options) -> ^Node {
	if arg.kind == .String_Literal { return rewrite_module_specifier(arg, options) }
	if arg.kind == .No_Substitution_Template_Literal { return arg }
	return create_rewrite_relative_import_extensions_helper(ctx, arg)
}
