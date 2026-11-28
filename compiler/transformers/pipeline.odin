package transformers

// The emit transformer pipeline (TS transformer.ts getTransformers).

import "core:strings"
import "../ast"
import "../checker"
import "../core"

Pipeline :: struct {
	ctx: ^Context,
	ts:  ^TS_Transformer,
	esm: ^ESM_Transformer,
	cjs: ^CJS_Transformer,
}

pipeline_create :: proc(options: ^core.Compiler_Options, resolver: ^checker.Checker) -> ^Pipeline {
	p := new(Pipeline)
	p.ctx = context_make(options, resolver)
	p.ts = transform_type_script_create(p.ctx)
	#partial switch p.ctx.module_kind {
	case .ESNext, .ES2022, .ES2020, .ES2015, .Preserve:
		p.esm = transform_ecmascript_module_create(p.ctx)
	case .Node16, .Node18, .Node20, .NodeNext:
		// TS transformImpliedNodeFormatDependentModule
		p.esm = transform_ecmascript_module_create(p.ctx)
		p.cjs = transform_module_create(p.ctx)
	case:
		p.cjs = transform_module_create(p.ctx)
	}
	return p
}

// file_is_esm_format: approximates the implied node format (no package.json
// lookup): .mts/.mjs are ESM, everything else CommonJS.
file_is_esm_format :: proc(sf: ^ast.Source_File) -> bool {
	return strings.has_suffix(sf.file_name, ".mts") || strings.has_suffix(sf.file_name, ".mjs")
}

pipeline_transform :: proc(p: ^Pipeline, sf: ^ast.Source_File) -> ^Node {
	node := transform_type_script_source_file(p.ts, sf.root)
	if p.esm != nil && p.cjs != nil {
		if file_is_esm_format(sf) { return transform_ecmascript_module_source_file(p.esm, node) }
		return transform_module_source_file(p.cjs, node)
	}
	if p.esm != nil { node = transform_ecmascript_module_source_file(p.esm, node) }
	if p.cjs != nil { node = transform_module_source_file(p.cjs, node) }
	return node
}
