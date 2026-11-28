package transformers

// The emit transformer pipeline (TS transformer.ts getTransformers).

import "../ast"
import "../checker"
import "../core"

Pipeline :: struct {
	ctx: ^Context,
	ts:  ^TS_Transformer,
	esm: ^ESM_Transformer,
}

pipeline_create :: proc(options: ^core.Compiler_Options, resolver: ^checker.Checker) -> ^Pipeline {
	p := new(Pipeline)
	p.ctx = context_make(options, resolver)
	p.ts = transform_type_script_create(p.ctx)
	#partial switch p.ctx.module_kind {
	case .ESNext, .ES2022, .ES2020, .ES2015, .Preserve, .Node16, .Node18, .Node20, .NodeNext:
		p.esm = transform_ecmascript_module_create(p.ctx)
	}
	return p
}

pipeline_transform :: proc(p: ^Pipeline, sf: ^ast.Source_File) -> ^Node {
	node := transform_type_script_source_file(p.ts, sf.root)
	if p.esm != nil { node = transform_ecmascript_module_source_file(p.esm, node) }
	return node
}
