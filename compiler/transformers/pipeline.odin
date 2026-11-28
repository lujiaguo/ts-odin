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
	es2017: ^ES2017_Transformer,
	es2018: ^ES2018_Transformer,
	class_fields: ^Class_Fields_Transformer,
	legacy: ^Legacy_Decorators_Transformer,
	esnext: ^ESNext_Transformer,
	esdec: ^ES_Decorators_Transformer,
	jsx: ^JSX_Transformer,
	es2015: ^ES2015_Transformer,
	generators: ^Generators_Transformer,
	system: ^System_Transformer,
}

pipeline_create :: proc(options: ^core.Compiler_Options, resolver: ^checker.Checker) -> ^Pipeline {
	p := new(Pipeline)
	p.ctx = context_make(options, resolver)
	p.ts = transform_type_script_create(p.ctx)
	if core.is_true(options.experimental_decorators) { p.legacy = transform_legacy_decorators_create(p.ctx) }
	if jsx := options.jsx.? or_else .None; jsx != .None && jsx != .Preserve && jsx != .React_Native { p.jsx = transform_jsx_create(p.ctx) }
	if p.ctx.target < .ESNext { p.esnext = transform_esnext_create(p.ctx) }
	if !core.is_true(options.experimental_decorators) && (p.ctx.target < .ESNext || !core.get_use_define_for_class_fields(options)) { p.esdec = transform_es_decorators_create(p.ctx) }
	p.class_fields = transform_class_fields_create(p.ctx)
	if p.ctx.target < .ES2018 { p.es2018 = transform_es2018_create(p.ctx) }
	if p.ctx.target < .ES2017 { p.es2017 = transform_es2017_create(p.ctx) }
	if p.ctx.target < .ES2015 {
		p.es2015 = transform_es2015_create(p.ctx)
		p.generators = transform_generators_create(p.ctx)
	}
	#partial switch p.ctx.module_kind {
	case .System:
		p.system = transform_system_module_create(p.ctx)
	case .Preserve:
		p.esm = transform_ecmascript_module_create(p.ctx)
	case .ESNext, .ES2022, .ES2020, .ES2015, .Node16, .Node18, .Node20, .NodeNext, .CommonJS:
		// TS transformImpliedNodeFormatDependentModule
		p.esm = transform_ecmascript_module_create(p.ctx)
		p.cjs = transform_module_create(p.ctx)
	case:
		p.cjs = transform_module_create(p.ctx)
	}
	return p
}

Implied_Format :: enum u8 { None, Common_JS, ES_Next }

// get_implied_node_format_for_file: TS getImpliedNodeFormatForFile (no
// package.json "type" lookup: extensionless formats default to CommonJS).
get_implied_node_format_for_file :: proc(sf: ^ast.Source_File, options: ^core.Compiler_Options) -> Implied_Format {
	n := sf.file_name
	if strings.has_suffix(n, ".mts") || strings.has_suffix(n, ".mjs") { return .ES_Next }
	if strings.has_suffix(n, ".cts") || strings.has_suffix(n, ".cjs") { return .Common_JS }
	#partial switch core.get_emit_module_resolution_kind(options) {
	case .Node16, .NodeNext:
		return .Common_JS
	}
	return .None
}

// get_emit_module_format_of_file: TS getEmitModuleFormatOfFileWorker.
get_emit_module_format_of_file :: proc(sf: ^ast.Source_File, options: ^core.Compiler_Options) -> core.Module_Kind {
	mk := core.get_emit_module_kind(options)
	implied := get_implied_node_format_for_file(sf, options)
	n := sf.file_name
	if mk >= .Node16 && mk <= .NodeNext {
		#partial switch implied {
		case .ES_Next: return .ESNext
		case .Common_JS: return .CommonJS
		}
		return mk
	}
	if implied == .Common_JS && (strings.has_suffix(n, ".cts") || strings.has_suffix(n, ".cjs")) { return .CommonJS }
	if implied == .ES_Next && (strings.has_suffix(n, ".mts") || strings.has_suffix(n, ".mjs")) { return .ESNext }
	return mk
}

file_is_esm_format :: proc(sf: ^ast.Source_File, options: ^core.Compiler_Options) -> bool {
	return get_emit_module_format_of_file(sf, options) >= .ES2015
}

pipeline_transform :: proc(p: ^Pipeline, sf: ^ast.Source_File) -> ^Node {
	node := transform_type_script_source_file(p.ts, sf.root)
	if p.legacy != nil { node = transform_legacy_decorators_source_file(p.legacy, node) }
	if p.jsx != nil { node = transform_jsx_source_file(p.jsx, node) }
	if p.esnext != nil { node = transform_esnext_source_file(p.esnext, node) }
	if p.esdec != nil { node = transform_es_decorators_source_file(p.esdec, node) }
	node = transform_class_fields_source_file(p.class_fields, node)
	target := p.ctx.target
	if target < .ES2021 { node = transform_es2021_source_file(p.ctx, node) }
	if target < .ES2020 { node = transform_es2020_source_file(p.ctx, node) }
	if target < .ES2019 { node = transform_es2019_source_file(p.ctx, node) }
	if p.es2018 != nil { node = transform_es2018_source_file(p.es2018, node) }
	if p.es2017 != nil { node = transform_es2017_source_file(p.es2017, node) }
	if target < .ES2016 { node = transform_es2016_source_file(p.ctx, node) }
	if p.es2015 != nil { node = transform_es2015_source_file(p.es2015, node) }
	if p.generators != nil { node = transform_generators_source_file(p.generators, node) }
	if p.system != nil { return transform_system_module_source_file(p.system, node) }
	if p.esm != nil && p.cjs != nil {
		esm := file_is_esm_format(sf, p.ctx.options)
		p.esm.inactive = !esm
		p.cjs.inactive = esm
		if esm { return transform_ecmascript_module_source_file(p.esm, node) }
		return transform_module_source_file(p.cjs, node)
	}
	if p.esm != nil { node = transform_ecmascript_module_source_file(p.esm, node) }
	if p.cjs != nil { node = transform_module_source_file(p.cjs, node) }
	return node
}
