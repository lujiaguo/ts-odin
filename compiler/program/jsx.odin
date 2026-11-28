package program

// TS getJSXImplicitImportBase / getJSXRuntimeImport.

import "core:strings"

import "../ast"
import "../core"

// get_jsx_implicit_import_base: the automatic-runtime import source, if any.
get_jsx_implicit_import_base :: proc(options: ^core.Compiler_Options, file: ^ast.Source_File) -> (string, bool) {
	import_source_pragma, has_import_source_pragma := "", false
	runtime_pragma, has_runtime_pragma := "", false
	if file != nil {
		import_source_pragma, has_import_source_pragma = file.jsx_pragmas[.Jsx_Import_Source].?
		runtime_pragma, has_runtime_pragma = file.jsx_pragmas[.Jsx_Runtime].?
	}
	if has_runtime_pragma && runtime_pragma == "classic" { return "", false }
	jsx := options.jsx.? or_else .None
	option_source, has_option_source := options.jsx_import_source.?
	if jsx == .React_JSX || jsx == .React_JSXDev || has_option_source && option_source != "" || has_import_source_pragma ||
	   has_runtime_pragma && runtime_pragma == "automatic" {
		if has_import_source_pragma && import_source_pragma != "" { return import_source_pragma, true }
		if has_option_source && option_source != "" { return option_source, true }
		return "react", true
	}
	return "", false
}

get_jsx_runtime_import :: proc(base: string, options: ^core.Compiler_Options) -> string {
	jsx := options.jsx.? or_else .None
	return strings.concatenate({base, jsx == .React_JSXDev ? "/jsx-dev-runtime" : "/jsx-runtime"})
}

