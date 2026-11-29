package core

// Script_Target mirrors TypeScript's ScriptTarget.
Script_Target :: enum u8 {
	ES3    = 0,
	ES5    = 1,
	ES2015 = 2,
	ES2016 = 3,
	ES2017 = 4,
	ES2018 = 5,
	ES2019 = 6,
	ES2020 = 7,
	ES2021 = 8,
	ES2022 = 9,
	ES2023 = 10,
	ES2024 = 11,
	ESNext = 99,
	JSON   = 100,
}

// Module_Kind mirrors TypeScript's ModuleKind.
Module_Kind :: enum u8 {
	None     = 0,
	CommonJS = 1,
	AMD      = 2,
	UMD      = 3,
	System   = 4,
	ES2015   = 5,
	ES2020   = 6,
	ES2022   = 7,
	ESNext   = 99,
	Node16   = 100,
	Node18   = 101,
	Node20   = 102,
	NodeNext = 199,
	Preserve = 200,
}

Jsx_Emit :: enum u8 {
	None = 0, Preserve = 1, React = 2, React_Native = 3, React_JSX = 4, React_JSXDev = 5,
}

Imports_Not_Used_As_Values :: enum u8 { Remove = 0, Preserve = 1, Error = 2 }

Module_Resolution_Kind :: enum u8 {
	Classic = 1, Node10 = 2, Node16 = 3, NodeNext = 99, Bundler = 100,
}

New_Line_Kind :: enum u8 { CRLF = 0, LF = 1 }

Module_Detection_Kind :: enum u8 { Legacy = 1, Auto = 2, Force = 3 }

// get_emit_script_target mirrors TypeScript's getEmitScriptTarget.
get_emit_script_target :: proc(o: ^Compiler_Options) -> Script_Target {
	if t, ok := o.target.?; ok && t != .ES3 { return t }
	if m, ok := o.module.?; ok {
		#partial switch m {
		case .Node16, .Node18: return .ES2022
		case .Node20:          return .ES2023
		case .NodeNext:        return .ESNext
		}
	}
	return .ES5
}

// get_strict_option_value: a strict-family option defaults to `strict`.
get_strict_option_value :: proc(o: ^Compiler_Options, value: Maybe(bool)) -> bool {
	if v, ok := value.?; ok { return v }
	return o.strict.? or_else false
}

should_preserve_const_enums :: proc(o: ^Compiler_Options) -> bool {
	return (o.preserve_const_enums.? or_else false) || (o.isolated_modules.? or_else false) ||
		(o.verbatim_module_syntax.? or_else false)
}

// unreachable_code_is_error: allowUnreachableCode === false
unreachable_code_is_error :: proc(o: ^Compiler_Options) -> bool {
	v, ok := o.allow_unreachable_code.?
	return ok && !v
}

// unused_label_is_error: allowUnusedLabels === false
unused_label_is_error :: proc(o: ^Compiler_Options) -> bool {
	v, ok := o.allow_unused_labels.?
	return ok && !v
}

// is_true: an optional boolean option that is set to true.
is_true :: #force_inline proc(v: Maybe(bool)) -> bool { return v.? or_else false }

// get_emit_module_kind: TS getEmitModuleKind.
get_emit_module_kind :: proc(o: ^Compiler_Options) -> Module_Kind {
	if m, ok := o.module.?; ok { return m }
	return get_emit_script_target(o) >= .ES2015 ? .ES2015 : .CommonJS
}

// get_emit_module_resolution_kind: TS getEmitModuleResolutionKind.
get_emit_module_resolution_kind :: proc(o: ^Compiler_Options) -> Module_Resolution_Kind {
	if r, ok := o.module_resolution.?; ok { return r }
	#partial switch get_emit_module_kind(o) {
	case .CommonJS: return .Node10
	case .Node16, .Node18, .Node20: return .Node16
	case .NodeNext: return .NodeNext
	case .Preserve: return .Bundler
	}
	return .Classic
}

get_isolated_modules :: proc(o: ^Compiler_Options) -> bool {
	return is_true(o.isolated_modules) || is_true(o.verbatim_module_syntax)
}

get_es_module_interop :: proc(o: ^Compiler_Options) -> bool {
	if v, ok := o.es_module_interop.?; ok { return v }
	#partial switch get_emit_module_kind(o) {
	case .Node16, .Node18, .Node20, .NodeNext, .Preserve: return true
	}
	return false
}

get_allow_synthetic_default_imports :: proc(o: ^Compiler_Options) -> bool {
	if v, ok := o.allow_synthetic_default_imports.?; ok { return v }
	return get_es_module_interop(o) || get_emit_module_kind(o) == .System ||
		get_emit_module_resolution_kind(o) == .Bundler
}

get_use_define_for_class_fields :: proc(o: ^Compiler_Options) -> bool {
	if v, ok := o.use_define_for_class_fields.?; ok { return v }
	return get_emit_script_target(o) >= .ES2022
}

get_emit_standard_class_fields :: proc(o: ^Compiler_Options) -> bool {
	return (o.use_define_for_class_fields.? or_else true) && get_emit_script_target(o) >= .ES2022
}

get_allow_js :: proc(o: ^Compiler_Options) -> bool {
	if v, ok := o.allow_js.?; ok { return v }
	return is_true(o.check_js)
}

get_resolve_json_module :: proc(o: ^Compiler_Options) -> bool {
	if v, ok := o.resolve_json_module.?; ok { return v }
	#partial switch get_emit_module_kind(o) {
	case .Node20, .NodeNext: return true
	}
	return get_emit_module_resolution_kind(o) == .Bundler
}

get_are_declaration_maps_enabled :: proc(o: ^Compiler_Options) -> bool {
	return is_true(o.declaration_map) && get_emit_declarations(o)
}

get_emit_declarations :: proc(o: ^Compiler_Options) -> bool {
	return is_true(o.declaration) || is_true(o.composite)
}

module_resolution_supports_package_json_exports_and_imports :: proc(o: ^Compiler_Options) -> bool {
	#partial switch get_emit_module_resolution_kind(o) {
	case .Node16, .NodeNext, .Bundler: return true
	}
	return false
}

get_resolve_package_json_exports :: proc(o: ^Compiler_Options) -> bool {
	if v, ok := o.resolve_package_json_exports.?; ok { return v }
	return module_resolution_supports_package_json_exports_and_imports(o)
}

get_resolve_package_json_imports :: proc(o: ^Compiler_Options) -> bool {
	if v, ok := o.resolve_package_json_imports.?; ok { return v }
	return module_resolution_supports_package_json_exports_and_imports(o)
}
