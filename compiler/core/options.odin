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

// Compiler_Options holds the options the compiler reads. Tri-state options
// (unset / true / false) use Maybe(bool), as TypeScript distinguishes
// `undefined` from `false` for several of them.
Compiler_Options :: struct {
	target:                       Maybe(Script_Target),
	module:                       Maybe(Module_Kind),
	strict:                       Maybe(bool),
	always_strict:                Maybe(bool),
	allow_unreachable_code:       Maybe(bool),
	allow_unused_labels:          Maybe(bool),
	no_fallthrough_cases_in_switch: Maybe(bool),
	preserve_const_enums:         Maybe(bool),
	isolated_modules:             Maybe(bool),
	verbatim_module_syntax:       Maybe(bool),
}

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
