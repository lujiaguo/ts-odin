package checker

import "core:mem"
import "core:mem/virtual"
import "core:strings"

import "../ast"
import "../core"
import "../program"
import "../utils"
import diag "../diagnostics"

Diagnostic :: diag.Diagnostic
Message :: diag.Message
Message_Chain :: diag.Message_Chain

// Relation_Comparison_Result: TS RelationComparisonResult.
Relation_Comparison_Result :: distinct u8
RCR_None                 :: Relation_Comparison_Result(0)
RCR_Succeeded            :: Relation_Comparison_Result(1 << 0)
RCR_Failed               :: Relation_Comparison_Result(1 << 1)
RCR_Reports_Unmeasurable :: Relation_Comparison_Result(1 << 3)
RCR_Reports_Unreliable   :: Relation_Comparison_Result(1 << 4)
RCR_Reports_Mask         :: RCR_Reports_Unmeasurable | RCR_Reports_Unreliable
RCR_Complexity_Overflow  :: Relation_Comparison_Result(1 << 5)
RCR_Stack_Depth_Overflow :: Relation_Comparison_Result(1 << 6)
RCR_Overflow             :: RCR_Complexity_Overflow | RCR_Stack_Depth_Overflow

Relation :: map[string]Relation_Comparison_Result

Type_System_Entity :: union { ^Node, ^Symbol, ^Type, ^Signature }

Type_System_Property_Name :: enum u8 {
	Type,
	Resolved_Base_Constructor_Type,
	Declared_Type,
	Resolved_Return_Type,
	Immediate_Base_Constraint,
	Resolved_Type_Arguments,
	Resolved_Base_Types,
	Write_Type,
	Parameter_Initializer_Contains_Undefined,
}

// Check_Mode: TS CheckMode.
Check_Mode :: distinct u8
CM_Normal                 :: Check_Mode(0)
CM_Contextual             :: Check_Mode(1 << 0)
CM_Inferential            :: Check_Mode(1 << 1)
CM_Skip_Context_Sensitive :: Check_Mode(1 << 2)
CM_Skip_Generic_Functions :: Check_Mode(1 << 3)
CM_Is_For_Signature_Help  :: Check_Mode(1 << 4)
CM_Rest_Binding_Element   :: Check_Mode(1 << 5)
CM_Type_Only              :: Check_Mode(1 << 6)

Signature_Check_Mode :: distinct u8
SCM_None                 :: Signature_Check_Mode(0)
SCM_Bivariant_Callback   :: Signature_Check_Mode(1 << 0)
SCM_Strict_Callback      :: Signature_Check_Mode(1 << 1)
SCM_Ignore_Return_Types  :: Signature_Check_Mode(1 << 2)
SCM_Strict_Arity         :: Signature_Check_Mode(1 << 3)
SCM_Strict_Top_Signature :: Signature_Check_Mode(1 << 4)
SCM_Callback             :: SCM_Bivariant_Callback | SCM_Strict_Callback

Duplicate_Info_For_Symbol :: struct {
	first_file_locations:  [dynamic]^Node,
	second_file_locations: [dynamic]^Node,
	is_block_scoped:       bool,
}

Duplicate_Info_For_Files :: struct {
	first_file, second_file: ^ast.Source_File,
	conflicting_symbols:     ^Ordered_Map(Duplicate_Info_For_Symbol),
	conflicting_names:       [dynamic]string,
}

// Ordered_Map: string-keyed map that iterates in insertion order.
Ordered_Map :: struct($V: typeid) {
	index:  map[string]int,
	keys:   [dynamic]string,
	values: [dynamic]V,
}

ordered_map_get_or_add :: proc(m: ^Ordered_Map($V), key: string) -> ^V {
	if i, ok := m.index[key]; ok { return &m.values[i] }
	m.index[key] = len(m.values)
	append(&m.keys, key)
	append(&m.values, V{})
	return &m.values[len(m.values) - 1]
}

// Diagnostic_Collection: TS createDiagnosticCollection; per-file lists are
// kept sorted and deduplicated.
Diagnostic_Collection :: struct {
	non_file:   [dynamic]^Diagnostic,
	file_diags: map[rawptr][dynamic]^Diagnostic,
}

Checker :: struct {
	declaration_emit_error: string, // set by the type printer in declaration emit mode
	declaration_emit_unresolved_names: map[string]bool,
	extended_containers: map[^Symbol][]^Symbol, // getAlternativeContainingModules cache // reused names that don't resolve in their own file either
	program:           ^program.Program,
	options:           ^core.Compiler_Options,
	arena:             virtual.Arena,
	allocator:         mem.Allocator,

	// counters
	type_count:        int,
	symbol_count:      int,
	total_instantiation_count: int,
	instantiation_count: int,
	instantiation_depth: int,
	inline_level:      int,
	current_node:      ^Node,
	variance_type_parameter: ^Type,
	is_inference_partially_blocked: bool,
	next_merge_id:     u32,

	empty_symbols:     ^Symbol_Table,
	array_variances:   []Variance_Flags,

	// options
	language_version:  core.Script_Target,
	module_kind:       core.Module_Kind,
	legacy_decorators: bool,
	requested_external_emit_helpers: map[^Symbol]External_Emit_Helpers,
	external_helpers_module: map[^ast.Source_File]^Symbol,
	use_define_for_class_fields: bool,
	emit_standard_class_fields: bool,
	allow_synthetic_default_imports: bool,
	strict_null_checks: bool,
	strict_function_types: bool,
	strict_bind_call_apply: bool,
	strict_property_initialization: bool,
	strict_builtin_iterator_return: bool,
	no_implicit_any:   bool,
	no_implicit_this:  bool,
	use_unknown_in_catch_variables: bool,
	exact_optional_property_types: bool,
	no_unchecked_side_effect_imports: bool,
	isolated_modules_like_flag_name: string,
	can_collect_symbol_alias_accessability_data: bool,

	globals:           ^Symbol_Table,
	undefined_symbol:  ^Symbol,
	global_this_symbol: ^Symbol,
	arguments_symbol:  ^Symbol,
	require_symbol:    ^Symbol,
	apparent_argument_count: Maybe(int),
	last_get_combined_node_flags_node: ^Node,
	last_get_combined_node_flags_result: ast.Node_Flags,
	last_get_combined_modifier_flags_node: ^Node,
	last_get_combined_modifier_flags_result: ast.Modifier_Flags,

	// type caches
	tuple_types:           map[string]^Type,
	union_types:           map[string]^Type,
	union_of_union_types:  map[string]^Type,
	intersection_types:    map[string]^Type,
	string_literal_types:  map[string]^Type,
	number_literal_types:  map[f64]^Type,
	big_int_literal_types: map[string]^Type,
	enum_literal_types:    map[string]^Type,
	indexed_access_types:  map[string]^Type,
	template_literal_types: map[string]^Type,
	string_mapping_types:  map[string]^Type,
	substitution_types:    map[string]^Type,
	subtype_reduction_cache: map[string][]^Type,
	decorator_context_override_type_cache: map[string]^Type,
	cached_types:          map[string]^Type,
	evolving_array_types:  map[Type_Id]^Type,
	undefined_properties:  ^Symbol_Table,
	marker_types:          map[Type_Id]struct{},

	unknown_symbol:        ^Symbol,
	resolving_symbol:      ^Symbol,
	unresolved_symbols:    map[string]^Symbol,
	error_types:           map[string]^Type,
	seen_intrinsic_names:  map[string]struct{},

	// intrinsic types
	any_type, auto_type, wildcard_type, blocked_string_type, error_type, unresolved_type: ^Type,
	non_inferrable_any_type, intrinsic_marker_type, unknown_type, undefined_type: ^Type,
	undefined_widening_type, missing_type, undefined_or_missing_type, optional_type: ^Type,
	null_type, null_widening_type, string_type, number_type, bigint_type: ^Type,
	false_type, regular_false_type, true_type, regular_true_type, boolean_type: ^Type,
	es_symbol_type, void_type, never_type, silent_never_type, implicit_never_type: ^Type,
	unreachable_never_type, non_primitive_type, string_or_number_type: ^Type,
	string_number_symbol_type, number_or_big_int_type, template_constraint_type: ^Type,
	numeric_string_type: ^Type,
	restrictive_mapper, permissive_mapper: ^Type_Mapper,
	unique_literal_type: ^Type,
	unique_literal_mapper: ^Type_Mapper,
	outofband_variance_marker_handler: proc(c: ^Checker, only_unreliable: bool),
	outofband_variance_marker_handler_data: rawptr,
	report_unreliable_mapper, report_unmeasurable_mapper: ^Type_Mapper,
	empty_object_type, empty_jsx_object_type, empty_fresh_jsx_object_type: ^Type,
	empty_type_literal_symbol: ^Symbol,
	empty_type_literal_type, unknown_empty_object_type, unknown_union_type: ^Type,
	empty_generic_type, any_function_type, no_constraint_type, circular_constraint_type: ^Type,
	resolving_default_type: ^Type,
	marker_super_type, marker_sub_type, marker_other_type: ^Type,
	marker_super_type_for_check, marker_sub_type_for_check: ^Type,
	no_type_predicate: ^Type_Predicate,
	any_signature, unknown_signature, resolving_signature, silent_never_signature: ^Signature,
	enum_number_index_info, any_base_type_index_info: ^Index_Info,
	iteration_types_cache: map[string]^Iteration_Types,
	no_iteration_types: ^Iteration_Types,
	any_iteration_types, silent_never_iteration_types: ^Iteration_Types,

	amalgamated_duplicates: ^Ordered_Map(Duplicate_Info_For_Files),
	reverse_mapped_cache: map[string]^Type,
	reverse_homomorphic_mapped_cache: map[string]^Type,
	ambient_modules_cache: []^Symbol,
	ambient_modules_cache_set: bool,
	pattern_ambient_modules: [dynamic]ast.Pattern_Ambient_Module,
	pattern_ambient_module_augmentations: map[string]^Symbol,

	global_object_type, global_function_type, global_callable_function_type: ^Type,
	global_newable_function_type, global_array_type, global_readonly_array_type: ^Type,
	global_string_type, global_number_type, global_boolean_type, global_reg_exp_type: ^Type,
	global_this_type, any_array_type, auto_array_type, any_readonly_array_type: ^Type,
	deferred_global_non_nullable_type_alias: ^Symbol,
	deferred_global_types:   map[string]^Type,   // getGlobalXxxType caches, keyed by name
	deferred_global_symbols: map[string]^Symbol,

	deferred_global_es_symbol_constructor_symbol: ^Symbol,
	deferred_global_es_symbol_constructor_type_symbol: ^Symbol,
	deferred_global_es_symbol_type: ^Type,
	deferred_global_typed_property_descriptor_type: ^Type,
	deferred_global_promise_type: ^Type,
	deferred_global_promise_like_type: ^Type,
	deferred_global_promise_constructor_symbol: ^Symbol,
	deferred_global_promise_constructor_like_type: ^Type,
	deferred_global_iterable_type: ^Type,
	deferred_global_iterator_type: ^Type,
	deferred_global_iterable_iterator_type: ^Type,
	deferred_global_iterator_object_type: ^Type,
	deferred_global_generator_type: ^Type,
	deferred_global_iterator_yield_result_type: ^Type,
	deferred_global_iterator_return_result_type: ^Type,
	deferred_global_async_iterable_type: ^Type,
	deferred_global_async_iterator_type: ^Type,
	deferred_global_async_iterable_iterator_type: ^Type,
	deferred_global_builtin_iterator_types: []^Type,
	deferred_global_builtin_async_iterator_types: []^Type,
	deferred_global_async_iterator_object_type: ^Type,
	deferred_global_async_generator_type: ^Type,
	deferred_global_template_strings_array_type: ^Type,
	deferred_global_import_meta_type: ^Type,
	deferred_global_import_meta_expression_type: ^Type,
	deferred_global_import_call_options_type: ^Type,
	deferred_global_import_attributes_type: ^Type,
	deferred_global_disposable_type: ^Type,
	deferred_global_async_disposable_type: ^Type,
	deferred_global_extract_symbol: ^Symbol,
	deferred_global_omit_symbol: ^Symbol,
	deferred_global_awaited_symbol: ^Symbol,
	deferred_global_big_int_type: ^Type,
	deferred_global_na_n_symbol: ^Symbol,
	deferred_global_record_symbol: ^Symbol,
	deferred_global_class_decorator_context_type: ^Type,
	deferred_global_class_method_decorator_context_type: ^Type,
	deferred_global_class_getter_decorator_context_type: ^Type,
	deferred_global_class_setter_decorator_context_type: ^Type,
	deferred_global_class_accessor_decorator_context_type: ^Type,
	deferred_global_class_accessor_decorator_target_type: ^Type,
	deferred_global_class_accessor_decorator_result_type: ^Type,
	deferred_global_class_field_decorator_context_type: ^Type,

	all_potentially_unused_identifiers: map[rawptr][dynamic]^Node,

	// control flow analysis
	flow_loop_start:       int,
	flow_loop_count:       int,
	shared_flow_count:     int,
	flow_analysis_disabled: bool,
	flow_invocation_count: int,
	last_flow_node:        ^ast.Flow_Node,
	last_flow_node_reachable: bool,
	flow_type_cache:       ^map[u32]^Type,
	next_flow_id:          u32,

	contextual_type_nodes:  [dynamic]^Node,
	contextual_types:       [dynamic]^Type,
	contextual_is_cache:    [dynamic]bool,
	contextual_type_count:  int,
	contextual_binding_patterns: [dynamic]^Node,

	inference_context_nodes: [dynamic]^Node,
	inference_contexts:      [dynamic]^Inference_Context,
	inference_context_count: int,

	active_type_mappers:        [dynamic]^Type_Mapper,
	active_type_mappers_caches: [dynamic]map[string]^Type,
	active_type_mappers_count:  int,

	empty_string_type, zero_type, zero_big_int_type: ^Type,

	resolution_targets:        [dynamic]Type_System_Entity,
	resolution_results:        [dynamic]bool,
	resolution_property_names: [dynamic]Type_System_Property_Name,
	resolution_start:          int,
	in_variance_computation:   bool,

	suggestion_count:          int,
	maximum_suggestion_count:  int,
	merged_symbols:            map[u32]^Symbol,
	flow_loop_caches:          map[u32]^map[string]^Type,
	flow_loop_nodes:           [dynamic]^ast.Flow_Node,
	flow_loop_keys:            [dynamic]string,
	flow_loop_types:           [dynamic]^[dynamic]^Type,
	shared_flow_nodes:         [dynamic]^ast.Flow_Node,
	shared_flow_types:         [dynamic]Flow_Type,
	flow_node_reachable:       map[u32]bool,
	flow_node_post_super:      map[u32]bool,
	potential_this_collisions: [dynamic]^Node,
	potential_new_target_collisions: [dynamic]^Node,
	potential_weak_map_set_collisions: [dynamic]^Node,
	potential_reflect_collisions: [dynamic]^Node,
	potential_unused_renamed_binding_elements_in_types: [dynamic]^Node,
	awaited_type_stack:        [dynamic]Type_Id,
	reverse_mapped_source_stack: [dynamic]^Type,
	reverse_mapped_target_stack: [dynamic]^Type,
	reverse_expanding_flags:   u8,

	diagnostics:               Diagnostic_Collection,
	suggestion_diagnostics:    Diagnostic_Collection,
	deferred_diagnostics_callbacks: [dynamic]Deferred_Callback,
	eager_lazy_diagnostics:    bool,

	typeof_type:               ^Type,
	jsx_namespace:             string,
	jsx_factory_entity:        ^Node,

	subtype_relation:          Relation,
	strict_subtype_relation:   Relation,
	assignable_relation:       Relation,
	comparable_relation:       Relation,
	identity_relation:         Relation,
	enum_relation:             Relation,
}

// Flow_Type: TS FlowType, either a type or an incomplete type.
Flow_Type :: struct {
	type:       ^Type,
	incomplete: bool,
}

// Deferred_Callback: a closure run when diagnostics are requested
// (TS addLazyDiagnostic).
Deferred_Callback :: struct {
	run:  proc(c: ^Checker, data: rawptr),
	data: rawptr,
}

// ---------------------------------------------------------------------------
// Creation

create_checker :: proc(p: ^program.Program) -> ^Checker {
	c := new(Checker)
	_ = virtual.arena_init_growing(&c.arena)
	c.allocator = virtual.arena_allocator(&c.arena)
	context.allocator = c.allocator
	c.program = p
	o := p.options
	c.options = o
	c.next_merge_id = 1
	c.empty_symbols = ast.symbol_table_make(c.allocator)
	c.array_variances = make([]Variance_Flags, 1)
	c.array_variances[0] = VF_Covariant

	c.language_version = core.get_emit_script_target(o)
	c.module_kind = core.get_emit_module_kind(o)
	c.legacy_decorators = core.is_true(o.experimental_decorators)
	c.use_define_for_class_fields = core.get_use_define_for_class_fields(o)
	c.emit_standard_class_fields = core.get_emit_standard_class_fields(o)
	c.allow_synthetic_default_imports = core.get_allow_synthetic_default_imports(o)
	c.strict_null_checks = core.get_strict_option_value(o, o.strict_null_checks)
	c.strict_function_types = core.get_strict_option_value(o, o.strict_function_types)
	c.strict_bind_call_apply = core.get_strict_option_value(o, o.strict_bind_call_apply)
	c.strict_property_initialization = core.get_strict_option_value(o, o.strict_property_initialization)
	c.strict_builtin_iterator_return = core.get_strict_option_value(o, o.strict_builtin_iterator_return)
	c.no_implicit_any = core.get_strict_option_value(o, o.no_implicit_any)
	c.no_implicit_this = core.get_strict_option_value(o, o.no_implicit_this)
	c.use_unknown_in_catch_variables = core.get_strict_option_value(o, o.use_unknown_in_catch_variables)
	c.exact_optional_property_types = core.is_true(o.exact_optional_property_types)
	c.no_unchecked_side_effect_imports = core.is_true(o.no_unchecked_side_effect_imports)

	c.globals = ast.symbol_table_make(c.allocator)
	c.undefined_symbol = create_symbol(c, {.Property}, "undefined")
	c.global_this_symbol = create_symbol(c, {.Value_Module}, "globalThis", CF_Readonly)
	c.global_this_symbol.exports = c.globals
	ast.symbol_table_set(c.globals, c.global_this_symbol.escaped_name, c.global_this_symbol)
	c.arguments_symbol = create_symbol(c, {.Property}, "arguments")
	c.require_symbol = create_symbol(c, {.Property}, "require")
	c.isolated_modules_like_flag_name = core.is_true(o.verbatim_module_syntax) ? "verbatimModuleSyntax" : "isolatedModules"
	c.can_collect_symbol_alias_accessability_data = !core.is_true(o.verbatim_module_syntax)

	c.undefined_properties = ast.symbol_table_make(c.allocator)
	c.unknown_symbol = create_symbol(c, {.Property}, "unknown")
	c.resolving_symbol = create_symbol(c, {}, ast.NAME_RESOLVING)

	init_intrinsic_types(c)
	c.maximum_suggestion_count = 10
	initialize_type_checker(c)
	return c
}

// ---------------------------------------------------------------------------
// Diagnostics

@(private)
diag_file_name :: proc(d: ^Diagnostic) -> string {
	if !d.has_file { return "" }
	return (^ast.Source_File)(d.file).file_name
}

@(private)
diag_text :: proc(d: ^Diagnostic) -> string {
	if d.chain != nil { return d.chain.text }
	return diag.format(d^, context.temp_allocator)
}

@(private)
compare_ints :: proc(a, b: int) -> int { return a < b ? -1 : a > b ? 1 : 0 }

@(private)
compare_strings :: proc(a, b: string) -> int {
	return strings.compare(a, b)
}

// compare_diagnostics_skip_related_information: TS
// compareDiagnosticsSkipRelatedInformation.
compare_diagnostics_skip_related_information :: proc(d1, d2: ^Diagnostic) -> int {
	if r := compare_strings(diag_file_name(d1), diag_file_name(d2)); r != 0 { return r }
	if r := compare_ints(d1.start, d2.start); r != 0 { return r }
	if r := compare_ints(d1.length, d2.length); r != 0 { return r }
	if r := compare_ints(diag.code(d1^), diag.code(d2^)); r != 0 { return r }
	return compare_message_text(d1, d2)
}

@(private)
compare_message_text :: proc(d1, d2: ^Diagnostic) -> int {
	if r := compare_strings(diag_text(d1), diag_text(d2)); r != 0 { return r }
	c1: []^Message_Chain = d1.chain != nil ? d1.chain.next[:] : nil
	c2: []^Message_Chain = d2.chain != nil ? d2.chain.next[:] : nil
	has1 := d1.chain != nil && d1.chain.next != nil
	has2 := d2.chain != nil && d2.chain.next != nil
	if !has1 && !has2 { return 0 }
	if !has1 { return 1 }
	if !has2 { return -1 }
	return compare_message_chain_size(c1, c2) or_else compare_message_chain_content(c1, c2)
}

@(private)
compare_message_chain_size :: proc(c1, c2: []^Message_Chain) -> (int, bool) {
	if len(c1) != len(c2) { return compare_ints(len(c2), len(c1)), true }
	for i in 0 ..< len(c1) {
		n1 := len(c1[i].next)
		n2 := len(c2[i].next)
		if r := compare_ints(n2, n1); r != 0 { return r, true }
		if n1 > 0 {
			if r, ok := compare_message_chain_size(c1[i].next[:], c2[i].next[:]); ok && r != 0 { return r, true }
		}
	}
	return 0, false
}

@(private)
compare_message_chain_content :: proc(c1, c2: []^Message_Chain) -> int {
	for i in 0 ..< len(c1) {
		if r := compare_strings(c1[i].text, c2[i].text); r != 0 { return r }
		if len(c1[i].next) > 0 {
			if r := compare_message_chain_content(c1[i].next[:], c2[i].next[:]); r != 0 { return r }
		}
	}
	return 0
}

// compare_diagnostics: TS compareDiagnostics (including related info).
compare_diagnostics :: proc(d1, d2: ^Diagnostic) -> int {
	if r := compare_diagnostics_skip_related_information(d1, d2); r != 0 { return r }
	return compare_related_information(d1, d2)
}

@(private)
compare_related_information :: proc(d1, d2: ^Diagnostic) -> int {
	if d1.related == nil && d2.related == nil { return 0 }
	if d1.related != nil && d2.related != nil {
		if r := compare_ints(len(d2.related), len(d1.related)); r != 0 { return r }
		for i in 0 ..< len(d1.related) {
			if r := compare_diagnostics(&d1.related[i], &d2.related[i]); r != 0 { return r }
		}
		return 0
	}
	return d1.related != nil ? -1 : 1
}

@(private)
diagnostics_equal :: proc(d1, d2: ^Diagnostic) -> bool {
	// TS diagnosticsEqualityComparer: compareDiagnostics without message
	// chain content beyond the head text.
	return diag_file_name(d1) == diag_file_name(d2) && d1.start == d2.start && d1.length == d2.length &&
		diag.code(d1^) == diag.code(d2^) && diag_text(d1) == diag_text(d2) && compare_related_information(d1, d2) == 0
}

diagnostic_collection_add :: proc(dc: ^Diagnostic_Collection, d: ^Diagnostic) {
	list: ^[dynamic]^Diagnostic
	if d.has_file {
		if d.file not_in dc.file_diags { dc.file_diags[d.file] = make([dynamic]^Diagnostic) }
		list = &dc.file_diags[d.file]
	} else {
		list = &dc.non_file
	}
	append(list, d)
}

// diagnostic_collection_lookup: an equal diagnostic already in the
// collection, or nil.
diagnostic_collection_lookup :: proc(dc: ^Diagnostic_Collection, d: ^Diagnostic) -> ^Diagnostic {
	list: []^Diagnostic
	if d.has_file {
		if l, ok := dc.file_diags[d.file]; ok { list = l[:] }
	} else {
		list = dc.non_file[:]
	}
	for e in list {
		if compare_diagnostics_skip_related_information(e, d) == 0 { return e }
	}
	return nil
}

// sort_and_deduplicate: sorted by compareDiagnostics, equal entries removed.
sort_and_deduplicate :: proc(list: []^Diagnostic, allocator := context.allocator) -> [dynamic]^Diagnostic {
	sorted := make([dynamic]^Diagnostic, 0, len(list), allocator)
	append(&sorted, ..list)
	// stable insertion sort; diagnostic lists are short
	for i in 1 ..< len(sorted) {
		j := i
		for j > 0 && compare_diagnostics(sorted[j - 1], sorted[j]) > 0 {
			sorted[j - 1], sorted[j] = sorted[j], sorted[j - 1]
			j -= 1
		}
	}
	out := make([dynamic]^Diagnostic, 0, len(sorted), allocator)
	for d in sorted {
		if len(out) > 0 && diagnostics_equal(out[len(out) - 1], d) { continue }
		append(&out, d)
	}
	return out
}

// format_args fills a diagnostic's {0}..{4} arguments.
@(private)
set_args :: proc(d: ^Diagnostic, args: []string) {
	for a, i in args {
		if i < len(d.args) { d.args[i] = a }
	}
}

create_diagnostic_for_node :: proc(c: ^Checker, node: ^Node, message: Message, args: ..string) -> ^Diagnostic {
	file := ast.get_source_file_of_node(node)
	span := utils.get_error_span_for_node(file, node)
	d := new(Diagnostic)
	d.message = message
	d.start = span.start
	d.length = span.length
	d.file = file
	d.has_file = true
	set_args(d, args)
	return d
}

create_file_diagnostic :: proc(c: ^Checker, file: ^ast.Source_File, start, length: int, message: Message, args: ..string) -> ^Diagnostic {
	d := new(Diagnostic)
	d.message = message
	d.start = start
	d.length = length
	d.file = file
	d.has_file = true
	set_args(d, args)
	return d
}

create_compiler_diagnostic :: proc(c: ^Checker, message: Message, args: ..string) -> ^Diagnostic {
	d := new(Diagnostic)
	d.message = message
	set_args(d, args)
	return d
}

create_diagnostic_for_node_from_message_chain :: proc(c: ^Checker, file: ^ast.Source_File, node: ^Node, chain: ^Message_Chain, related: []Diagnostic = nil) -> ^Diagnostic {
	span := utils.get_error_span_for_node(file, node)
	return create_file_diagnostic_from_message_chain(c, file, span.start, span.length, chain, related)
}

create_file_diagnostic_from_message_chain :: proc(c: ^Checker, file: ^ast.Source_File, start, length: int, chain: ^Message_Chain, related: []Diagnostic = nil) -> ^Diagnostic {
	d := new(Diagnostic)
	d.message = Message{code = chain.code, category = chain.category, text = chain.text}
	if len(chain.next) > 0 { d.chain = chain }
	d.start = start
	d.length = length
	d.file = file
	d.has_file = true
	if related != nil {
		d.related = make([dynamic]Diagnostic)
		append(&d.related, ..related)
	}
	return d
}

// chain_diagnostic_messages: TS chainDiagnosticMessages.
chain_diagnostic_messages :: proc(c: ^Checker, details: ^Message_Chain, message: Message, args: ..string) -> ^Message_Chain {
	ch := new(Message_Chain)
	ch.text = diag.format_message(message.text, args, c.allocator)
	ch.code = message.code
	ch.category = message.category
	if details != nil {
		ch.next = make([dynamic]^Message_Chain)
		append(&ch.next, details)
	}
	return ch
}

chain_diagnostic_messages_multiple :: proc(c: ^Checker, details: []^Message_Chain, message: Message, args: ..string) -> ^Message_Chain {
	ch := chain_diagnostic_messages(c, nil, message, ..args)
	if details != nil {
		ch.next = make([dynamic]^Message_Chain)
		append(&ch.next, ..details)
	}
	return ch
}

// concatenate_diagnostic_message_chains: TS concatenateDiagnosticMessageChains.
concatenate_diagnostic_message_chains :: proc(head, tail: ^Message_Chain) {
	last := head
	for len(last.next) > 0 { last = last.next[0] }
	last.next = make([dynamic]^Message_Chain)
	append(&last.next, tail)
}

add_related_info :: proc(d: ^Diagnostic, related: ..^Diagnostic) -> ^Diagnostic {
	if len(related) == 0 { return d }
	if d.related == nil { d.related = make([dynamic]Diagnostic) }
	for r in related { append(&d.related, r^) }
	return d
}

lookup_or_issue_error :: proc(c: ^Checker, location: ^Node, message: Message, args: ..string) -> ^Diagnostic {
	d := location != nil ? create_diagnostic_for_node(c, location, message, ..args) : create_compiler_diagnostic(c, message, ..args)
	if existing := diagnostic_collection_lookup(&c.diagnostics, d); existing != nil { return existing }
	diagnostic_collection_add(&c.diagnostics, d)
	return d
}

error_skipped_on :: proc(c: ^Checker, key: string, location: ^Node, message: Message, args: ..string) -> ^Diagnostic {
	d := error(c, location, message, ..args)
	d.skipped_on = key
	return d
}

create_error :: proc(c: ^Checker, location: ^Node, message: Message, args: ..string) -> ^Diagnostic {
	return location != nil ? create_diagnostic_for_node(c, location, message, ..args) : create_compiler_diagnostic(c, message, ..args)
}

error :: proc(c: ^Checker, location: ^Node, message: Message, args: ..string) -> ^Diagnostic {
	d := create_error(c, location, message, ..args)
	diagnostic_collection_add(&c.diagnostics, d)
	return d
}

add_error_or_suggestion :: proc(c: ^Checker, is_error: bool, d: ^Diagnostic) {
	if is_error {
		diagnostic_collection_add(&c.diagnostics, d)
	} else {
		s := new(Diagnostic)
		s^ = d^
		s.category = .Suggestion
		s.override_category = true
		diagnostic_collection_add(&c.suggestion_diagnostics, s)
	}
}

error_or_suggestion :: proc(c: ^Checker, is_error: bool, location: ^Node, message: Message, args: ..string) {
	if location.pos < 0 || location.end < 0 {
		if !is_error { return }
		file := ast.get_source_file_of_node(location)
		add_error_or_suggestion(c, is_error, create_file_diagnostic(c, file, 0, 0, message, ..args))
		return
	}
	add_error_or_suggestion(c, is_error, create_diagnostic_for_node(c, location, message, ..args))
}

error_or_suggestion_chain :: proc(c: ^Checker, is_error: bool, location: ^Node, chain: ^Message_Chain) {
	file := ast.get_source_file_of_node(location)
	if location.pos < 0 || location.end < 0 {
		if !is_error { return }
		add_error_or_suggestion(c, is_error, create_file_diagnostic_from_message_chain(c, file, 0, 0, chain))
		return
	}
	add_error_or_suggestion(c, is_error, create_diagnostic_for_node_from_message_chain(c, file, location, chain))
}

error_and_maybe_suggest_await :: proc(c: ^Checker, location: ^Node, maybe_missing_await: bool, message: Message, args: ..string) -> ^Diagnostic {
	d := error(c, location, message, ..args)
	if maybe_missing_await {
		related := create_diagnostic_for_node(c, location, diag.Did_you_forget_to_use_await)
		add_related_info(d, related)
	}
	return d
}

add_lazy_diagnostic :: proc(c: ^Checker, run: proc(c: ^Checker, data: rawptr), data: rawptr) {
	if c.eager_lazy_diagnostics {
		run(c, data)
		return
	}
	append(&c.deferred_diagnostics_callbacks, Deferred_Callback{run, data})
}

// ---------------------------------------------------------------------------
// Symbols

create_symbol :: proc(c: ^Checker, flags: Symbol_Flags, name: string, check_flags: u32 = 0) -> ^Symbol {
	c.symbol_count += 1
	s := new(Symbol, c.allocator)
	s.flags = flags + {.Transient}
	s.escaped_name = name
	s.declarations = make([dynamic]^Node, c.allocator)
	links := new(Symbol_Links, c.allocator)
	s.links = links
	s.check_flags = check_flags
	return s
}

create_parameter :: proc(c: ^Checker, name: string, type: ^Type) -> ^Symbol {
	s := create_symbol(c, {.Function_Scoped_Variable}, name)
	get_symbol_links(c, s).type = type
	return s
}

create_property :: proc(c: ^Checker, name: string, type: ^Type) -> ^Symbol {
	s := create_symbol(c, {.Property}, name)
	get_symbol_links(c, s).type = type
	return s
}

get_excluded_symbol_flags :: proc(flags: Symbol_Flags) -> Symbol_Flags {
	result: Symbol_Flags
	if .Block_Scoped_Variable in flags { result += ast.BLOCK_SCOPED_VARIABLE_EXCLUDES }
	if .Function_Scoped_Variable in flags { result += ast.FUNCTION_SCOPED_VARIABLE_EXCLUDES }
	if .Property in flags { result += ast.PROPERTY_EXCLUDES }
	if .Enum_Member in flags { result += ast.ENUM_MEMBER_EXCLUDES }
	if .Function in flags { result += ast.FUNCTION_EXCLUDES }
	if .Class in flags { result += ast.CLASS_EXCLUDES }
	if .Interface in flags { result += ast.INTERFACE_EXCLUDES }
	if .Regular_Enum in flags { result += ast.REGULAR_ENUM_EXCLUDES }
	if .Const_Enum in flags { result += ast.CONST_ENUM_EXCLUDES }
	if .Value_Module in flags { result += ast.VALUE_MODULE_EXCLUDES }
	if .Method in flags { result += ast.METHOD_EXCLUDES }
	if .Get_Accessor in flags { result += ast.GET_ACCESSOR_EXCLUDES }
	if .Set_Accessor in flags { result += ast.SET_ACCESSOR_EXCLUDES }
	if .Type_Parameter in flags { result += ast.TYPE_PARAMETER_EXCLUDES }
	if .Type_Alias in flags { result += ast.TYPE_ALIAS_EXCLUDES }
	if .Alias in flags { result += ast.ALIAS_EXCLUDES }
	return result
}

record_merged_symbol :: proc(c: ^Checker, target, source: ^Symbol) {
	if source.merge_id == 0 {
		source.merge_id = c.next_merge_id
		c.next_merge_id += 1
	}
	c.merged_symbols[source.merge_id] = target
}

clone_symbol_table :: proc(c: ^Checker, t: ^Symbol_Table) -> ^Symbol_Table {
	r := ast.symbol_table_make(c.allocator)
	for name, i in t.names { ast.symbol_table_set(r, name, t.symbols[i]) }
	return r
}

clone_symbol :: proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol {
	result := create_symbol(c, symbol.flags, symbol.escaped_name)
	append(&result.declarations, ..symbol.declarations[:])
	result.parent = symbol.parent
	if symbol.value_declaration != nil { result.value_declaration = symbol.value_declaration }
	if v, ok := symbol.const_enum_only_module.?; ok && v { result.const_enum_only_module = true }
	if symbol.members != nil { result.members = clone_symbol_table(c, symbol.members) }
	if symbol.exports != nil { result.exports = clone_symbol_table(c, symbol.exports) }
	record_merged_symbol(c, result, symbol)
	return result
}

// merge_symbol: if target is transient it is mutated and returned; otherwise
// a transient clone is produced, mutated and returned.
merge_symbol :: proc(c: ^Checker, target_in, source: ^Symbol, unidirectional := false) -> ^Symbol {
	target := target_in
	if target.flags & get_excluded_symbol_flags(source.flags) == {} || .Assignment in (source.flags + target.flags) {
		if source == target {
			// This can happen when an export assigned namespace exports something also erroneously exported at the top level
			return target
		}
		if .Transient not_in target.flags {
			resolved_target := resolve_symbol(c, target)
			if resolved_target == c.unknown_symbol {
				return source
			}
			if resolved_target.flags & get_excluded_symbol_flags(source.flags) == {} || .Assignment in (source.flags + resolved_target.flags) {
				target = clone_symbol(c, resolved_target)
			} else {
				report_merge_symbol_error(c, target, source)
				return source
			}
		}
		// Javascript static-property-assignment declarations always merge, even though they are also values
		if .Value_Module in source.flags && .Value_Module in target.flags && (target.const_enum_only_module.? or_else false) && !(source.const_enum_only_module.? or_else false) {
			// reset flag when merging instantiated module into value module that has only const enums
			target.const_enum_only_module = false
		}
		target.flags += source.flags
		if source.value_declaration != nil {
			ast.set_value_declaration(target, source.value_declaration)
		}
		append(&target.declarations, ..source.declarations[:])
		if source.members != nil {
			if target.members == nil { target.members = ast.symbol_table_make(c.allocator) }
			merge_symbol_table(c, target.members, source.members, unidirectional)
		}
		if source.exports != nil {
			if target.exports == nil { target.exports = ast.symbol_table_make(c.allocator) }
			merge_symbol_table(c, target.exports, source.exports, unidirectional, target)
		}
		if !unidirectional {
			record_merged_symbol(c, target, source)
		}
	} else if .Namespace_Module in target.flags {
		// Do not report an error when merging `var globalThis` with the built-in `globalThis`,
		// as we will already report a "Declaration name conflicts..." error, and this error
		// won't make much sense.
		if target != c.global_this_symbol {
			loc: ^Node
			if len(source.declarations) > 0 { loc = ast.get_name_of_declaration(source.declarations[0]) }
			error(c, loc, diag.Cannot_augment_module_0_with_value_exports_because_it_resolves_to_a_non_module_entity, symbol_to_string(c, target))
		}
	} else {
		report_merge_symbol_error(c, target, source)
	}
	return target
}

@(private)
report_merge_symbol_error :: proc(c: ^Checker, target, source: ^Symbol) {
	is_either_enum := target.flags & ast.SYMBOL_ENUM != {} || source.flags & ast.SYMBOL_ENUM != {}
	is_either_block_scoped := .Block_Scoped_Variable in target.flags || .Block_Scoped_Variable in source.flags
	message := is_either_enum ? diag.Enum_declarations_can_only_merge_with_namespace_or_other_enum_declarations : is_either_block_scoped ? diag.Cannot_redeclare_block_scoped_variable_0 : diag.Duplicate_identifier_0
	source_file: ^ast.Source_File = len(source.declarations) > 0 ? ast.get_source_file_of_node(source.declarations[0]) : nil
	target_file: ^ast.Source_File = len(target.declarations) > 0 ? ast.get_source_file_of_node(target.declarations[0]) : nil
	is_source_plain_js := is_plain_js_file(source_file, c.options.check_js)
	is_target_plain_js := is_plain_js_file(target_file, c.options.check_js)
	symbol_name := symbol_to_string(c, source)

	// Collect top-level duplicate identifier errors into one mapping, so we can then merge their diagnostics if there are a bunch
	if source_file != nil && target_file != nil && c.amalgamated_duplicates != nil && !is_either_enum && source_file != target_file {
		first_file := strings.compare(file_path(c, source_file), file_path(c, target_file)) < 0 ? source_file : target_file
		second_file := first_file == source_file ? target_file : source_file
		key := strings.concatenate({file_path(c, first_file), "|", file_path(c, second_file)}, c.allocator)
		files_duplicates := ordered_map_get_or_add(c.amalgamated_duplicates, key)
		if files_duplicates.conflicting_symbols == nil {
			files_duplicates.first_file = first_file
			files_duplicates.second_file = second_file
			files_duplicates.conflicting_symbols = new(Ordered_Map(Duplicate_Info_For_Symbol))
		}
		info := ordered_map_get_or_add(files_duplicates.conflicting_symbols, symbol_name)
		if info.first_file_locations == nil {
			info.is_block_scoped = is_either_block_scoped
			info.first_file_locations = make([dynamic]^Node)
			info.second_file_locations = make([dynamic]^Node)
		}
		if !is_source_plain_js { add_duplicate_locations(&info.first_file_locations, source) }
		if !is_target_plain_js { add_duplicate_locations(&info.second_file_locations, target) }
	} else {
		if !is_source_plain_js { add_duplicate_declaration_errors_for_symbols(c, source, message, symbol_name, target) }
		if !is_target_plain_js { add_duplicate_declaration_errors_for_symbols(c, target, message, symbol_name, source) }
	}
}

@(private)
add_duplicate_locations :: proc(locs: ^[dynamic]^Node, symbol: ^Symbol) {
	outer: for decl in symbol.declarations {
		for l in locs { if l == decl { continue outer } }
		append(locs, decl)
	}
}

file_path :: proc(c: ^Checker, f: ^ast.Source_File) -> string {
	return program.get_normalized_absolute_path(f.file_name, c.program.host.current_directory, context.temp_allocator)
}

add_duplicate_declaration_errors_for_symbols :: proc(c: ^Checker, target: ^Symbol, message: Message, symbol_name: string, source: ^Symbol) {
	for node in target.declarations {
		add_duplicate_declaration_error(c, node, message, symbol_name, source.declarations[:])
	}
}

add_duplicate_declaration_error :: proc(c: ^Checker, node: ^Node, message: Message, symbol_name: string, related_nodes: []^Node) {
	error_node := duplicate_error_node(node)
	err := lookup_or_issue_error(c, error_node, message, symbol_name)
	for related_node in related_nodes {
		adjusted := duplicate_error_node(related_node)
		if adjusted == error_node { continue }
		leading := create_diagnostic_for_node(c, adjusted, diag._0_was_also_declared_here, symbol_name)
		follow_on := create_diagnostic_for_node(c, adjusted, diag.and_here)
		if len(err.related) >= 5 { continue }
		dup := false
		for &r in err.related {
			if compare_diagnostics(&r, follow_on) == 0 || compare_diagnostics(&r, leading) == 0 { dup = true; break }
		}
		if dup { continue }
		add_related_info(err, len(err.related) == 0 ? leading : follow_on)
	}
}

@(private)
duplicate_error_node :: proc(node: ^Node) -> ^Node {
	n: ^Node
	if get_expando_initializer(node, false) != nil {
		n = get_name_of_expando(node)
	} else {
		n = ast.get_name_of_declaration(node)
	}
	return n != nil ? n : node
}

combine_symbol_tables :: proc(c: ^Checker, first, second: ^Symbol_Table) -> ^Symbol_Table {
	if ast.symbol_table_len(first) == 0 { return second }
	if ast.symbol_table_len(second) == 0 { return first }
	combined := ast.symbol_table_make(c.allocator)
	merge_symbol_table(c, combined, first)
	merge_symbol_table(c, combined, second)
	return combined
}

merge_symbol_table :: proc(c: ^Checker, target, source: ^Symbol_Table, unidirectional := false, merged_parent: ^Symbol = nil) {
	for i := 0; i < len(source.names); i += 1 {
		id := source.names[i]
		source_symbol := source.symbols[i]
		target_symbol := ast.symbol_table_get(target, id)
		merged := target_symbol != nil ? merge_symbol(c, target_symbol, source_symbol, unidirectional) : get_merged_symbol(c, source_symbol)
		if merged_parent != nil && target_symbol != nil {
			// If a merge was performed on the target symbol, set its parent to the merged parent that initiated the merge
			// of its exports. Otherwise, `merged` came only from `sourceSymbol` and can keep its parent.
			merged.parent = merged_parent
		}
		ast.symbol_table_set(target, id, merged)
	}
}

merge_module_augmentation :: proc(c: ^Checker, module_name: ^Node) {
	module_augmentation := module_name.parent
	if len(module_augmentation.symbol.declarations) == 0 || module_augmentation.symbol.declarations[0] != module_augmentation {
		// this is a combined symbol for multiple augmentations within the same file.
		// its symbol already has accumulated information for all declarations
		// so we need to add it just once - do the work only for first declaration
		return
	}
	if ast.is_global_scope_augmentation(module_augmentation) {
		merge_symbol_table(c, c.globals, module_augmentation.symbol.exports)
	} else {
		// find a module that about to be augmented
		// do not validate names of augmentations that are defined in ambient context
		not_found := diag.Invalid_module_name_in_augmentation_module_0_cannot_be_found
		has_error := .Ambient not_in module_name.parent.parent.flags
		nf: Maybe(Message)
		if has_error { nf = not_found }
		main_module := resolve_external_module_name_worker(c, module_name, module_name, nf, false, true)
		if main_module == nil {
			return
		}
		// obtain item referenced by 'export='
		main_module = resolve_external_module_symbol(c, main_module)
		if main_module.flags & ast.SYMBOL_NAMESPACE != {} {
			// If we're merging an augmentation to a pattern ambient module, we want to
			// perform the merge unidirectionally from the augmentation ('a.foo') to
			// the pattern ('*.foo'), so that 'getMergedSymbol()' on a.foo gives you
			// all the exports both from the pattern and from the augmentation, but
			// 'getMergedSymbol()' on *.foo only gives you exports from *.foo.
			is_pattern := false
			for m in c.pattern_ambient_modules { if m.symbol == main_module { is_pattern = true; break } }
			if is_pattern {
				merged := merge_symbol(c, module_augmentation.symbol, main_module, true)
				// moduleName will be a StringLiteral since this is not `declare global`.
				c.pattern_ambient_module_augmentations[ast.identifier_text(module_name)] = merged
			} else {
				if ast.symbol_table_get(main_module.exports, ast.NAME_EXPORT_STAR) != nil && ast.symbol_table_len(module_augmentation.symbol.exports) > 0 {
					// We may need to merge the module augmentation's exports into the target symbols of the resolved exports
					resolved_exports := get_resolved_members_or_exports_of_symbol(c, main_module, .Resolved_Exports)
					aug := module_augmentation.symbol.exports
					for key, i in aug.names {
						if ast.symbol_table_has(resolved_exports, key) && !ast.symbol_table_has(main_module.exports, key) {
							merge_symbol(c, ast.symbol_table_get(resolved_exports, key), aug.symbols[i])
						}
					}
				}
				merge_symbol(c, main_module, module_augmentation.symbol)
			}
		} else {
			// moduleName will be a StringLiteral since this is not `declare global`.
			error(c, module_name, diag.Cannot_augment_module_0_because_it_resolves_to_a_non_module_entity, ast.identifier_text(module_name))
		}
	}
}

add_undefined_to_globals_or_error_on_redeclaration :: proc(c: ^Checker) {
	name := c.undefined_symbol.escaped_name
	target_symbol := ast.symbol_table_get(c.globals, name)
	if target_symbol != nil {
		for declaration in target_symbol.declarations {
			// checkTypeNameIsReserved will have added better diagnostics for type declarations.
			if !is_type_declaration(declaration) {
				diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node(c, declaration, diag.Declaration_name_conflicts_with_built_in_global_identifier_0, ast.unescape_leading_underscores(name)))
			}
		}
	} else {
		ast.symbol_table_set(c.globals, name, c.undefined_symbol)
	}
}

get_symbol_links :: #force_inline proc(c: ^Checker, symbol: ^Symbol) -> ^Symbol_Links {
	if symbol.links == nil { symbol.links = new(Symbol_Links, c.allocator) }
	return (^Symbol_Links)(symbol.links)
}

get_node_links :: #force_inline proc(c: ^Checker, node: ^Node) -> ^Node_Links {
	if node.links == nil { node.links = new(Node_Links, c.allocator) }
	return (^Node_Links)(node.links)
}

get_symbol :: proc(c: ^Checker, symbols: ^Symbol_Table, name: string, meaning: Symbol_Flags) -> ^Symbol {
	if meaning != {} {
		symbol := get_merged_symbol(c, ast.symbol_table_get(symbols, name))
		if symbol != nil {
			if symbol.flags & meaning != {} {
				return symbol
			}
			if .Alias in symbol.flags {
				target_flags := get_symbol_flags(c, symbol)
				// `targetFlags` will be `SymbolFlags.All` if an error occurred in alias resolution; this avoids cascading errors
				if target_flags & meaning != {} {
					return symbol
				}
			}
		}
	}
	// return nil if we can't find a symbol.
	return nil
}

// ---------------------------------------------------------------------------
// initializeTypeChecker

initialize_type_checker :: proc(c: ^Checker) {
	c.amalgamated_duplicates = new(Ordered_Map(Duplicate_Info_For_Files))

	// Initialize global symbol table
	augmentations := make([dynamic][]^Node, context.temp_allocator)
	for file in c.program.files {
		if !ast.is_external_or_common_js_module(file) {
			// It is an error for a non-external-module (i.e. script) to declare its own `globalThis`.
			file_global_this_symbol := ast.symbol_table_get(file.root.locals, "globalThis")
			if file_global_this_symbol != nil {
				for declaration in file_global_this_symbol.declarations {
					diagnostic_collection_add(&c.diagnostics, create_diagnostic_for_node(c, declaration, diag.Declaration_name_conflicts_with_built_in_global_identifier_0, "globalThis"))
				}
			}
			merge_symbol_table(c, c.globals, file.root.locals)
		}
		if file.js_global_augmentations != nil {
			merge_symbol_table(c, c.globals, file.js_global_augmentations)
		}
		if len(file.pattern_ambient_modules) > 0 {
			append(&c.pattern_ambient_modules, ..file.pattern_ambient_modules[:])
		}
		if augs := c.program.module_augmentations[file]; len(augs) > 0 {
			append(&augmentations, augs[:])
		}
		if file.root.symbol != nil && file.root.symbol.global_exports != nil {
			// Merge in UMD exports with first-in-wins semantics (see #9771)
			source := file.root.symbol.global_exports
			for id, i in source.names {
				if !ast.symbol_table_has(c.globals, id) {
					ast.symbol_table_set(c.globals, id, source.symbols[i])
				}
			}
		}
	}

	// We do global augmentations separately from module augmentations (and before creating global types) because they
	//  1. Affect global types. We won't have the correct global types until global augmentations are merged. Also,
	//  2. Module augmentation instantiation requires creating the type of a module, which, in turn, can require
	//       checking for an export or property on the module (if export=) which, in turn, can fall back to the
	//       apparent type of the module - either globalObjectType or globalFunctionType - which wouldn't exist if we
	//       did module augmentations prior to finalizing the global types.
	for list in augmentations {
		for augmentation in list {
			if !ast.is_global_scope_augmentation(augmentation.parent) { continue }
			merge_module_augmentation(c, augmentation)
		}
	}

	add_undefined_to_globals_or_error_on_redeclaration(c)

	get_symbol_links(c, c.undefined_symbol).type = c.undefined_widening_type
	get_symbol_links(c, c.arguments_symbol).type = get_global_type(c, "IArguments", 0, true)
	get_symbol_links(c, c.unknown_symbol).type = c.error_type
	get_symbol_links(c, c.global_this_symbol).type = create_object_type(c, OF_Anonymous, c.global_this_symbol)

	// Initialize special types
	c.global_array_type = get_global_type(c, "Array", 1, true)
	c.global_object_type = get_global_type(c, "Object", 0, true)
	c.global_function_type = get_global_type(c, "Function", 0, true)
	c.global_callable_function_type = c.global_function_type
	if c.strict_bind_call_apply {
		if t := get_global_type(c, "CallableFunction", 0, true); t != nil { c.global_callable_function_type = t }
	}
	c.global_newable_function_type = c.global_function_type
	if c.strict_bind_call_apply {
		if t := get_global_type(c, "NewableFunction", 0, true); t != nil { c.global_newable_function_type = t }
	}
	c.global_string_type = get_global_type(c, "String", 0, true)
	c.global_number_type = get_global_type(c, "Number", 0, true)
	c.global_boolean_type = get_global_type(c, "Boolean", 0, true)
	c.global_reg_exp_type = get_global_type(c, "RegExp", 0, true)
	c.any_array_type = create_array_type(c, c.any_type)

	c.auto_array_type = create_array_type(c, c.auto_type)
	if c.auto_array_type == c.empty_object_type {
		// autoArrayType is used as a marker, so even if global Array type is not defined, it needs to be a unique type
		c.auto_array_type = create_anonymous_type(c, nil, c.empty_symbols, nil, nil, nil)
	}

	c.global_readonly_array_type = get_global_type_or_undefined(c, "ReadonlyArray", 1)
	if c.global_readonly_array_type == nil { c.global_readonly_array_type = c.global_array_type }
	c.any_readonly_array_type = c.global_readonly_array_type != nil ? create_type_from_generic_global_type(c, c.global_readonly_array_type, {c.any_type}) : c.any_array_type
	c.global_this_type = get_global_type_or_undefined(c, "ThisType", 1)

	// merge _nonglobal_ module augmentations.
	// this needs to be done after global symbol table is initialized to make sure that all ambient modules are indexed
	for list in augmentations {
		for augmentation in list {
			if ast.is_global_scope_augmentation(augmentation.parent) { continue }
			merge_module_augmentation(c, augmentation)
		}
	}

	for &files in c.amalgamated_duplicates.values {
		syms := files.conflicting_symbols
		// If not many things conflict, issue individual errors
		if len(syms.keys) < 8 {
			for symbol_name, i in syms.keys {
				info := &syms.values[i]
				message := info.is_block_scoped ? diag.Cannot_redeclare_block_scoped_variable_0 : diag.Duplicate_identifier_0
				for node in info.first_file_locations {
					add_duplicate_declaration_error(c, node, message, symbol_name, info.second_file_locations[:])
				}
				for node in info.second_file_locations {
					add_duplicate_declaration_error(c, node, message, symbol_name, info.first_file_locations[:])
				}
			}
		} else {
			// Otherwise issue top-level error since the files appear very identical in terms of what they contain
			list := strings.join(syms.keys[:], ", ", c.allocator)
			d1 := create_diagnostic_for_node(c, files.first_file.root, diag.Definitions_of_the_following_identifiers_conflict_with_those_in_another_file_Colon_0, list)
			add_related_info(d1, create_diagnostic_for_node(c, files.second_file.root, diag.Conflicts_are_in_this_file))
			diagnostic_collection_add(&c.diagnostics, d1)
			d2 := create_diagnostic_for_node(c, files.second_file.root, diag.Definitions_of_the_following_identifiers_conflict_with_those_in_another_file_Colon_0, list)
			add_related_info(d2, create_diagnostic_for_node(c, files.first_file.root, diag.Conflicts_are_in_this_file))
			diagnostic_collection_add(&c.diagnostics, d2)
		}
	}
	c.amalgamated_duplicates = nil
}
