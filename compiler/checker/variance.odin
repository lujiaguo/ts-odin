package checker

// Variances, relation keys, recursion identities, property and signature
// identity (checker.ts typeCouldHaveTopLevelSingletonTypes .. compareSignaturesIdentical).

import "core:fmt"
import "core:strings"

import "../ast"
import "../core"

type_could_have_top_level_singleton_types :: proc(c: ^Checker, type: ^Type) -> bool {
	// 'boolean' is a union of 'true | false', but that's not useful in error reporting.
	if type.flags & TF_Boolean != 0 {
		return false
	}
	if type.flags & TF_Union_Or_Intersection != 0 {
		for t in union_types(type) {
			if type_could_have_top_level_singleton_types(c, t) { return true }
		}
		return false
	}
	if type.flags & TF_Instantiable != 0 {
		constraint := get_constraint_of_type(c, type)
		if constraint != nil && constraint != type {
			return type_could_have_top_level_singleton_types(c, constraint)
		}
	}
	return is_unit_type(type) || type.flags & TF_Template_Literal != 0 || type.flags & TF_String_Mapping != 0
}

get_exact_optional_unassignable_properties :: proc(c: ^Checker, source, target: ^Type) -> []^Symbol {
	if is_tuple_type(source) && is_tuple_type(target) { return nil }
	result: [dynamic]^Symbol
	for target_prop in get_properties_of_type(c, target) {
		if is_exact_optional_property_mismatch(c, get_type_of_property_of_type(c, source, target_prop.escaped_name), get_type_of_symbol(c, target_prop)) {
			append(&result, target_prop)
		}
	}
	return result[:]
}

is_exact_optional_property_mismatch :: proc(c: ^Checker, source, target: ^Type) -> bool {
	return source != nil && target != nil && maybe_type_of_kind(c, source, TF_Undefined) && contains_missing_type(c, target)
}

get_exact_optional_properties :: proc(c: ^Checker, type: ^Type) -> []^Symbol {
	result: [dynamic]^Symbol
	for target_prop in get_properties_of_type(c, type) {
		if contains_missing_type(c, get_type_of_symbol(c, target_prop)) {
			append(&result, target_prop)
		}
	}
	return result[:]
}

get_best_matching_type :: proc(c: ^Checker, source, target: ^Type, is_related_to := compare_types_assignable_comparer) -> ^Type {
	if t := find_matching_discriminant_type(c, source, target, is_related_to); t != nil { return t }
	if t := find_matching_type_reference_or_type_alias_reference(c, source, target); t != nil { return t }
	if t := find_best_type_for_object_literal(c, source, target); t != nil { return t }
	if t := find_best_type_for_invokable(c, source, target); t != nil { return t }
	return find_most_overlappy_type(c, source, target)
}

// Discriminator: TS `readonly [() => Type, __String]`.
Discriminator :: struct {
	get_discriminating_type: proc(c: ^Checker, data: rawptr) -> ^Type,
	data:                    rawptr,
	property_name:           string,
}

// Type_Relation_Predicate: TS `(source, target) => boolean | Ternary`.
Type_Relation_Predicate :: struct {
	func: proc(c: ^Checker, data: rawptr, s, t: ^Type) -> bool,
	data: rawptr,
}

discriminate_type_by_discriminable_items :: proc(c: ^Checker, target: ^Type, discriminators: []Discriminator, related: Type_Relation_Predicate) -> ^Type {
	types := union_types(target)
	include := make([]Ternary, len(types))
	for t, i in types {
		include[i] = t.flags & TF_Primitive != 0 ? T_False : T_True
	}
	for d in discriminators {
		// If the remaining target types include at least one with a matching
		// discriminant, eliminate those that have non-matching discriminants.
		matched := false
		for i in 0 ..< len(types) {
			if include[i] != T_False {
				target_type := get_type_of_property_or_index_signature_of_type(c, types[i], d.property_name)
				if target_type != nil {
					Ctx :: struct { related: Type_Relation_Predicate, target_type: ^Type }
					ctx := Ctx{related, target_type}
					if some_type(c, d.get_discriminating_type(c, d.data), proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
						x := cast(^Ctx)data
						return x.related.func(c, x.related.data, t, x.target_type)
					}, &ctx) {
						matched = true
					} else {
						include[i] = T_Maybe
					}
				}
			}
		}
		// Turn each Ternary.Maybe into Ternary.False if there was a match, otherwise revert to Ternary.True.
		for i in 0 ..< len(types) {
			if include[i] == T_Maybe {
				include[i] = matched ? T_False : T_True
			}
		}
	}
	has_false := false
	for x in include {
		if x == T_False { has_false = true; break }
	}
	filtered := target
	if has_false {
		kept: [dynamic]^Type
		for t, i in types {
			if include[i] != T_False { append(&kept, t) }
		}
		filtered = get_union_type(c, kept[:], .None)
	}
	return filtered.flags & TF_Never != 0 ? target : filtered
}

// isWeakType: an object type with at least one optional property and no
// required properties, call/construct signatures or index signatures.
is_weak_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if type.flags & TF_Object != 0 {
		resolved := resolve_structured_type_members(c, type)
		if len(resolved.call_signatures) == 0 && len(resolved.construct_signatures) == 0 && len(resolved.index_infos) == 0 && len(resolved.properties) > 0 {
			for p in resolved.properties {
				if .Optional not_in p.flags { return false }
			}
			return true
		}
		return false
	}
	if type.flags & TF_Substitution != 0 {
		return is_weak_type(c, type.data.(Substitution_Data).base_type)
	}
	if type.flags & TF_Intersection != 0 {
		for t in union_types(type) {
			if !is_weak_type(c, t) { return false }
		}
		return true
	}
	return false
}

has_common_properties :: proc(c: ^Checker, source, target: ^Type, is_comparing_jsx_attributes: bool) -> bool {
	for prop in get_properties_of_type(c, source) {
		if is_known_property(c, target, prop.escaped_name, is_comparing_jsx_attributes) {
			return true
		}
	}
	return false
}

get_variances :: proc(c: ^Checker, type: ^Type) -> []Variance_Flags {
	// Arrays and tuples are known to be covariant.
	if type == c.global_array_type || type == c.global_readonly_array_type || type.object_flags & OF_Tuple != 0 {
		return c.array_variances
	}
	return get_variances_worker(c, type.symbol, iface(type).type_parameters)
}

get_alias_variances :: proc(c: ^Checker, symbol: ^Symbol) -> []Variance_Flags {
	return get_variances_worker(c, symbol, get_symbol_links(c, symbol).type_parameters)
}

Variance_Marker_State :: struct {
	unmeasurable, unreliable: bool,
}

variance_marker_handler :: proc(c: ^Checker, only_unreliable: bool) {
	st := cast(^Variance_Marker_State)c.outofband_variance_marker_handler_data
	if only_unreliable {
		st.unreliable = true
	} else {
		st.unmeasurable = true
	}
}

// getVariancesWorker: an array with the variance of each type parameter,
// inferred by comparing instantiations of the generic type for type
// arguments with known relations. Returns the in-progress marker when
// invoked recursively for the given generic type.
get_variances_worker :: proc(c: ^Checker, symbol: ^Symbol, type_parameters: []^Type) -> []Variance_Flags {
	links := get_symbol_links(c, symbol)
	if raw_data(links.variances) == nil {
		old_variance_computation := c.in_variance_computation
		save_resolution_start := c.resolution_start
		if !c.in_variance_computation {
			c.in_variance_computation = true
			c.resolution_start = len(c.resolution_targets)
		}
		links.variances = variances_in_progress()
		variances := make([dynamic]Variance_Flags, 0, max(len(type_parameters), 1))
		for tp in type_parameters {
			modifiers := get_type_parameter_modifiers(c, tp)
			variance: Variance_Flags
			has_variance := true
			if .Out in modifiers {
				variance = .In in modifiers ? VF_Invariant : VF_Covariant
			} else if .In in modifiers {
				variance = VF_Contravariant
			} else {
				has_variance = false
			}
			if !has_variance {
				state: Variance_Marker_State
				old_handler := c.outofband_variance_marker_handler
				old_handler_data := c.outofband_variance_marker_handler_data
				c.outofband_variance_marker_handler = variance_marker_handler
				c.outofband_variance_marker_handler_data = &state
				// First compare instantiations where the type parameter is
				// replaced with marker types that have a known subtype
				// relationship.
				type_with_super := create_marker_type(c, symbol, tp, c.marker_super_type)
				type_with_sub := create_marker_type(c, symbol, tp, c.marker_sub_type)
				variance = (is_type_assignable_to(c, type_with_sub, type_with_super) ? VF_Covariant : VF_Invariant) |
					(is_type_assignable_to(c, type_with_super, type_with_sub) ? VF_Contravariant : VF_Invariant)
				// Bivariant instantiations may mean the type parameter is
				// independent: compare with marker types known to be unrelated.
				if variance == VF_Bivariant && is_type_assignable_to(c, create_marker_type(c, symbol, tp, c.marker_other_type), type_with_super) {
					variance = VF_Independent
				}
				c.outofband_variance_marker_handler = old_handler
				c.outofband_variance_marker_handler_data = old_handler_data
				if state.unmeasurable {
					variance |= VF_Unmeasurable
				}
				if state.unreliable {
					variance |= VF_Unreliable
				}
			}
			append(&variances, variance)
		}
		if !old_variance_computation {
			c.in_variance_computation = false
			c.resolution_start = save_resolution_start
		}
		links.variances = variances[:]
	}
	return links.variances
}

create_marker_type :: proc(c: ^Checker, symbol: ^Symbol, source: ^Type, target: ^Type) -> ^Type {
	mapper := make_unary_type_mapper(c, source, target)
	type := get_declared_type_of_symbol(c, symbol)
	if is_error_type(c, type) {
		return type
	}
	result: ^Type
	if .Type_Alias in symbol.flags {
		result = get_type_alias_instantiation(c, symbol, instantiate_types(c, get_symbol_links(c, symbol).type_parameters, mapper))
	} else {
		result = create_type_reference(c, type, instantiate_types(c, iface(type).type_parameters, mapper))
	}
	c.marker_types[result.id] = {}
	return result
}

is_marker_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return type.id in c.marker_types
}

get_type_parameter_modifiers :: proc(c: ^Checker, tp: ^Type) -> ast.Modifier_Flags {
	modifiers: ast.Modifier_Flags
	if tp.symbol != nil {
		for d in tp.symbol.declarations {
			modifiers += ast.get_effective_modifier_flags(d)
		}
	}
	return modifiers & ast.Modifier_Flags{.In, .Out, .Const}
}

// hasCovariantVoidArgument: the type reference has a 'void' type argument
// for a covariant type parameter.
has_covariant_void_argument :: proc(c: ^Checker, type_arguments: []^Type, variances: []Variance_Flags) -> bool {
	for v, i in variances {
		if v & VF_Variance_Mask == VF_Covariant && i < len(type_arguments) && type_arguments[i].flags & TF_Void != 0 {
			return true
		}
	}
	return false
}

is_unconstrained_type_parameter :: proc(c: ^Checker, type: ^Type) -> bool {
	return type.flags & TF_Type_Parameter != 0 && get_constraint_of_type_parameter(c, type) == nil
}

is_non_deferred_type_reference :: proc(type: ^Type) -> bool {
	return get_object_flags(type) & OF_Reference != 0 && type_ref(type).node == nil
}

is_type_reference_with_generic_arguments :: proc(c: ^Checker, type: ^Type) -> bool {
	if !is_non_deferred_type_reference(type) { return false }
	for t in get_type_arguments(c, type) {
		if t.flags & TF_Type_Parameter != 0 || is_type_reference_with_generic_arguments(c, t) { return true }
	}
	return false
}

Generic_Reference_Key_State :: struct {
	type_parameters:    [dynamic]^Type,
	constraint_marker:  string,
	ignore_constraints: bool,
}

get_generic_type_reference_relation_key :: proc(c: ^Checker, source, target: ^Type, post_fix: string, ignore_constraints: bool) -> string {
	st := Generic_Reference_Key_State{ignore_constraints = ignore_constraints}
	source_id := get_type_reference_id(c, &st, source, 0)
	target_id := get_type_reference_id(c, &st, target, 0)
	return fmt.aprintf("%s%s,%s%s", st.constraint_marker, source_id, target_id, post_fix)
}

// getTypeReferenceId(A<T, number, U>) returns "111=0-12=1" where A.id=111
// and number.id=12.
@(private="file")
get_type_reference_id :: proc(c: ^Checker, st: ^Generic_Reference_Key_State, type: ^Type, depth: int) -> string {
	b := strings.builder_make()
	fmt.sbprintf(&b, "%d", type_target(type).id)
	for t in get_type_arguments(c, type) {
		if t.flags & TF_Type_Parameter != 0 {
			if st.ignore_constraints || is_unconstrained_type_parameter(c, t) {
				index := -1
				for p, i in st.type_parameters {
					if p == t { index = i; break }
				}
				if index < 0 {
					index = len(st.type_parameters)
					append(&st.type_parameters, t)
				}
				fmt.sbprintf(&b, "=%d", index)
				continue
			}
			// Mark type references that reference constrained type parameters
			// so we know to look for a "broadest equivalent key".
			st.constraint_marker = "*"
		} else if depth < 4 && is_type_reference_with_generic_arguments(c, t) {
			fmt.sbprintf(&b, "<%s>", get_type_reference_id(c, st, t, depth + 1))
			continue
		}
		fmt.sbprintf(&b, "-%d", t.id)
	}
	return strings.to_string(b)
}

// getRelationKey: the relation key for two generic types uses the target's id
// plus ids of the type parameters; otherwise the type ids are used.
get_relation_key :: proc(c: ^Checker, source_in, target_in: ^Type, intersection_state: Intersection_State, relation: ^Relation, ignore_constraints: bool) -> string {
	source, target := source_in, target_in
	if relation == &c.identity_relation && source.id > target.id {
		source, target = target, source
	}
	post_fix := intersection_state != IS_None ? fmt.tprintf(":%d", intersection_state) : ""
	if is_type_reference_with_generic_arguments(c, source) && is_type_reference_with_generic_arguments(c, target) {
		return get_generic_type_reference_relation_key(c, source, target, post_fix, ignore_constraints)
	}
	return fmt.aprintf("%d,%d%s", source.id, target.id, post_fix)
}

// Property_Callback: TS forEachProperty callback returning a truthy value.
Property_Callback :: proc(c: ^Checker, p: ^Symbol, data: rawptr) -> bool

// forEachProperty: invoke the callback for each underlying property symbol of
// the given symbol; return true at the first callback returning true.
for_each_property :: proc(c: ^Checker, prop: ^Symbol, callback: Property_Callback, data: rawptr) -> bool {
	if get_check_flags(prop) & CF_Synthetic != 0 {
		for t in union_types(get_symbol_links(c, prop).containing_type) {
			p := get_property_of_type(c, t, prop.escaped_name)
			if p != nil && for_each_property(c, p, callback, data) {
				return true
			}
		}
		return false
	}
	return callback(c, prop, data)
}

// getDeclaringClass: the declaring class type of a property, or nil if the
// property is not declared in a class.
get_declaring_class :: proc(c: ^Checker, prop: ^Symbol) -> ^Type {
	if prop.parent != nil && .Class in prop.parent.flags {
		return get_declared_type_of_symbol(c, get_parent_of_symbol(c, prop))
	}
	return nil
}

// getTypeOfPropertyInBaseClass: the inherited type of the given property, or
// nil if it doesn't exist in a base class.
get_type_of_property_in_base_class :: proc(c: ^Checker, property: ^Symbol) -> ^Type {
	class_type := get_declaring_class(c, property)
	if class_type == nil { return nil }
	base_types := get_base_types(c, class_type)
	if len(base_types) == 0 { return nil }
	return get_type_of_property_of_type(c, base_types[0], property.escaped_name)
}

// isPropertyInClassDerivedFrom: some underlying source property is declared
// in a class that derives from the given base class.
is_property_in_class_derived_from :: proc(c: ^Checker, prop: ^Symbol, base_class: ^Type) -> bool {
	return for_each_property(c, prop, proc(c: ^Checker, sp: ^Symbol, data: rawptr) -> bool {
		source_class := get_declaring_class(c, sp)
		return source_class != nil ? has_base_type(c, source_class, cast(^Type)data) : false
	}, base_class)
}

// isValidOverrideOf: the source property is a valid override of protected
// parts of the target property.
is_valid_override_of :: proc(c: ^Checker, source_prop, target_prop: ^Symbol) -> bool {
	return !for_each_property(c, target_prop, proc(c: ^Checker, tp: ^Symbol, data: rawptr) -> bool {
		if .Protected in get_declaration_modifier_flags_from_symbol(c, tp) {
			return !is_property_in_class_derived_from(c, cast(^Symbol)data, get_declaring_class(c, tp))
		}
		return false
	}, source_prop)
}

// isClassDerivedFromDeclaringClasses: the class derives from each of the
// declaring classes of the protected constituents of the property; returns
// check_class or nil.
is_class_derived_from_declaring_classes :: proc(c: ^Checker, check_class: ^Type, prop: ^Symbol, writing: bool) -> ^Type {
	Ctx :: struct { check_class: ^Type, writing: bool }
	ctx := Ctx{check_class, writing}
	failed := for_each_property(c, prop, proc(c: ^Checker, p: ^Symbol, data: rawptr) -> bool {
		x := cast(^Ctx)data
		if .Protected in get_declaration_modifier_flags_from_symbol(c, p, x.writing) {
			return !has_base_type(c, x.check_class, get_declaring_class(c, p))
		}
		return false
	}, &ctx)
	return failed ? nil : check_class
}

// isDeeplyNestedType: the stack contains max_depth or more occurrences of
// types with the same recursion identity as the given type.
is_deeply_nested_type :: proc(c: ^Checker, type_in: ^Type, stack: []^Type, depth: int, max_depth := 3) -> bool {
	type := type_in
	if depth >= max_depth {
		if get_object_flags(type) & OF_Instantiated_Mapped == OF_Instantiated_Mapped {
			type = get_mapped_target_with_symbol(c, type)
		}
		if type.flags & TF_Intersection != 0 {
			for t in union_types(type) {
				if is_deeply_nested_type(c, t, stack, depth, max_depth) { return true }
			}
			return false
		}
		identity := get_recursion_identity(c, type)
		count := 0
		last_type_id: Type_Id = 0
		for i in 0 ..< depth {
			t := stack[i]
			if has_matching_recursion_identity(c, t, identity) {
				// Only count occurrences with a higher type id than the previous
				// occurrence (newer instantiations caused by recursion).
				if t.id >= last_type_id {
					count += 1
					if count >= max_depth {
						return true
					}
				}
				last_type_id = t.id
			}
		}
	}
	return false
}

// getMappedTargetWithSymbol: unwrap nested homomorphic mapped types and
// return the deepest target type that has a symbol.
get_mapped_target_with_symbol :: proc(c: ^Checker, type_in: ^Type) -> ^Type {
	type := type_in
	for get_object_flags(type) & OF_Instantiated_Mapped == OF_Instantiated_Mapped {
		target := get_modifiers_type_from_mapped_type(c, type)
		if target == nil { break }
		ok := target.symbol != nil
		if !ok && target.flags & TF_Intersection != 0 {
			for t in union_types(target) {
				if t.symbol != nil { ok = true; break }
			}
		}
		if !ok { break }
		type = target
	}
	return type
}

has_matching_recursion_identity :: proc(c: ^Checker, type_in: ^Type, identity: rawptr) -> bool {
	type := type_in
	if get_object_flags(type) & OF_Instantiated_Mapped == OF_Instantiated_Mapped {
		type = get_mapped_target_with_symbol(c, type)
	}
	if type.flags & TF_Intersection != 0 {
		for t in union_types(type) {
			if has_matching_recursion_identity(c, t, identity) { return true }
		}
		return false
	}
	return get_recursion_identity(c, type) == identity
}

// getRecursionIdentity: an object identity shared among multiple
// instantiations of the type.
get_recursion_identity :: proc(c: ^Checker, type_in: ^Type) -> rawptr {
	type := type_in
	// Object and array literals are known not to contain recursive references.
	if type.flags & TF_Object != 0 && !is_object_or_array_literal_type(type) {
		if get_object_flags(type) & OF_Reference != 0 && type_ref(type).node != nil {
			// Deferred type references are tracked through their AST node.
			return type_ref(type).node
		}
		if type.symbol != nil && !(get_object_flags(type) & OF_Anonymous != 0 && .Class in type.symbol.flags) {
			// Object types with a symbol are tracked by that symbol, excluding the
			// static side of a class.
			return type.symbol
		}
		if is_tuple_type(type) {
			return type_target(type)
		}
	}
	if type.flags & TF_Type_Parameter != 0 {
		// All "fresh" instantiations of a type parameter share its symbol.
		return type.symbol
	}
	if type.flags & TF_Indexed_Access != 0 {
		// Identity is the leftmost object type in a chain of indexed accesses.
		for {
			type = indexed_access_data(type).object_type
			if type.flags & TF_Indexed_Access == 0 { break }
		}
		return type
	}
	if type.flags & TF_Conditional != 0 {
		// The root object represents the origin of the conditional type.
		return conditional_data(type).root
	}
	return type
}

is_property_identical_to :: proc(c: ^Checker, source_prop, target_prop: ^Symbol) -> bool {
	return compare_properties(c, source_prop, target_prop, compare_types_identical_comparer) != T_False
}

// compareProperties: two members are identical when they are public
// properties with identical names, optionality and types, or private or
// protected properties originating in the same declaration with identical types.
compare_properties :: proc(c: ^Checker, source_prop, target_prop: ^Symbol, compare_types: Type_Comparer) -> Ternary {
	if source_prop == target_prop {
		return T_True
	}
	source_prop_accessibility := get_declaration_modifier_flags_from_symbol(c, source_prop) & ast.MODIFIER_NON_PUBLIC_ACCESSIBILITY
	target_prop_accessibility := get_declaration_modifier_flags_from_symbol(c, target_prop) & ast.MODIFIER_NON_PUBLIC_ACCESSIBILITY
	if source_prop_accessibility != target_prop_accessibility {
		return T_False
	}
	if source_prop_accessibility != {} {
		if get_target_symbol(c, source_prop) != get_target_symbol(c, target_prop) {
			return T_False
		}
	} else {
		if (.Optional in source_prop.flags) != (.Optional in target_prop.flags) {
			return T_False
		}
	}
	if is_readonly_symbol(c, source_prop) != is_readonly_symbol(c, target_prop) {
		return T_False
	}
	return compare(c, compare_types, get_type_of_symbol(c, source_prop), get_type_of_symbol(c, target_prop))
}

is_matching_signature :: proc(c: ^Checker, source, target: ^Signature, partial_match: bool) -> bool {
	source_parameter_count := get_parameter_count(c, source)
	target_parameter_count := get_parameter_count(c, target)
	source_min_argument_count := get_min_argument_count(c, source)
	target_min_argument_count := get_min_argument_count(c, target)
	source_has_rest_parameter := has_effective_rest_parameter(c, source)
	target_has_rest_parameter := has_effective_rest_parameter(c, target)
	// The same number of required, optional, and rest parameters.
	if source_parameter_count == target_parameter_count && source_min_argument_count == target_min_argument_count && source_has_rest_parameter == target_has_rest_parameter {
		return true
	}
	// A partial match: the target has no fewer required parameters.
	if partial_match && source_min_argument_count <= target_min_argument_count {
		return true
	}
	return false
}

// compareSignaturesIdentical: see signatureRelatedTo.
compare_signatures_identical :: proc(c: ^Checker, source_in, target: ^Signature, partial_match, ignore_this_types, ignore_return_types: bool, compare_types: Type_Comparer) -> Ternary {
	source := source_in
	if source == target {
		return T_True
	}
	if !is_matching_signature(c, source, target, partial_match) {
		return T_False
	}
	// Check that the two signatures have the same number of type parameters.
	if len(source.type_parameters) != len(target.type_parameters) {
		return T_False
	}
	// Check that type parameter constraints and defaults match; if so,
	// instantiate the source signature with the type parameters of the target.
	if target.type_parameters != nil {
		mapper := create_type_mapper(c, source.type_parameters, target.type_parameters)
		for i in 0 ..< len(target.type_parameters) {
			s := source.type_parameters[i]
			t := target.type_parameters[i]
			if s == t { continue }
			sc := instantiate_type(c, get_constraint_from_type_parameter(c, s), mapper)
			tc := get_constraint_from_type_parameter(c, t)
			sd := instantiate_type(c, get_default_from_type_parameter(c, s), mapper)
			td := get_default_from_type_parameter(c, t)
			if !(compare(c, compare_types, sc != nil ? sc : c.unknown_type, tc != nil ? tc : c.unknown_type) != T_False &&
			     compare(c, compare_types, sd != nil ? sd : c.unknown_type, td != nil ? td : c.unknown_type) != T_False) {
				return T_False
			}
		}
		source = instantiate_signature(c, source, mapper, true)
	}
	result := T_True
	if !ignore_this_types {
		source_this_type := get_this_type_of_signature(c, source)
		if source_this_type != nil {
			target_this_type := get_this_type_of_signature(c, target)
			if target_this_type != nil {
				related := compare(c, compare_types, source_this_type, target_this_type)
				if related == T_False {
					return T_False
				}
				result &= related
			}
		}
	}
	target_len := get_parameter_count(c, target)
	for i in 0 ..< target_len {
		s := get_type_at_position(c, source, i)
		t := get_type_at_position(c, target, i)
		related := compare(c, compare_types, t, s)
		if related == T_False {
			return T_False
		}
		result &= related
	}
	if !ignore_return_types {
		source_type_predicate := get_type_predicate_of_signature(c, source)
		target_type_predicate := get_type_predicate_of_signature(c, target)
		if source_type_predicate != nil || target_type_predicate != nil {
			result &= compare_type_predicates_identical(c, source_type_predicate, target_type_predicate, compare_types)
		} else {
			result &= compare(c, compare_types, get_return_type_of_signature(c, source), get_return_type_of_signature(c, target))
		}
	}
	return result
}

compare_type_predicates_identical :: proc(c: ^Checker, source, target: ^Type_Predicate, compare_types: Type_Comparer) -> Ternary {
	if !(source != nil && target != nil && type_predicate_kinds_match(source, target)) { return T_False }
	if source.type == target.type { return T_True }
	if source.type != nil && target.type != nil { return compare(c, compare_types, source.type, target.type) }
	return T_False
}

literal_types_with_same_base_type :: proc(c: ^Checker, types: []^Type) -> bool {
	common_base_type: ^Type
	for t in types {
		if t.flags & TF_Never == 0 {
			base_type := get_base_type_of_literal_type(c, t)
			if common_base_type == nil { common_base_type = base_type }
			if base_type == t || base_type != common_base_type {
				return false
			}
		}
	}
	return true
}

get_combined_type_flags :: proc(types: []^Type) -> Type_Flags {
	flags: Type_Flags
	for t in types {
		flags |= t.flags & TF_Union != 0 ? get_combined_type_flags(union_types(t)) : t.flags
	}
	return flags
}

get_common_supertype :: proc(c: ^Checker, types: []^Type) -> ^Type {
	if len(types) == 1 {
		return types[0]
	}
	// Remove nullable types from each of the candidates.
	primary_types := types
	changed := false
	if c.strict_null_checks {
		mapped := make([]^Type, len(types))
		for t, i in types {
			mapped[i] = filter_type(c, t, proc(c: ^Checker, u: ^Type, _: rawptr) -> bool { return u.flags & TF_Nullable == 0 })
			if mapped[i] != t { changed = true }
		}
		if changed { primary_types = mapped }
	}
	// When the candidate types are all literal types with the same base type,
	// return a union of those literal types. Otherwise, return the leftmost
	// type for which no type to the right is a supertype.
	super_type_or_union := literal_types_with_same_base_type(c, primary_types) ? get_union_type(c, primary_types) : get_single_common_supertype(c, primary_types)
	// Add any nullable types that occurred in the candidates back to the result.
	return !changed ? super_type_or_union : get_nullable_type(c, super_type_or_union, get_combined_type_flags(types) & TF_Nullable)
}

get_single_common_supertype :: proc(c: ^Checker, types: []^Type) -> ^Type {
	// First, find the leftmost type for which no type to the right is a strict
	// supertype; if that type is a strict supertype of all other candidates,
	// return it. Otherwise, return the leftmost type for which no type to the
	// right is a (regular) supertype.
	candidate := types[0]
	for t in types[1:] {
		if is_type_strict_subtype_of(c, candidate, t) { candidate = t }
	}
	all := true
	for t in types {
		if !(t == candidate || is_type_strict_subtype_of(c, t, candidate)) { all = false; break }
	}
	if all { return candidate }
	s := types[0]
	for t in types[1:] {
		if is_type_subtype_of(c, s, t) { s = t }
	}
	return s
}

// getCommonSubtype: the leftmost type for which no type to the right is a subtype.
get_common_subtype :: proc(c: ^Checker, types: []^Type) -> ^Type {
	s := types[0]
	for t in types[1:] {
		if is_type_subtype_of(c, t, s) { s = t }
	}
	return s
}

is_array_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return get_object_flags(type) & OF_Reference != 0 && (type_target(type) == c.global_array_type || type_target(type) == c.global_readonly_array_type)
}

is_readonly_array_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return get_object_flags(type) & OF_Reference != 0 && type_target(type) == c.global_readonly_array_type
}

is_array_or_tuple_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return is_array_type(c, type) || is_tuple_type(type)
}

is_mutable_array_or_tuple :: proc(c: ^Checker, type: ^Type) -> bool {
	return is_array_type(c, type) && !is_readonly_array_type(c, type) || is_tuple_type(type) && !iface(type_target(type)).tuple.readonly
}

get_element_type_of_array_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return is_array_type(c, type) ? get_type_arguments(c, type)[0] : nil
}

// isArrayLikeType: a reference to the global Array or ReadonlyArray type, or
// a non-nullable type assignable to ReadonlyArray<any>.
is_array_like_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return is_array_type(c, type) || type.flags & TF_Nullable == 0 && is_type_assignable_to(c, type, c.any_readonly_array_type)
}

is_mutable_array_like_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return is_mutable_array_or_tuple(c, type) || type.flags & (TF_Any | TF_Nullable) == 0 && is_type_assignable_to(c, type, c.any_array_type)
}

get_single_base_for_non_augmenting_subtype :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if get_object_flags(type) & OF_Reference == 0 || get_object_flags(type_target(type)) & OF_Class_Or_Interface == 0 {
		return nil
	}
	if get_object_flags(type) & OF_Identical_Base_Type_Calculated != 0 {
		return get_object_flags(type) & OF_Identical_Base_Type_Exists != 0 ? type_ref(type).cached_equivalent_base_type : nil
	}
	type.object_flags |= OF_Identical_Base_Type_Calculated
	target := type_target(type)
	if get_object_flags(target) & OF_Class != 0 {
		base_type_node := get_base_type_node_of_class(target)
		// A base type expression may circularly reference the class itself, so
		// we only check base types specified as simple qualified names.
		if base_type_node != nil {
			expr := ast.expression_of(base_type_node)
			if expr != nil && expr.kind != .Identifier && expr.kind != .Property_Access_Expression {
				return nil
			}
		}
	}
	bases := get_base_types(c, target)
	if len(bases) != 1 {
		return nil
	}
	if ast.symbol_table_len(get_members_of_symbol(c, type.symbol)) > 0 {
		return nil // Members may subtype members in the base: do a full structural comparison.
	}
	tps := iface(target).type_parameters
	type_arguments := get_type_arguments(c, type)
	instantiated_base := len(tps) == 0 ? bases[0] : instantiate_type(c, bases[0], create_type_mapper(c, tps, type_arguments[:len(tps)]))
	if len(type_arguments) > len(tps) {
		instantiated_base = get_type_with_this_argument(c, instantiated_base, type_arguments[len(type_arguments) - 1])
	}
	type.object_flags |= OF_Identical_Base_Type_Exists
	type_ref(type).cached_equivalent_base_type = instantiated_base
	return instantiated_base
}

is_empty_literal_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return c.strict_null_checks ? type == c.implicit_never_type : type == c.undefined_widening_type
}

is_empty_array_literal_type :: proc(c: ^Checker, type: ^Type) -> bool {
	element_type := get_element_type_of_array_type(c, type)
	return element_type != nil && is_empty_literal_type(c, element_type)
}

is_tuple_like_type :: proc(c: ^Checker, type: ^Type) -> bool {
	if is_tuple_type(type) || get_property_of_type(c, type, "0") != nil { return true }
	if is_array_like_type(c, type) {
		length_type := get_type_of_property_of_type(c, type, "length")
		if length_type != nil {
			return every_type(c, length_type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return t.flags & TF_Number_Literal != 0 })
		}
	}
	return false
}

is_array_or_tuple_like_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return is_array_like_type(c, type) || is_tuple_like_type(c, type)
}

get_tuple_element_type :: proc(c: ^Checker, type: ^Type, index: int) -> ^Type {
	prop_type := get_type_of_property_of_type(c, type, itoa(index))
	if prop_type != nil {
		return prop_type
	}
	if every_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return is_tuple_type(t) }) {
		return get_tuple_element_type_out_of_start_count(c, type, index, core.is_true(c.options.no_unchecked_indexed_access) ? c.undefined_type : nil)
	}
	return nil
}

is_neither_unit_type_nor_never :: proc(type: ^Type) -> bool {
	return type.flags & (TF_Unit | TF_Never) == 0
}

is_unit_like_type :: proc(c: ^Checker, type: ^Type) -> bool {
	// Intersections that reduce to 'never' are not unit types.
	t := get_base_constraint_or_type(c, type)
	// Scan intersections such that tagged literal types are considered unit types.
	if t.flags & TF_Intersection != 0 {
		for u in union_types(t) {
			if is_unit_type(u) { return true }
		}
		return false
	}
	return is_unit_type(t)
}

extract_unit_type :: proc(type: ^Type) -> ^Type {
	if type.flags & TF_Intersection != 0 {
		for t in union_types(type) {
			if is_unit_type(t) { return t }
		}
	}
	return type
}

is_literal_type :: proc(type: ^Type) -> bool {
	if type.flags & TF_Boolean != 0 { return true }
	if type.flags & TF_Union != 0 {
		if type.flags & TF_Enum_Literal != 0 { return true }
		for t in union_types(type) {
			if !is_unit_type(t) { return false }
		}
		return true
	}
	return is_unit_type(type)
}

get_base_type_of_literal_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Enum_Like != 0 { return get_base_type_of_enum_like_type(c, type) }
	if type.flags & (TF_String_Literal | TF_Template_Literal | TF_String_Mapping) != 0 { return c.string_type }
	if type.flags & TF_Number_Literal != 0 { return c.number_type }
	if type.flags & TF_BigInt_Literal != 0 { return c.bigint_type }
	if type.flags & TF_Boolean_Literal != 0 { return c.boolean_type }
	if type.flags & TF_Union != 0 { return get_base_type_of_literal_type_union(c, type) }
	return type
}

get_base_type_of_literal_type_union :: proc(c: ^Checker, type: ^Type) -> ^Type {
	key := fmt.aprintf("B%d", type.id)
	if t, ok := c.cached_types[key]; ok { return t }
	t := map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_base_type_of_literal_type(c, t) })
	c.cached_types[key] = t
	return t
}

// getBaseTypeOfLiteralTypeForComparison: like getBaseTypeOfLiteralType, but
// treats enum literals as strings/numbers instead of their enum base type.
get_base_type_of_literal_type_for_comparison :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & (TF_String_Literal | TF_Template_Literal | TF_String_Mapping) != 0 { return c.string_type }
	if type.flags & (TF_Number_Literal | TF_Enum) != 0 { return c.number_type }
	if type.flags & TF_BigInt_Literal != 0 { return c.bigint_type }
	if type.flags & TF_Boolean_Literal != 0 { return c.boolean_type }
	if type.flags & TF_Union != 0 {
		return map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_base_type_of_literal_type_for_comparison(c, t) })
	}
	return type
}

get_widened_literal_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Enum_Like != 0 && is_fresh_literal_type(type) { return get_base_type_of_enum_like_type(c, type) }
	if type.flags & TF_String_Literal != 0 && is_fresh_literal_type(type) { return c.string_type }
	if type.flags & TF_Number_Literal != 0 && is_fresh_literal_type(type) { return c.number_type }
	if type.flags & TF_BigInt_Literal != 0 && is_fresh_literal_type(type) { return c.bigint_type }
	if type.flags & TF_Boolean_Literal != 0 && is_fresh_literal_type(type) { return c.boolean_type }
	if type.flags & TF_Union != 0 {
		return map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_widened_literal_type(c, t) })
	}
	return type
}

get_widened_unique_es_symbol_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_Unique_ES_Symbol != 0 { return c.es_symbol_type }
	if type.flags & TF_Union != 0 {
		return map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_widened_unique_es_symbol_type(c, t) })
	}
	return type
}

get_widened_literal_like_type_for_contextual_type :: proc(c: ^Checker, type_in: ^Type, contextual_type: ^Type) -> ^Type {
	type := type_in
	if !is_literal_of_contextual_type(c, type, contextual_type) {
		type = get_widened_unique_es_symbol_type(c, get_widened_literal_type(c, type))
	}
	return get_regular_type_of_literal_type(c, type)
}

get_widened_literal_like_type_for_contextual_return_type_if_needed :: proc(c: ^Checker, type: ^Type, contextual_signature_return_type: ^Type, is_async: bool) -> ^Type {
	if type != nil && is_unit_type(type) {
		contextual_type: ^Type
		if contextual_signature_return_type != nil {
			contextual_type = is_async ? get_promised_type_of_promise(c, contextual_signature_return_type) : contextual_signature_return_type
		}
		return get_widened_literal_like_type_for_contextual_type(c, type, contextual_type)
	}
	return type
}

get_widened_literal_like_type_for_contextual_iteration_type_if_needed :: proc(c: ^Checker, type: ^Type, contextual_signature_return_type: ^Type, kind: Iteration_Type_Kind, is_async_generator: bool) -> ^Type {
	if type != nil && is_unit_type(type) {
		contextual_type: ^Type
		if contextual_signature_return_type != nil {
			contextual_type = get_iteration_type_of_generator_function_return_type(c, kind, contextual_signature_return_type, is_async_generator)
		}
		return get_widened_literal_like_type_for_contextual_type(c, type, contextual_type)
	}
	return type
}

// isTupleType: the type was written as a tuple type literal.
is_tuple_type :: proc(type: ^Type) -> bool {
	return get_object_flags(type) & OF_Reference != 0 && type_target(type).object_flags & OF_Tuple != 0
}

is_generic_tuple_type :: proc(type: ^Type) -> bool {
	return is_tuple_type(type) && iface(type_target(type)).tuple.combined_flags & EF_Variadic != {}
}

is_single_element_generic_tuple_type :: proc(c: ^Checker, type: ^Type) -> bool {
	return is_generic_tuple_type(type) && len(iface(type_target(type)).tuple.element_flags) == 1
}

is_tuple_type_structure_matching :: proc(t1, t2: ^Type) -> bool {
	if get_type_reference_arity(t1) != get_type_reference_arity(t2) { return false }
	f1 := iface(type_target(t1)).tuple.element_flags
	f2 := iface(type_target(t2)).tuple.element_flags
	for f, i in f1 {
		if (f & EF_Variable) != (f2[i] & EF_Variable) { return false }
	}
	return true
}

is_zero_big_int :: proc(type: ^Type) -> bool {
	v, ok := type.data.(Literal_Data).value.(Pseudo_Big_Int)
	return ok && v.base10_value == "0"
}

remove_definitely_falsy_types :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return filter_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> bool { return has_type_facts(c, t, TFA_Truthy) })
}

extract_definitely_falsy_types :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return map_type(c, type, proc(c: ^Checker, t: ^Type, _: rawptr) -> ^Type { return get_definitely_falsy_part_of_type(c, t) })
}

get_definitely_falsy_part_of_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if type.flags & TF_String != 0 { return c.empty_string_type }
	if type.flags & TF_Number != 0 { return c.zero_type }
	if type.flags & TF_BigInt != 0 { return c.zero_big_int_type }
	if type == c.regular_false_type || type == c.false_type || type.flags & (TF_Void | TF_Undefined | TF_Null | TF_Any_Or_Unknown) != 0 {
		return type
	}
	if type.flags & TF_String_Literal != 0 {
		if s, ok := type.data.(Literal_Data).value.(string); ok && s == "" { return type }
	}
	if type.flags & TF_Number_Literal != 0 {
		if n, ok := type.data.(Literal_Data).value.(f64); ok && n == 0 { return type }
	}
	if type.flags & TF_BigInt_Literal != 0 && is_zero_big_int(type) { return type }
	return c.never_type
}

// getNullableType: add undefined or null or both to a type if they are missing.
get_nullable_type :: proc(c: ^Checker, type: ^Type, flags: Type_Flags) -> ^Type {
	missing := (flags & ~type.flags) & (TF_Undefined | TF_Null)
	if missing == {} { return type }
	if missing == TF_Undefined { return get_union_type(c, []^Type{type, c.undefined_type}) }
	if missing == TF_Null { return get_union_type(c, []^Type{type, c.null_type}) }
	return get_union_type(c, []^Type{type, c.undefined_type, c.null_type})
}

get_optional_type :: proc(c: ^Checker, type: ^Type, is_property := false) -> ^Type {
	assert(c.strict_null_checks)
	missing_or_undefined := is_property ? c.undefined_or_missing_type : c.undefined_type
	if type == missing_or_undefined || type.flags & TF_Union != 0 && union_types(type)[0] == missing_or_undefined {
		return type
	}
	return get_union_type(c, []^Type{type, missing_or_undefined})
}

get_global_non_nullable_type_instantiation :: proc(c: ^Checker, type: ^Type) -> ^Type {
	if c.deferred_global_non_nullable_type_alias == nil {
		c.deferred_global_non_nullable_type_alias = get_global_symbol(c, "NonNullable", {.Type_Alias}, nil)
		if c.deferred_global_non_nullable_type_alias == nil { c.deferred_global_non_nullable_type_alias = c.unknown_symbol }
	}
	if c.deferred_global_non_nullable_type_alias != c.unknown_symbol {
		return get_type_alias_instantiation(c, c.deferred_global_non_nullable_type_alias, clone_types([]^Type{type}))
	}
	return get_intersection_type(c, []^Type{type, c.empty_object_type})
}

get_non_nullable_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return c.strict_null_checks ? get_adjusted_type_with_facts(c, type, TFA_NE_Undefined_Or_Null) : type
}

add_optional_type_marker :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return c.strict_null_checks ? get_union_type(c, []^Type{type, c.optional_type}) : type
}

remove_optional_type_marker :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return c.strict_null_checks ? remove_type(c, type, c.optional_type) : type
}

propagate_optional_type_marker :: proc(c: ^Checker, type: ^Type, node: ^Node, was_optional: bool) -> ^Type {
	if !was_optional { return type }
	return ast.is_outermost_optional_chain(node) ? get_optional_type(c, type) : add_optional_type_marker(c, type)
}

get_optional_expression_type :: proc(c: ^Checker, expr_type: ^Type, expression: ^Node) -> ^Type {
	if ast.is_expression_of_optional_chain_root(expression) { return get_non_nullable_type(c, expr_type) }
	if ast.is_optional_chain(expression) { return remove_optional_type_marker(c, expr_type) }
	return expr_type
}

remove_missing_type :: proc(c: ^Checker, type: ^Type, is_optional: bool) -> ^Type {
	return c.exact_optional_property_types && is_optional ? remove_type(c, type, c.missing_type) : type
}

remove_missing_or_undefined_type :: proc(c: ^Checker, type: ^Type) -> ^Type {
	return c.exact_optional_property_types ? remove_type(c, type, c.missing_type) : get_type_with_facts(c, type, TFA_NE_Undefined)
}

// isCoercibleUnderDoubleEquals: source is potentially coercible to target
// under `==` (see narrowTypeByEquality).
is_coercible_under_double_equals :: proc(source, target: ^Type) -> bool {
	return source.flags & (TF_Number | TF_String | TF_Boolean_Literal) != {} && target.flags & (TF_Number | TF_String | TF_Boolean) != {}
}
