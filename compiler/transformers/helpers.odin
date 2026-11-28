package transformers

// Emit helper factory (TS factory/emitHelpers.ts createEmitHelperFactory).

import "../ast"
import ef "../emitter"

get_unscoped_helper_name :: proc(name: string) -> ^Node {
	return ast.set_emit_flags(ef.create_identifier(name), {.Helper_Name, .Advise_On_Emit_Node})
}

create_rest_helper :: proc(ctx: ^Context, value: ^Node, elements: []^Node, computed_temps: []^Node, location: ^Node) -> ^Node {
	request_emit_helper(ctx, &REST_HELPER)
	property_names := make([dynamic]^Node)
	offset := 0
	for i in 0 ..< len(elements) - 1 {
		pn := try_get_property_name_of_binding_or_assignment_element(elements[i])
		if pn == nil { continue }
		if pn.kind == .Computed_Property_Name {
			temp := computed_temps[offset]
			offset += 1
			append(&property_names, ef.create_conditional(ef.create_type_check(temp, "symbol"), temp, ef.create_binary(temp, .Plus_Token, ef.create_string_literal(""))))
		} else {
			append(&property_names, ef.create_string_literal_from_node(pn))
		}
	}
	arr := ef.create_array_literal(ef.list_of(property_names))
	if location != nil { ef.set_text_range(arr, location) }
	return ef.create_call(get_unscoped_helper_name("__rest"), nil, ef.lists(value, arr))
}

// create_read_helper: count < 0 means no count argument.
create_read_helper :: proc(ctx: ^Context, iterator_record: ^Node, count: int) -> ^Node {
	request_emit_helper(ctx, &READ_HELPER)
	if count >= 0 {
		return ef.create_call(get_unscoped_helper_name("__read"), nil, ef.lists(iterator_record, ef.create_numeric_literal_f64(f64(count))))
	}
	return ef.create_call(get_unscoped_helper_name("__read"), nil, ef.list1(iterator_record))
}
