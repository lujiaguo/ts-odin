package checker

// Type printer: a direct string writer that mirrors the TypeScript node
// builder + printer pair (typeToTypeNodeHelper and friends) closely enough to
// reproduce the type text tsc shows in diagnostics. Instead of building type
// nodes and then printing them, each step returns the printed text together
// with the syntactic kind of the node it stands for, which is all the
// parenthesizer rules need.

import "core:strings"
import "../ast"
import "../jsnum"
import "../scanner"
import "../program"

DEFAULT_MAXIMUM_TRUNCATION_LENGTH :: 160
NO_TRUNCATION_MAXIMUM_TRUNCATION_LENGTH :: 1_000_000

P_Kind :: enum u8 {
	Other,
	Union,
	Intersection,
	Function,
	Constructor,
	Conditional,
	Type_Operator,
	Infer,
	Type_Query,
}

// A printed type node. ref_name is set when the node is a type reference
// whose name is a single identifier (isIdentifierTypeReference).
P :: struct {
	s:        string,
	kind:     P_Kind,
	ref_name: string,
}

Depth_Key :: struct {
	p:    rawptr,
	ctor: bool,
}

Printer :: struct {
	no_context: bool, // getNameOfSymbolAsWritten without a NodeBuilderContext
	c:                     ^Checker,
	flags:                 Type_Format_Flags,
	enclosing:             ^Node,
	approx:                int,
	max_len:               int,
	truncating:            bool,
	no_symbol_chain:       bool,
	visited:               map[Type_Id]bool,
	symbol_depth:          map[Depth_Key]int,
	infer_type_parameters: []^Type,
	// GenerateNamesForShadowedTypeParams state
	tp_names:              map[Type_Id]string,
	tp_names_by_text:      map[string]bool,
	tp_next_count:         map[string]int,
	mapper:                ^Type_Mapper, // of the signature being printed (enterNewScope)
	reverse_mapped_stack:  [dynamic]^Symbol,
}

Tp_Scope :: struct {
	names:     map[Type_Id]string,
	by_text:   map[string]bool,
	next:      map[string]int,
	enclosing: ^Node,
	active:    bool,
}

@(private = "file")
shadows_names :: proc(pr: ^Printer) -> bool { return pr.flags & TFF_Generate_Names_For_Shadowed_Type_Params != 0 }

// typeParameterShadowsOtherTypeParameterInScope
@(private = "file")
type_parameter_shadows :: proc(pr: ^Printer, name: string, tp: ^Type) -> bool {
	if pr.enclosing == nil { return false }
	result := resolve_name(pr.c, pr.enclosing, name, ast.SYMBOL_TYPE, nil, false)
	return result != nil && .Type_Parameter in result.flags && result != tp.symbol
}

// typeParameterToName
pr_type_parameter_name :: proc(pr: ^Printer, tp: ^Type) -> string {
	raw := tp.symbol != nil ? ast.symbol_name(tp.symbol) : "T"
	if !shadows_names(pr) { return raw }
	if cached, ok := pr.tp_names[tp.id]; ok { return cached }
	i := pr.tp_next_count[raw]
	text := raw
	for pr.tp_names_by_text[text] || type_parameter_shadows(pr, text, tp) {
		i += 1
		text = strings.concatenate({raw, "_", itoa(i)})
	}
	pr.tp_next_count[raw] = i
	pr.tp_names[tp.id] = text
	pr.tp_names_by_text[text] = true
	return text
}

// enterNewScope (type parameter part): copies the naming state and adds a
// fake scope holding the type parameters, so references inside resolve to
// them and outer ones count as shadowed.
pr_enter_scope :: proc(pr: ^Printer, type_parameters: []^Type, params: []^Symbol = nil) -> Tp_Scope {
	if len(params) > 0 && pr.enclosing != nil {
		// the "params" fake scope: the signature's parameters (and the
		// names bound by their patterns) are visible inside it
		saved := Tp_Scope{pr.tp_names, pr.tp_names_by_text, pr.tp_next_count, pr.enclosing, true}
		fake := new(Node)
		fake.kind = .Block
		fake.flags = {.Synthesized}
		fake.pos, fake.end = -1, -1
		fake.parent = pr.enclosing
		fake.locals = ast.symbol_table_make(context.allocator)
		bind :: proc(c: ^Checker, locals: ^ast.Symbol_Table, n: ^Node) {
			if n == nil { return }
			#partial switch n.kind {
			case .Object_Binding_Pattern, .Array_Binding_Pattern:
				for e in n.data.(ast.List_Node).list.nodes {
					if e.kind != .Binding_Element { continue }
					en := e.data.(ast.Variable_Like).name
					if en != nil && en.kind == .Identifier {
						if s := get_symbol_of_declaration(c, e); s != nil { ast.symbol_table_set(locals, ast.symbol_name(s), s) }
					} else { bind(c, locals, en) }
				}
			}
		}
		for p in params {
			d := get_declaration_of_kind(p, .Parameter)
			if d != nil && d.data.(ast.Variable_Like).name != nil && d.data.(ast.Variable_Like).name.kind != .Identifier {
				bind(pr.c, fake.locals, d.data.(ast.Variable_Like).name)
			} else {
				ast.symbol_table_set(fake.locals, ast.symbol_name(p), p)
			}
		}
		pr.enclosing = fake
		inner := pr_enter_scope(pr, type_parameters)
		if inner.active {
			inner.enclosing = saved.enclosing
			return inner
		}
		pr.tp_names = clone_map(saved.names)
		pr.tp_names_by_text = clone_map(saved.by_text)
		pr.tp_next_count = clone_map(saved.next)
		return saved
	}
	if !shadows_names(pr) { return {} }
	saved := Tp_Scope{pr.tp_names, pr.tp_names_by_text, pr.tp_next_count, pr.enclosing, true}
	pr.tp_names = clone_map(saved.names)
	pr.tp_names_by_text = clone_map(saved.by_text)
	pr.tp_next_count = clone_map(saved.next)
	if pr.enclosing != nil && len(type_parameters) > 0 {
		fake := new(Node)
		fake.kind = .Block
		fake.flags = {.Synthesized}
		fake.pos, fake.end = -1, -1
		fake.parent = pr.enclosing
		fake.locals = ast.symbol_table_make(context.allocator)
		for tp in type_parameters {
			if tp.symbol == nil { continue }
			ast.symbol_table_set(fake.locals, pr_type_parameter_name(pr, tp), tp.symbol)
		}
		pr.enclosing = fake
	}
	return saved
}

@(private = "file")
clone_map :: proc(m: map[$K]$V) -> map[K]V {
	r := make(map[K]V)
	for k, v in m { r[k] = v }
	return r
}

pr_exit_scope :: proc(pr: ^Printer, saved: Tp_Scope) {
	if !saved.active { return }
	pr.tp_names = saved.names
	pr.tp_names_by_text = saved.by_text
	pr.tp_next_count = saved.next
	pr.enclosing = saved.enclosing
}

@(private = "file")
cat :: proc(parts: ..string) -> string {
	return strings.concatenate(parts)
}

@(private = "file")
txt :: proc(s: string, kind := P_Kind.Other) -> P {
	return P{s = s, kind = kind}
}

@(private = "file")
paren :: proc(p: P) -> P {
	return P{s = cat("(", p.s, ")")}
}

// parenthesizeCheckTypeOfConditionalType
@(private = "file")
par_check :: proc(p: P) -> P {
	#partial switch p.kind {
	case .Function, .Constructor, .Conditional: return paren(p)
	}
	return p
}

@(private = "file")
par_extends :: proc(p: P) -> P {
	return p.kind == .Conditional ? paren(p) : p
}

// parenthesizeConstituentTypeOfUnionType / OfIntersectionType (identical)
@(private = "file")
par_member :: proc(p: P) -> P {
	#partial switch p.kind {
	case .Union, .Intersection: return paren(p)
	}
	return par_check(p)
}

// parenthesizeOperandOfTypeOperator
@(private = "file")
par_operand :: proc(p: P) -> P {
	return par_member(p)
}

@(private = "file")
par_readonly_operand :: proc(p: P) -> P {
	if p.kind == .Type_Operator { return paren(p) }
	return par_operand(p)
}

// parenthesizeNonArrayTypeOfPostfixType
@(private = "file")
par_postfix :: proc(p: P) -> P {
	#partial switch p.kind {
	case .Infer, .Type_Operator, .Type_Query: return paren(p)
	}
	return par_operand(p)
}

@(private = "file")
join_p :: proc(items: []P, sep: string) -> string {
	b := strings.builder_make()
	for it, i in items {
		if i > 0 { strings.write_string(&b, sep) }
		strings.write_string(&b, it.s)
	}
	return strings.to_string(b)
}

@(private = "file")
join_s :: proc(items: []string, sep: string) -> string {
	return strings.join(items, sep)
}

printer_make :: proc(c: ^Checker, enclosing: ^Node, flags: Type_Format_Flags) -> Printer {
	pr := Printer{c = c, flags = flags, enclosing = enclosing}
	pr.max_len = flags & TFF_No_Truncation != 0 ? NO_TRUNCATION_MAXIMUM_TRUNCATION_LENGTH : DEFAULT_MAXIMUM_TRUNCATION_LENGTH
	pr.visited = make(map[Type_Id]bool, 8, context.temp_allocator)
	pr.symbol_depth = make(map[Depth_Key]int, 8, context.temp_allocator)
	return pr
}

@(private = "file")
check_truncation_length :: proc(pr: ^Printer) -> bool {
	if pr.truncating { return true }
	pr.truncating = pr.approx > pr.max_len
	return pr.truncating
}

// ELIDED_SENTINEL: `/*elided*/ any` for declaration emit (the transformer turns it back into a commented `any`).
ELIDED_SENTINEL :: "__tsodin_elided__"

@(private = "file")
elided_placeholder :: proc(pr: ^Printer) -> P {
	pr.approx += 3
	if pr.flags & TFF_No_Truncation == 0 { return txt("...") }
	if pr.flags & TFF_Declaration_Emit != 0 { return txt(ELIDED_SENTINEL) }
	return txt("any")
}

// ---------------------------------------------------------------------------
// Public entry points

type_to_string :: proc(c: ^Checker, type: ^Type, enclosing: ^Node = nil, flags := TFF_Allow_Unique_ES_Symbol_Type | TFF_Use_Alias_Defined_Outside_Current_Scope) -> string {
	no_truncation := c.options.no_error_truncation.? or_else false || flags & TFF_No_Truncation != 0
	f := flags
	if no_truncation { f |= TFF_No_Truncation }
	pr := printer_make(c, enclosing, f)
	result := pr_type(&pr, type).s
	if (pr.truncating || len(result) > NO_TRUNCATION_MAXIMUM_TRUNCATION_LENGTH) && f & TFF_Declaration_Emit != 0 && f & TFF_No_Truncation != 0 && c.declaration_emit_error == "" {
		// reportTruncationError
		c.declaration_emit_error = "..."
	}
	if type == c.unresolved_type { result = cat("/*unresolved*/ ", result) }
	max_length := no_truncation ? NO_TRUNCATION_MAXIMUM_TRUNCATION_LENGTH * 2 : DEFAULT_MAXIMUM_TRUNCATION_LENGTH * 2
	if len(result) >= max_length {
		return cat(result[:max_length - 3], "...")
	}
	return result
}

get_type_name_for_error_display :: proc(c: ^Checker, type: ^Type) -> string {
	return type_to_string(c, type, nil, TFF_Use_Fully_Qualified_Type)
}

signature_to_string :: proc(c: ^Checker, signature: ^Signature, enclosing: ^Node = nil, flags := TFF_None, kind := Signature_Kind.Call) -> string {
	pr := printer_make(c, enclosing, flags)
	out: Sig_Output
	if flags & TFF_Write_Arrow_Style_Signature != 0 {
		out = kind == .Construct ? .Constructor_Type : .Function_Type
	} else {
		out = kind == .Construct ? .Construct_Signature : .Call_Signature
	}
	return pr_signature(&pr, signature, out).s
}

type_predicate_to_string :: proc(c: ^Checker, predicate: ^Type_Predicate, enclosing: ^Node = nil, flags := TFF_Use_Alias_Defined_Outside_Current_Scope) -> string {
	pr := printer_make(c, enclosing, flags)
	return pr_type_predicate(&pr, predicate).s
}

symbol_to_string :: proc(c: ^Checker, symbol: ^Symbol, enclosing: ^Node = nil, meaning := ast.Symbol_Flags{}, flags := SFF_Allow_Any_Node_Kind) -> string {
	tff := TFF_None
	if flags & SFF_Use_Alias_Defined_Outside_Current_Scope != 0 { tff |= TFF_Use_Alias_Defined_Outside_Current_Scope }
	pr := printer_make(c, enclosing, tff)
	pr.no_symbol_chain = flags & SFF_Do_Not_Include_Symbol_Chain != 0
	if flags & SFF_Write_Computed_Props != 0 {
		if symbol.value_declaration != nil {
			name := ast.get_name_of_declaration(symbol.value_declaration)
			if name != nil && name.kind == .Computed_Property_Name {
				return text_of_node(name)
			}
		}
		name_type := get_symbol_links(c, symbol).name_type
		if name_type != nil && name_type.flags & (TF_Enum_Literal | TF_Unique_ES_Symbol) != 0 {
			pr.enclosing = name_type.symbol.value_declaration
			return cat("[", pr_symbol_expression(&pr, name_type.symbol, meaning), "]")
		}
	}
	return pr_symbol_expression(&pr, symbol, meaning)
}

// literalValueToString-like helper for literal type values.
literal_value_to_string :: proc(value: Literal_Value) -> string {
	switch v in value {
	case string: return v
	case f64: return jsnum.to_string(v)
	case Pseudo_Big_Int: return pseudo_big_int_to_string(v)
	}
	return ""
}


// ---------------------------------------------------------------------------
// typeToTypeNodeHelper

pr_type :: proc(pr: ^Printer, type_in: ^Type) -> P {
	c := pr.c
	saved_flags := pr.flags
	defer pr.flags = saved_flags
	in_type_alias := pr.flags & TFF_In_Type_Alias != 0
	pr.flags &~= TFF_In_Type_Alias

	type := type_in
	if type == nil {
		pr.approx += 3
		return txt("any")
	}
	if pr.flags & TFF_No_Type_Reduction == 0 {
		type = get_reduced_type(c, type)
	}

	if type.flags & TF_Any != 0 {
		if type.alias_symbol != nil {
			// symbolToEntityNameNode: the parent chain, no accessibility lookup
			name := type.alias_symbol.escaped_name
			for p := type.alias_symbol.parent; p != nil; p = p.parent { name = cat(p.escaped_name, ".", name) }
			args := pr_map_types(pr, type.alias_type_arguments, false)
			if len(args) > 0 { name = cat(name, "<", join_p(args, ", "), ">") }
			return P{s = name, ref_name = name}
		}
		pr.approx += 3
		return txt(type == c.intrinsic_marker_type ? "intrinsic" : "any")
	}
	if type.flags & TF_Unknown != 0 { return txt("unknown") }
	if type.flags & TF_String != 0 { pr.approx += 6; return txt("string") }
	if type.flags & TF_Number != 0 { pr.approx += 6; return txt("number") }
	if type.flags & TF_BigInt != 0 { pr.approx += 6; return txt("bigint") }
	if type.flags & TF_Boolean != 0 && type.alias_symbol == nil { pr.approx += 7; return txt("boolean") }
	if type.flags & TF_Enum_Like != 0 {
		if .Enum_Member in type.symbol.flags {
			parent := get_parent_of_symbol(c, type.symbol)
			parent_name := pr_symbol_type_node(pr, parent, false, nil)
			if get_declared_type_of_symbol(c, parent) == type {
				return parent_name
			}
			member_name := ast.symbol_name(type.symbol)
			if scanner.is_identifier_text(member_name) {
				return txt(cat(parent_name.s, ".", member_name))
			}
			return txt(cat("(typeof ", parent_name.s, ")[\"", escape_string(member_name, '"'), "\"]"))
		}
		return pr_symbol_type_node(pr, type.symbol, false, nil)
	}
	if type.flags & TF_String_Literal != 0 {
		value := type.data.(Literal_Data).value.(string)
		pr.approx += len(value) + 2
		if pr.flags & TFF_Use_Single_Quotes_For_String_Literal_Type != 0 {
			return txt(cat("'", escape_string(value, '\''), "'"))
		}
		return txt(cat("\"", escape_string(value, '"'), "\""))
	}
	if type.flags & TF_Number_Literal != 0 {
		value := type.data.(Literal_Data).value.(f64)
		s := jsnum.to_string(value)
		pr.approx += len(s)
		return txt(s)
	}
	if type.flags & TF_BigInt_Literal != 0 {
		s := pseudo_big_int_to_string(type.data.(Literal_Data).value.(Pseudo_Big_Int))
		pr.approx += len(s) + 1
		return txt(cat(s, "n"))
	}
	if type.flags & TF_Boolean_Literal != 0 {
		name := type.data.(Intrinsic_Data).intrinsic_name
		pr.approx += len(name)
		return txt(name)
	}
	if type.flags & TF_Unique_ES_Symbol != 0 {
		if pr.flags & TFF_Allow_Unique_ES_Symbol_Type == 0 && type.symbol != nil {
			pr.approx += 6
			return pr_symbol_type_node(pr, type.symbol, true, nil)
		}
		pr.approx += 13
		return txt("unique symbol", .Type_Operator)
	}
	if type.flags & TF_Void != 0 { pr.approx += 4; return txt("void") }
	if type.flags & TF_Undefined != 0 { pr.approx += 9; return txt("undefined") }
	if type.flags & TF_Null != 0 { pr.approx += 4; return txt("null") }
	if type.flags & TF_Never != 0 { pr.approx += 5; return txt("never") }
	if type.flags & TF_ES_Symbol != 0 { pr.approx += 6; return txt("symbol") }
	if type.flags & TF_Non_Primitive != 0 { pr.approx += 6; return txt("object") }
	if is_this_type_parameter(type) {
		if pr.flags & TFF_In_Object_Type_Literal != 0 && pr.flags & TFF_Declaration_Emit != 0 && c.declaration_emit_error == "" {
			// reportInaccessibleThisError
			c.declaration_emit_error = "this"
		}
		pr.approx += 4
		return txt("this")
	}

	if !in_type_alias && type.alias_symbol != nil &&
	   (pr.flags & TFF_Declaration_Emit == 0 || pr.flags & TFF_Use_Alias_Defined_Outside_Current_Scope != 0 || is_symbol_accessible(c, type.alias_symbol, pr.enclosing, ast.SYMBOL_TYPE, true)) {
		args := pr_map_types(pr, type.alias_type_arguments, false)
		if len(args) == 1 && c.global_array_type != nil && type.alias_symbol == c.global_array_type.symbol {
			return txt(cat(par_postfix(args[0]).s, "[]"))
		}
		return pr_symbol_type_node(pr, type.alias_symbol, false, args)
	}

	object_flags := get_object_flags(type)

	if object_flags & OF_Reference != 0 {
		if type_ref(type).node != nil {
			return pr_visit(pr, type, .Type_Reference)
		}
		return pr_type_reference(pr, type)
	}
	if type.flags & TF_Type_Parameter != 0 || object_flags & OF_Class_Or_Interface != 0 {
		if type.flags & TF_Type_Parameter != 0 && index_of(pr.infer_type_parameters, type) >= 0 {
			name := pr_type_parameter_name(pr, type)
			pr.approx += len(name) + 6
			if get_constraint_declaration(type) != nil {
				constraint := get_constraint_of_type_parameter(c, type)
				if constraint != nil {
					pr.approx += 9
					return txt(cat("infer ", name, " extends ", pr_type(pr, constraint).s), .Infer)
				}
			}
			return txt(cat("infer ", name), .Infer)
		}
		if shadows_names(pr) && type.flags & TF_Type_Parameter != 0 {
			name := pr_type_parameter_name(pr, type)
			pr.approx += len(name)
			return txt(name)
		}
		if type.symbol != nil {
			return pr_symbol_type_node(pr, type.symbol, false, nil)
		}
		c := pr.c
		vtp := c.variance_type_parameter
		if (type == c.marker_super_type_for_check || type == c.marker_sub_type_for_check) && vtp != nil && vtp.symbol != nil {
			return txt(cat(type == c.marker_sub_type_for_check ? "sub-" : "super-", ast.symbol_name(vtp.symbol)))
		}
		return txt("?")
	}
	if type.flags & TF_Union != 0 {
		if origin := union_data(type).origin; origin != nil {
			type = origin
		}
	}
	if type.flags & (TF_Union | TF_Intersection) != 0 {
		is_union := type.flags & TF_Union != 0
		types := is_union ? format_union_types(c, union_types(type), false) : union_types(type)
		if len(types) == 1 {
			return pr_type(pr, types[0])
		}
		nodes := pr_map_types(pr, types, true)
		if len(nodes) == 0 { return txt("") }
		for &n in nodes { n = par_member(n) }
		return txt(join_p(nodes, is_union ? " | " : " & "), is_union ? .Union : .Intersection)
	}
	if object_flags & (OF_Anonymous | OF_Mapped) != 0 {
		return pr_anonymous(pr, type, false, false)
	}
	if type.flags & TF_Index != 0 {
		pr.approx += 6
		operand := pr_type(pr, type.data.(Index_Data).type)
		return txt(cat("keyof ", par_operand(operand).s), .Type_Operator)
	}
	if type.flags & TF_Template_Literal != 0 {
		d := type.data.(Template_Literal_Data)
		b := strings.builder_make()
		strings.write_byte(&b, '`')
		write_template_text(&b, d.texts[0])
		for t, i in d.types {
			strings.write_string(&b, "${")
			strings.write_string(&b, pr_type(pr, t).s)
			strings.write_byte(&b, '}')
			write_template_text(&b, d.texts[i + 1])
		}
		strings.write_byte(&b, '`')
		pr.approx += 2
		return txt(strings.to_string(b))
	}
	if type.flags & TF_String_Mapping != 0 {
		inner := pr_type(pr, type.data.(String_Mapping_Data).type)
		args := make([]P, 1)
		args[0] = inner
		return pr_symbol_type_node(pr, type.symbol, false, args)
	}
	if type.flags & TF_Indexed_Access != 0 {
		d := type.data.(Indexed_Access_Data)
		obj := pr_type(pr, d.object_type)
		idx := pr_type(pr, d.index_type)
		pr.approx += 2
		return txt(cat(par_postfix(obj).s, "[", idx.s, "]"))
	}
	if type.flags & TF_Conditional != 0 {
		return pr_visit(pr, type, .Conditional)
	}
	if type.flags & TF_Substitution != 0 {
		base := pr_type(pr, type.data.(Substitution_Data).base_type)
		if is_no_infer_type(type) {
			if no_infer := get_global_type_symbol(c, "NoInfer", false); no_infer != nil {
				args := make([]P, 1)
				args[0] = base
				return pr_symbol_type_node(pr, no_infer, false, args)
			}
		}
		return base
	}
	return txt("?")
}

@(private = "file")
write_template_text :: proc(b: ^strings.Builder, s: string) {
	for i := 0; i < len(s); i += 1 {
		ch := s[i]
		switch ch {
		case '`', '\\':
			strings.write_byte(b, '\\')
			strings.write_byte(b, ch)
		case '$':
			if i + 1 < len(s) && s[i + 1] == '{' { strings.write_byte(b, '\\') }
			strings.write_byte(b, ch)
		case '\n': strings.write_string(b, "\\n")
		case '\r': strings.write_string(b, "\\r")
		case '\t': strings.write_string(b, "\\t")
		case: strings.write_byte(b, ch)
		}
	}
}

// ---------------------------------------------------------------------------
// mapToTypeNodes

@(private = "file")
Seen_Entry :: struct {
	type:  ^Type,
	index: int,
}

@(private = "file")
types_are_same_reference :: proc(a, b: ^Type) -> bool {
	return a == b || a.symbol != nil && a.symbol == b.symbol || a.alias_symbol != nil && a.alias_symbol == b.alias_symbol
}

pr_map_types :: proc(pr: ^Printer, types: []^Type, is_bare_list: bool) -> []P {
	if len(types) == 0 { return nil }
	if check_truncation_length(pr) {
		if !is_bare_list {
			r := make([]P, 1)
			r[0] = txt(pr.flags & TFF_No_Truncation != 0 ? "any" : "...")
			return r
		} else if len(types) > 2 {
			r := make([]P, 3)
			r[0] = pr_type(pr, types[0])
			r[1] = txt(pr.flags & TFF_No_Truncation != 0 ? "any" : cat("... ", itoa(len(types) - 2), " more ..."))
			r[2] = pr_type(pr, types[len(types) - 1])
			return r
		}
	}
	may_have_name_collisions := pr.flags & TFF_Use_Fully_Qualified_Type == 0
	seen: map[string][dynamic]Seen_Entry
	seen_order: [dynamic]string
	if may_have_name_collisions {
		seen = make(map[string][dynamic]Seen_Entry, 8, context.temp_allocator)
		seen_order = make([dynamic]string, context.temp_allocator)
	}
	result := make([dynamic]P, 0, len(types))
	i := 0
	for t in types {
		i += 1
		if check_truncation_length(pr) && i + 2 < len(types) - 1 {
			append(&result, txt(pr.flags & TFF_No_Truncation != 0 ? "any" : cat("... ", itoa(len(types) - i), " more ...")))
			append(&result, pr_type(pr, types[len(types) - 1]))
			break
		}
		pr.approx += 2
		node := pr_type(pr, t)
		append(&result, node)
		if may_have_name_collisions && node.ref_name != "" {
			entries, ok := &seen[node.ref_name]
			if !ok {
				seen[node.ref_name] = make([dynamic]Seen_Entry, context.temp_allocator)
				entries = &seen[node.ref_name]
				append(&seen_order, node.ref_name)
			}
			append(entries, Seen_Entry{t, len(result) - 1})
		}
	}
	if may_have_name_collisions {
		saved := pr.flags
		pr.flags |= TFF_Use_Fully_Qualified_Type
		for name in seen_order {
			entries := seen[name]
			homogeneous := true
			for k in 1 ..< len(entries) {
				if !types_are_same_reference(entries[0].type, entries[k].type) { homogeneous = false; break }
			}
			if !homogeneous {
				for e in entries {
					result[e.index] = pr_type(pr, e.type)
				}
			}
		}
		pr.flags = saved
	}
	return result[:]
}

// ---------------------------------------------------------------------------
// visitAndTransformType

Visit_Kind :: enum u8 {
	Type_Reference,
	Object,
	Conditional,
	Plain,
}

pr_visit :: proc(pr: ^Printer, type: ^Type, kind: Visit_Kind) -> P {
	key: Depth_Key
	if get_object_flags(type) & OF_Reference != 0 && type_ref(type).node != nil {
		key.p = type_ref(type).node
	} else if type.flags & TF_Conditional != 0 {
		key.p = type.data.(Conditional_Data).root.node
	} else if type.symbol != nil {
		key.p = type.symbol
		key.ctor = get_object_flags(type) & OF_Anonymous != 0 && .Class in type.symbol.flags
	}
	depth := 0
	if key.p != nil {
		depth = pr.symbol_depth[key]
		if depth > 10 {
			return elided_placeholder(pr)
		}
		pr.symbol_depth[key] = depth + 1
	}
	pr.visited[type.id] = true
	result: P
	switch kind {
	case .Type_Reference: result = pr_type_reference(pr, type)
	case .Object:         result = pr_object_type(pr, type)
	case .Conditional:    result = pr_conditional(pr, type)
	case .Plain:          result = pr_type(pr, type)
	}
	delete_key(&pr.visited, type.id)
	if key.p != nil {
		pr.symbol_depth[key] = depth
	}
	return result
}

// ---------------------------------------------------------------------------
// Conditional and mapped types

@(private = "file")
pr_conditional :: proc(pr: ^Printer, type: ^Type) -> P {
	c := pr.c
	d := type.data.(Conditional_Data)
	check := pr_type(pr, d.check_type)
	pr.approx += 15
	if shadows_names(pr) && d.root.is_distributive && d.check_type.flags & TF_Type_Parameter == 0 {
		// checkType extends infer T ? T extends checkType ? T extends extendsType<T> ? trueType<T> : falseType<T> : never : never
		new_param := create_type_parameter(c, create_symbol(c, {.Type_Parameter}, "T"))
		name := pr_type_parameter_name(pr, new_param)
		pr.approx += 37
		new_mapper := prepend_type_mapping(c, d.root.check_type, new_param, d.mapper)
		saved_infer := pr.infer_type_parameters
		pr.infer_type_parameters = d.root.infer_type_parameters
		extends := pr_type(pr, instantiate_type(c, d.root.extends_type, new_mapper))
		pr.infer_type_parameters = saved_infer
		ct := d.root.node.data.(ast.Conditional_Type)
		true_node := pr_type_or_circularity_elision(pr, instantiate_type(c, get_type_from_type_node(c, ct.true_type), new_mapper))
		false_node := pr_type_or_circularity_elision(pr, instantiate_type(c, get_type_from_type_node(c, ct.false_type), new_mapper))
		check2 := pr_type(pr, d.check_type)
		inner := cat(name, " extends ", par_extends(extends).s, " ? ", true_node.s, " : ", false_node.s)
		middle := cat(name, " extends ", par_extends(check2).s, " ? ", inner, " : never")
		return txt(cat(par_check(check).s, " extends infer ", name, " ? ", middle, " : never"), .Conditional)
	}
	saved_infer := pr.infer_type_parameters
	pr.infer_type_parameters = d.root.infer_type_parameters
	extends := pr_type(pr, d.extends_type)
	pr.infer_type_parameters = saved_infer
	true_node := pr_type_or_circularity_elision(pr, get_true_type_from_conditional_type(c, type))
	false_node := pr_type_or_circularity_elision(pr, get_false_type_from_conditional_type(c, type))
	return txt(cat(par_check(check).s, " extends ", par_extends(extends).s, " ? ", true_node.s, " : ", false_node.s), .Conditional)
}

@(private = "file")
pr_type_or_circularity_elision :: proc(pr: ^Printer, type: ^Type) -> P {
	if type.flags & TF_Union != 0 {
		if pr.visited[type.id] {
			return elided_placeholder(pr)
		}
		return pr_visit(pr, type, .Plain)
	}
	return pr_type(pr, type)
}

@(private = "file")
pr_mapped :: proc(pr: ^Printer, type: ^Type) -> P {
	c := pr.c
	md := mapped_data(type)
	decl := md.declaration.data.(ast.Mapped_Type)
	readonly_s := ""
	if decl.readonly_token != nil {
		#partial switch decl.readonly_token.kind {
		case .Plus_Token:  readonly_s = "+readonly "
		case .Minus_Token: readonly_s = "-readonly "
		case:              readonly_s = "readonly "
		}
	}
	question_s := ""
	if decl.question_token != nil {
		#partial switch decl.question_token.kind {
		case .Plus_Token:  question_s = "+?"
		case .Minus_Token: question_s = "-?"
		case:              question_s = "?"
		}
	}
	template_type := get_template_type_from_mapped_type(c, type)
	type_parameter := get_type_parameter_from_mapped_type(c, type)
	homomorphic_rewrite := shadows_names(pr) && md.target != nil &&
		get_homomorphic_type_variable(c, md.target) != nil && get_homomorphic_type_variable(c, type) == nil
	needs_modifier_wrapper := false
	new_var := ""
	constraint_s: string
	if is_mapped_type_with_keyof_constraint_declaration(type) {
		if homomorphic_rewrite {
			new_param := create_type_parameter(c, create_symbol(c, {.Type_Parameter}, "T"))
			new_var = pr_type_parameter_name(pr, new_param)
			target := md.target
			template_type = instantiate_type(c, get_template_type_from_mapped_type(c, target),
				make_array_type_mapper(c, {get_type_parameter_from_mapped_type(c, target), get_modifiers_type_from_mapped_type(c, target)}, {type_parameter, new_param}))
			constraint_s = cat("keyof ", new_var)
		} else {
			modifiers := pr_type(pr, get_modifiers_type_from_mapped_type(c, type))
			constraint_s = cat("keyof ", par_operand(modifiers).s)
		}
	} else {
		ct := get_constraint_type_from_mapped_type(c, type)
		needs_modifier_wrapper = shadows_names(pr) && get_modifiers_type_from_mapped_type(c, type).flags & TF_Unknown == 0
		if needs_modifier_wrapper && ct.flags & TF_Type_Parameter != 0 {
			if cc := get_constraint_of_type_parameter(c, ct); cc != nil && cc.flags & TF_Index != 0 { needs_modifier_wrapper = false }
		}
		if needs_modifier_wrapper {
			new_param := create_type_parameter(c, create_symbol(c, {.Type_Parameter}, "T"))
			new_var = pr_type_parameter_name(pr, new_param)
			constraint_s = new_var
		} else {
			constraint_s = pr_type(pr, ct).s
		}
	}
	name := pr_type_parameter_name(pr, type_parameter)
	scope := pr_enter_scope(pr, {type_parameter})
	name_s := ""
	if decl.name_type != nil {
		name_s = cat(" as ", pr_type(pr, get_name_type_from_mapped_type(c, type)).s)
	}
	template_s := pr_type(pr, remove_missing_type(c, template_type, get_mapped_type_modifiers(type) & MTM_Include_Optional != 0)).s
	pr_exit_scope(pr, scope)
	pr.approx += 10
	result := cat("{ ", readonly_s, "[", name, " in ", constraint_s, name_s, "]", question_s, ": ", template_s, "; }")
	if homomorphic_rewrite && new_var != "" {
		op := decl.type_parameter.data.(ast.Type_Parameter).constraint
		original_constraint := c.unknown_type
		if op != nil && op.kind == .Type_Operator {
			if tp := get_type_from_type_node(c, op.data.(ast.Single).child); tp != nil && tp.flags & TF_Type_Parameter != 0 {
				if cc := get_constraint_of_type_parameter(c, tp); cc != nil { original_constraint = instantiate_type(c, cc, md.mapper) }
			}
		}
		check := pr_type(pr, get_modifiers_type_from_mapped_type(c, type))
		infer_s := cat("infer ", new_var)
		if original_constraint.flags & TF_Unknown == 0 { infer_s = cat(infer_s, " extends ", pr_type(pr, original_constraint).s) }
		return txt(cat(par_check(check).s, " extends ", infer_s, " ? ", result, " : never"), .Conditional)
	} else if needs_modifier_wrapper {
		check := pr_type(pr, get_constraint_type_from_mapped_type(c, type))
		modifiers := pr_type(pr, get_modifiers_type_from_mapped_type(c, type))
		return txt(cat(par_check(check).s, " extends infer ", new_var, " extends keyof ", par_operand(modifiers).s, " ? ", result, " : never"), .Conditional)
	}
	return txt(result)
}

// ---------------------------------------------------------------------------
// Anonymous and object types

@(private = "file")
is_class_instance_side :: proc(c: ^Checker, type: ^Type) -> bool {
	return type.symbol != nil && .Class in type.symbol.flags &&
		(type == get_declared_type_of_class_or_interface(c, type.symbol) ||
			type.flags & TF_Object != 0 && get_object_flags(type) & OF_Is_Class_Instance_Clone != 0)
}

@(private = "file")
should_write_type_of_function_symbol :: proc(pr: ^Printer, type: ^Type) -> bool {
	symbol := type.symbol
	// a member with a computed name is not reachable through a symbol chain
	if pr.flags & TFF_Use_Structural_Fallback != 0 && (get_check_flags(symbol) & CF_Late != 0 || symbol.escaped_name == ast.NAME_COMPUTED) { return false }
	is_static_method_symbol := false
	if .Method in symbol.flags {
		for d in symbol.declarations {
			if ast.is_static(d) { is_static_method_symbol = true; break }
		}
	}
	is_non_local_function_symbol := false
	if .Function in symbol.flags {
		if symbol.parent != nil {
			is_non_local_function_symbol = true
		} else {
			for d in symbol.declarations {
				if d.parent != nil && (d.parent.kind == .Source_File || d.parent.kind == .Module_Block) {
					is_non_local_function_symbol = true
					break
				}
			}
		}
	}
	if is_static_method_symbol || is_non_local_function_symbol {
		return (pr.flags & TFF_Use_Type_Of_Function != 0 || pr.visited[type.id]) &&
			(pr.flags & TFF_Use_Structural_Fallback == 0 || is_symbol_accessible(pr.c, symbol, pr.enclosing, ast.SYMBOL_VALUE, true))
	}
	return false
}

pr_anonymous :: proc(pr: ^Printer, type: ^Type, force_class_expansion, force_expansion: bool) -> P {
	c := pr.c
	symbol := type.symbol
	if symbol == nil {
		return pr_object_type(pr, type)
	}
	if get_object_flags(type) & OF_Instantiation_Expression_Type != 0 {
		// reuse the `typeof f<T>` query that produced it
		if d, ok := type.data.(Anonymous_Data); ok && d.node != nil && d.node.kind == .Type_Query && get_type_from_type_node(c, d.node) == type {
			if sf := ast.get_source_file_of_node(d.node); sf != nil {
				r := Reuse{pr = pr, text = sf.text}
				if p, ok2 := reuse_worker(&r, d.node); ok2 { return p }
			}
		}
		if pr.visited[type.id] {
			return elided_placeholder(pr)
		}
		return pr_visit(pr, type, .Object)
	}
	is_type_of := !is_class_instance_side(c, type)
	if is_js_constructor(c, symbol.value_declaration) {
		return pr_symbol_type_node(pr, symbol, is_type_of, nil)
	}
	if !force_expansion {
		use_name := false
		if .Class in symbol.flags && !force_class_expansion && get_base_type_variable_of_class(c, symbol) == nil {
			use_name = true
			if pr.flags & TFF_Write_Class_Expression_As_Type_Literal != 0 && symbol.value_declaration != nil && ast.is_class_like(symbol.value_declaration) &&
			   (symbol.value_declaration.kind != .Class_Declaration ||
				   pr.flags & TFF_Declaration_Emit != 0 && !is_symbol_accessible(c, symbol, pr.enclosing, is_type_of ? ast.SYMBOL_VALUE : ast.SYMBOL_TYPE, true)) {
				use_name = false
			}
		}
		if !use_name && symbol.flags & (ast.SYMBOL_ENUM + {.Value_Module}) != {} {
			use_name = true
		}
		if !use_name && should_write_type_of_function_symbol(pr, type) {
			use_name = true
		}
		if use_name {
			return pr_symbol_type_node(pr, symbol, is_type_of, nil)
		}
	}
	if pr.visited[type.id] {
		if alias := get_type_alias_for_type_literal(c, type); alias != nil {
			return pr_symbol_type_node(pr, alias, false, nil)
		}
		return elided_placeholder(pr)
	}
	return pr_visit(pr, type, .Object)
}

// createTypeNodeFromObjectType
pr_object_type :: proc(pr: ^Printer, type: ^Type) -> P {
	c := pr.c
	if is_generic_mapped_type(c, type) || get_object_flags(type) & OF_Mapped != 0 && mapped_data(type).contains_error {
		return pr_mapped(pr, type)
	}
	resolved := resolve_structured_type_members(c, type)
	if len(resolved.properties) == 0 && len(resolved.index_infos) == 0 {
		if len(resolved.call_signatures) == 0 && len(resolved.construct_signatures) == 0 {
			pr.approx += 2
			return txt("{}")
		}
		if len(resolved.call_signatures) == 1 && len(resolved.construct_signatures) == 0 {
			return pr_signature(pr, resolved.call_signatures[0], .Function_Type)
		}
		if len(resolved.construct_signatures) == 1 && len(resolved.call_signatures) == 0 {
			return pr_signature(pr, resolved.construct_signatures[0], .Constructor_Type)
		}
	}
	abstract_count := 0
	for s in resolved.construct_signatures {
		if s.flags & SIGF_Abstract != 0 { abstract_count += 1 }
	}
	if abstract_count > 0 {
		types := make([dynamic]^Type, 0, abstract_count + 1)
		for s in resolved.construct_signatures {
			if s.flags & SIGF_Abstract != 0 { append(&types, get_or_create_type_from_signature(c, s)) }
		}
		property_count := len(resolved.properties)
		if pr.flags & TFF_Write_Class_Expression_As_Type_Literal != 0 {
			property_count = 0
			for p in resolved.properties {
				if .Prototype not_in p.flags { property_count += 1 }
			}
		}
		type_element_count := len(resolved.call_signatures) + (len(resolved.construct_signatures) - abstract_count) + len(resolved.index_infos) + property_count
		if type_element_count > 0 {
			append(&types, get_resolved_type_without_abstract_construct_signatures(c, type))
		}
		return pr_type(pr, get_intersection_type(c, types[:]))
	}
	saved_flags := pr.flags
	pr.flags |= TFF_In_Object_Type_Literal
	members := pr_type_elements(pr, resolved)
	pr.flags = saved_flags
	pr.approx += 2
	if len(members) == 0 { return txt("{}") }
	return txt(cat("{ ", join_s(members, " "), " }"))
}

// createTypeNodesFromResolvedType. Each element is returned with its
// trailing semicolon.
@(private = "file")
pr_type_elements :: proc(pr: ^Printer, resolved: ^Resolved_Members) -> []string {
	if check_truncation_length(pr) {
		if pr.flags & TFF_No_Truncation != 0 { return nil }
		r := make([]string, 1)
		r[0] = "...;"
		return r
	}
	elements := make([dynamic]string)
	for s in resolved.call_signatures {
		append(&elements, cat(pr_signature(pr, s, .Call_Signature).s, ";"))
	}
	for s in resolved.construct_signatures {
		if s.flags & SIGF_Abstract != 0 { continue }
		append(&elements, cat(pr_signature(pr, s, .Construct_Signature).s, ";"))
	}
	for info in resolved.index_infos {
		if pr.flags & TFF_Declaration_Emit != 0 && pr_component_signatures(pr, info, &elements) { continue }
		append(&elements, cat(pr_index_signature(pr, info), ";"))
	}
	properties := resolved.properties
	i := 0
	for prop in properties {
		i += 1
		if pr.flags & TFF_Write_Class_Expression_As_Type_Literal != 0 && .Prototype in prop.flags {
			continue
		}
		if check_truncation_length(pr) && i + 2 < len(properties) - 1 {
			if pr.flags & TFF_No_Truncation == 0 {
				append(&elements, cat("... ", itoa(len(properties) - i), " more ...;"))
			}
			pr_add_property(pr, properties[len(properties) - 1], &elements)
			break
		}
		pr_add_property(pr, prop, &elements)
	}
	return elements[:]
}

// indexInfoToObjectComputedNamesOrSignatureDeclaration: an index info
// derived from computed property names is written as those names when all
// of them are visible entity names.
@(private = "file")
pr_component_signatures :: proc(pr: ^Printer, info: ^Index_Info, elements: ^[dynamic]string) -> bool {
	c := pr.c
	if len(info.components) == 0 || pr.enclosing == nil { return false }
	for e in info.components {
		name := ast.get_name_of_declaration(e)
		if name == nil || name.kind != .Computed_Property_Name { return false }
		expr := name.data.(ast.Single).child
		if !ast.is_entity_name_expression(expr) { return false }
		if is_entity_name_visible(c, expr, pr.enclosing, nil) != .Accessible { return false }
	}
	for e in info.components {
		if has_late_bindable_name(c, e) { continue }
		name := ast.get_name_of_declaration(e)
		expr := name.data.(ast.Single).child
		sym := get_symbol_of_declaration(c, e)
		value := pr_type(pr, sym != nil ? get_type_of_symbol(c, sym) : c.any_type)
		q := has_question_token(e) ? "?" : ""
		append(elements, cat(info.is_readonly ? "readonly " : "", "[", entity_name_to_string(expr), "]", q, ": ", value.s, ";"))
	}
	return true
}

@(private = "file")
pr_index_signature :: proc(pr: ^Printer, info: ^Index_Info) -> string {
	name := "x"
	if info.declaration != nil {
		params := ast.parameters_of(info.declaration)
		if params != nil && len(params.nodes) > 0 {
			name = declaration_name_to_string(ast.get_name_of_declaration(params.nodes[0]))
		}
	}
	key := pr_type(pr, info.key_type)
	value := pr_type(pr, info.type != nil ? info.type : pr.c.any_type)
	pr.approx += len(name) + 4
	return cat(info.is_readonly ? "readonly " : "", "[", name, ": ", key.s, "]: ", value.s)
}

@(private = "file")
not_undefined_filter :: proc(c: ^Checker, t: ^Type, data: rawptr) -> bool {
	return t.flags & TF_Undefined == 0
}

// shouldUsePlaceholderForProperty
@(private = "file")
should_use_placeholder_for_property :: proc(pr: ^Printer, prop: ^Symbol) -> bool {
	if get_check_flags(prop) & CF_Reverse_Mapped == 0 { return false }
	stack := pr.reverse_mapped_stack[:]
	for p in stack { if p == prop { return true } }
	if len(stack) > 0 {
		pt := get_symbol_links(pr.c, stack[len(stack) - 1]).property_type
		if pt == nil || get_object_flags(pt) & OF_Anonymous == 0 { return true }
	}
	depth :: 3
	if len(stack) < depth { return false }
	ms := get_symbol_links(pr.c, prop).mapped_type
	for i in 0 ..< depth {
		mt := get_symbol_links(pr.c, stack[len(stack) - 1 - i]).mapped_type
		if (mt != nil ? mt.symbol : nil) != (ms != nil ? ms.symbol : nil) { return false }
	}
	return true
}

@(private = "file")
pr_add_property :: proc(pr: ^Printer, prop: ^Symbol, elements: ^[dynamic]string) {
	c := pr.c
	property_is_reverse_mapped := get_check_flags(prop) & CF_Reverse_Mapped != 0
	use_placeholder := should_use_placeholder_for_property(pr, prop)
	if pr.flags & TFF_Declaration_Emit != 0 && get_declaration_modifier_flags_from_symbol(c, prop) & {.Private, .Protected} != {} && c.declaration_emit_error == "" {
		// reportPrivateInBaseOfClassExpression
		c.declaration_emit_error = ast.symbol_name(prop)
	}
	if pr.flags & TFF_Declaration_Emit != 0 && is_late_bound_name(prop.escaped_name) && len(prop.declarations) == 0 && c.declaration_emit_error == "" {
		// reportNonSerializableProperty
		c.declaration_emit_error = ast.symbol_name(prop)
	}
	property_type := use_placeholder ? c.any_type : get_non_missing_type_of_symbol(c, prop)
	saved_enclosing := pr.enclosing
	pr.enclosing = prop.value_declaration
	if pr.enclosing == nil && len(prop.declarations) > 0 { pr.enclosing = prop.declarations[0] }
	if pr.enclosing == nil { pr.enclosing = saved_enclosing }
	property_name := pr_property_name(pr, prop)
	pr.enclosing = saved_enclosing
	pr.approx += len(ast.symbol_name(prop)) + 1

	if prop.flags & ast.SYMBOL_ACCESSOR != {} {
		write_type := get_write_type_of_symbol(c, prop)
		if !is_error_type(c, property_type) && !is_error_type(c, write_type) {
			mapper := get_symbol_links(c, prop).mapper
			prop_declaration := get_declaration_of_kind(prop, .Property_Declaration)
			parent_is_class := prop.parent != nil && .Class in prop.parent.flags
			if property_type != write_type || parent_is_class && prop_declaration == nil {
				if getter := get_declaration_of_kind(prop, .Get_Accessor); getter != nil {
					sig := get_signature_from_declaration(c, getter)
					if mapper != nil { sig = instantiate_signature(c, sig, mapper) }
					append(elements, cat(pr_jsdoc(pr, getter), pr_signature(pr, sig, .Get_Accessor, property_name).s, ";"))
				}
				if setter := get_declaration_of_kind(prop, .Set_Accessor); setter != nil {
					sig := get_signature_from_declaration(c, setter)
					if mapper != nil { sig = instantiate_signature(c, sig, mapper) }
					append(elements, cat(pr_jsdoc(pr, setter), pr_signature(pr, sig, .Set_Accessor, property_name).s, ";"))
				}
				return
			}
			if parent_is_class && prop_declaration != nil && ast.has_syntactic_modifier(prop_declaration, .Accessor) {
				append(elements, cat("get ", property_name, "(): ", pr_type(pr, property_type).s, ";"))
				append(elements, cat("set ", property_name, "(arg: ", pr_type(pr, write_type).s, ");"))
				return
			}
		}
	}

	optional := .Optional in prop.flags
	if prop.flags & {.Function, .Method} != {} && len(get_properties_of_object_type(c, property_type)) == 0 && !is_readonly_symbol(c, prop) {
		signatures := get_signatures_of_type(c, filter_type(c, property_type, not_undefined_filter), .Call)
		for s in signatures {
			append(elements, cat(pr_jsdoc(pr, s.declaration != nil ? s.declaration : prop.value_declaration), pr_signature(pr, s, .Method_Signature, property_name, optional).s, ";"))
		}
		if len(signatures) > 0 || !optional {
			return
		}
	}
	if pr.flags & TFF_Declaration_Emit != 0 && optional && c.strict_null_checks {
		// serializeTypeForDeclaration reuses the annotation (without the optional `undefined`)
		if d := prop.value_declaration; d != nil && (d.kind == .Property_Signature || d.kind == .Property_Declaration) {
			if ann := d.data.(ast.Variable_Like).type; ann != nil {
				at := get_type_from_type_node(c, ann)
				if get_optional_type(c, at, true) == property_type { property_type = at }
			}
		}
	}
	type_node: P
	reused := false
	if d := prop.value_declaration; d != nil && pr.flags & TFF_Declaration_Emit != 0 && (d.kind == .Property_Signature || d.kind == .Property_Declaration) {
		type_node.s, reused = pr_try_reuse_annotation(pr, d, d.data.(ast.Variable_Like).type, get_non_missing_type_of_symbol(c, prop))
	} else if d != nil && pr.flags & TFF_Declaration_Emit != 0 && d.kind == .Property_Assignment {
		// typeFromPropertyAssignment: the type of an `as` / type assertion initializer
		if init := d.data.(ast.Variable_Like).initializer; init != nil && (init.kind == .As_Expression || init.kind == .Type_Assertion_Expression) {
			pair := init.data.(ast.Pair)
			assertion := init.kind == .As_Expression ? pair.second : pair.first
			is_const := assertion != nil && assertion.kind == .Type_Reference && assertion.data.(ast.Type_Reference).type_arguments == nil &&
				assertion.data.(ast.Type_Reference).name.kind == .Identifier && ast.identifier_text(assertion.data.(ast.Type_Reference).name) == "const"
			if assertion != nil && !is_const {
				type_node.s, reused = pr_try_reuse_annotation(pr, d, assertion, get_non_missing_type_of_symbol(c, prop))
			}
		}
	}
	if !reused {
		if use_placeholder {
			type_node = elided_placeholder(pr)
		} else {
			if property_is_reverse_mapped { append(&pr.reverse_mapped_stack, prop) }
			type_node = pr_type(pr, property_type)
			if property_is_reverse_mapped { pop(&pr.reverse_mapped_stack) }
		}
	}
	readonly := is_readonly_symbol(c, prop)
	if readonly { pr.approx += 9 }
	append(elements, cat(pr_jsdoc(pr, prop.value_declaration), readonly ? "readonly " : "", property_name, optional ? "?" : "", ": ", type_node.s, ";"))
}

// preserveCommentsOn (declaration emit): the JSDoc comments of the member's
// declaration, written in front of the member so the reparsed type keeps
// them. Lines after the first are dedented by the comment's column, as
// writeCommentRange re-indents relative to the first line.
@(private = "file")
pr_jsdoc :: proc(pr: ^Printer, decl: ^Node) -> string {
	if pr.flags & TFF_Declaration_Emit == 0 || decl == nil || decl.pos < 0 { return "" }
	sf := ast.get_source_file_of_node(decl)
	if sf == nil { return "" }
	text := sf.text
	b := strings.builder_make()
	for r in scanner.get_leading_comment_ranges(text, decl.pos, context.temp_allocator) {
		ct := text[r.pos:r.end]
		if !strings.has_prefix(ct, "/**") || ct == "/**/" { continue }
		line_start := r.pos
		for line_start > 0 && text[line_start - 1] != '\n' && text[line_start - 1] != '\r' { line_start -= 1 }
		col := r.pos - line_start
		// start on a new line: getLeadingCommentRanges skips comments that
		// share the previous token's line
		strings.write_byte(&b, '\n')
		lines := strings.split_lines(ct, context.temp_allocator)
		for line, i in lines {
			l := line
			if i > 0 {
				k := 0
				for k < col && k < len(l) && (l[k] == ' ' || l[k] == '\t') { k += 1 }
				l = l[k:]
				strings.write_byte(&b, '\n')
			}
			strings.write_string(&b, l)
		}
		strings.write_byte(&b, '\n')
	}
	return strings.to_string(b)
}

@(private = "file")
is_string_named :: proc(c: ^Checker, d: ^Node) -> bool {
	name := ast.get_name_of_declaration(d)
	if name == nil { return false }
	if name.kind == .Computed_Property_Name {
		return check_expression(c, name.data.(ast.Single).child).flags & TF_String_Like != 0
	}
	if name.kind == .Element_Access_Expression {
		return check_expression(c, name.data.(ast.Access).name).flags & TF_String_Like != 0
	}
	return name.kind == .String_Literal
}

@(private = "file")
is_single_quoted_string_named :: proc(d: ^Node) -> bool {
	name := ast.get_name_of_declaration(d)
	if name == nil || name.kind != .String_Literal { return false }
	t := text_of_node(name)
	return len(t) > 0 && t[0] == '\''
}

@(private = "file")
quote_string :: proc(s: string, single_quote: bool) -> string {
	return single_quote ? cat("'", escape_string(s, '\''), "'") : cat("\"", escape_string(s, '"'), "\"")
}

// createPropertyNameNodeForIdentifierOrLiteral
@(private = "file")
property_name_for_identifier_or_literal :: proc(name: string, single_quote, string_named, is_method: bool) -> string {
	is_method_named_new := is_method && name == "new"
	if !is_method_named_new && scanner.is_identifier_text(name) {
		return name
	}
	if !string_named && !is_method_named_new && is_numeric_literal_name(name) && string_to_number(name) >= 0 {
		return jsnum.to_string(string_to_number(name))
	}
	return quote_string(name, single_quote)
}

// getPropertyNameNodeForSymbol
@(private = "file")
pr_property_name :: proc(pr: ^Printer, symbol: ^Symbol) -> string {
	c := pr.c
	if symbol.value_declaration != nil {
		if n := ast.get_name_of_declaration(symbol.value_declaration); n != nil && n.kind == .Private_Identifier {
			if pr.flags & TFF_Declaration_Emit != 0 && pr.flags & TFF_Write_Class_Expression_As_Type_Literal != 0 {
				return cat("\"__#private@", ast.identifier_text(n), "\"")
			}
			return ast.identifier_text(n)
		}
	}
	string_named := len(symbol.declarations) > 0
	single_quote := len(symbol.declarations) > 0
	for d in symbol.declarations {
		if !is_string_named(c, d) { string_named = false }
		if !is_single_quoted_string_named(d) { single_quote = false }
	}
	is_method := .Method in symbol.flags
	if name_type := get_symbol_links(c, symbol).name_type; name_type != nil {
		if name_type.flags & TF_String_Or_Number_Literal != 0 {
			name := literal_value_to_string(name_type.data.(Literal_Data).value)
			if !scanner.is_identifier_text(name) && (string_named || !is_numeric_literal_name(name)) {
				return quote_string(name, single_quote)
			}
			if is_numeric_literal_name(name) && strings.has_prefix(name, "-") {
				return cat("[", name, "]")
			}
			return property_name_for_identifier_or_literal(name, single_quote, string_named, is_method)
		}
		if name_type.flags & TF_Unique_ES_Symbol != 0 {
			meaning: Symbol_Flags = ast.SYMBOL_VALUE
			return cat("[", pr_symbol_expression(pr, name_type.symbol, meaning), "]")
		}
	}
	return property_name_for_identifier_or_literal(ast.symbol_name(symbol), single_quote, string_named, is_method)
}

// ---------------------------------------------------------------------------
// Type references

@(private = "file")
range_equals :: proc(a, b: []^Type, start, end: int) -> bool {
	for i in start ..< end {
		if i >= len(a) || i >= len(b) || a[i] != b[i] { return false }
	}
	return true
}

pr_type_reference :: proc(pr: ^Printer, type: ^Type) -> P {
	c := pr.c
	type_arguments := get_type_arguments(c, type)
	target := type_target(type)
	if target == c.global_array_type || target == c.global_readonly_array_type {
		element := pr_type(pr, type_arguments[0])
		if pr.flags & TFF_Write_Array_As_Generic_Type != 0 {
			name := target == c.global_array_type ? "Array" : "ReadonlyArray"
			return P{s = cat(name, "<", element.s, ">"), ref_name = name}
		}
		array := cat(par_postfix(element).s, "[]")
		if target == c.global_array_type { return txt(array) }
		return txt(cat("readonly ", array), .Type_Operator)
	}
	if target.object_flags & OF_Tuple != 0 {
		tuple := iface(target).tuple
		readonly := tuple.readonly
		if len(type_arguments) > 0 {
			args := make([]^Type, len(type_arguments))
			for t, i in type_arguments {
				optional := i < len(tuple.element_flags) && tuple.element_flags[i] & EF_Optional != 0
				args[i] = remove_missing_type(c, t, optional)
			}
			arity := get_type_reference_arity(type)
			nodes := pr_map_types(pr, args[:min(arity, len(args))], false)
			if len(nodes) > 0 {
				parts := make([]string, len(nodes))
				for node, i in nodes {
					flags := i < len(tuple.element_flags) ? tuple.element_flags[i] : EF_Required
					label: ^Node
					if i < len(tuple.labeled_element_declarations) { label = tuple.labeled_element_declarations[i] }
					if label != nil {
						type_s := flags & EF_Rest != 0 ? cat(par_postfix(node).s, "[]") : node.s
						parts[i] = cat(flags & EF_Variable != 0 ? "..." : "", get_tuple_element_label(c, label), flags & EF_Optional != 0 ? "?" : "", ": ", type_s)
					} else if flags & EF_Variable != 0 {
						parts[i] = cat("...", flags & EF_Rest != 0 ? cat(par_postfix(node).s, "[]") : node.s)
					} else if flags & EF_Optional != 0 {
						parts[i] = cat(par_postfix(node).s, "?")
					} else {
						parts[i] = node.s
					}
				}
				s := cat("[", join_s(parts, ", "), "]")
				if readonly { return txt(cat("readonly ", s), .Type_Operator) }
				return txt(s)
			}
		}
		if readonly { return txt("readonly []", .Type_Operator) }
		return txt("[]")
	}
	if pr.flags & TFF_Write_Class_Expression_As_Type_Literal != 0 && type.symbol != nil && type.symbol.value_declaration != nil && ast.is_class_like(type.symbol.value_declaration) &&
	   (type.symbol.value_declaration.kind == .Class_Expression ||
		   pr.flags & TFF_Declaration_Emit != 0 && !is_symbol_accessible(c, type.symbol, pr.enclosing, ast.SYMBOL_VALUE, true)) {
		return pr_anonymous(pr, type, false, false)
	}

	outer_type_parameters := iface(target).outer_type_parameters
	i := 0
	result := ""
	if len(outer_type_parameters) > 0 {
		length := len(outer_type_parameters)
		for i < length {
			start := i
			parent := get_parent_symbol_of_type_parameter(c, outer_type_parameters[i])
			for {
				i += 1
				if !(i < length && get_parent_symbol_of_type_parameter(c, outer_type_parameters[i]) == parent) { break }
			}
			if !range_equals(outer_type_parameters, type_arguments, start, i) {
				slice := pr_map_types(pr, type_arguments[start:min(i, len(type_arguments))], false)
				ref := pr_symbol_type_node(pr, parent, false, slice)
				result = result == "" ? ref.s : cat(result, ".", ref.s)
			}
		}
	}
	type_argument_nodes: []P
	if len(type_arguments) > 0 {
		type_parameter_count := 0
		type_parameters := iface(target).type_parameters
		if len(type_parameters) > 0 {
			type_parameter_count = min(len(type_parameters), len(type_arguments))
			if is_reference_to_type(type, get_global_iterable_type(c, false)) ||
			   is_reference_to_type(type, get_global_iterable_iterator_type(c, false)) ||
			   is_reference_to_type(type, get_global_async_iterable_type(c, false)) ||
			   is_reference_to_type(type, get_global_async_iterable_iterator_type(c, false)) {
				node := type_ref(type).node
				written_count := -1
				if node != nil && node.kind == .Type_Reference {
					if args := node.data.(ast.Type_Reference).type_arguments; args != nil {
						written_count = len(args.nodes)
					}
				}
				if written_count < type_parameter_count {
					for type_parameter_count > 0 {
						type_argument := type_arguments[type_parameter_count - 1]
						default_type := get_default_from_type_parameter(c, type_parameters[type_parameter_count - 1])
						if default_type == nil || !is_type_identical_to(c, type_argument, default_type) { break }
						type_parameter_count -= 1
					}
				}
			}
		}
		if i < type_parameter_count {
			type_argument_nodes = pr_map_types(pr, type_arguments[i:type_parameter_count], false)
		}
	}
	final_ref := pr_symbol_type_node(pr, type.symbol, false, type_argument_nodes)
	if result == "" { return final_ref }
	return txt(cat(result, ".", final_ref.s))
}

// ---------------------------------------------------------------------------
// Signatures

Sig_Output :: enum u8 {
	Call_Signature,
	Construct_Signature,
	Method_Signature,
	Function_Type,
	Constructor_Type,
	Get_Accessor,
	Set_Accessor,
}

@(private = "file")
pr_type_parameter :: proc(pr: ^Printer, tp: ^Type) -> string {
	c := pr.c
	b := strings.builder_make()
	modifiers := get_type_parameter_modifiers(c, tp)
	if .Const in modifiers { strings.write_string(&b, "const ") }
	if .In in modifiers { strings.write_string(&b, "in ") }
	if .Out in modifiers { strings.write_string(&b, "out ") }
	name := pr_type_parameter_name(pr, tp)
	pr.approx += len(name)
	strings.write_string(&b, name)
	if constraint := get_constraint_of_type_parameter(c, tp); constraint != nil {
		strings.write_string(&b, " extends ")
		// typeToTypeNodeHelperWithPossibleReusableTypeNode
		reused := false
		if cd := get_constraint_declaration(tp); pr.flags & TFF_Declaration_Emit == 0 && cd != nil && cd.kind == .Type_Reference && .Synthesized not_in cd.flags && cd.pos >= 0 && get_type_from_type_node(c, cd) == constraint {
			if sf := ast.get_source_file_of_node(cd); sf != nil {
				r := Reuse{pr = pr, text = sf.text}
				if p, ok := reuse_worker(&r, cd); ok {
					strings.write_string(&b, p.s)
					reused = true
				}
			}
		}
		if !reused { strings.write_string(&b, pr_type(pr, constraint).s) }
	}
	if default_type := get_default_from_type_parameter(c, tp); default_type != nil {
		strings.write_string(&b, " = ")
		strings.write_string(&b, pr_type(pr, default_type).s)
	}
	return strings.to_string(b)
}

@(private = "file")
binding_name_to_string :: proc(n: ^Node) -> string {
	if n == nil { return "" }
	#partial switch n.kind {
	case .Identifier:
		return ast.identifier_text(n)
	case .Object_Binding_Pattern, .Array_Binding_Pattern:
		elements := n.data.(ast.List_Node).list
		parts := make([dynamic]string)
		if elements != nil {
			for e in elements.nodes {
				if e.kind == .Omitted_Expression {
					append(&parts, "")
					continue
				}
				v := e.data.(ast.Variable_Like)
				s := binding_name_to_string(v.name)
				if v.property_name != nil {
					s = cat(v.property_name.kind == .Identifier ? ast.identifier_text(v.property_name) : text_of_node(v.property_name), ": ", s)
				}
				if v.dot_dot_dot_token != nil { s = cat("...", s) }
				append(&parts, s)
			}
		}
		if n.kind == .Array_Binding_Pattern {
			return cat("[", join_s(parts[:], ", "), "]")
		}
		if len(parts) == 0 { return "{}" }
		return cat("{ ", join_s(parts[:], ", "), " }")
	}
	return text_of_node(n)
}

@(private = "file")
pr_parameter :: proc(pr: ^Printer, symbol: ^Symbol) -> string {
	c := pr.c
	declaration := get_declaration_of_kind(symbol, .Parameter)
	parameter_type := get_type_of_symbol(c, symbol)
	type_s: string
	reused := false
	if declaration != nil && pr.flags & TFF_Declaration_Emit != 0 && declaration.parent != nil && declaration.parent.kind != .Set_Accessor &&
	   !requires_adding_implicit_undefined(c, declaration, pr.enclosing) {
		type_s, reused = pr_try_reuse_annotation(pr, declaration, declaration.data.(ast.Variable_Like).type, parameter_type)
	}
	if !reused { type_s = pr_type(pr, parameter_type).s }
	is_rest := get_check_flags(symbol) & CF_Rest_Parameter != 0
	is_optional := get_check_flags(symbol) & CF_Optional_Parameter != 0
	name := ast.symbol_name(symbol)
	if declaration != nil {
		v := declaration.data.(ast.Variable_Like)
		if v.dot_dot_dot_token != nil { is_rest = true }
		if is_optional_parameter(c, declaration) { is_optional = true }
		if v.name != nil {
			name = binding_name_to_string(v.name)
		}
	}
	pr.approx += len(ast.symbol_name(symbol)) + 3
	return cat(is_rest ? "..." : "", name, is_optional ? "?" : "", ": ", type_s)
}

// serializeReturnTypeForSignature; returns "" when the return type is
// suppressed.
@(private = "file")
pr_return_type :: proc(pr: ^Printer, signature: ^Signature) -> (string, bool) {
	c := pr.c
	suppress_any := pr.flags & TFF_Suppress_Any_Return_Type != 0
	saved := pr.flags
	defer pr.flags = saved
	pr.flags &~= TFF_Suppress_Any_Return_Type
	return_type := get_return_type_of_signature(c, signature)
	if !(suppress_any && is_type_any(return_type)) {
		if d := signature.declaration; d != nil && pr.flags & TFF_Declaration_Emit != 0 && d.kind != .Get_Accessor && d.kind != .Set_Accessor {
			if fl, is_fl := d.data.(ast.Function_Like); is_fl && fl.type != nil {
				if s, ok := pr_try_reuse_annotation(pr, d, fl.type, return_type); ok { return s, true }
			}
		}
		if predicate := get_type_predicate_of_signature(c, signature); predicate != nil {
			return pr_type_predicate(pr, predicate).s, true
		}
		// typeFromSingleReturnExpression: a lone `return x as T` reuses T
		if d := signature.declaration; d != nil && .Synthesized not_in d.flags && d.pos >= 0 && !ast.is_in_js_file(d) && !is_error_type(c, return_type) {
			if tn := single_return_assertion_type_node(d); tn != nil && pr.mapper == nil && get_type_from_type_node(c, tn) == return_type {
				if pr.flags & TFF_Declaration_Emit != 0 {
					if s, ok := pr_try_reuse_annotation(pr, d, tn, return_type); ok { return s, true }
				} else if sf := ast.get_source_file_of_node(tn); sf != nil {
					r := Reuse{pr = pr, text = sf.text}
					if p, ok := reuse_worker(&r, tn); ok { return p.s, true }
				}
			}
		}
		return pr_type(pr, return_type).s, true
	}
	return "", false
}

pr_signature :: proc(pr: ^Printer, signature: ^Signature, kind: Sig_Output, name := "", optional := false) -> P {
	c := pr.c
	pr.approx += 3
	scope_params: []^Symbol
	if pr.flags & TFF_Declaration_Emit != 0 && signature.declaration != nil { scope_params = signature.parameters }
	scope := pr_enter_scope(pr, signature.type_parameters, scope_params)
	defer pr_exit_scope(pr, scope)
	saved_mapper := pr.mapper
	if signature.mapper != nil { pr.mapper = signature.mapper }
	defer pr.mapper = saved_mapper
	type_params_s := ""
	if pr.flags & TFF_Write_Type_Arguments_Of_Signature != 0 && signature.target != nil && signature.mapper != nil && len(signature.target.type_parameters) > 0 {
		parts := make([]string, len(signature.target.type_parameters))
		for tp, i in signature.target.type_parameters {
			parts[i] = pr_type(pr, instantiate_type(c, tp, signature.mapper)).s
		}
		type_params_s = cat("<", join_s(parts, ", "), ">")
	} else if len(signature.type_parameters) > 0 {
		parts := make([]string, len(signature.type_parameters))
		for tp, i in signature.type_parameters {
			parts[i] = pr_type_parameter(pr, tp)
		}
		type_params_s = cat("<", join_s(parts, ", "), ">")
	}

	saved := pr.flags
	pr.flags &~= TFF_Suppress_Any_Return_Type
	expanded := get_expanded_parameters(c, signature, true)[0]
	params := expanded
	for p, i in expanded {
		if i != len(expanded) - 1 && get_check_flags(p) & CF_Rest_Parameter != 0 {
			params = signature.parameters
			break
		}
	}
	param_strings := make([dynamic]string, 0, len(params) + 1)
	if pr.flags & TFF_Omit_This_Parameter == 0 && signature.this_parameter != nil {
		append(&param_strings, pr_parameter(pr, signature.this_parameter))
	}
	for p in params {
		append(&param_strings, pr_parameter(pr, p))
	}
	pr.flags = saved
	params_s := cat("(", join_s(param_strings[:], ", "), ")")

	return_s, has_return := "", false
	if kind != .Set_Accessor {
		return_s, has_return = pr_return_type(pr, signature)
	}
	annotation := has_return ? cat(": ", return_s) : ""

	switch kind {
	case .Call_Signature:
		return txt(cat(type_params_s, params_s, annotation))
	case .Construct_Signature:
		return txt(cat("new ", type_params_s, params_s, annotation))
	case .Method_Signature:
		return txt(cat(name, optional ? "?" : "", type_params_s, params_s, annotation))
	case .Function_Type:
		return txt(cat(type_params_s, params_s, " => ", return_s), .Function)
	case .Constructor_Type:
		prefix := signature.flags & SIGF_Abstract != 0 ? "abstract new " : "new "
		return txt(cat(prefix, type_params_s, params_s, " => ", return_s), .Constructor)
	case .Get_Accessor:
		return txt(cat("get ", name, params_s, annotation))
	case .Set_Accessor:
		return txt(cat("set ", name, params_s))
	}
	return txt("")
}

pr_type_predicate :: proc(pr: ^Printer, predicate: ^Type_Predicate) -> P {
	asserts := predicate.kind == .Asserts_This || predicate.kind == .Asserts_Identifier
	name := predicate.kind == .Identifier || predicate.kind == .Asserts_Identifier ? predicate.parameter_name : "this"
	s := cat(asserts ? "asserts " : "", name)
	if predicate.type != nil {
		s = cat(s, " is ", pr_type(pr, predicate.type).s)
	}
	return txt(s)
}

// ---------------------------------------------------------------------------
// Symbols

// getNameOfSymbolFromNameType
@(private = "file")
name_of_symbol_from_name_type :: proc(pr: ^Printer, symbol: ^Symbol) -> (string, bool) {
	name_type := get_symbol_links(pr.c, symbol).name_type
	if name_type == nil { return "", false }
	if name_type.flags & TF_String_Or_Number_Literal != 0 {
		name := literal_value_to_string(name_type.data.(Literal_Data).value)
		if !scanner.is_identifier_text(name) && !is_numeric_literal_name(name) {
			return cat("\"", escape_string(name, '"'), "\""), true
		}
		if is_numeric_literal_name(name) && strings.has_prefix(name, "-") {
			return cat("[", name, "]"), true
		}
		return name, true
	}
	if name_type.flags & TF_Unique_ES_Symbol != 0 {
		return cat("[", get_name_of_symbol_as_written(pr, name_type.symbol, false), "]"), true
	}
	return "", false
}

// getNameOfSymbolAsWritten
get_name_of_symbol_as_written :: proc(pr: ^Printer, symbol: ^Symbol, in_initial_entity_name: bool) -> string {
	if !pr.no_context && symbol.escaped_name == ast.NAME_DEFAULT && pr.flags & TFF_Use_Alias_Defined_Outside_Current_Scope == 0 &&
	   (!in_initial_entity_name || len(symbol.declarations) == 0) {
		return "default"
	}
	if len(symbol.declarations) > 0 {
		declaration: ^Node
		name: ^Node
		for d in symbol.declarations {
			if n := ast.get_name_of_declaration(d); n != nil {
				declaration = d
				name = n
				break
			}
		}
		if declaration != nil && name != nil {
			if declaration.kind == .Call_Expression && ast.is_bindable_object_define_property_call(declaration) {
				return ast.symbol_name(symbol)
			}
			if name.kind == .Computed_Property_Name && get_check_flags(symbol) & CF_Late == 0 {
				name_type := get_symbol_links(pr.c, symbol).name_type
				if name_type != nil && name_type.flags & TF_String_Or_Number_Literal != 0 {
					if result, ok := name_of_symbol_from_name_type(pr, symbol); ok {
						return result
					}
				}
			}
			return declaration_name_to_string(name)
		}
		declaration = symbol.declarations[0]
		if declaration.parent != nil && declaration.parent.kind == .Variable_Declaration {
			return declaration_name_to_string(declaration.parent.data.(ast.Variable_Like).name)
		}
		#partial switch declaration.kind {
		case .Class_Expression:
			return "(Anonymous class)"
		case .Function_Expression, .Arrow_Function:
			return "(Anonymous function)"
		}
	}
	if result, ok := name_of_symbol_from_name_type(pr, symbol); ok {
		return result
	}
	return ast.symbol_name(symbol)
}

@(private = "file")
is_external_module_symbol_for_printing :: proc(symbol: ^Symbol) -> bool {
	name := symbol.escaped_name
	return symbol.flags & ast.SYMBOL_MODULE != {} && len(name) >= 2 && name[0] == '"' && name[len(name) - 1] == '"'
}

@(private = "file")
is_symbol_accessible_by_name :: proc(pr: ^Printer, symbol: ^Symbol) -> bool {
	c := pr.c
	meaning := ast.SYMBOL_TYPE + ast.SYMBOL_VALUE + ast.SYMBOL_NAMESPACE + {.Alias}
	// enum members are not in any symbol table forEachSymbolTableInScope visits
	if .Enum_Member in symbol.flags { return false }
	found: ^Symbol
	if pr.enclosing == nil {
		// no location: only the global scope is searched
		found = ast.symbol_table_get(c.globals, symbol.escaped_name)
	} else {
		found = resolve_name(c, pr.enclosing, symbol.escaped_name, meaning, nil, false)
	}
	if found == nil { return false }
	if found == symbol || get_merged_symbol(c, found) == get_merged_symbol(c, symbol) { return true }
	if .Alias in found.flags {
		target := resolve_alias(c, found)
		return target == symbol || get_merged_symbol(c, target) == get_merged_symbol(c, symbol)
	}
	return false
}

// lookupSymbolChain (approximation of getAccessibleSymbolChain: a symbol is
// qualified by its parents until it can be reached by name from the
// enclosing declaration, or up to its containing module).
pr_lookup_symbol_chain :: proc(pr: ^Printer, symbol: ^Symbol, meaning := ast.SYMBOL_TYPE) -> []^Symbol {
	c := pr.c
	if pr.flags & TFF_Declaration_Emit != 0 {
		if .Type_Parameter in symbol.flags || pr.enclosing == nil {
			r := make([]^Symbol, 1)
			r[0] = symbol
			return r
		}
		chain := get_symbol_chain(c, symbol, pr.enclosing, meaning, true)
		// trackSymbol: the declaration emitter reports a symbol it cannot name
		if !is_symbol_accessible(c, symbol, pr.enclosing, meaning, true) && c.declaration_emit_error == "" {
			c.declaration_emit_error = ast.symbol_name(symbol)
		}
		return chain
	}
	if .Type_Parameter in symbol.flags || pr.no_symbol_chain ||
	   (pr.enclosing == nil && pr.flags & TFF_Use_Fully_Qualified_Type == 0) {
		r := make([]^Symbol, 1)
		r[0] = symbol
		return r
	}
	chain := make([dynamic]^Symbol)
	current := symbol
	append(&chain, current)
	for depth := 0; depth < 32; depth += 1 {
		if is_external_module_symbol_for_printing(current) { break }
		if is_symbol_accessible_by_name(pr, current) { break }
		parent := get_parent_of_symbol(c, current)
		if parent == nil { break }
		if depth == 0 {
			if v := variable_of_type_container(c, parent, pr.enclosing, meaning); v != nil { parent = v }
		}
		if parent.flags & ast.SYMBOL_MODULE != {} && len(parent.declarations) > 0 && parent.declarations[0].kind == .Source_File && !is_external_module_symbol_for_printing(parent) {
			break
		}
		append(&chain, parent)
		current = parent
	}
	// reverse: outermost first
	n := len(chain)
	for i in 0 ..< n / 2 {
		chain[i], chain[n - 1 - i] = chain[n - 1 - i], chain[i]
	}
	return chain[:]
}

@(private = "file")
can_use_property_access :: proc(name: string) -> bool {
	if len(name) == 0 { return false }
	if name[0] == '#' { return len(name) > 1 && scanner.is_identifier_start(rune(name[1])) }
	for r in name {
		return scanner.is_identifier_start(r)
	}
	return false
}

// hasNonGlobalAugmentationExternalModuleSymbol over a symbol's declarations.
@(private = "file")
has_non_global_augmentation_external_module_symbol :: proc(symbol: ^Symbol) -> bool {
	for d in symbol.declarations {
		if d.kind == .Module_Declaration && ast.node_name(d) != nil && ast.node_name(d).kind == .String_Literal { return true }
		if d.kind == .Source_File && ast.is_external_or_common_js_module(d.data.(ast.Source_File_Data).file) { return true }
	}
	return false
}

@(private = "file")
strip_module_extension :: proc(path: string) -> string {
	// declaration files for arbitrary extensions: foo.d.html.ts -> foo.html
	if strings.has_suffix(path, ".ts") {
		base := path[:len(path) - 3]
		slash := strings.last_index_byte(base, '/')
		if i := strings.last_index(base, ".d."); i > slash && i >= 0 && strings.index_byte(base[i + 3:], '/') < 0 && len(base) > i + 3 {
			return cat(base[:i], base[i + 2:])
		}
	}
	// processEnding: .mts/.cts (and their declaration forms) always map to .mjs/.cjs
	for pe in ([][2]string{{".d.mts", ".mjs"}, {".d.cts", ".cjs"}, {".mts", ".mjs"}, {".cts", ".cjs"}}) {
		if strings.has_suffix(path, pe[0]) { return cat(path[:len(path) - len(pe[0])], pe[1]) }
	}
	for ext in ([]string{".d.ts", ".ts", ".tsx", ".js", ".jsx", ".json"}) {
		if strings.has_suffix(path, ext) {
			// .mts/.cts and their .d forms keep a JS extension in specifiers
			return path[:len(path) - len(ext)]
		}
	}
	return path
}

// relative_module_specifier: a minimal-ending specifier for target_file as
// imported from from_file (TS moduleSpecifiers.getModuleSpecifiers with the
// basic resolution host).
// usesExtensionsOnImports: the first relative import (that could be
// written without an extension) decides the specifier ending.
uses_extensions_on_imports :: proc(c: ^Checker, file: ^ast.Source_File) -> bool {
	if c.program == nil { return false }
	// shouldAllowImportingTsExtension: the inferred preference may be .ts; not modelled
	if c.options.allow_importing_ts_extensions.? or_else false { return false }
	if c.options.rewrite_relative_import_extensions.? or_else false { return false }
	imports, ok := c.program.imports[file]
	if !ok { return false }
	for n in imports {
		if n == nil || n.kind != .String_Literal { continue }
		text := n.data.(ast.Literal).text
		if !(strings.has_prefix(text, "./") || strings.has_prefix(text, "../") || text == "." || text == "..") { continue }
		skip := false
		for ext in ([]string{".mts", ".mjs", ".cts", ".cjs"}) { if strings.has_suffix(text, ext) { skip = true } }
		if skip { continue }
		base := text[strings.last_index_byte(text, '/') + 1:]
		return strings.index_byte(base, '.') > 0
	}
	return false
}

@(private = "file")
js_ending_of :: proc(target_file: string) -> string {
	pairs := [][2]string{{".d.ts", ".js"}, {".d.mts", ".mjs"}, {".d.cts", ".cjs"}, {".tsx", ".js"}, {".ts", ".js"}, {".mts", ".mjs"}, {".cts", ".cjs"}}
	for p in pairs {
		if strings.has_suffix(target_file, p[0]) {
			stripped := strip_module_extension(target_file)
			if stripped != target_file[:len(target_file) - len(p[0])] { return stripped } // foo.d.html.ts
			return cat(target_file[:len(target_file) - len(p[0])], p[1])
		}
	}
	return target_file
}

relative_module_specifier :: proc(from_file, target_file: string, js_ending := false) -> string {
	target := js_ending && strings.index(target_file, "/node_modules/") < 0 ? js_ending_of(target_file) : strip_module_extension(target_file)
	if i := strings.last_index(target, "/node_modules/"); i >= 0 {
		// the outermost node_modules that the importing file can see
		for j := 0; j < len(target); {
			k := strings.index(target[j:], "/node_modules/")
			if k < 0 { break }
			k += j
			if strings.has_prefix(from_file, cat(target[:k], "/")) || k == 0 { i = k; break }
			j = k + 1
		}
		pkg := target[i + len("/node_modules/"):]
		if strings.has_prefix(pkg, "@types/") {
			pkg = pkg[len("@types/"):]
			if j := strings.index_byte(pkg, '_'); j >= 0 && strings.index_byte(pkg, '/') < 0 { pkg = cat("@", pkg[:j], "/", pkg[j + 1:]) }
		}
		if strings.has_suffix(pkg, "/index") { pkg = pkg[:len(pkg) - len("/index")] }
		return pkg
	}
	from_dir := from_file
	if k := strings.last_index_byte(from_dir, '/'); k >= 0 { from_dir = from_dir[:k] } else { from_dir = "" }
	from_parts := strings.split(from_dir, "/")
	to_parts := strings.split(target, "/")
	common := 0
	for common < len(from_parts) && common < len(to_parts) - 1 && from_parts[common] == to_parts[common] { common += 1 }
	b := strings.builder_make()
	ups := len(from_parts) - common
	if ups == 0 {
		strings.write_string(&b, "./")
	} else {
		for _ in 0 ..< ups { strings.write_string(&b, "../") }
	}
	for part, i in to_parts[common:] {
		if i > 0 { strings.write_byte(&b, '/') }
		strings.write_string(&b, part)
	}
	rel := strings.to_string(b)
	if !js_ending && strings.has_suffix(rel, "/index") { rel = rel[:len(rel) - len("/index")] }
	return rel
}

// getSpecifierForModuleSymbol
get_specifier_for_module_symbol :: proc(pr: ^Printer, symbol: ^Symbol) -> string {
	file: ^ast.Source_File
	for d in symbol.declarations {
		if d.kind == .Source_File { file = d.data.(ast.Source_File_Data).file; break }
	}
	if file != nil && file.module_name != "" { return file.module_name }
	name := symbol.escaped_name
	is_ambient_name := len(name) >= 2 && name[0] == '"' && name[len(name) - 1] == '"'
	if file == nil && is_ambient_name { return name[1:len(name) - 1] }
	enclosing_file: ^ast.Source_File
	if pr.enclosing != nil { enclosing_file = ast.get_source_file_of_node(pr.enclosing) }
	if enclosing_file == nil || !pr.no_symbol_chain {
		if is_ambient_name { return name[1:len(name) - 1] }
		if file != nil { return file.file_name }
		return name
	}
	if file == nil { return is_ambient_name ? name[1:len(name) - 1] : name }
	if spec := program.get_existing_import_specifier(pr.c.program, enclosing_file, file.file_name); spec != "" { return spec }
	if spec, ok, _ := program.try_get_module_name_from_package_exports(pr.c.program, enclosing_file, file.file_name); ok { return spec }
	return relative_module_specifier(enclosing_file.file_name, program.apply_types_versions_to_path(pr.c.program, file.file_name), uses_extensions_on_imports(pr.c, enclosing_file))
}

// getSpecifierForModuleSymbol for declaration emit: a relative (or package) specifier.
decl_specifier_for_module_symbol :: proc(pr: ^Printer, symbol: ^Symbol) -> string {
	file: ^ast.Source_File
	for d in symbol.declarations {
		if d.kind == .Source_File { file = d.data.(ast.Source_File_Data).file; break }
	}
	if file != nil && file.module_name != "" { return file.module_name }
	name := symbol.escaped_name
	is_ambient_name := len(name) >= 2 && name[0] == '"' && name[len(name) - 1] == '"'
	if file == nil { return is_ambient_name ? name[1:len(name) - 1] : name }
	enclosing_file := ast.get_source_file_of_node(pr.enclosing)
	if enclosing_file == nil { return file.file_name }
	if spec := program.get_existing_import_specifier(pr.c.program, enclosing_file, file.file_name); spec != "" { return spec }
	if spec, ok, _ := program.try_get_module_name_from_package_exports(pr.c.program, enclosing_file, file.file_name); ok { return spec }
	spec := relative_module_specifier(enclosing_file.file_name, program.apply_types_versions_to_path(pr.c.program, file.file_name), uses_extensions_on_imports(pr.c, enclosing_file))
	if strings.contains(spec, "/node_modules/") && pr.c.declaration_emit_error == "" {
		// reportLikelyUnsafeImportRequiredError
		pr.c.declaration_emit_error = spec
	}
	return spec
}

// symbolToExpression / createExpressionFromSymbolChain
pr_symbol_expression :: proc(pr: ^Printer, symbol: ^Symbol, meaning: ast.Symbol_Flags) -> string {
	chain := pr_lookup_symbol_chain(pr, symbol, meaning)
	b := strings.builder_make()
	for s, index in chain {
		if has_non_global_augmentation_external_module_symbol(s) {
			spec := get_specifier_for_module_symbol(pr, s)
			if index > 0 { strings.write_byte(&b, '[') }
			strings.write_string(&b, cat("\"", escape_string(spec, '"'), "\""))
			if index > 0 { strings.write_byte(&b, ']') }
			pr.approx += len(spec) + 2
			continue
		}
		name := get_name_of_symbol_as_written(pr, s, index == 0)
		pr.approx += len(name) + 1
		if index == 0 || can_use_property_access(name) {
			if index > 0 { strings.write_byte(&b, '.') }
			strings.write_string(&b, name)
			continue
		}
		inner := name
		if len(inner) >= 2 && inner[0] == '[' {
			inner = inner[1:len(inner) - 1]
		}
		strings.write_byte(&b, '[')
		strings.write_string(&b, inner)
		strings.write_byte(&b, ']')
	}
	return strings.to_string(b)
}

// symbolToTypeNode: an entity name (or import type) for the symbol, with the
// given type arguments attached to the last name. is_type_of gives the
// `typeof X` form (meaning === SymbolFlags.Value).
pr_symbol_type_node :: proc(pr: ^Printer, symbol: ^Symbol, is_type_of: bool, type_arguments: []P) -> P {
	if symbol == nil { return txt("?") }
	chain := pr_lookup_symbol_chain(pr, symbol, is_type_of ? ast.SYMBOL_VALUE : ast.SYMBOL_TYPE)
	args_s := ""
	if len(type_arguments) > 0 {
		args_s = cat("<", join_p(type_arguments, ", "), ">")
	}
	b := strings.builder_make()
	start := 0
	is_import := false
	if pr.flags & TFF_Declaration_Emit != 0 && symbol_has_non_global_augmentation_external_module(chain[0]) {
		specifier := decl_specifier_for_module_symbol(pr, chain[0])
		pr.approx += len(specifier) + 10
		strings.write_string(&b, "import(\"")
		strings.write_string(&b, escape_string(specifier, '"'))
		strings.write_string(&b, "\")")
		start = 1
		is_import = true
		for i in start ..< len(chain) {
			name := get_name_of_symbol_as_written(pr, chain[i], false)
			pr.approx += len(name) + 1
			strings.write_byte(&b, '.')
			strings.write_string(&b, name)
		}
		strings.write_string(&b, args_s)
		s := strings.to_string(b)
		if is_type_of { return txt(cat("typeof ", s), .Type_Query) }
		return P{s = s}
	} else if is_external_module_symbol_for_printing(chain[0]) {
		name := chain[0].escaped_name
		specifier := name[1:len(name) - 1]
		pr.approx += len(specifier) + 10
		strings.write_string(&b, "import(\"")
		strings.write_string(&b, specifier)
		strings.write_string(&b, "\")")
		start = 1
		is_import = true
	} else if has_non_global_augmentation_external_module_symbol(chain[0]) {
		// getSpecifierForModuleSymbol without a resolver host: the file name in full
		file_name := ""
		for d in chain[0].declarations { if d.kind == .Source_File { file_name = d.data.(ast.Source_File_Data).file.file_name; break } }
		if file_name != "" {
			pr.approx += len(file_name) + 10
			strings.write_string(&b, "import(\"")
			strings.write_string(&b, file_name)
			strings.write_string(&b, "\")")
			start = 1
			is_import = true
		}
	}
	for i in start ..< len(chain) {
		name := get_name_of_symbol_as_written(pr, chain[i], i == 0)
		pr.approx += len(name) + 1
		if i > 0 { strings.write_byte(&b, '.') }
		strings.write_string(&b, name)
	}
	strings.write_string(&b, args_s)
	s := strings.to_string(b)
	if is_type_of {
		return txt(cat("typeof ", s), .Type_Query)
	}
	ref_name := ""
	if !is_import && len(chain) == 1 {
		ref_name = get_name_of_symbol_as_written(pr, chain[0], true)
	}
	return P{s = s, ref_name = ref_name}
}

// createLateBoundIndexSignatures: class index signatures that come from
// computed member names, as class member texts (each ending in `;`).
late_bound_index_signature_texts :: proc(c: ^Checker, cls: ^Node, enclosing: ^Node) -> []string {
	sym := get_symbol_of_declaration(c, cls)
	if sym == nil { return nil }
	result := make([dynamic]string)
	static_infos := get_index_infos_of_type(c, get_type_of_symbol(c, sym))
	instance_infos: []^Index_Info
	if index_symbol := get_index_symbol(c, sym); index_symbol != nil {
		instance_infos = get_index_infos_of_index_symbol(c, index_symbol, get_members_of_symbol(c, sym).symbols[:])
	}
	for infos, k in ([2][]^Index_Info{static_infos, instance_infos}) {
		is_static := k == 0
		for info in infos {
			if info.declaration != nil || info == c.any_base_type_index_info { continue }
			pr := printer_make(c, enclosing, DECLARATION_EMIT_TFF)
			if len(info.components) > 0 {
				elements := make([dynamic]string)
				if pr_component_signatures(&pr, info, &elements) {
					for e in elements { append(&result, cat(is_static ? "static " : "", e)) }
					continue
				}
			}
			append(&result, cat(is_static ? "static " : "", pr_index_signature(&pr, info), ";"))
		}
	}
	return result[:]
}

// symbolToExpression in declaration emit mode.
symbol_to_declaration_expression_text :: proc(c: ^Checker, symbol: ^Symbol, enclosing: ^Node, meaning: Symbol_Flags) -> string {
	pr := printer_make(c, enclosing, DECLARATION_EMIT_TFF)
	return pr_symbol_expression(&pr, symbol, meaning)
}

// ---------------------------------------------------------------------------
// Reuse of existing type annotations (serializeTypeAnnotationOfDeclaration /
// tryReuseExistingTypeNode), declaration emit only. The annotation is copied
// from its source text; entity names that don't mean the same thing at the
// enclosing declaration are rewritten through the symbol chain, and nodes
// that can't be reused are replaced by the printed type they denote.

@(private = "file")
Reuse :: struct {
	pr:     ^Printer,
	text:   string,
	failed: bool,
}

@(private = "file")
is_type_node_kind :: proc(k: ast.Kind) -> bool {
	if k >= .Type_Predicate && k <= .Import_Type { return k != .Named_Tuple_Member && k != .Template_Literal_Type_Span }
	#partial switch k {
	case .Any_Keyword, .Unknown_Keyword, .String_Keyword, .Number_Keyword, .Big_Int_Keyword, .Boolean_Keyword,
	     .Symbol_Keyword, .Object_Keyword, .Never_Keyword, .Void_Keyword, .Undefined_Keyword, .Intrinsic_Keyword:
		return true
	}
	return false
}

@(private = "file")
strip_comments :: proc(s: string) -> string {
	if strings.index(s, "/") < 0 { return s }
	b := strings.builder_make()
	i := 0
	for i < len(s) {
		if s[i] == '/' && i + 1 < len(s) && s[i + 1] == '/' {
			for i < len(s) && s[i] != '\n' { i += 1 }
			continue
		}
		if s[i] == '/' && i + 1 < len(s) && s[i + 1] == '*' {
			j := strings.index(s[i + 2:], "*/")
			i = j < 0 ? len(s) : i + 2 + j + 2
			strings.write_byte(&b, ' ')
			continue
		}
		strings.write_byte(&b, s[i])
		i += 1
	}
	return strings.to_string(b)
}

@(private = "file")
node_start :: proc(r: ^Reuse, n: ^Node) -> int {
	return scanner.skip_trivia(r.text, n.pos)
}

// The parenthesization a substituted child needs in its parent.
@(private = "file")
reuse_wrap :: proc(parent: ^Node, child: ^Node, p: P) -> string {
	if parent == nil { return p.s }
	#partial switch parent.kind {
	case .Array_Type, .Optional_Type: return par_postfix(p).s
	case .Indexed_Access_Type:
		if child == parent.data.(ast.Pair).first { return par_postfix(p).s }
	case .Type_Operator:
		if parent.data.(ast.Single).op == .Readonly_Keyword { return par_readonly_operand(p).s }
		return par_operand(p).s
	case .Union_Type, .Intersection_Type: return par_member(p).s
	case .Conditional_Type:
		d := parent.data.(ast.Conditional_Type)
		if child == d.check_type { return par_check(p).s }
		if child == d.extends_type { return par_extends(p).s }
	}
	return p.s
}

@(private = "file")
reuse_kind :: proc(n: ^Node) -> P_Kind {
	#partial switch n.kind {
	case .Union_Type: return .Union
	case .Intersection_Type: return .Intersection
	case .Function_Type: return .Function
	case .Constructor_Type: return .Constructor
	case .Conditional_Type: return .Conditional
	case .Type_Operator: return .Type_Operator
	case .Infer_Type: return .Infer
	case .Type_Query: return .Type_Query
	}
	return .Other
}

// visitExistingNodeTreeSymbols: a type node that fails is replaced by its type.
@(private = "file")
reuse_visit :: proc(r: ^Reuse, n: ^Node) -> P {
	if r.failed { return txt("") }
	p, ok := reuse_worker(r, n)
	if ok { return p }
	if is_type_node_kind(n.kind) && n.kind != .Type_Predicate {
		r.failed = false
		t := get_type_from_type_node(r.pr.c, n)
		if r.pr.mapper != nil { t = instantiate_type(r.pr.c, t, r.pr.mapper) }
		return pr_type(r.pr, t)
	}
	r.failed = true
	return txt("")
}

// The node's source text with each child replaced by its visited text.
@(private = "file")
reuse_copy :: proc(r: ^Reuse, n: ^Node) -> (P, bool) {
	State :: struct { r: ^Reuse, parent: ^Node, b: strings.Builder, cursor: int }
	st := State{r = r, parent = n, b = strings.builder_make(), cursor = node_start(r, n)}
	walk :: proc(c: ^Node, user: rawptr) -> bool {
		st := (^State)(user)
		if c.pos < 0 { st.r.failed = true; return true }
		start := node_start(st.r, c)
		if start < st.cursor { st.r.failed = true; return true }
		strings.write_string(&st.b, strip_comments(st.r.text[st.cursor:start]))
		orig_kind := reuse_kind(c)
		p := reuse_visit(st.r, c)
		if st.r.failed { return true }
		// a substituted child may need parentheses its source text didn't
		s := p.kind != orig_kind ? reuse_wrap(st.parent, c, p) : p.s
		strings.write_string(&st.b, s)
		st.cursor = c.end
		return false
	}
	ast.for_each_child(n, walk, &st)
	if r.failed { return {}, false }
	if st.cursor < n.end { strings.write_string(&st.b, strip_comments(r.text[st.cursor:n.end])) }
	return P{s = strings.to_string(st.b), kind = reuse_kind(n)}, true
}

@(private = "file")
reuse_meaning :: proc(name: ^Node, is_type_of: bool) -> Symbol_Flags {
	if is_type_of { return ast.SYMBOL_VALUE + {.Export_Value} }
	if name.kind == .Qualified_Name { return ast.SYMBOL_NAMESPACE }
	return ast.SYMBOL_TYPE
}

// trackExistingEntityName: true when the name can be written as is.
@(private = "file")
reuse_entity_name_ok :: proc(r: ^Reuse, name: ^Node, is_type_of: bool) -> bool {
	pr := r.pr
	c := pr.c
	leftmost := get_first_identifier(name)
	if leftmost == nil || leftmost.kind != .Identifier { return false }
	if ast.identifier_text(leftmost) == "this" { return false }
	meaning := reuse_meaning(name, is_type_of)
	sym := resolve_entity_name(c, leftmost, meaning, true, true)
	if pr.enclosing != nil && !(sym != nil && .Type_Parameter in sym.flags) {
		sym = get_export_symbol_of_value_symbol_if_exported(c, sym)
		at := resolve_entity_name(c, leftmost, meaning, true, true, pr.enclosing)
		if at == c.unknown_symbol { return false }
		if at == nil && sym != nil { return false }
		if at != nil && sym != nil && get_symbol_if_same_reference(c, get_export_symbol_of_value_symbol_if_exported(c, at), sym) == nil { return false }
		sym = at
	}
	if sym == nil { return true }
	if .Function_Scoped_Variable in sym.flags && sym.value_declaration != nil && ast.is_part_of_parameter_declaration(sym.value_declaration) {
		return true
	}
	if .Type_Parameter in sym.flags { return true }
	return is_symbol_accessible(c, sym, pr.enclosing, meaning, true)
}

@(private = "file")
reuse_type_arguments :: proc(r: ^Reuse, args: ^ast.Node_List) -> ([]P, bool) {
	if args == nil || len(args.nodes) == 0 { return nil, true }
	out := make([]P, len(args.nodes))
	for a, i in args.nodes {
		out[i] = reuse_visit(r, a)
		if r.failed { return nil, false }
	}
	return out, true
}

// serializeTypeName
@(private = "file")
reuse_serialize_type_name :: proc(r: ^Reuse, name: ^Node, is_type_of: bool, args: []P) -> (P, bool) {
	c := r.pr.c
	meaning := is_type_of ? ast.SYMBOL_VALUE : ast.SYMBOL_TYPE
	symbol := resolve_entity_name(c, name, meaning, true)
	if symbol == nil { return {}, false }
	resolved := .Alias in symbol.flags ? resolve_alias(c, symbol) : symbol
	if !is_symbol_accessible(c, symbol, r.pr.enclosing, meaning, true) { return {}, false }
	return pr_symbol_type_node(r.pr, resolved, is_type_of, args), true
}

@(private = "file")
reuse_name_text :: proc(r: ^Reuse, name: ^Node) -> string {
	return strip_comments(r.text[node_start(r, name):name.end])
}

@(private = "file")
reuse_args_text :: proc(args: []P) -> string {
	if len(args) == 0 { return "" }
	return cat("<", join_p(args, ", "), ">")
}

// tryVisitSimpleTypeNode: the operand of keyof / an indexed access object
// type fails as a whole instead of being recovered on its own.
@(private = "file")
reuse_simple :: proc(r: ^Reuse, n: ^Node) -> (P, bool) {
	inner := n
	for inner.kind == .Parenthesized_Type { inner = inner.data.(ast.Single).child }
	#partial switch inner.kind {
	case .Type_Reference, .Type_Query, .Indexed_Access_Type:
		return reuse_worker(r, inner)
	case .Type_Operator:
		if inner.data.(ast.Single).op == .Key_Of_Keyword { return reuse_worker(r, inner) }
	}
	p := reuse_visit(r, n)
	return p, !r.failed
}

@(private = "file")
reuse_type_parameters_of :: proc(c: ^Checker, list: ^ast.Node_List) -> []^Type {
	if list == nil { return nil }
	out := make([dynamic]^Type)
	for tp in list.nodes {
		if s := get_symbol_of_declaration(c, tp); s != nil { append(&out, get_declared_type_of_symbol(c, s)) }
	}
	return out[:]
}

@(private = "file")
reuse_worker :: proc(r: ^Reuse, n: ^Node) -> (P, bool) {
	pr := r.pr
	c := pr.c
	#partial switch n.kind {
	case .String_Literal:
		return txt(cat("\"", escape_string(n.data.(ast.Literal).text, '"'), "\"")), true
	case .Identifier, .Numeric_Literal, .Big_Int_Literal, .Private_Identifier:
		return txt(r.text[node_start(r, n):n.end]), true
	case .Type_Reference:
		d := n.data.(ast.Type_Reference)
		if d.name == nil || (d.name.kind != .Identifier && d.name.kind != .Qualified_Name) { return {}, false }
		if d.name.kind == .Identifier && ast.identifier_text(d.name) == "const" { return {}, false }
		symbol := resolve_entity_name(c, d.name, reuse_meaning(d.name, false) == ast.SYMBOL_NAMESPACE ? ast.SYMBOL_TYPE : ast.SYMBOL_TYPE, true)
		if symbol == nil { return {}, false }
		if .Type_Parameter in symbol.flags {
			if d.type_arguments != nil && len(d.type_arguments.nodes) > 0 { return {}, false }
			declared := get_declared_type_of_symbol(c, symbol)
			if pr.mapper != nil && instantiate_type(c, declared, pr.mapper) != declared { return {}, false }
			pr.approx += len(ast.symbol_name(symbol))
			return P{s = pr_type_parameter_name(pr, get_declared_type_of_symbol(c, symbol)), ref_name = ast.symbol_name(symbol)}, true
		}
		ok_name := reuse_entity_name_ok(r, d.name, false)
		args, ok := reuse_type_arguments(r, d.type_arguments)
		if !ok { return {}, false }
		if ok_name {
			s := reuse_name_text(r, d.name)
			pr.approx += len(s)
			return P{s = cat(s, reuse_args_text(args)), ref_name = d.name.kind == .Identifier && len(args) == 0 ? s : ""}, true
		}
		return reuse_serialize_type_name(r, d.name, false, args)
	case .Type_Query:
		d := n.data.(ast.Type_Reference)
		if d.name == nil || (d.name.kind != .Identifier && d.name.kind != .Qualified_Name) { return {}, false }
		args, ok := reuse_type_arguments(r, d.type_arguments)
		if !ok { return {}, false }
		if reuse_entity_name_ok(r, d.name, true) {
			s := reuse_name_text(r, d.name)
			pr.approx += len(s) + 7
			return txt(cat("typeof ", s, reuse_args_text(args)), .Type_Query), true
		}
		return reuse_serialize_type_name(r, d.name, true, args)
	case .Indexed_Access_Type:
		d := n.data.(ast.Pair)
		obj, ok := reuse_simple(r, d.first)
		if !ok { r.failed = false; return {}, false }
		idx := reuse_visit(r, d.second)
		if r.failed { return {}, false }
		return txt(cat(par_postfix(obj).s, "[", idx.s, "]")), true
	case .Type_Operator:
		d := n.data.(ast.Single)
		if d.op == .Key_Of_Keyword {
			operand, ok := reuse_simple(r, d.child)
			if !ok { r.failed = false; return {}, false }
			return txt(cat("keyof ", par_operand(operand).s), .Type_Operator), true
		}
		if d.op == .Unique_Keyword {
			// only within the enclosing declaration
			enc := pr.enclosing
			for enc != nil && (.Synthesized in enc.flags) { enc = enc.parent }
			inside := false
			for a := n; a != nil; a = a.parent { if a == enc { inside = true; break } }
			if !inside { return {}, false }
		}
		return reuse_copy(r, n)
	case .Type_Predicate:
		d := n.data.(ast.Triple)
		if d.second != nil && d.second.kind == .Identifier {
			if !reuse_entity_name_ok(r, d.second, true) {
				// a parameter of the signature itself
				sym := resolve_entity_name(c, d.second, ast.SYMBOL_VALUE, true, true)
				if sym == nil || sym.value_declaration == nil || sym.value_declaration.kind != .Parameter { return {}, false }
			}
		}
		return reuse_copy(r, n)
	case .Function_Type, .Constructor_Type, .Method_Signature, .Call_Signature, .Construct_Signature:
		fl := n.data.(ast.Function_Like)
		if fl.type == nil { return {}, false }
		if fl.parameters != nil {
			for p in fl.parameters.nodes {
				vl := p.data.(ast.Variable_Like)
				if vl.type == nil || vl.modifiers != nil && len(vl.modifiers.nodes) > 0 { return {}, false }
			}
		}
		scope := pr_enter_scope(pr, reuse_type_parameters_of(c, fl.type_parameters))
		defer pr_exit_scope(pr, scope)
		return reuse_copy(r, n)
	case .Property_Signature:
		vl := n.data.(ast.Variable_Like)
		if vl.type == nil { return {}, false }
		return reuse_copy(r, n)
	case .Computed_Property_Name:
		e := n.data.(ast.Single).child
		if e.kind == .Identifier || e.kind == .Property_Access_Expression {
			if !reuse_entity_name_ok(r, e, true) { return {}, false }
			if first := get_first_identifier(e); first != nil && first.kind == .Identifier && resolve_entity_name(c, first, ast.SYMBOL_VALUE, true, true) == nil {
				c.declaration_emit_unresolved_names[ast.identifier_text(first)] = true
			}
			return reuse_copy(r, n)
		}
		if e.kind == .String_Literal || e.kind == .Numeric_Literal { return reuse_copy(r, n) }
		return {}, false
	case .Property_Access_Expression:
		return txt(reuse_name_text(r, n)), true
	case .Mapped_Type:
		d := n.data.(ast.Mapped_Type)
		scope := pr_enter_scope(pr, reuse_type_parameters_of(c, d.type_parameter != nil ? &ast.Node_List{nodes = []^Node{d.type_parameter}} : nil))
		defer pr_exit_scope(pr, scope)
		return reuse_copy(r, n)
	case .Conditional_Type:
		d := n.data.(ast.Conditional_Type)
		check := reuse_visit(r, d.check_type)
		if r.failed { return {}, false }
		scope := pr_enter_scope(pr, get_infer_type_parameters(c, n))
		ext := reuse_visit(r, d.extends_type)
		tt := reuse_visit(r, d.true_type)
		pr_exit_scope(pr, scope)
		if r.failed { return {}, false }
		ff := reuse_visit(r, d.false_type)
		if r.failed { return {}, false }
		return txt(cat(par_check(check).s, " extends ", par_extends(ext).s, " ? ", tt.s, " : ", ff.s), .Conditional), true
	case .Type_Parameter:
		d := n.data.(ast.Type_Parameter)
		sym := get_symbol_of_declaration(c, n)
		if sym == nil || d.name == nil || d.expression != nil { return {}, false }
		b := strings.builder_make()
		if d.modifiers != nil {
			for m in d.modifiers.nodes { strings.write_string(&b, reuse_name_text(r, m)); strings.write_byte(&b, ' ') }
		}
		strings.write_string(&b, pr_type_parameter_name(pr, get_declared_type_of_symbol(c, sym)))
		if d.constraint != nil {
			p := reuse_visit(r, d.constraint)
			if r.failed { return {}, false }
			strings.write_string(&b, " extends ")
			strings.write_string(&b, p.s)
		}
		if d.default_ != nil {
			p := reuse_visit(r, d.default_)
			if r.failed { return {}, false }
			strings.write_string(&b, " = ")
			strings.write_string(&b, p.s)
		}
		return txt(strings.to_string(b)), true
	case .Import_Type:
		d := n.data.(ast.Import_Type)
		if d.attributes != nil { return {}, false }
		lit := d.argument
		if lit != nil && lit.kind == .Literal_Type { lit = lit.data.(ast.Single).child }
		if lit == nil || lit.kind != .String_Literal { return {}, false }
		if pr.enclosing != nil && ast.get_source_file_of_node(pr.enclosing) != ast.get_source_file_of_node(n) {
			// getModuleSpecifierOverride: the specifier as seen from the enclosing file
			if module := resolve_external_module_name(c, lit, lit, true); module != nil {
				name := decl_specifier_for_module_symbol(pr, module)
				if name != "" && name != lit.data.(ast.Literal).text {
					b := strings.builder_make()
					if d.is_type_of { strings.write_string(&b, "typeof ") }
					strings.write_string(&b, "import(\"")
					strings.write_string(&b, escape_string(name, '"'))
					strings.write_string(&b, "\")")
					if d.qualifier != nil { strings.write_byte(&b, '.'); strings.write_string(&b, reuse_name_text(r, d.qualifier)) }
					args, ok := reuse_type_arguments(r, d.type_arguments)
					if !ok { return {}, false }
					strings.write_string(&b, reuse_args_text(args))
					return txt(strings.to_string(b), d.is_type_of ? .Type_Query : .Other), true
				}
			}
		}
		return reuse_copy(r, n)
	case .JSDoc_All_Type, .JSDoc_Unknown_Type, .JSDoc_Nullable_Type, .JSDoc_Non_Nullable_Type, .JSDoc_Optional_Type,
	     .JSDoc_Variadic_Type, .JSDoc_Function_Type:
		return {}, false
	}
	return reuse_copy(r, n)
}

// serializeExistingTypeNode for an annotation of `decl` whose type should be
// `type`; ok is false when the annotation can't stand for the type.
pr_try_reuse_annotation :: proc(pr: ^Printer, decl: ^Node, annotation: ^Node, type: ^Type) -> (string, bool) {
	c := pr.c
	if pr.flags & TFF_Declaration_Emit == 0 || pr.enclosing == nil || annotation == nil || decl == nil { return "", false }
	if .Synthesized in decl.flags || decl.pos < 0 || annotation.pos < 0 || ast.is_in_js_file(decl) { return "", false }
	if get_object_flags(type) & OF_Requires_Widening != 0 { return "", false }
	annotation_type := get_type_from_type_node(c, annotation)
	if annotation_type == nil || is_error_type(c, annotation_type) { return "", false }
	// canReuseTypeNode: the annotation must not change under the signature's mapper
	if pr.mapper != nil && instantiate_type(c, annotation_type, pr.mapper) != annotation_type { return "", false }
	// typeNodeIsEquivalentToType
	if annotation_type != type {
		q: ^Node
		#partial switch decl.kind {
		case .Property_Signature, .Property_Declaration, .Parameter: q = decl.data.(ast.Variable_Like).question_token
		}
		if q == nil || get_type_with_facts(c, type, TFA_NE_Undefined) != annotation_type { return "", false }
	}
	// existingTypeNodeIsNotReferenceOrIsReferenceWithCompatibleTypeArgumentCount
	if get_object_flags(type) & OF_Reference != 0 && annotation.kind == .Type_Reference {
		if s := resolve_entity_name(c, annotation.data.(ast.Type_Reference).name, ast.SYMBOL_TYPE, true); s != nil {
			target := get_declared_type_of_symbol(c, s)
			if target == type_target(type) {
				args := annotation.data.(ast.Type_Reference).type_arguments
				tps: []^Type
				if idata, is_i := target.data.(Interface_Data); is_i { tps = idata.type_parameters }
				if (args == nil ? 0 : len(args.nodes)) < get_min_type_argument_count(c, tps) { return "", false }
			}
		}
	}
	sf := ast.get_source_file_of_node(annotation)
	if sf == nil { return "", false }
	r := Reuse{pr = pr, text = sf.text}
	p, ok := reuse_worker(&r, annotation)
	if !ok {
		if annotation.kind == .Type_Predicate { return "", false }
		return pr_type(pr, annotation_type).s, true
	}
	return p.s, true
}

// The asserted type node of a value signature whose body is a single
// top-level `return e as T` (or `<T>e`, or an expression body), from
// typeFromSingleReturnExpression; nil otherwise.
@(private = "file")
single_return_assertion_type_node :: proc(d: ^Node) -> ^Node {
	#partial switch d.kind {
	case .Function_Expression, .Arrow_Function, .Method_Declaration, .Get_Accessor, .Set_Accessor, .Function_Declaration, .Constructor:
	case: return nil
	}
	fl := d.data.(ast.Function_Like)
	if fl.type != nil || fl.body == nil || ast.node_is_missing(fl.body) { return nil }
	if get_function_flags(d) & FF_Async_Generator == FF_Async_Generator { return nil }
	cand: ^Node
	if fl.body.kind == .Block {
		X :: struct { body, cand: ^Node, done: bool }
		x := X{body = fl.body}
		ast.for_each_return_statement(fl.body, proc(s: ^Node, u: rawptr) -> bool {
			x := cast(^X)u
			if s.parent != x.body || x.cand != nil { x.cand = nil; return true }
			x.cand = ast.expression_of(s)
			return x.cand == nil
		}, &x)
		cand = x.cand
	} else {
		cand = fl.body
	}
	for cand != nil && cand.kind == .Parenthesized_Expression { cand = ast.expression_of(cand) }
	if cand == nil || !(cand.kind == .As_Expression || cand.kind == .Type_Assertion_Expression) { return nil }
	pair := cand.data.(ast.Pair)
	tn := cand.kind == .As_Expression ? pair.second : pair.first
	if tn == nil || is_const_type_reference(tn) { return nil }
	return tn
}
