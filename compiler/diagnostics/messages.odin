package diagnostics

import "core:strings"

// Category mirrors TypeScript's `DiagnosticCategory`.
Category :: enum u8 {
	Warning,
	Error,
	Suggestion,
	Message,
}

// Message is a diagnostic template. Codes and text match TypeScript's
// diagnosticMessages.json so output can be compared against `tsc`.
Message :: struct {
	code:     int,
	category: Category,
	text:     string,
	reports_unnecessary: bool,
	reports_deprecated:  bool,
	elided_in_compatability_pyramid: bool,
}

// Messages specific to this implementation.
Jsx_Not_Supported :: Message{code = 90000, category = .Error, text = "JSX is not supported yet."}

// Diagnostic is a message attached to a byte range of a source file.
Diagnostic :: struct {
	message: Message,
	start:   int, // byte offset
	length:  int, // byte length
	args:    [5]string, // substituted for {0}..{4}
	// Checker diagnostics: the file (an ^ast.Source_File, nil for global
	// diagnostics), an optional message chain replacing message+args, and
	// related information.
	file:    rawptr,
	has_file: bool,
	chain:   ^Message_Chain,
	related: [dynamic]Diagnostic,
	category: Category, // overrides message.category when override_category is set
	override_category: bool,
	reports_unnecessary: bool,
	reports_deprecated:  bool,
	skipped_on: string,
}

// Message_Chain: TypeScript's DiagnosticMessageChain.
Message_Chain :: struct {
	text:     string, // formatted
	code:     int,
	category: Category,
	next:     [dynamic]^Message_Chain,
}

// code: the diagnostic's code (the head of its chain, if it has one).
code :: proc(d: Diagnostic) -> int {
	if d.chain != nil { return d.chain.code }
	return d.message.code
}

get_category :: proc(d: Diagnostic) -> Category {
	if d.override_category { return d.category }
	if d.chain != nil { return d.chain.category }
	return d.message.category
}

// flatten: TS flattenDiagnosticMessageText.
flatten :: proc(d: Diagnostic, new_line := "\n", allocator := context.temp_allocator) -> string {
	if d.chain == nil { return format(d, allocator) }
	b := strings.builder_make(allocator)
	flatten_chain(&b, d.chain, new_line, 0)
	return strings.to_string(b)
}

flatten_chain :: proc(b: ^strings.Builder, chain: ^Message_Chain, new_line: string, indent: int) {
	if indent > 0 {
		strings.write_string(b, new_line)
		for _ in 0 ..< indent { strings.write_string(b, "  ") }
	}
	strings.write_string(b, chain.text)
	for kid in chain.next { flatten_chain(b, kid, new_line, indent + 1) }
}

// format returns the message text with {n} replaced by args[n].
format :: proc(d: Diagnostic, allocator := context.temp_allocator) -> string {
	args := d.args
	return format_message(d.message.text, args[:], allocator)
}

format_message :: proc(text: string, args: []string, allocator := context.temp_allocator) -> string {
	if strings.index_byte(text, '{') < 0 { return text }
	b := strings.builder_make(allocator)
	i := 0
	for i < len(text) {
		if text[i] == '{' && i + 2 < len(text) && text[i + 1] >= '0' && text[i + 1] <= '9' && text[i + 2] == '}' {
			n := int(text[i + 1] - '0')
			if n < len(args) { strings.write_string(&b, args[n]) }
			i += 3
			continue
		}
		strings.write_byte(&b, text[i])
		i += 1
	}
	return strings.to_string(b)
}
