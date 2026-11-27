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
}

// Messages specific to this implementation.
Jsx_Not_Supported :: Message{90000, .Error, "JSX is not supported yet."}

// Diagnostic is a message attached to a byte range of a source file.
Diagnostic :: struct {
	message: Message,
	start:   int, // byte offset
	length:  int, // byte length
	args:    [5]string, // substituted for {0}..{4}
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
