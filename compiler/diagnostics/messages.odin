package diagnostics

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

// Scanner diagnostics.
Unterminated_String_Literal :: Message{1002, .Error, "Unterminated string literal."}
Identifier_Expected :: Message{1003, .Error, "Identifier expected."}
Asterisk_Slash_Expected :: Message{1010, .Error, "'*/' expected."}
Invalid_Character :: Message{1127, .Error, "Invalid character."}
Digit_Expected :: Message{1124, .Error, "Digit expected."}
Hexadecimal_Digit_Expected :: Message{1125, .Error, "Hexadecimal digit expected."}
Unexpected_End_Of_Text :: Message{1126, .Error, "Unexpected end of text."}
Unterminated_Template_Literal :: Message{1160, .Error, "Unterminated template literal."}
Unterminated_Regular_Expression_Literal :: Message{1161, .Error, "Unterminated regular expression literal."}
Binary_Digit_Expected :: Message{1177, .Error, "Binary digit expected."}
Octal_Digit_Expected :: Message{1178, .Error, "Octal digit expected."}
Merge_Conflict_Marker_Encountered :: Message{1185, .Error, "Merge conflict marker encountered."}
Extended_Unicode_Escape_Out_Of_Range :: Message{1198, .Error, "An extended Unicode escape value must be between 0x0 and 0x10FFFF inclusive."}
Unterminated_Unicode_Escape_Sequence :: Message{1199, .Error, "Unterminated Unicode escape sequence."}
Identifier_Or_Keyword_Cannot_Follow_Numeric_Literal :: Message{1351, .Error, "An identifier or keyword cannot immediately follow a numeric literal."}
Hash_Bang_Only_At_Start_Of_File :: Message{18026, .Error, "'#!' can only be used at the start of a file."}
Numeric_Separators_Not_Allowed_Here :: Message{6188, .Error, "Numeric separators are not allowed here."}
Multiple_Consecutive_Numeric_Separators :: Message{6189, .Error, "Multiple consecutive numeric separators are not permitted."}
Decimals_With_Leading_Zeros_Not_Allowed :: Message{1489, .Error, "Decimals with leading zeros are not allowed."}

// Parser diagnostics.
X_Expected :: Message{1005, .Error, "'{0}' expected."}
Expression_Expected :: Message{1109, .Error, "Expression expected."}
Type_Expected :: Message{1110, .Error, "Type expected."}
Reserved_Word_Identifier_Expected :: Message{1359, .Error, "Identifier expected. '{0}' is a reserved word that cannot be used here."}
Declaration_Or_Statement_Expected :: Message{1128, .Error, "Declaration or statement expected."}
Statement_Expected :: Message{1129, .Error, "Statement expected."}
Case_Or_Default_Expected :: Message{1130, .Error, "'case' or 'default' expected."}
Property_Or_Signature_Expected :: Message{1131, .Error, "Property or signature expected."}
Enum_Member_Expected :: Message{1132, .Error, "Enum member expected."}
Variable_Declaration_Expected :: Message{1134, .Error, "Variable declaration expected."}
Argument_Expression_Expected :: Message{1135, .Error, "Argument expression expected."}
Property_Assignment_Expected :: Message{1136, .Error, "Property assignment expected."}
Expression_Or_Comma_Expected :: Message{1137, .Error, "Expression or comma expected."}
Parameter_Declaration_Expected :: Message{1138, .Error, "Parameter declaration expected."}
Type_Parameter_Declaration_Expected :: Message{1139, .Error, "Type parameter declaration expected."}
Type_Argument_Expected :: Message{1140, .Error, "Type argument expected."}
String_Literal_Expected :: Message{1141, .Error, "String literal expected."}
Brace_Or_Semicolon_Expected :: Message{1144, .Error, "'{' or ';' expected."}
Declaration_Expected :: Message{1146, .Error, "Declaration expected."}
Unexpected_Token_Class_Member_Expected :: Message{1068, .Error, "Unexpected token. A constructor, method, accessor, or property was expected."}
Unexpected_Token_Brace_Expected :: Message{1176, .Error, "Unexpected token. '{' expected."}
Property_Destructuring_Pattern_Expected :: Message{1180, .Error, "Property destructuring pattern expected."}
Array_Element_Destructuring_Pattern_Expected :: Message{1181, .Error, "Array element destructuring pattern expected."}
Element_Access_Should_Take_Argument :: Message{1011, .Error, "An element access expression should take an argument."}
Catch_Or_Finally_Expected :: Message{1472, .Error, "'catch' or 'finally' expected."}
Identifier_Or_String_Literal_Expected :: Message{1478, .Error, "Identifier or string literal expected."}
Line_Break_Not_Permitted_Here :: Message{1142, .Error, "Line break not permitted here."}
Jsx_Not_Supported :: Message{90000, .Error, "JSX is not supported yet."}
Jsdoc_Type_Not_Supported :: Message{90001, .Error, "JSDoc types are not supported in this position."}

// Diagnostic is a message attached to a byte range of a source file.
Diagnostic :: struct {
	message: Message,
	start:   int, // byte offset
	length:  int, // byte length
	arg:     string, // substituted for {0}
}

// format returns the message text with {0} replaced.
format :: proc(d: Diagnostic, allocator := context.temp_allocator) -> string {
	text := d.message.text
	for i in 0 ..< len(text) - 2 {
		if text[i] == '{' && text[i + 1] == '0' && text[i + 2] == '}' {
			parts := [3]string{text[:i], d.arg, text[i + 3:]}
			return concat(parts[:], allocator)
		}
	}
	return text
}

@(private)
concat :: proc(parts: []string, allocator := context.allocator) -> string {
	n := 0
	for p in parts { n += len(p) }
	buf := make([]u8, n, allocator)
	i := 0
	for p in parts { copy(buf[i:], p); i += len(p) }
	return string(buf)
}
