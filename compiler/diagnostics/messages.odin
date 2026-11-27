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

// Diagnostic is a message attached to a byte range of a source file.
Diagnostic :: struct {
	message: Message,
	start:   int, // byte offset
	length:  int, // byte length
}
