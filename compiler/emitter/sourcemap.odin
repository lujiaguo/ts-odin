package emitter

import "core:fmt"
import "core:strings"

// Source_Map_Generator: TypeScript's createSourceMapGenerator (sourcemap.ts).
Source_Map_Generator :: struct {
	file:            string,
	source_root:     string,
	sources:         [dynamic]string, // as written in the map (relative)
	raw_sources:     [dynamic]string,
	source_index:    map[string]int,
	sources_content: [dynamic]Maybe(string),
	has_content:     bool,
	names:           [dynamic]string,
	mappings:        strings.Builder,

	last_generated_line, last_generated_character: int,
	last_source_index, last_source_line, last_source_character, last_name_index: int,
	has_last: bool,

	pending_generated_line, pending_generated_character: int,
	pending_source_index, pending_source_line, pending_source_character, pending_name_index: int,
	has_pending, has_pending_source, has_pending_name: bool,
}

source_map_generator_make :: proc(file, source_root: string) -> ^Source_Map_Generator {
	g := new(Source_Map_Generator)
	g.file = file
	g.source_root = source_root
	g.mappings = strings.builder_make()
	return g
}

// sm_add_source registers a source by the path to write in the map.
sm_add_source :: proc(g: ^Source_Map_Generator, source, raw_file_name: string) -> int {
	if i, ok := g.source_index[source]; ok { return i }
	i := len(g.sources)
	append(&g.sources, source)
	append(&g.raw_sources, raw_file_name)
	g.source_index[source] = i
	return i
}

sm_set_source_content :: proc(g: ^Source_Map_Generator, index: int, content: string) {
	for len(g.sources_content) <= index { append(&g.sources_content, nil) }
	g.sources_content[index] = content
	g.has_content = true
}

sm_add_mapping :: proc(g: ^Source_Map_Generator, generated_line, generated_character: int, source_index, source_line, source_character: int, has_source: bool) {
	is_new := !g.has_pending || g.pending_generated_line != generated_line || g.pending_generated_character != generated_character
	backtracking := has_source && g.pending_source_index == source_index &&
		(g.pending_source_line > source_line || g.pending_source_line == source_line && g.pending_source_character > source_character)
	if is_new || backtracking {
		sm_commit_pending(g)
		g.pending_generated_line = generated_line
		g.pending_generated_character = generated_character
		g.has_pending_source = false
		g.has_pending_name = false
		g.has_pending = true
	}
	if has_source {
		g.pending_source_index = source_index
		g.pending_source_line = source_line
		g.pending_source_character = source_character
		g.has_pending_source = true
	}
}

@(private = "file")
sm_should_commit :: proc(g: ^Source_Map_Generator) -> bool {
	return !g.has_last ||
		g.last_generated_line != g.pending_generated_line ||
		g.last_generated_character != g.pending_generated_character ||
		g.last_source_index != g.pending_source_index ||
		g.last_source_line != g.pending_source_line ||
		g.last_source_character != g.pending_source_character ||
		g.last_name_index != g.pending_name_index
}

@(private = "file")
sm_commit_pending :: proc(g: ^Source_Map_Generator) {
	if !g.has_pending || !sm_should_commit(g) { return }
	if g.last_generated_line < g.pending_generated_line {
		for g.last_generated_line < g.pending_generated_line {
			strings.write_byte(&g.mappings, ';')
			g.last_generated_line += 1
		}
		g.last_generated_character = 0
	} else if g.has_last {
		strings.write_byte(&g.mappings, ',')
	}
	vlq(&g.mappings, g.pending_generated_character - g.last_generated_character)
	g.last_generated_character = g.pending_generated_character
	if g.has_pending_source {
		vlq(&g.mappings, g.pending_source_index - g.last_source_index)
		g.last_source_index = g.pending_source_index
		vlq(&g.mappings, g.pending_source_line - g.last_source_line)
		g.last_source_line = g.pending_source_line
		vlq(&g.mappings, g.pending_source_character - g.last_source_character)
		g.last_source_character = g.pending_source_character
		if g.has_pending_name {
			vlq(&g.mappings, g.pending_name_index - g.last_name_index)
			g.last_name_index = g.pending_name_index
		}
	}
	g.has_last = true
}

@(private = "file")
vlq :: proc(b: ^strings.Builder, value: int) {
	BASE64 := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
	v := value < 0 ? ((-value) << 1) + 1 : value << 1
	for {
		digit := v & 31
		v >>= 5
		if v > 0 { digit |= 32 }
		strings.write_byte(b, BASE64[digit])
		if v <= 0 { break }
	}
}

// sm_to_string: JSON.stringify(toJSON())
sm_to_string :: proc(g: ^Source_Map_Generator) -> string {
	sm_commit_pending(g)
	b := strings.builder_make()
	strings.write_string(&b, `{"version":3,"file":`)
	json_quote(&b, g.file)
	strings.write_string(&b, `,"sourceRoot":`)
	json_quote(&b, g.source_root)
	strings.write_string(&b, `,"sources":[`)
	for s, i in g.sources {
		if i > 0 { strings.write_byte(&b, ',') }
		json_quote(&b, s)
	}
	strings.write_string(&b, `],"names":[`)
	for s, i in g.names {
		if i > 0 { strings.write_byte(&b, ',') }
		json_quote(&b, s)
	}
	strings.write_string(&b, `],"mappings":`)
	json_quote(&b, strings.to_string(g.mappings))
	if g.has_content {
		strings.write_string(&b, `,"sourcesContent":[`)
		for c, i in g.sources_content {
			if i > 0 { strings.write_byte(&b, ',') }
			if s, ok := c.?; ok { json_quote(&b, s) } else { strings.write_string(&b, "null") }
		}
		strings.write_byte(&b, ']')
	}
	strings.write_byte(&b, '}')
	return strings.to_string(b)
}

// JSON.stringify for strings
json_quote :: proc(b: ^strings.Builder, s: string) {
	strings.write_byte(b, '"')
	for r in s {
		switch r {
		case '"': strings.write_string(b, `\"`)
		case '\\': strings.write_string(b, `\\`)
		case '\n': strings.write_string(b, `\n`)
		case '\r': strings.write_string(b, `\r`)
		case '\t': strings.write_string(b, `\t`)
		case '\b': strings.write_string(b, `\b`)
		case '\f': strings.write_string(b, `\f`)
		case:
			if r < 0x20 || r == 0x2028 || r == 0x2029 && false {
				fmt.sbprintf(b, "\\u%04x", r)
			} else if r >= 0xd800 && r <= 0xdfff {
				// lone surrogates (WTF-8) as escapes, like JSON.stringify
				fmt.sbprintf(b, "\\u%04x", r)
			} else {
				strings.write_rune(b, r)
			}
		}
	}
	strings.write_byte(b, '"')
}
