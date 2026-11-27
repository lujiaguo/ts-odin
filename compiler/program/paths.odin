package program

import "core:strings"

// Paths are '/'-separated; backslashes are converted on the way in.

normalize_slashes :: proc(path: string, allocator := context.allocator) -> string {
	if strings.index_byte(path, '\\') < 0 { return path }
	s, _ := strings.replace_all(path, "\\", "/", allocator)
	return s
}

// root_length: length of the root ("/", "c:/", "//server/") of a path.
root_length :: proc(path: string) -> int {
	if len(path) == 0 { return 0 }
	if path[0] == '/' {
		if len(path) > 1 && path[1] == '/' {
			i := strings.index_byte(path[2:], '/')
			return i < 0 ? len(path) : i + 3
		}
		return 1
	}
	if len(path) >= 2 && path[1] == ':' && ((path[0] >= 'a' && path[0] <= 'z') || (path[0] >= 'A' && path[0] <= 'Z')) {
		if len(path) == 2 { return 2 }
		if path[2] == '/' { return 3 }
	}
	return 0
}

is_rooted :: proc(path: string) -> bool { return root_length(path) > 0 }

// combine_paths: TS combinePaths.
combine_paths :: proc(base: string, rel: string, allocator := context.allocator) -> string {
	if rel == "" { return base }
	if base == "" || is_rooted(rel) { return rel }
	if strings.has_suffix(base, "/") { return strings.concatenate({base, rel}, allocator) }
	return strings.concatenate({base, "/", rel}, allocator)
}

// normalize_path: resolves "." and ".." segments and collapses repeated
// separators (TS normalizePath).
normalize_path :: proc(input: string, allocator := context.allocator) -> string {
	path := normalize_slashes(input, allocator)
	root_len := root_length(path)
	root := path[:root_len]
	parts := make([dynamic]string, context.temp_allocator)
	trailing := len(path) > root_len && strings.has_suffix(path, "/")
	for seg in strings.split(path[root_len:], "/", context.temp_allocator) {
		switch seg {
		case "", ".":
			continue
		case "..":
			if len(parts) > 0 && parts[len(parts) - 1] != ".." {
				pop(&parts)
				continue
			}
			if root_len > 0 { continue }
		}
		append(&parts, seg)
	}
	b := strings.builder_make(allocator)
	strings.write_string(&b, root)
	for p, i in parts {
		if i > 0 { strings.write_byte(&b, '/') }
		strings.write_string(&b, p)
	}
	if trailing && len(parts) > 0 { strings.write_byte(&b, '/') }
	return strings.to_string(b)
}

get_normalized_absolute_path :: proc(path: string, current_directory: string, allocator := context.allocator) -> string {
	return normalize_path(combine_paths(current_directory, normalize_slashes(path, context.temp_allocator), context.temp_allocator), allocator)
}

// get_directory_path: everything before the last separator (TS getDirectoryPath).
get_directory_path :: proc(path: string) -> string {
	root_len := root_length(path)
	p := path
	if len(p) > root_len && strings.has_suffix(p, "/") { p = p[:len(p) - 1] }
	i := strings.last_index_byte(p, '/')
	if i < root_len { return path[:root_len] }
	return p[:i]
}

get_base_file_name :: proc(path: string) -> string {
	p := path
	if len(p) > 1 && strings.has_suffix(p, "/") { p = p[:len(p) - 1] }
	i := strings.last_index_byte(p, '/')
	return p[i + 1:]
}

has_extension :: proc(path: string) -> bool {
	return strings.index_byte(get_base_file_name(path), '.') >= 0
}

file_extension_is :: proc(path, ext: string) -> bool {
	return len(path) > len(ext) && strings.has_suffix(path, ext)
}

remove_file_extension :: proc(path: string) -> string {
	for ext in ([]string{".d.ts", ".d.mts", ".d.cts", ".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs", ".json"}) {
		if file_extension_is(path, ext) { return path[:len(path) - len(ext)] }
	}
	return path
}

// is_external_module_name_relative: TS isExternalModuleNameRelative.
is_external_module_name_relative :: proc(name: string) -> bool {
	return path_is_relative(name) || is_rooted(name)
}

path_is_relative :: proc(path: string) -> bool {
	// /^\.\.?($|[\\/])/
	if !strings.has_prefix(path, ".") { return false }
	rest := path[1:]
	if strings.has_prefix(rest, ".") { rest = rest[1:] }
	return rest == "" || rest[0] == '/' || rest[0] == '\\'
}
