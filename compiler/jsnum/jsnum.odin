// Package jsnum implements the bits of ECMAScript number semantics the
// compiler needs: Number::toString, string-to-number conversion of numeric
// literals, and decimal conversion of non-decimal bigint literals.
package jsnum

import "base:intrinsics"

import "core:math"
import "core:strconv"
import "core:strings"

// to_string formats `v` exactly like JavaScript's `String(v)`.
to_string :: proc(v: f64, allocator := context.allocator) -> string {
	if math.is_nan(v) { return strings.clone("NaN", allocator) }
	if v == 0 { return strings.clone("0", allocator) } // also -0
	if math.is_inf(v, 1) { return strings.clone("Infinity", allocator) }
	if math.is_inf(v, -1) { return strings.clone("-Infinity", allocator) }

	negative := v < 0
	x := abs(v)
	buf: [32]u8
	digits, n := shortest_digits(x, buf[:])
	k := len(digits)

	b := strings.builder_make(allocator)
	if negative { strings.write_byte(&b, '-') }
	switch {
	case k <= n && n <= 21:
		strings.write_string(&b, digits)
		for _ in 0 ..< n - k { strings.write_byte(&b, '0') }
	case 0 < n && n <= 21:
		strings.write_string(&b, digits[:n])
		strings.write_byte(&b, '.')
		strings.write_string(&b, digits[n:])
	case -6 < n && n <= 0:
		strings.write_string(&b, "0.")
		for _ in 0 ..< -n { strings.write_byte(&b, '0') }
		strings.write_string(&b, digits)
	case:
		strings.write_byte(&b, digits[0])
		if k > 1 {
			strings.write_byte(&b, '.')
			strings.write_string(&b, digits[1:])
		}
		strings.write_byte(&b, 'e')
		e := n - 1
		strings.write_byte(&b, e < 0 ? '-' : '+')
		strings.write_int(&b, abs(e))
	}
	return strings.to_string(b)
}

// A non-negative decimal: 0.digits × 10^point, digits without trailing
// zeros ("0" with point 0 for zero).
@(private)
Decimal :: struct {
	digits: []u8,
	point:  int,
}

@(private)
decimal_compare :: proc(a, b: Decimal) -> int {
	a_zero := len(a.digits) == 1 && a.digits[0] == '0'
	b_zero := len(b.digits) == 1 && b.digits[0] == '0'
	if a_zero || b_zero {
		if a_zero && b_zero { return 0 }
		return a_zero ? -1 : 1
	}
	if a.point != b.point { return a.point < b.point ? -1 : 1 }
	n := max(len(a.digits), len(b.digits))
	for i in 0 ..< n {
		da := i < len(a.digits) ? a.digits[i] : '0'
		db := i < len(b.digits) ? b.digits[i] : '0'
		if da != db { return da < db ? -1 : 1 }
	}
	return 0
}

// Decomposes a finite positive double into mantissa × 2^e2.
@(private)
decompose :: proc(x: f64) -> (mantissa: u64, e2: int, is_lower_boundary_closer: bool) {
	bits := transmute(u64)x
	exponent := int((bits >> 52) & 0x7FF)
	mantissa = bits & ((1 << 52) - 1)
	if exponent == 0 {
		exponent = 1
	} else {
		is_lower_boundary_closer = mantissa == 0 && exponent > 1
		mantissa |= 1 << 52
	}
	e2 = exponent - 1075
	return
}

// Rounding interval of x: every real strictly inside (and, when the
// mantissa is even, on the boundary) parses back to x.
@(private)
rounding_interval :: proc(x: f64, allocator := context.allocator) -> (low, high: Decimal, inclusive: bool) {
	m, e2, closer := decompose(x)
	if closer {
		low = exact_decimal_of(4 * m - 1, e2 - 2, allocator)
	} else {
		low = exact_decimal_of(2 * m - 1, e2 - 1, allocator)
	}
	high = exact_decimal_of(2 * m + 1, e2 - 1, allocator)
	inclusive = m % 2 == 0
	return
}

@(private)
in_interval :: proc(d, low, high: Decimal, inclusive: bool) -> bool {
	cl := decimal_compare(d, low)
	ch := decimal_compare(d, high)
	if inclusive { return cl >= 0 && ch <= 0 }
	return cl > 0 && ch < 0
}

// shortest_digits returns the shortest decimal digit string `s` and exponent
// `n` such that s × 10^(n - len(s)) round-trips to `x` (x > 0, finite),
// choosing the candidate closest to `x` (ECMAScript Number::toString).
@(private)
shortest_digits :: proc(x: f64, out: []u8) -> (digits: string, n: int) {
	m, e2, _ := decompose(x)
	exact := exact_decimal_of(m, e2, context.temp_allocator)
	low, high, inclusive := rounding_interval(x, context.temp_allocator)
	for prec in 1 ..= 17 {
		count, point := round_digits(exact.digits, exact.point, prec, out)
		for count > 1 && out[count - 1] == '0' { count -= 1 }
		if in_interval(Decimal{out[:count], point}, low, high, inclusive) {
			return string(out[:count]), point
		}
	}
	count, point := round_digits(exact.digits, exact.point, 17, out)
	for count > 1 && out[count - 1] == '0' { count -= 1 }
	return string(out[:count]), point
}

// round_digits rounds the exact digit string to `prec` significant digits
// (to nearest, ties to even), writing them to `out`. Returns the digit
// count and the new decimal point position.
@(private)
round_digits :: proc(exact: []u8, point: int, prec: int, out: []u8) -> (count: int, new_point: int) {
	count = min(prec, len(exact))
	copy(out[:count], exact[:count])
	new_point = point
	round_up := false
	if prec < len(exact) {
		first := exact[prec]
		if first > '5' {
			round_up = true
		} else if first == '5' {
			rest_nonzero := len(exact) > prec + 1 // digits have no trailing zeros
			round_up = rest_nonzero || (out[count - 1] - '0') % 2 == 1
		}
	}
	if round_up {
		i := count - 1
		for i >= 0 {
			if out[i] == '9' {
				out[i] = '0'
				i -= 1
			} else {
				out[i] += 1
				break
			}
		}
		if i < 0 {
			// carried out of the top digit: 999 -> 1000
			for j := count; j > 0; j -= 1 { out[j] = out[j - 1] }
			out[0] = '1'
			new_point += 1
		}
	}
	return
}

// exact_decimal_of returns mantissa × 2^e2 as an exact decimal.
@(private)
exact_decimal_of :: proc(mantissa: u64, e2: int, allocator := context.allocator) -> Decimal {
	if mantissa == 0 { return Decimal{digits = transmute([]u8)string("0"), point = 0} }
	// big number as little-endian base-10^9 limbs
	limbs := make([dynamic]u64, 0, 64, allocator)
	append(&limbs, mantissa % 1_000_000_000, (mantissa / 1_000_000_000) % 1_000_000_000, mantissa / 1_000_000_000_000_000_000)
	mul_small :: proc(limbs: ^[dynamic]u64, m: u64) {
		carry: u64 = 0
		for &l in limbs {
			t := l * m + carry
			l = t % 1_000_000_000
			carry = t / 1_000_000_000
		}
		for carry > 0 {
			append(limbs, carry % 1_000_000_000)
			carry /= 1_000_000_000
		}
	}
	decimal_shift := 0
	if e2 >= 0 {
		for _ in 0 ..< e2 { mul_small(&limbs, 2) }
	} else {
		// x = mantissa × 5^-e2 / 10^-e2
		for _ in 0 ..< -e2 { mul_small(&limbs, 5) }
		decimal_shift = e2
	}
	for len(limbs) > 1 && limbs[len(limbs) - 1] == 0 { pop(&limbs) }

	b := strings.builder_make(allocator)
	strings.write_u64(&b, limbs[len(limbs) - 1])
	for i := len(limbs) - 2; i >= 0; i -= 1 {
		buf: [16]u8
		s := strconv.write_uint(buf[:], limbs[i], 10)
		for _ in 0 ..< 9 - len(s) { strings.write_byte(&b, '0') }
		strings.write_string(&b, s)
	}
	all := transmute([]u8)strings.to_string(b)
	point := len(all) + decimal_shift
	end := len(all)
	for end > 1 && all[end - 1] == '0' { end -= 1 }
	return Decimal{all[:end], point}
}

// parse_decimal converts decimal literal text (digits, optional fraction and
// exponent, no separators) to the correctly rounded double.
parse_decimal :: proc(text: string) -> f64 {
	s := text
	if strings.has_suffix(s, ".") { s = s[:len(s) - 1] }
	if len(s) == 0 || s == "." { return 0 }
	d0, dok0 := decimal_from_text(s, context.temp_allocator)
	if dok0 {
		if len(d0.digits) == 1 && d0.digits[0] == '0' { return 0 }
		// 0.d × 10^point: beyond the double range either way
		if d0.point > 310 { return math.inf_f64(1) }
		if d0.point < -330 { return 0 }
	}
	v, ok := strconv.parse_f64(s)
	if !ok && !math.is_inf(v, 0) { return 0 }
	if math.is_inf(v, 0) || v == 0 { return v }
	// strconv.parse_f64 is not always correctly rounded; fix up by checking
	// the neighbours against the exact decimal value.
	d, dok := decimal_from_text(s, context.temp_allocator)
	if !dok { return v }
	for _ in 0 ..< 4 {
		low, high, inclusive := rounding_interval(v, context.temp_allocator)
		if in_interval(d, low, high, inclusive) { return v }
		if decimal_compare(d, low) <= 0 {
			v = math.nextafter(v, 0)
		} else {
			v = math.nextafter(v, math.inf_f64(1))
		}
	}
	return v
}

@(private)
decimal_from_text :: proc(text: string, allocator := context.allocator) -> (Decimal, bool) {
	mant := text
	exp := 0
	if i := strings.index_any(text, "eE"); i >= 0 {
		mant = text[:i]
		e, ok := strconv.parse_int(text[i + 1:])
		if !ok { return {}, false }
		exp = e
	}
	digits := make([dynamic]u8, 0, len(mant), allocator)
	point := 0
	seen_point := false
	for c in transmute([]u8)mant {
		if c == '.' { seen_point = true; continue }
		if c < '0' || c > '9' { return {}, false }
		if len(digits) == 0 && c == '0' {
			if seen_point { point -= 1 }
			continue
		}
		append(&digits, c)
		if !seen_point { point += 1 }
	}
	for len(digits) > 0 && digits[len(digits) - 1] == '0' { pop(&digits) }
	if len(digits) == 0 { return Decimal{transmute([]u8)string("0"), 0}, true }
	return Decimal{digits[:], point + exp}, true
}

// parse_radix converts digits in base 2, 8 or 16 to the correctly rounded
// double, like JavaScript's parseInt for these bases.
parse_radix :: proc(digits: string, base: int) -> f64 {
	bits_per_digit: uint = base == 2 ? 1 : base == 8 ? 3 : 4
	// Skip leading zeros, then accumulate the top 64 bits exactly and
	// remember whether anything non-zero was dropped below them.
	acc: u64 = 0
	acc_bits: uint = 0
	dropped_bits: int = 0
	sticky := false
	started := false
	for c in transmute([]u8)digits {
		d: u64
		switch c {
		case '0' ..= '9': d = u64(c - '0')
		case 'a' ..= 'f': d = u64(c - 'a' + 10)
		case 'A' ..= 'F': d = u64(c - 'A' + 10)
		case: continue
		}
		if !started {
			if d == 0 { continue }
			started = true
		}
		if acc_bits + bits_per_digit <= 64 {
			acc = acc << bits_per_digit | d
			acc_bits += bits_per_digit
		} else {
			// shift in what fits, the rest is dropped
			room := 64 - acc_bits
			if room > 0 {
				acc = acc << room | d >> (bits_per_digit - room)
				acc_bits = 64
				if d & ((1 << (bits_per_digit - room)) - 1) != 0 { sticky = true }
				dropped_bits += int(bits_per_digit - room)
			} else {
				if d != 0 { sticky = true }
				dropped_bits += int(bits_per_digit)
			}
		}
	}
	if acc == 0 { return 0 }
	if acc_bits < 64 && dropped_bits == 0 && acc < (1 << 53) { return f64(acc) }
	// normalise so the top bit is bit 63
	lz := uint(intrinsics.count_leading_zeros(acc))
	acc <<= lz
	exp := dropped_bits - int(lz) // value = acc × 2^exp
	mant := acc >> 11
	rest := acc & 0x7FF
	half: u64 = 0x400
	if rest > half || (rest == half && (sticky || mant & 1 == 1)) || (rest == half && sticky) {
		mant += 1
		if mant == 1 << 53 { mant >>= 1; exp += 1 }
	}
	return math.ldexp(f64(mant), exp + 11)
}

// to_radix_string formats a non-negative integral double in base 2..36
// (JavaScript's Number.prototype.toString(radix) for integers).
to_radix_string :: proc(v: f64, radix: int, allocator := context.allocator) -> string {
	if v == 0 { return strings.clone("0", allocator) }
	m, e2, _ := decompose(v)
	// big integer m × 2^e2 as little-endian u32 limbs
	limbs := make([dynamic]u32, 0, 40, context.temp_allocator)
	append(&limbs, u32(m), u32(m >> 32))
	if e2 > 0 {
		for _ in 0 ..< e2 {
			carry: u32 = 0
			for &l in limbs {
				nl := l << 1 | carry
				carry = l >> 31
				l = nl
			}
			if carry != 0 { append(&limbs, carry) }
		}
	} else if e2 < 0 {
		// integral: drop fractional zero bits
		for _ in 0 ..< -e2 {
			carry: u32 = 0
			for i := len(limbs) - 1; i >= 0; i -= 1 {
				nl := limbs[i] >> 1 | carry << 31
				carry = limbs[i] & 1
				limbs[i] = nl
			}
		}
	}
	out := make([dynamic]u8, 0, 64, context.temp_allocator)
	digit_chars := "0123456789abcdefghijklmnopqrstuvwxyz"
	for {
		for len(limbs) > 0 && limbs[len(limbs) - 1] == 0 { pop(&limbs) }
		if len(limbs) == 0 { break }
		rem: u64 = 0
		for i := len(limbs) - 1; i >= 0; i -= 1 {
			cur := rem << 32 | u64(limbs[i])
			limbs[i] = u32(cur / u64(radix))
			rem = cur % u64(radix)
		}
		append(&out, digit_chars[rem])
	}
	res := make([]u8, len(out), allocator)
	for c, i in out { res[len(out) - 1 - i] = c }
	return string(res)
}

// radix_to_decimal converts an arbitrarily long base-2/8/16 digit string to
// a decimal digit string (TypeScript's parsePseudoBigInt).
radix_to_decimal :: proc(digits: string, base: int, allocator := context.allocator) -> string {
	// little-endian base-10^9 limbs
	limbs := make([dynamic]u64, 0, 4, context.temp_allocator)
	append(&limbs, 0)
	for c in transmute([]u8)digits {
		d: u64
		switch c {
		case '0' ..= '9': d = u64(c - '0')
		case 'a' ..= 'f': d = u64(c - 'a' + 10)
		case 'A' ..= 'F': d = u64(c - 'A' + 10)
		case: continue
		}
		carry := d
		for &l in limbs {
			t := l * u64(base) + carry
			l = t % 1_000_000_000
			carry = t / 1_000_000_000
		}
		for carry > 0 {
			append(&limbs, carry % 1_000_000_000)
			carry /= 1_000_000_000
		}
	}
	b := strings.builder_make(allocator)
	strings.write_u64(&b, limbs[len(limbs) - 1])
	for i := len(limbs) - 2; i >= 0; i -= 1 {
		buf: [16]u8
		s := strconv.write_uint(buf[:], limbs[i], 10)
		for _ in 0 ..< 9 - len(s) { strings.write_byte(&b, '0') }
		strings.write_string(&b, s)
	}
	return strings.to_string(b)
}
