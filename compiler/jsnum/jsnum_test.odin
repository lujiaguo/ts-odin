package jsnum

import "core:math"
import "core:testing"

@(test)
test_to_string :: proc(t: ^testing.T) {
	cases := [?]struct{v: f64, want: string}{
		{0, "0"}, {1, "1"}, {-1, "-1"}, {1.5, "1.5"}, {0.1, "0.1"}, {123.456, "123.456"},
		{5e-7, "5e-7"}, {0.000001, "0.000001"}, {1e21, "1e+21"}, {1e20, "100000000000000000000"},
		{123456789012345678901234.0, "1.2345678901234569e+23"}, {255, "255"},
		{9007199254740993, "9007199254740992"}, {1.7976931348623157e308, "1.7976931348623157e+308"},
		{5e-324, "5e-324"}, {0.30000000000000004, "0.30000000000000004"},
	}
	for c in cases {
		got := to_string(c.v, context.temp_allocator)
		testing.expectf(t, got == c.want, "%v: got %q want %q", c.v, got, c.want)
	}
}

@(test)
test_radix_to_decimal :: proc(t: ^testing.T) {
	testing.expect_value(t, radix_to_decimal("ff", 16, context.temp_allocator), "255")
	testing.expect_value(t, radix_to_decimal("0", 2, context.temp_allocator), "0")
	testing.expect_value(t, radix_to_decimal("ffffffffffffffffffffffff", 16, context.temp_allocator), "79228162514264337593543950335")
	testing.expect_value(t, radix_to_decimal("777", 8, context.temp_allocator), "511")
}

@(test)
test_parse_decimal_extremes :: proc(t: ^testing.T) {
	testing.expect(t, math.is_inf(parse_decimal("1e999"), 1))
	testing.expect_value(t, parse_decimal("1e-999"), 0)
	testing.expect_value(t, parse_decimal("1.7976931348623157e308"), math.F64_MAX)
	testing.expect(t, math.is_inf(parse_decimal("1.7976931348623159e308"), 1))
	testing.expect_value(t, parse_decimal("5e-324"), 5e-324)
	testing.expect_value(t, parse_decimal("2e-324"), 0)
	testing.expect_value(t, to_string(parse_decimal("1e999")), "Infinity")
}
