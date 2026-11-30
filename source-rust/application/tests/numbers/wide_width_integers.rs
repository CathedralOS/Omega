//! Multiword width-indexed integers (`N > 64`) on Psi checking and
//! interpretation, plus resource refusal for widths above the compiler limit.
use super::program;

fn assert_psi_silent_return(source: &str) {
    let (output, detail) = program::invoke(source, &["run"]);
    assert!(output.status.success(), "Psi run failed:\n{detail}");
    assert!(
        output.stdout.is_empty(),
        "expected silent stdout:\n{detail}"
    );
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("Psi exit 0"),
        "expected Psi exit 0:\n{detail}"
    );
}

#[test]
fn wide_width_literals_arithmetic_shifts_bitwise_and_conversions_run_on_psi() {
    assert_psi_silent_return(
        r"
machine add_u257(a: u257, b: u257) -> u257 crashes none {
    ((a as +Wrapping) + b) as -Wrapping
}

machine wrap_shift_u129(v: u129, count: u64) -> u129 crashes none {
    ((v as +Wrapping) << count) as -Wrapping
}

machine wrap_shift_i200(v: i200, count: i64) -> i200 crashes none {
    ((v as +Wrapping) >> count) as -Wrapping
}

machine sat_sub_i200(a: i200, b: i200) -> i200 crashes none {
    ((a as +Saturating) - b) as -Saturating
}

machine widen_chain(x: u13) -> u257 crashes none {
    let mid: u129 = x as u129;
    mid as u257
}

machine main() crashes Trap {
    // 2^128 = 340282366920938463463374607431768211456
    // 2^256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936
    let p128: u257 = 340282366920938463463374607431768211456u257;
    let p256: u257 = 115792089237316195423570985008687907853269984665640564039457584007913129639936u257;
    let max_u257: u257 = add_u257(p256, add_u257(p256, ((0u257 as +Wrapping) - 1u257) as -Wrapping));
    let wrapped: u257 = add_u257(max_u257, 1u257);

    // 129 * 1000 + 128 == 129128 -> mod 129 == 128
    let s129: u129 = wrap_shift_u129(1u129, 129128u64);
    let expected_p128_u129: u129 = 340282366920938463463374607431768211456u129;

    // Negative > 128-bit literal: -2^199 (minimum i200)
    let min_i200: i200 = -803469022129495137770981046170581301261101496891396417650688i200;
    let sat_floor: i200 = sat_sub_i200(min_i200, 5i200);
    // Arithmetic right shift of -2^199 by (-1 mod 200) == 199 yields -1i200
    let shifted_neg: i200 = wrap_shift_i200(min_i200, -1i64);

    // Exact arithmetic on proved wide values
    let exact_sum: u257 = p128 + p128;
    let exact_prod: u257 = p128 * p128;
    let exact_quot: u257 = exact_prod / p128;
    let exact_rem: u257 = (exact_sum + 7u257) % p128;

    // Bitwise ops and mixed-width comparisons
    let wide_or: u257 = p256 | p128;
    let wide_and: u257 = wide_or & p128;
    let wide_xor: u257 = wide_or ^ p256;

    // Widening & exact narrowing
    let widened: u257 = widen_chain(8191u13);
    let narrowed: u13 = widened as u13;

    // Maximum supported fixed width (4096 bits)
    let big4096: u4096 = ((1u4096 as +Wrapping) << 4095u64) as -Wrapping;
    let wrap4096: u4096 = ((big4096 as +Wrapping) + big4096) as -Wrapping;

    match wrapped == 0u257
        && s129 == expected_p128_u129
        && sat_floor == min_i200
        && shifted_neg == -1i200
        && exact_prod == p256
        && exact_quot == p128
        && exact_rem == 7u257
        && wide_and == p128
        && wide_xor == p128
        && min_i200 < p128
        && narrowed == 8191u13
        && wrap4096 == 0u4096 {
        true -> {},
        false -> { crash Trap; },
    }
}
",
    );
}

#[test]
fn wide_width_records_arrays_and_generics_run_on_psi() {
    assert_psi_silent_return(
        r"
data WidePair {
    low: u129;
    high: i200;
    tag: u13;
}

machine advance<const N: u64>(x: u<N>, limit: u<N>) -> u<N>
requires N > 0u64 && x < limit crashes none {
    x + 1
}

machine main() crashes Trap {
    let pair: WidePair = WidePair {
        low: 340282366920938463463374607431768211456u129,
        high: -803469022129495137770981046170581301261101496891396417650688i200,
        tag: 42u13
    };
    let table: [u257; 2] = [
        340282366920938463463374607431768211456u257,
        115792089237316195423570985008687907853269984665640564039457584007913129639936u257
    ];
    let inc_narrow: u13 = advance::<13u64>(8190u13, 8191u13);
    let inc_wide: u257 = advance::<257u64>(
        table[0u64],
        table[1u64],
    );
    match pair.low == 340282366920938463463374607431768211456u129
        && pair.high == -803469022129495137770981046170581301261101496891396417650688i200
        && pair.tag == 42u13
        && inc_narrow == 8191u13
        && inc_wide == 340282366920938463463374607431768211457u257 {
        true -> {},
        false -> { crash Trap; },
    }
}
",
    );
}

#[test]
fn wide_width_trapping_overflow_crashes_on_psi() {
    let (output, detail) = program::invoke(
        r"
machine trap_add(a: u257, b: u257) -> u257 crashes Trap {
    ((a as +Trapping) + b) as -Trapping
}
machine main() crashes Trap {
    let max_u257: u257 = ((0u257 as +Wrapping) - 1u257) as -Wrapping;
    let _boom: u257 = trap_add(max_u257, 1u257);
}
",
        &["run"],
    );
    assert!(
        !output.status.success(),
        "expected trapping u257 overflow to crash:\n{detail}"
    );
}

#[test]
fn oversized_fixed_width_integer_is_rejected_with_resource_refusal() {
    let (output, detail) = program::invoke(
        r"
machine huge(x: u1000000) -> u1000000 crashes none { x }
machine main() crashes none {}
",
        &["--check"],
    );
    assert!(
        !output.status.success(),
        "expected u1000000 to be refused:\n{detail}"
    );
    assert!(
        detail.contains("exceeds the compiler resource limit"),
        "expected explicit resource limit refusal, got:\n{detail}"
    );
}

#[test]
fn wide_width_out_of_range_literal_zero_width_and_unproved_overflow_are_refused() {
    let (zero_out, zero_detail) = program::invoke(
        r"
machine bad_zero(x: u0) -> u0 crashes none { x }
machine main() crashes none {}
",
        &["--check"],
    );
    assert!(
        !zero_out.status.success(),
        "expected u0 to be refused:\n{zero_detail}"
    );

    let (lit_out, lit_detail) = program::invoke(
        r"
machine main() crashes none {
    let _too_big: u129 = 680564733841876926926749214863536422912u129;
}
",
        &["--check"],
    );
    assert!(
        !lit_out.status.success(),
        "expected 2^129 literal to be refused for u129:\n{lit_detail}"
    );

    let (ovf_out, ovf_detail) = program::invoke(
        r"
machine bad(x: u257) -> u257 crashes none {
    x + 1u257
}
machine main() crashes none {}
",
        &["--check"],
    );
    assert!(
        !ovf_out.status.success(),
        "expected unproved u257 addition overflow to be refused:\n{ovf_detail}"
    );
}
