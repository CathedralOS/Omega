// Tests multiword fixed-width integers (`65..=4096` bits) for Psi/native
// agreement, cross-target compilation, and resource refusal above the width limit.

use std::process::Command;

use super::program;

// Trapping programs must exit non-zero in both Psi and native execution, so we
// invoke `run` and `build` separately instead of using `program::assert_silent_return`.
fn assert_trap_agreement(source: &str) {
    let (psi_output, psi_detail) = program::invoke(source, &["run"]);
    assert!(
        !psi_output.status.success(),
        "expected Psi trapping crash:\n{psi_detail}"
    );

    let scratch = program::project::stage("omega-wide-trapping-native", &[("main.omg", source)]);
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .arg("build")
        .arg("main.omg")
        .current_dir(scratch.path());
    let result = program::project::build_and_run_command(&mut command);
    assert!(
        result.compiler.status.success(),
        "expected native build to succeed for trapping program:\n{:?}\n{}",
        result.compiler,
        result.report
    );
    let execution = result.execution.expect("compiled trapping binary must run");
    assert!(
        !execution.status.success(),
        "expected native trapping crash, got exit 0:\n{execution:?}"
    );
}

#[test]
fn wide_width_literals_arithmetic_shifts_bitwise_and_conversions_agree_natively_and_on_psi() {
    program::assert_silent_return(
        r"
machine add_u257(a: u257, b: u257) -> u257 {
    (a +% b)
}

machine wrap_shift_u129(v: u129, count: u64) -> u129 {
    (v <<% count)
}

machine wrap_shift_i200(v: i200, count: i64) -> i200 {
    (v >>% count)
}

machine sat_sub_i200(a: i200, b: i200) -> i200 {
    (a -| b)
}

machine widen_chain(x: u13) -> u257
ensures result == x as u257 {
    let mid: u129 = x as u129;
    mid as u257
}

machine main() crashes? Trap {
    // 2^128 = 340282366920938463463374607431768211456
    // 2^256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936
    let p128: u257 = 340282366920938463463374607431768211456u257;
    let p256: u257 = 115792089237316195423570985008687907853269984665640564039457584007913129639936u257;
    let max_u257: u257 = add_u257(p256, add_u257(p256, (0u257 -% 1u257)));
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
    let big4096: u4096 = (1u4096 <<% 4095u64);
    let wrap4096: u4096 = (big4096 +% big4096);

    transition wrapped == 0u257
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
fn wide_width_records_arrays_and_generics_agree_natively_and_on_psi() {
    program::assert_silent_return(
        r"
data WidePair {
    low: u129;
    high: i200;
    tag: u13;
}

machine advance<const N: u64>(x: u<N>, limit: u<N>) -> u<N>
requires N > 0u64 && x < limit {
    x + 1
}

machine main() crashes? Trap {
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
    transition pair.low == 340282366920938463463374607431768211456u129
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
fn runtime_index_keeps_the_displacement_of_a_wide_field() {
    program::assert_silent_return(
        r"
data Row [copy] {
    before: u128;
    value: i128;
    after: u128;
}
data Table {
    prefix: u128;
    rows: [Row; 2];
}
machine read(table: @Table, slot: u64) -> i128
    requires slot < 2
{
    table.rows[slot].value
}
machine write(table: @mutable Table, slot: u64, next: i128)
    requires slot < 2
{
    table.rows[slot].value = next;
}
machine main() crashes? Trap {
    let first: Row = Row { before: 11, value: 12, after: 13 };
    let second: Row = Row { before: 21, value: -18446744073709551617i128, after: 23 };
    mutable table: Table = Table { prefix: 42, rows: [first, second] };
    let prior: i128 = read(@table, 1);
    write(@mutable table, 1, 18446744073709551619i128);
    match prior == -18446744073709551617i128 && table.prefix == 42 && table.rows[0].value == 12
        && table.rows[1].before == 21 && table.rows[1].value == 18446744073709551619i128
        && table.rows[1].after == 23 && read(@table, 1) == 18446744073709551619i128 {
        true -> {},
        false -> { crash Trap; }
    };
}
",
    );
}

#[test]
fn forwarded_record_borrow_preserves_register_and_indirect_wide_results() {
    // Forwarding an incoming reference exercises the physical internal
    // call plan. Passing only a caller-local record bypasses that check.
    let source = r"
data Pair {
    signed: i128;
    unsigned: u128;
}

machine signed_value(p: @Pair, flag: bool8) -> i128 {
    transition flag { true -> p.signed, false -> 0i128 }
}

machine unsigned_value(p: @Pair, flag: bool8) -> u128 {
    transition flag { true -> p.unsigned, false -> 0u128 }
}

machine verify(p: @Pair, flag: bool8) -> bool8 {
    signed_value(p, flag) == -154742504910672534362390636i128
        && unsigned_value(p, flag) == 170141183460469231731687303715884105729u128
}

machine main() crashes? Trap {
    let pair: Pair = Pair {
        signed: -154742504910672534362390636i128,
        unsigned: 170141183460469231731687303715884105729u128,
    };
    match verify(@pair, true) {
        true -> {},
        false -> { crash Trap; },
    };
}
";
    program::assert_silent_return(source);
    // The same i128 result uses a register pair on System V and a
    // caller-provided result slot on Windows x64.
    for target in ["linux_x86_64", "windows_x86_64"] {
        let (output, detail) = program::invoke(source, &["build", "--target", target]);
        assert!(
            output.status.success(),
            "build failed on {target}:\n{detail}"
        );
    }
}

#[test]
fn wide_width_control_flow_joins_signed_div_rem_and_boundary_widths_agree_natively_and_on_psi() {
    program::assert_silent_return(
        r"
machine choose_u128(flag: bool8, a: u128, b: u128) -> u128 {
    transition flag {
        true -> a,
        false -> b,
    }
}

machine signed_div_i129(a: i129, b: i129) -> i129 crashes? Trap {
    (a /! b)
}

machine signed_rem_i129(a: i129, b: i129) -> i129 crashes? Trap {
    (a %! b)
}

machine sat_mul_u65(a: u65, b: u65) -> u65 {
    (a *| b)
}

machine main() crashes? Trap {
    let lo: u128 = 18446744073709551615u128;
    let hi: u128 = (lo +% 2u128);
    let picked: u128 = choose_u128(true, hi, lo);
    let picked_other: u128 = choose_u128(false, hi, lo);

    let q: i129 = signed_div_i129(-100i129, 7i129);
    let r: i129 = signed_rem_i129(-100i129, 7i129);

    let max_u65: u65 = (0u65 -% 1u65);
    let clamped: u65 = sat_mul_u65(max_u65, 3u65);

    transition picked == hi
        && picked_other == lo
        && q == -14i129
        && r == -2i129
        && clamped == max_u65 {
        true -> {},
        false -> { crash Trap; },
    }
}
",
    );
}

#[test]
fn wide_width_trapping_overflow_crashes_natively_and_on_psi() {
    let cases = [
        // u257 trapping add overflow
        r"
machine trap_add(a: u257, b: u257) -> u257 crashes? Trap {
    (a +! b)
}
machine main() crashes? Trap {
    let max_u257: u257 = (0u257 -% 1u257);
    let _boom: u257 = trap_add(max_u257, 1u257);
}
",
        // u128 trapping divide by zero
        r"
machine trap_div(a: u128, b: u128) -> u128 crashes? Trap {
    (a /! b)
}
machine main() crashes? Trap {
    let _boom: u128 = trap_div(100u128, 0u128);
}
",
        // u129 trapping shift out of range
        r"
machine trap_shl(a: u129, c: u64) -> u129 crashes? Trap {
    (a <<! c)
}
machine main() crashes? Trap {
    let _boom: u129 = trap_shl(1u129, 129u64);
}
",
    ];
    for case in cases {
        assert_trap_agreement(case);
    }
}

#[test]
fn wide_width_builds_natively_for_all_hosted_targets() {
    let source = r"
machine add_u128(a: u128, b: u128) -> u128 {
    (a +% b)
}
machine add_u257(a: u257, b: u257) -> u257 {
    (a +% b)
}
machine wrap_shift_i200(v: i200, count: i64) -> i200 {
    (v >>% count)
}
machine main() crashes? Trap {
    let a: u128 = 340282366920938463463374607431768211455u128;
    let b: u128 = add_u128(a, 1u128);
    let c: u257 = add_u257(1u257, 2u257);
    let d: i200 = wrap_shift_i200(-1i200, 1i64);
    transition b == 0u128 && c == 3u257 && d == -1i200 {
        true -> {},
        false -> { crash Trap; },
    }
}
";
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let (output, detail) = program::invoke(source, &["build", "--target", target]);
        assert!(
            output.status.success(),
            "native build failed for target `{target}`:\n{detail}"
        );
    }
}

#[test]
fn oversized_fixed_width_integer_is_rejected_with_resource_refusal() {
    let (output, detail) = program::invoke(
        r"
machine huge(x: u1000000) -> u1000000 { x }
machine main() {}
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
    let (zero_output, zero_detail) = program::invoke(
        r"
machine bad_zero(x: u0) -> u0 { x }
machine main() {}
",
        &["--check"],
    );
    assert!(
        !zero_output.status.success(),
        "expected u0 to be refused:\n{zero_detail}"
    );

    let (literal_output, literal_detail) = program::invoke(
        r"
machine main() {
    let _too_big: u129 = 680564733841876926926749214863536422912u129;
}
",
        &["--check"],
    );
    assert!(
        !literal_output.status.success(),
        "expected 2^129 literal to be refused for u129:\n{literal_detail}"
    );

    let (overflow_output, overflow_detail) = program::invoke(
        r"
machine bad(x: u257) -> u257 {
    x + 1u257
}
machine main() {}
",
        &["--check"],
    );
    assert!(
        !overflow_output.status.success(),
        "expected unproved u257 addition overflow to be refused:\n{overflow_detail}"
    );
}

const NESTED_WIDE_ZERO: &str =
    include_str!("../../../fixtures/numbers/positive/nested_wide_zero/main.omg");

#[test]
fn nested_wide_zero_inline() {
    program::assert_silent_return(NESTED_WIDE_ZERO);
}

#[test]
fn nested_wide_zero_local() {
    let (before, after) = NESTED_WIDE_ZERO
        .split_once("output.record = Record { .. };")
        .expect("inline record reset");
    program::assert_silent_return(&format!(
        "{before}mutable empty: Record; output.record = empty;{after}"
    ));
}
