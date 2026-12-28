// We check that acyclic non-leaf wrappers (with cold recursive calls, >4-argument stack slots, or mutable state borrows) inline cleanly under `SelectedAcyclicCallInlining`, match Psi, and pass `--every-validator`.

use super::assert_inlining_and_every_validator;

const MAIN_SOURCE: &str = r#"
machine cold_recur(n: u32, acc: u32) -> u32 terminates? {
    transition n { 0 -> done(acc), _ -> step(n, acc) }
    machine step(n: u32, acc: u32) -> u32 terminates? requires n > 0u32 {
        transition { _ -> cold_recur(n - 1u32, acc +% n) }
    }
    machine done(acc: u32) -> u32 { acc }
}

machine cold_many_args(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, acc: u32) -> u32 terminates? {
    transition a { 0 -> done(b, c, d, e, f, acc), _ -> step(a, b, c, d, e, f, acc) }
    machine step(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, acc: u32) -> u32 terminates? requires a > 0u32 {
        transition { _ -> cold_many_args(a - 1u32, b, c, d, e, f, acc +% e +% f) }
    }
    machine done(b: u32, c: u32, d: u32, e: u32, f: u32, acc: u32) -> u32 { acc +% b +% c +% d +% e +% f }
}

machine step_hot(x: u32, cold_flag: u32) -> u32 terminates? {
    transition cold_flag { 0 -> fast(x), _ -> slow(x) }
    machine fast(x: u32) -> u32 { x +% 3u32 }
    machine slow(x: u32) -> u32 terminates? { cold_recur(x, 0u32) }
}

machine step_many_args(x: u32, cold_flag: u32) -> u32 terminates? {
    transition cold_flag { 0 -> fast(x), _ -> slow(x) }
    machine fast(x: u32) -> u32 { x +% 7u32 }
    machine slow(x: u32) -> u32 terminates? { cold_many_args(x, 1u32, 2u32, 3u32, 4u32, 5u32, 0u32) }
}

machine flag_for(i: u32) -> u32 {
    transition i == 2u32 { true -> one(), _ -> zero() }
    machine one() -> u32 { 1u32 }
    machine zero() -> u32 { 0u32 }
}

machine run_loop(i: u32, acc: u32) -> u32 terminates? {
    transition i { 0 -> done(acc), _ -> iter(i, acc) }
    machine iter(i: u32, acc: u32) -> u32 terminates? requires i > 0u32 {
        let flag: u32 = flag_for(i);
        let v1: u32 = step_hot(i, flag);
        let v2: u32 = step_hot(i, 0u32);
        let v3: u32 = step_many_args(i, flag);
        let v4: u32 = step_many_args(i, 0u32);
        transition { _ -> run_loop(i - 1u32, acc +% v1 +% v2 +% v3 +% v4) }
    }
    machine done(acc: u32) -> u32 { acc }
}

public machine start() terminates? crashes? Trap {
    // Total across i = 4, 3, 2, 1 = 36 + 32 + 50 + 24 = 142
    let total: u32 = run_loop(4u32, 0u32);
    transition total == 142u32 { true -> ok(), _ -> fail() }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;

const STRUCTURAL_MAIN_SOURCE: &str = r#"
data State { acc: u32; ticks: u32; }

machine cold_update(s: @mutable State, n: u32) -> u32 terminates? {
    transition n { 0 -> done(s), _ -> step(s, n) }
    machine step(s: @mutable State, n: u32) -> u32 terminates? requires n > 0u32 {
        s.acc = s.acc +% n; s.ticks = s.ticks +% 1u32;
        transition { _ -> cold_update(s, n - 1u32) }
    }
    machine done(s: @mutable State) -> u32 { s.acc }
}

machine step_state(s: @mutable State, x: u32, cold_flag: u32) -> u32 terminates? {
    transition cold_flag { 0 -> fast(s, x), _ -> slow(s, x) }
    machine fast(s: @mutable State, x: u32) -> u32 { s.acc = s.acc +% x; s.ticks = s.ticks +% 1u32; s.acc }
    machine slow(s: @mutable State, x: u32) -> u32 terminates? { cold_update(s, x) }
}

machine flag_for(i: u32) -> u32 {
    transition i == 2u32 { true -> one(), _ -> zero() }
    machine one() -> u32 { 1u32 }
    machine zero() -> u32 { 0u32 }
}

machine run_state_loop(s: @mutable State, i: u32, checksum: u32) -> u32 terminates? {
    transition i { 0 -> done(s, checksum), _ -> iter(s, i, checksum) }
    machine iter(s: @mutable State, i: u32, checksum: u32) -> u32 terminates? requires i > 0u32 {
        let flag: u32 = flag_for(i);
        let a: u32 = step_state(s, i, flag);
        let b: u32 = step_state(s, i, 0u32);
        transition { _ -> run_state_loop(s, i - 1u32, checksum +% a +% b) }
    }
    machine done(s: @mutable State, checksum: u32) -> u32 { checksum +% s.acc +% s.ticks }
}

public machine start() terminates? crashes? Trap {
    // Final checksum + s.acc + s.ticks = 114 + 21 + 9 = 144
    mutable state: State = State { acc: 0u32, ticks: 0u32 };
    let total: u32 = run_state_loop(@mutable state, 4u32, 0u32);
    transition total == 144u32 { true -> ok(), _ -> fail() }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;

#[test]
fn non_leaf_wrappers_with_cold_calls_and_stack_args_inline_and_pass_every_validator() {
    assert_inlining_and_every_validator(
        "omega-non-leaf-inlining",
        "inlined_non_leaf_wrapper",
        MAIN_SOURCE,
    );
}

#[test]
fn non_leaf_structural_wrapper_inlines_and_passes_every_validator() {
    assert_inlining_and_every_validator(
        "omega-non-leaf-structural-inlining",
        "inlined_non_leaf_wrapper",
        STRUCTURAL_MAIN_SOURCE,
    );
}
