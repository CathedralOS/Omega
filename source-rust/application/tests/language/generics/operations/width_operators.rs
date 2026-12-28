// We verify that checked arithmetic over width-generic integers preserves the const width binder,
// infers local operand widths, and still requires overflow proofs when unbounded.

use super::program;

const SUCCESSOR: &str = r"
machine advance<const N: u64>(value: u<N>, limit: u<N>) -> u<N>
requires N > 0u64 && value < limit { value + 1 }
machine main() crashes? Trap {
    match advance::<8u64>(254u8, 255u8) == 255u8 && advance::<32u64>(7u32, 9u32) == 8u32 {
        true -> {}, false -> { crash Trap; },
    };
}";

#[test]
fn a_proved_successor_runs_at_two_widths() {
    program::assert_silent_return(SUCCESSOR);
}

#[test]
fn an_unbounded_successor_still_requires_an_overflow_proof() {
    let unchecked = SUCCESSOR.replace(" && value < limit", "");
    let (command_output, report) = program::invoke(&unchecked, &["--check"]);
    assert!(!command_output.status.success(), "{report}");
    assert!(report.contains("may overflow"), "{report}");
    assert!(
        !report.contains("remains unresolved as CheckedOperator"),
        "{report}"
    );
}

#[test]
fn a_local_width_supplies_the_carrier_for_inferred_operands() {
    program::assert_silent_return(
        r"
machine local<const A: u64, const B: u64>() -> bool8
requires A > 0u64 && B > 1u64 {
    let x: u<A> = 0;
    let y: i<B> = 0;
    x + 1 == 1 && y < 1
}
machine main() crashes? Trap {
    match local::<8u64, 32u64>() && local::<32u64, 8u64>() {
        true -> {}, false -> { crash Trap; },
    };
}",
    );
}
