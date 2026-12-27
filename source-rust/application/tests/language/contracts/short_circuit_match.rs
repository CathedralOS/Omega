// We check that short-circuiting `match` guards preserve only the reads and bounds actually evaluated to select an arm, and skip unreached operands.

use super::program;

const SOURCE: &str = r"machine need(values: @[u32; 2]) -> u32
requires values[0u64] == 47u32
{ values[0u64] }

machine when_enabled(values: @[u32; 2], enabled: bool8) -> u32 {
    let outcome: u32 = match enabled && values[0u64] == 47u32 {
        true -> need(values), false -> 0u32,
    };
    outcome
}

machine unless_disabled(values: @[u32; 2], disabled: bool8) -> u32 {
    let outcome: u32 = match disabled || values[0u64] != 47u32 {
        false -> need(values), true -> 0u32,
    };
    outcome
}

machine main() crashes? Trap {
    let good: [u32; 2] = [47u32, 0u32];
    let other: [u32; 2] = [0u32, 47u32];
    match when_enabled(@good, true) == 47u32 && when_enabled(@other, true) == 0u32
        && when_enabled(@good, false) == 0u32 && unless_disabled(@good, false) == 47u32
        && unless_disabled(@other, false) == 0u32 && unless_disabled(@good, true) == 0u32 {
        true -> {}, false -> { crash Trap; },
    };
}";

#[test]
fn both_truth_polarities_preserve_the_read_that_selected_the_arm() {
    program::assert_silent_return(SOURCE);
}

#[test]
fn an_arm_reached_without_the_read_cannot_assume_its_value() {
    let unchecked = SOURCE.replace("enabled && values", "enabled || values");
    let (output, report) = program::invoke(&unchecked, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("call need from when_enabled") && report.contains("== 47"),
        "{report}"
    );
}

#[test]
fn each_match_operand_runs_once_and_skips_an_unreached_crash() {
    let source = r"
machine next_bit(bits: @mutable u64) -> bool8 {
    let before: u64 = $bits;
    $bits = before >> 1u64;
    (before & 1u64) == 1u64
}
machine stop() -> bool8 crashes Trap { crash Trap; }
machine conjunction(bits: @mutable u64) -> u32 crashes? Trap {
    let outcome: u32 = match next_bit(bits) && next_bit(bits) && stop() {
        false -> 11u32, true -> 19u32,
    };
    outcome
}
machine disjunction(bits: @mutable u64) -> u32 crashes? Trap {
    let outcome: u32 = match next_bit(bits) || next_bit(bits) || stop() {
        true -> 17u32, false -> 23u32,
    };
    outcome
}
machine main() crashes? Trap {
    mutable a: u64 = 13u64;
    mutable b: u64 = 10u64;
    match conjunction(@mutable a) == 11u32 && a == 3u64
        && disjunction(@mutable b) == 17u32 && b == 2u64 {
        true -> {}, false -> { crash Trap; },
    };
}
";
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(output.status.success(), "{report}");
    for arm in [
        "the `true` arm of a match in machine `conjunction`",
        "the `false` arm of a match in machine `disjunction`",
    ] {
        assert!(report.contains(arm), "{report}");
    }
    program::assert_silent_return(source);
}

/// Each guard tests a float the machine computed: a local difference, and the
/// same difference read back from a field for every test and for the call.
const COMPUTED_FLOAT: &str = r"data Gap { difference: f64; }

machine admit(start: f64, difference: f64) -> f64
requires start >= 0.0 && start <= 4.0 && difference >= 0.5 && difference <= 8.0
{ start / difference }

machine through_local(start: f64, end: f64) -> f64
requires start >= 0.0 && start <= 4.0 && end >= -4.0 && end <= 4.0
{
    let difference: f64 = start - end;
    let outcome: f64 = match difference >= 0.5 && difference <= 8.0 {
        true -> admit(start, difference), false -> 0.0,
    };
    outcome
}

machine through_field(start: f64, end: f64) -> f64
requires start >= 0.0 && start <= 4.0 && end >= -4.0 && end <= 4.0
{
    mutable gap: Gap;
    gap.difference = start - end;
    let outcome: f64 = match gap.difference >= 0.5 && gap.difference <= 8.0 {
        true -> admit(start, gap.difference), false -> 0.0,
    };
    outcome
}

machine main() crashes? Trap {
    match through_local(1.0, -1.0) == 0.5 && through_field(1.0, -1.0) == 0.5
        && through_local(1.0, 1.0) == 0.0 && through_field(1.0, 1.0) == 0.0 {
        true -> {}, false -> { crash Trap; },
    };
}";

#[test]
fn a_guard_chain_on_a_computed_float_proves_the_selected_arm() {
    program::assert_silent_return(COMPUTED_FLOAT);
}

#[test]
fn a_computed_float_guard_without_its_lower_bound_is_refused() {
    for (machine, guard, weak) in [
        (
            "through_local",
            "match difference >= 0.5 && difference <= 8.0",
            "match difference <= 8.0 && difference <= 8.0",
        ),
        (
            "through_field",
            "match gap.difference >= 0.5 && gap.difference <= 8.0",
            "match gap.difference <= 8.0 && gap.difference <= 8.0",
        ),
    ] {
        let unchecked = COMPUTED_FLOAT.replace(guard, weak);
        assert_ne!(unchecked, COMPUTED_FLOAT);
        let (output, report) = program::invoke(&unchecked, &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains(&format!("call admit from {machine}")),
            "{report}"
        );
    }
}
