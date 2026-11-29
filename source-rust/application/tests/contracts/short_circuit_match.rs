//! An arm can rely on the array element it had to read to select that arm.
use super::program;

const SOURCE: &str = r"machine need(values: @[u32; 2]) -> u32
requires values[0u64] == 47u32
crashes none { values[0u64] }

machine when_enabled(values: @[u32; 2], enabled: bool) -> u32 crashes none {
    match enabled && values[0u64] == 47u32 {
        true -> need(values), false -> 0u32,
    }
}

machine unless_disabled(values: @[u32; 2], disabled: bool) -> u32 crashes none {
    match disabled || values[0u64] != 47u32 {
        false -> need(values), true -> 0u32,
    }
}

machine main() crashes Trap {
    let good: [u32; 2] = [47u32, 0u32];
    let other: [u32; 2] = [0u32, 47u32];
    match when_enabled(@good, true) == 47u32 && when_enabled(@other, true) == 0u32
        && when_enabled(@good, false) == 0u32 && unless_disabled(@good, false) == 47u32
        && unless_disabled(@other, false) == 0u32 && unless_disabled(@good, true) == 0u32 {
        true -> {}, false -> { crash Trap; },
    }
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
machine next_bit(bits: @mutable u64) -> bool crashes none {
    let before: u64 = $bits;
    $bits = before >> 1u64;
    (before & 1u64) == 1u64
}
machine stop() -> bool crashes Trap { crash Trap; }
machine conjunction(bits: @mutable u64) -> u32 crashes Trap {
    match next_bit(bits) && next_bit(bits) && stop() {
        false -> 11u32, true -> 19u32,
    }
}
machine disjunction(bits: @mutable u64) -> u32 crashes Trap {
    match next_bit(bits) || next_bit(bits) || stop() {
        true -> 17u32, false -> 23u32,
    }
}
machine main() crashes Trap {
    let mutable a: u64 = 13u64;
    let mutable b: u64 = 10u64;
    match conjunction(@mutable a) == 11u32 && a == 3u64
        && disjunction(@mutable b) == 17u32 && b == 2u64 {
        true -> {}, false -> { crash Trap; },
    }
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
