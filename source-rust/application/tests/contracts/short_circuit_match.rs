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
