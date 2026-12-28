// Verifies that fixed-array slice windows agree across Psi and native registered tests and
// refuse missing Trap routes before execution.

use super::{assert_test_agreed_both_engines, project};

const BUILD: &str = include_str!("../../fixtures/build/run/fixed_array_slice_window/build.omg");
const PROGRAM: &str = include_str!("../../fixtures/build/run/fixed_array_slice_window/main.omg");

#[test]
fn simd_window_without_a_trap_route_is_refused_before_execution() {
    let program = PROGRAM.replace("\r\n", "\n");
    let unguarded = program.replace("crashes? Trap\nterminates by k", "terminates by k");
    assert_ne!(unguarded, program);
    let (_, report) = project::stage_and_assert_omega_refused(
        "fixed-array-missing-trap",
        &[("build.omg", BUILD), ("main.omg", &unguarded)],
        &[
            "build",
            "--compare-tests",
            "--target",
            "windows_x86_64",
            "build.omg",
        ],
        &[],
    );
    assert!(
        report.lines().any(|line| {
            line.contains("`accumulate`")
                && line.contains("`fma`")
                && line.contains("uncovered Trap")
        }),
        "{report}"
    );
    assert!(!report.contains("passed on"), "{report}");
}

#[test]
fn fixed_array_slice_windows_agree_on_psi_and_native() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let (_, report) = project::stage_and_assert_omega_succeeds(
        "fixed-array-slice-window",
        &[("build.omg", BUILD), ("main.omg", PROGRAM)],
        &[
            "build",
            "--compare-tests",
            "--target",
            host_profile.target_name(),
            "build.omg",
        ],
    );
    for test_name in [
        "offset_windows",
        "simd_loop",
        "mutable_window",
        "record_window",
    ] {
        assert_test_agreed_both_engines(&report, test_name, "Checks::windows");
    }
}
