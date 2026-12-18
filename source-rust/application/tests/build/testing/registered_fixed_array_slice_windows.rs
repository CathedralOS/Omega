// Verifies that fixed-array slice windows agree across Psi and native registered tests and refuse missing Trap routes before execution.
use super::project;

const BUILD: &str = include_str!("../../fixtures/build/run/fixed_array_slice_window/build.omg");
const PROGRAM: &str = include_str!("../../fixtures/build/run/fixed_array_slice_window/main.omg");

#[test]
fn simd_window_without_a_trap_route_is_refused_before_execution() {
    let program = PROGRAM.replace("\r\n", "\n");
    let unguarded = program.replace("crashes? Trap\nterminates by k", "terminates by k");
    assert_ne!(unguarded, program);
    let (success, report) = project::check(
        "fixed-array-missing-trap",
        &[("build.omg", BUILD), ("main.omg", &unguarded)],
        &[
            "build",
            "--compare-tests",
            "--target",
            "windows_x86_64",
            "build.omg",
        ],
    );
    assert!(!success, "{report}");
    assert!(
        report.lines().any(|line| line.contains("`accumulate`")
            && line.contains("`fma`")
            && line.contains("uncovered Trap")),
        "{report}"
    );
    assert!(!report.contains("passed on"), "{report}");
}

#[test]
fn fixed_array_slice_windows_agree_on_psi_and_native() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let scratch = project::stage(
        "fixed-array-slice-window",
        &[("build.omg", BUILD), ("main.omg", PROGRAM)],
    );
    let result = project::omega(
        scratch.path(),
        &[
            "build",
            "--compare-tests",
            "--target",
            host.target_name(),
            "build.omg",
        ],
    );
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(result.status.success(), "{report}");
    for name in [
        "offset_windows",
        "simd_loop",
        "mutable_window",
        "record_window",
    ] {
        let label = format!("test `{name}` in group `Checks::windows`");
        assert!(
            report.lines().any(|line| line.contains(&label)
                && line.contains("passed on Psi interpreter, native")
                && line.contains("native/Psi comparison agrees")),
            "{report}"
        );
    }
}
