use super::project;

#[test]
fn fixed_array_slice_windows_agree_on_psi_and_native() {
    const BUILD: &str = include_str!("../../fixtures/build/run/fixed_array_slice_window/build.omg");
    const PROGRAM: &str =
        include_str!("../../fixtures/build/run/fixed_array_slice_window/main.omg");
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
