// We verify on AArch64 targets (`macos_arm64` and `linux_arm64`) that foreign
// record results retain both register fragments and computed float arguments
// retain their exact producer width.

#[path = "../../support/project.rs"]
mod project;

#[test]
fn aarch64_foreign_record_result_retains_both_register_fragments() {
    let fixture = project::stage(
        "foreign-record-result",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/foreign_calls/build/record_result/build.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/foreign_calls/build/record_result/main.omg"),
            ),
        ],
    );
    for target in ["macos_arm64", "linux_arm64"] {
        let output = project::omega(fixture.path(), &["build", "--target", target, "build.omg"]);
        assert!(
            output.status.success(),
            "{target} failed to publish the foreign record result: {}",
            String::from_utf8_lossy(&output.stderr),
        );
    }
}

#[test]
fn aarch64_foreign_arguments_retain_their_computed_float_producers() {
    let source = include_str!("../../fixtures/foreign_calls/build/computed_float/main.omg");
    let fixture = project::stage(
        "foreign-computed-float",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/foreign_calls/build/computed_float/build.omg"),
            ),
            ("main.omg", source),
        ],
    );
    for target in ["macos_arm64", "linux_arm64"] {
        let output = project::omega(fixture.path(), &["build", "--target", target, "build.omg"]);
        assert!(
            output.status.success(),
            "{target} failed to publish computed f64 and f32 arguments: {}",
            String::from_utf8_lossy(&output.stderr),
        );
    }

    // Keeping the producer must never allow an implicit width change.
    let wrong_width = source.replace(
        "Magnitude::narrow(product)",
        "Magnitude::narrow(difference)",
    );
    project::write(fixture.path(), &[("main.omg", &wrong_width)]);
    let rejected = project::omega(
        fixture.path(),
        &["build", "--target", "macos_arm64", "build.omg"],
    );
    let reason = String::from_utf8_lossy(&rejected.stderr);
    assert!(!rejected.status.success());
    assert!(
        reason.contains("scalar carrier `f64`") && reason.contains("requires `f32`"),
        "{reason}"
    );
}
