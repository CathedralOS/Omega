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
