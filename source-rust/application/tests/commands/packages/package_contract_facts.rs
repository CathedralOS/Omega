//! Exercise the complete checked declaration through package update.
use super::project;

#[test]
fn review_checks_both_comparisons_and_the_crash_ceiling() {
    let build = r#"machine build(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "ranges" };
    }"#;
    for (upper, accepted) in [("45", true), ("false", false), ("128", false)] {
        let api = format!(
            "public machine bounded(value: i8) -> i8
             requires value >= 20 && value <= {upper}
             crashes? Trap
             {{ value }}"
        );
        let root = project::stage(
            "review-checked-range",
            &[("build.omg", build), ("api.omg", &api)],
        );
        let output = project::omega(
            root.path(),
            &[
                "packages",
                "update",
                "--offline",
                "--target",
                "linux_x86_64",
                "--project",
                ".",
            ],
        );
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), accepted, "{upper}: {diagnostic}");
        assert_eq!(root.path().join("omega.lock").is_file(), accepted);
    }
}

#[test]
fn review_keeps_the_result_and_borrowed_length_in_compound_contracts() {
    let build = r#"machine build(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "lengths" };
    }"#;
    let api = "public machine select(bytes: @[u8], index: u64) -> u64
        requires index < bytes.length && (index == 1 || index == 2)
        ensures result == index
        { index }";
    let (accepted, diagnostic) = project::check(
        "review-selected-index",
        &[("build.omg", build), ("api.omg", api)],
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
            "--project",
            ".",
        ],
    );
    assert!(accepted, "{diagnostic}");
}

#[test]
fn review_checks_the_effects_of_private_indexed_instances() {
    let build =
        include_str!("../../../../../samples/spec/language/source_indexed_family/build.omg");
    let source =
        include_str!("../../../../../samples/spec/language/source_indexed_family/main.omg");
    let crashing = source
        .replace("requires Length <= 8", "requires Length <= 8 crashes? Trap")
        .replace("    80u64 - Total", "    crash Trap;");
    for (program, expected) in [(source, true), (crashing.as_str(), false)] {
        let (accepted, diagnostic) = project::check(
            "review-indexed-effects",
            &[("build.omg", build), ("main.omg", program)],
            &[
                "packages",
                "update",
                "--offline",
                "--target",
                "windows_x86_64",
                "--project",
                ".",
            ],
        );
        assert_eq!(accepted, expected, "{diagnostic}");
        if !expected {
            assert!(
                diagnostic.contains("the complete effects of a private indexed helper"),
                "{diagnostic}"
            );
        }
    }
}
