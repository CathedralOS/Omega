use super::project;
use std::process::Output;

const PRODUCT: &str = include_str!("../../fixtures/build/run/registered_test_selection/main.omg");

fn invoke(options: &[&str]) -> Output {
    invoke_with_product(options, PRODUCT)
}

fn invoke_with_product(options: &[&str], product: &str) -> Output {
    let scratch = project::stage(
        "registered-test-selection",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/build/run/registered_test_selection/build.omg"),
            ),
            ("main.omg", product),
        ],
    );
    project::omega(
        scratch.path(),
        &[options, &["--target", "linux_x86_64", "build.omg"]].concat(),
    )
}

#[test]
fn a_default_build_checks_registered_bodies_called_by_the_product() {
    let product = PRODUCT.replace(
        "machine main() {",
        "machine main() {\n    checks_recursive();",
    );
    let (success, report) = project::status(&invoke_with_product(&["build"], &product));
    assert!(!success, "{report}");
    assert!(
        report.contains("recursive machine-call cycle has no ordinary termination proof"),
        "{report}"
    );
    assert!(!report.contains("test plan"), "{report}");
}

#[test]
fn default_builds_skip_test_roots_but_explicit_builds_check_them() {
    let (success, report) = project::status(&invoke(&["build"]));
    assert!(success, "{report}");
    assert!(!report.contains("test plan"), "{report}");

    let (success, report) = project::status(&invoke(&[]));
    assert!(!success, "{report}");
    assert!(
        report.contains("native source compilation requires `omega build <root.omg>`"),
        "{report}"
    );
    assert!(!report.contains("test plan"), "{report}");

    let (success, report) = project::status(&invoke(&["build", "--tests"]));
    assert!(!success, "{report}");
    assert!(
        report.contains("test plan for `checks_recursive`"),
        "{report}"
    );
    assert!(
        report.contains("recursion outside a terminal position"),
        "{report}"
    );
}

#[test]
fn group_tag_and_exclusion_flags_repeat_and_intersect_before_test_lowering() {
    for command in ["build", "run"] {
        for selectors in [
            &["--group", "Suite::arithmetic", "--group", "Suite::storage"][..],
            &[
                "--tag",
                "unit",
                "--tag",
                "memory",
                "--exclude-tag",
                "slow",
                "--exclude-tag",
                "integration",
            ],
            &[
                "--group",
                "Suite::arithmetic",
                "--group",
                "Suite::storage",
                "--group",
                "Suite::untagged",
                "--tag",
                "unit",
                "--tag",
                "memory",
            ],
        ] {
            let options = [&[command, "--tests"][..], selectors].concat();
            let (success, report) = project::status(&invoke(&options));
            assert!(success, "{options:?}\n{report}");
            for test in ["checks_arithmetic", "checks_storage"] {
                assert!(report.contains(&format!("test `{test}`")), "{report}");
            }
            for test in ["checks_recursive", "checks_integration", "checks_untagged"] {
                assert!(!report.contains(&format!("`{test}`")), "{report}");
            }
        }
    }
}

#[test]
fn unknown_selectors_list_registered_choices_before_any_test_is_planned() {
    for mode in [
        ["build", "--tests"],
        ["build", "--compare-tests"],
        ["run", "--tests"],
    ] {
        let (success, report) = project::status(&invoke(&[
            mode[0],
            mode[1],
            "--group",
            "Suite::*",
            "--tag",
            "Unit",
            "--exclude-tag",
            "absent",
        ]));
        assert!(!success, "{report}");
        for diagnostic in [
            "unknown test group `Suite::*`",
            "available groups",
            "`Suite::untagged`",
            "unknown test tag `Unit`",
            "unknown test tag `absent`",
            "available tags",
            "`slow`",
        ] {
            assert!(report.contains(diagnostic), "{diagnostic}: {report}");
        }
        assert!(!report.contains("test plan for"), "{report}");
    }
}

#[test]
fn selectors_require_test_mode() {
    for command in ["build", "run"] {
        for (flag, value) in [
            ("--group", "Suite::arithmetic"),
            ("--tag", "unit"),
            ("--exclude-tag", "slow"),
        ] {
            let output = invoke(&[command, flag, value]);
            assert_eq!(output.status.code(), Some(64));
            let (_, report) = project::status(&output);
            assert!(report.contains("require --tests"), "{report}");
        }
    }
}
