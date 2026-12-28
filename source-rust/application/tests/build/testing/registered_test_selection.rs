// Verifies CLI test selectors (`--group`, `--tag`, `--exclude-tag`), default vs explicit test
// checking, and `--psi-work-budget` enforcement.

use super::project;
use std::process::Output;

const BUILD: &str = include_str!("../../fixtures/build/run/registered_test_selection/build.omg");
const PRODUCT: &str = include_str!("../../fixtures/build/run/registered_test_selection/main.omg");

fn invoke_with_sources(options: &[&str], build_source: &str, product_source: &str) -> Output {
    let scratch_directory = project::stage(
        "registered-test-selection",
        &[("build.omg", build_source), ("main.omg", product_source)],
    );
    project::omega(
        scratch_directory.path(),
        &[options, &["--target", "linux_x86_64", "build.omg"]].concat(),
    )
}

fn invoke(options: &[&str]) -> Output {
    invoke_with_sources(options, BUILD, PRODUCT)
}

#[test]
fn a_default_build_checks_registered_bodies_called_by_the_product() {
    let product = PRODUCT.replace(
        "machine main() {",
        "machine main() {\n    checks_recursive();",
    );
    let report = project::assert_output_refused(
        &invoke_with_sources(&["build"], BUILD, &product),
        &["recursive machine-call cycle has no ordinary termination proof"],
        "called registered test body",
    );
    assert!(!report.contains("test plan"), "{report}");
}

#[test]
fn default_builds_skip_test_roots_but_explicit_builds_check_them() {
    let build_report = project::assert_output_succeeds(&invoke(&["build"]), "default build");
    assert!(!build_report.contains("test plan"), "{build_report}");

    let bare_report = project::assert_output_refused(
        &invoke(&[]),
        &["native source compilation requires `omega build <root.omg>`"],
        "bare invocation",
    );
    assert!(!bare_report.contains("test plan"), "{bare_report}");

    project::assert_output_refused(
        &invoke(&["build", "--tests"]),
        &[
            "test plan for `checks_recursive`",
            "recursion outside a terminal position",
        ],
        "explicit test build",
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
            let report =
                project::assert_output_succeeds(&invoke(&options), &format!("{options:?}"));
            for included in ["checks_arithmetic", "checks_storage"] {
                assert!(report.contains(&format!("test `{included}`")), "{report}");
            }
            for excluded in ["checks_recursive", "checks_integration", "checks_untagged"] {
                assert!(!report.contains(&format!("`{excluded}`")), "{report}");
            }
        }
    }
}

#[test]
fn unknown_selectors_list_registered_choices_before_any_test_is_planned() {
    for [command, mode] in [
        ["build", "--tests"],
        ["build", "--compare-tests"],
        ["run", "--tests"],
    ] {
        let report = project::assert_output_refused(
            &invoke(&[
                command,
                mode,
                "--group",
                "Suite::*",
                "--tag",
                "Unit",
                "--exclude-tag",
                "absent",
            ]),
            &[
                "unknown test group `Suite::*`",
                "available groups",
                "`Suite::untagged`",
                "unknown test tag `Unit`",
                "unknown test tag `absent`",
                "available tags",
                "`slow`",
            ],
            "unknown selectors",
        );
        assert!(!report.contains("test plan for"), "{report}");
    }
}

#[test]
fn disabled_suites_validate_selectors_without_scheduling_tests() {
    let disabled_build = BUILD.replace(
        "builder.product =",
        "builder.tests.disabled = true; builder.product =",
    );
    for [command, mode] in [
        ["build", "--tests"],
        ["build", "--compare-tests"],
        ["run", "--tests"],
    ] {
        let select = |group: &str, tag: &str, exclude: &str| {
            invoke_with_sources(
                &[
                    command,
                    mode,
                    "--group",
                    group,
                    "--tag",
                    tag,
                    "--exclude-tag",
                    exclude,
                ],
                &disabled_build,
                PRODUCT,
            )
        };
        let valid_report = project::assert_output_succeeds(
            &select("Suite::storage", "memory", "slow"),
            "disabled suite valid selectors",
        );
        assert!(
            valid_report.contains("registered tests disabled by Build"),
            "{valid_report}"
        );
        assert!(!valid_report.contains("test plan for"), "{valid_report}");

        let invalid_report = project::assert_output_refused(
            &select("missing", "Unit", "absent"),
            &[
                "unknown test group `missing`",
                "unknown test tag `Unit`",
                "unknown test tag `absent`",
                "`Suite::storage`",
                "`memory`",
            ],
            "disabled suite invalid selectors",
        );
        assert!(
            !invalid_report.contains("test plan for"),
            "{invalid_report}"
        );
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
            assert!(project::status(&output).1.contains("require --tests"));
        }
    }
}

#[test]
fn native_inspection_survives_single_test_and_cohort_selection() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let build = BUILD.replace("linux_x86_64", host.target_name());
    let arithmetic = ["--group", "Suite::arithmetic"];
    let storage = ["--group", "Suite::storage"];
    for (groups, count) in [
        (arithmetic.to_vec(), 1),
        ([arithmetic, storage].concat(), 2),
    ] {
        let options = [
            &["build", "--compare-tests", "--target", host.target_name()][..],
            &groups,
            &["build.omg"],
        ]
        .concat();
        let (success, report) = project::check(
            "inspect-selected-tests",
            &[("build.omg", &build), ("main.omg", PRODUCT)],
            &options,
        );
        assert!(success, "{report}");
        assert_eq!(
            report.matches("native/Psi comparison agrees").count(),
            count,
            "{report}"
        );
    }
}

#[test]
fn explicit_psi_work_limit_applies_to_single_tests_and_each_cohort_member() {
    let arithmetic = ["--group", "Suite::arithmetic"];
    let storage = ["--group", "Suite::storage"];
    for (mode, groups, expected_count) in [
        (["run", "--tests"], arithmetic.to_vec(), 1),
        (["build", "--tests"], [arithmetic, storage].concat(), 2),
    ] {
        let run_with_limit =
            |limit| invoke(&[&mode[..], &groups, &["--psi-work-budget", limit]].concat());
        let exhausted_report =
            project::assert_output_refused(&run_with_limit("1"), &[], "budget=1");
        assert_eq!(
            exhausted_report.matches("Work budget exhausted").count(),
            expected_count,
            "{exhausted_report}"
        );
        let ok_report =
            project::assert_output_succeeds(&run_with_limit("1000000"), "budget=1000000");
        assert_eq!(
            ok_report.matches("passed on Psi interpreter").count(),
            expected_count,
            "{ok_report}"
        );
    }
}

#[test]
fn a_build_accepts_one_positive_psi_limit_only_in_test_mode() {
    for arguments in [
        &["build", "--psi-work-budget", "1"][..],
        &["build", "--tests", "--psi-work-budget", "0"],
        &[
            "build",
            "--compare-tests",
            "--psi-work-budget",
            "5",
            "--psi-work-budget",
            "6",
        ],
    ] {
        let output = invoke(arguments);
        assert_eq!(output.status.code(), Some(64), "{output:?}");
        assert!(project::status(&output).1.contains("--psi-work-budget"));
    }
}
