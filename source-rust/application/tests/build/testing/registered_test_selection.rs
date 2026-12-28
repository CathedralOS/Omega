// Verifies CLI test selectors (`--group`, `--tag`, `--exclude-tag`), default vs explicit test checking, and `--psi-work-budget` enforcement.
use super::project;
use std::process::Output;

const BUILD: &str = include_str!("../../fixtures/build/run/registered_test_selection/build.omg");
const PRODUCT: &str = include_str!("../../fixtures/build/run/registered_test_selection/main.omg");

fn invoke(options: &[&str]) -> Output {
    invoke_with_product(options, PRODUCT)
}

fn invoke_with_product(options: &[&str], product: &str) -> Output {
    invoke_with_sources(options, BUILD, product)
}

fn invoke_with_sources(options: &[&str], build: &str, product: &str) -> Output {
    let scratch = project::stage(
        "registered-test-selection",
        &[("build.omg", build), ("main.omg", product)],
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
fn disabled_suites_validate_selectors_without_scheduling_tests() {
    let disabled = BUILD.replace(
        "builder.product =",
        "builder.tests.disabled = true; builder.product =",
    );
    for [command, mode] in [
        ["build", "--tests"],
        ["build", "--compare-tests"],
        ["run", "--tests"],
    ] {
        let select = |group: &str, tag: &str, exclude: &str| {
            let arguments = [
                command,
                mode,
                "--group",
                group,
                "--tag",
                tag,
                "--exclude-tag",
                exclude,
            ];
            project::status(&invoke_with_sources(&arguments, &disabled, PRODUCT))
        };
        let (success, report) = select("Suite::storage", "memory", "slow");
        assert!(success, "{report}");
        assert!(
            report.contains("registered tests disabled by Build"),
            "{report}"
        );
        assert!(!report.contains("test plan for"), "{report}");

        let (success, report) = select("missing", "Unit", "absent");
        assert!(!success, "{report}");
        for message in [
            "unknown test group `missing`",
            "unknown test tag `Unit`",
            "unknown test tag `absent`",
            "`Suite::storage`",
            "`memory`",
        ] {
            assert!(report.contains(message), "{message}: {report}");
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
    for (mode, groups, count) in [
        (["run", "--tests"], arithmetic.to_vec(), 1),
        (["build", "--tests"], [arithmetic, storage].concat(), 2),
    ] {
        let run = |limit| {
            let options = [&mode[..], &groups, &["--psi-work-budget", limit]].concat();
            project::status(&invoke(&options))
        };
        let (success, report) = run("1");
        assert!(!success, "{report}");
        assert_eq!(
            report.matches("Work budget exhausted").count(),
            count,
            "{report}"
        );
        let (success, report) = run("1000000");
        assert!(success, "{report}");
        assert_eq!(
            report.matches("passed on Psi interpreter").count(),
            count,
            "{report}"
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
