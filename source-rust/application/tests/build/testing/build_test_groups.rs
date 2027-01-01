// Exercises end-to-end test group discovery, cohort batching, native/Psi comparison, engine policies, process exit reporting, and per-group provider overrides.

use super::project;

const TESTS: &str = "trait Tests {
    machine arithmetic()
        crashes? Trap;
}

machine addition_is_correct()
satisfies Tests::arithmetic
crashes? Trap
{
    transition 2u32 + 3u32 != EXPECTED {
        true -> failed(),
        _ -> passed()
    }

    machine failed() crashes Trap {
        crash Trap;
    }

    machine passed() { }
}

machine subtraction_is_correct()
satisfies Tests::arithmetic
crashes? Trap
{
    transition 5u32 - 3u32 != 2u32 {
        true -> failed(),
        _ -> passed()
    }

    machine failed() crashes Trap {
        crash Trap;
    }

    machine passed() { }
}

public boundary trait Filesystem {
    machine sync() reaches none;
}

// Executing the application in place of a registered test would fail every passing case.
machine main() crashes Trap { crash Trap; }
";

// Compile a project whose Build registers tests with `registration`, and
// return whether it compiled and its combined output.
fn build(name: &str, expected_sum: &str, registration: &str) -> (bool, String) {
    build_with(name, expected_sum, registration, "linux_x86_64", &[])
}

fn build_with(
    name: &str,
    expected_sum: &str,
    registration: &str,
    target: &str,
    flags: &[&str],
) -> (bool, String) {
    let source = format!(
        "use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: \"{name}\" }};
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
{registration}
}}"
    );
    build_project(&source, expected_sum, target, flags)
}

fn build_project(source: &str, expected_sum: &str, target: &str, flags: &[&str]) -> (bool, String) {
    let program = TESTS.replace("EXPECTED", expected_sum);
    let scratch = project::stage(
        "build-test-group",
        &[("main.omg", &program), ("build.omg", source)],
    );
    let root = scratch.path();
    let mut arguments = vec!["build"];
    if !flags.contains(&"--compare-tests") {
        arguments.push("--tests");
    }
    arguments.extend(flags);
    arguments.extend(["--target", target, "build.omg"]);
    let output = project::omega(root, &arguments);
    if flags.contains(&"--report-file") {
        let report = std::fs::read_to_string(root.join("report.txt")).expect("build report");
        let stderr = String::from_utf8_lossy(&output.stderr);
        for test in stderr
            .lines()
            .filter(|line| line.starts_with("test plan for `") || line.starts_with("test `"))
        {
            assert!(
                report.lines().any(|row| row == test),
                "{test} missing from {report}"
            );
        }
    }
    (
        output.status.success(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
    )
}

const GROUP: &str = "    _ = builder.tests.group::<|app|::Tests::arithmetic>();";

#[test]
fn a_group_selects_the_declared_trait_across_files_and_aliases() {
    let build = r#"use selected.omg;
use other.omg as extra;
use imported.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "roster" };
    _ = builder.tests.group::<|selected|::Tests::run>();
}"#;
    let selected = r#"public trait Tests { machine run() crashes? Trap; }
machine chosen() satisfies Tests::run crashes? Trap { }"#;
    let other = r#"trait Tests { machine run() crashes? Trap; }
machine unrelated() satisfies Tests::run crashes? Trap { crash Trap; }"#;
    let imported = r#"use selected.omg as cases;
machine imported_test() satisfies |cases|::Tests::run crashes? Trap { }"#;
    let scratch = project::stage(
        "registered-trait-identity",
        &[
            ("build.omg", build),
            ("selected.omg", selected),
            ("other.omg", other),
            ("imported.omg", imported),
        ],
    );
    let (success, report) = project::status(&project::omega(
        scratch.path(),
        &["run", "--tests", "--target", "linux_x86_64", "build.omg"],
    ));
    assert!(success, "{report}");
    assert!(report.contains("test `chosen`"), "{report}");
    assert!(report.contains("test `imported_test`"), "{report}");
    assert!(!report.contains("test `unrelated`"), "{report}");
    assert_eq!(
        report.matches("passed on Psi interpreter").count(),
        2,
        "{report}"
    );
}

#[test]
fn a_registered_test_can_call_a_bundled_helper_without_selecting_test_prefixed_machines() {
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "library" };
    _ = builder.tests.group::<|app|::Tests::arithmetic>();
}"#;
    let helper_source = r#"use {omega}/language/core/numeric/integer.omg;
public machine count(value: u64) -> u64 reaches none {
    |integer|::trailing_zeros_u64(value)
}"#;
    let source = r#"use helper.omg;
trait Tests { machine arithmetic() crashes? Trap; }
machine test_decoy() crashes Trap { crash Trap; }
machine test_parameterized(value: u64) -> u64 { value }
machine count_bits() satisfies Tests::arithmetic crashes? Trap {
    match |helper|::count(8) == 3 {
        true -> passed(),
        _ -> failed()
    };
    machine failed() crashes Trap { crash Trap; }
    machine passed() { }
}"#;
    let scratch = project::stage(
        "registered-library-helper",
        &[
            ("build.omg", build),
            ("main.omg", source),
            ("helper.omg", helper_source),
        ],
    );
    let (success, report) = project::status(&project::omega(
        scratch.path(),
        &["run", "--tests", "--target", "linux_x86_64", "build.omg"],
    ));
    assert!(success, "{report}");
    assert!(report.contains("test `count_bits`"), "{report}");
    assert_eq!(
        report.matches("passed on Psi interpreter").count(),
        1,
        "{report}"
    );
    for name in ["test_decoy", "test_parameterized"] {
        assert!(!report.contains(&format!("test `{name}`")), "{report}");
    }
}

#[test]
fn a_group_cannot_use_an_alias_imported_by_another_file() {
    let build = r#"use selected.omg;
use imported.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "roster" };
    _ = builder.tests.group::<|cases|::Tests::run>();
}"#;
    let selected = r#"public trait Tests { machine run(); }
machine chosen() satisfies Tests::run { }"#;
    let imported = r#"use selected.omg as cases;
machine imported_test() satisfies |cases|::Tests::run { }"#;
    let scratch = project::stage(
        "registered-trait-author",
        &[
            ("build.omg", build),
            ("selected.omg", selected),
            ("imported.omg", imported),
        ],
    );
    let (success, report) = project::status(&project::omega(
        scratch.path(),
        &["run", "--tests", "--target", "linux_x86_64", "build.omg"],
    ));
    assert!(!success, "{report}");
    assert!(
        report.contains("Product operand requires one admitted file alias"),
        "{report}"
    );
    assert!(!report.contains("test plan for"), "{report}");
}

#[test]
fn shared_test_roots_run_distinct_entries_and_isolate_a_rejected_sibling() {
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "shared_roots" };
    _ = builder.tests.group::<|app|::Tests::check>();
}"#;
    for (value, accepted) in [("1u64", true), ("0u64", false)] {
        let source = format!(
            r#"trait Tests {{ machine check(); }}
machine first() satisfies Tests::check {{}}
machine second() satisfies Tests::check {{ _ = checked_value(); }}
machine checked_value() -> u64 ensures result > 0u64 {{ {value} }}"#
        );
        let scratch = project::stage(
            "shared-roots",
            &[("build.omg", build), ("main.omg", &source)],
        );
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .env("OMEGA_TEST_TIMINGS", "1")
            .args(["run", "--tests", "build.omg"])
            .current_dir(scratch.path())
            .stdin(std::process::Stdio::null())
            .output()
            .expect("omega runs");
        let report = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), accepted, "{report}");
        if accepted {
            for machine in ["first", "second", "checked_value"] {
                assert!(
                    !report.contains(&format!("unused machine `{machine}`")),
                    "{report}"
                );
            }
            assert!(
                report.contains("cohorts=1 cohort_tests=2 single_tests=0"),
                "{report}"
            );
            assert_eq!(
                report.matches("passed on Psi interpreter").count(),
                2,
                "{report}"
            );
        } else {
            assert!(!report.contains("cohort_fallback"), "{report}");
            assert!(
                report.contains("cannot prove ensures contract for exit from checked_value")
                    && !report.contains("passed on Psi interpreter"),
                "{report}"
            );
        }
    }
}

#[test]
fn a_local_test_group_retains_its_tag() {
    let registration = r#"
    let group: TestGroup = builder.tests.group::<|app|::Tests::arithmetic>();
    TestGroup::tag(group, "unit");"#;
    let (success, report) = build_with(
        "tagged_group",
        "5u32",
        registration,
        "linux_x86_64",
        &["--tag", "unit"],
    );
    assert!(success, "{report}");
    assert!(report.contains("test `addition_is_correct`"), "{report}");
}

#[test]
fn a_registered_group_runs_each_satisfier_as_a_test() {
    let (compiled, output) = build("passing", "5u32", GROUP);
    assert!(compiled, "{output}");
    for test in ["addition_is_correct", "subtraction_is_correct"] {
        assert!(
            output.contains(&format!(
                "test `{test}` in group `Tests::arithmetic` (target `linux_x86_64`): passed on Psi interpreter"
            )),
            "{output}"
        );
    }
}

#[test]
fn recursive_test_plan_refusals_identify_the_non_tail_call() {
    let build = "use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"cycle\" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    _ = builder.tests.group::<|app|::Suite::test>();
}";
    let invoke = "let result: u64 = counted(2u64);";
    for (termination, body, root, expected) in [
        ("terminates?", "counted(n)", invoke, None),
        (
            "terminates?",
            "counted(n) ^ 1u64",
            invoke,
            Some("call recursion outside a terminal position"),
        ),
        (
            "terminates by n",
            "counted(n) ^ 1u64",
            invoke,
            Some("call recursion outside a terminal position"),
        ),
        (
            "terminates?",
            "counted(n) ^ 1u64",
            "",
            Some("call unranked recursion outside a terminal position"),
        ),
    ] {
        let source = format!(
            "trait Suite {{ machine test() terminates?; }}
machine main() {{}}
machine cycle_test() satisfies Suite::test terminates? {{ {root} }}
machine counted(n: u64) -> u64 {termination} {{
    transition n > 0u64 {{ true -> indirect(n - 1u64), _ -> 0u64 }}
}}
machine indirect(n: u64) -> u64 {termination} {{
    {body}
}}"
        );
        let scratch = project::stage(
            "non-tail-test",
            &[("main.omg", &source), ("build.omg", build)],
        );
        let output = project::omega(
            scratch.path(),
            &["build", "--tests", "--target", "linux_x86_64", "build.omg"],
        );
        let (command_succeeded, stderr) = project::status(&output);
        if let Some(expected) = expected {
            assert!(!command_succeeded, "{stderr}");
            let plan = stderr
                .split("test plan for `cycle_test`")
                .nth(1)
                .unwrap_or_else(|| panic!("{stderr}"))
                .split("test `cycle_test`")
                .next()
                .unwrap();
            assert!(plan.contains(expected), "{plan}");
            assert!(plan.contains("`indirect` calls `counted`"), "{plan}");
            assert!(plan.contains("main.omg:8:5"), "{plan}");
        } else {
            assert!(command_succeeded, "{stderr}");
            assert!(stderr.contains("test `cycle_test`"), "{stderr}");
        }
    }
}

#[test]
fn a_test_that_crashes_refuses_the_build() {
    let (compiled, output) = build("failing", "6u32", GROUP);
    assert!(!compiled, "{output}");
    assert!(
        output.contains(
            "test `addition_is_correct` in group `Tests::arithmetic` failed on the Psi interpreter engine: crashed with Trap"
        ),
        "{output}"
    );
    assert!(
        output.contains("test `subtraction_is_correct` in group `Tests::arithmetic` (target `linux_x86_64`): passed on Psi interpreter"),
        "{output}"
    );
    let verdict = output.find("failed on the Psi interpreter engine").unwrap();
    for name in ["addition_is_correct", "subtraction_is_correct"] {
        let planned = format!("test plan for `{name}` in group `Tests::arithmetic`");
        let start = output.find(&planned).unwrap_or_else(|| panic!("{output}"));
        assert!(start < verdict, "{output}");
        let row = output[start..].lines().next().unwrap();
        assert!(
            row.contains("Psi interpreter scheduled") && row.contains("bindings"),
            "{row}"
        );
    }
}

#[test]
fn the_build_refuses_malformed_group_requests_before_any_test_runs() {
    for (name, registration, refusal) in [
        (
            "twice",
            "    _ = builder.tests.group::<|app|::Tests::arithmetic>();\n    _ = builder.tests.group::<|app|::Tests::arithmetic>();",
            "test group registration repeats the same requirement",
        ),
        (
            "wrong_adapter",
            "    _ = builder.tests.group::<|app|::Tests::arithmetic, |app|::Tests>();",
            "test group operand `|app|::Tests` must name one visible adapter machine with a body",
        ),
        (
            "extra_adapter",
            "    _ = builder.tests.group::<|app|::Tests::arithmetic, |app|::main, |app|::main>();",
            "one exact trait machine requirement and an optional adapter machine",
        ),
        (
            "retired_service",
            "    _ = builder.tests.group::<|app|::Tests::arithmetic>();\n    _ = builder.tests.service::<|app|::Tests::arithmetic, |app|::Filesystem>();",
            "this call has no visible declaration in its source scope",
        ),
    ] {
        let (compiled, output) = build(name, "5u32", registration);
        assert!(!compiled, "{name}: {output}");
        assert!(output.contains(refusal), "{name}: {output}");
        assert!(!output.contains("passed on"), "{name}: {output}");
    }
}

#[test]
fn comparing_registered_tests_reports_each_pair_and_keeps_failed_expectations() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let (command_succeeded, output) = build_with(
        "comparison",
        "5u32",
        GROUP,
        host.target_name(),
        &["--compare-tests", "--report-file", "report.txt"],
    );
    assert!(command_succeeded, "{output}");
    assert_eq!(
        output.matches("native/Psi comparison agrees").count(),
        2,
        "{output}"
    );

    let (command_succeeded, output) = build_with(
        "failed_expectation",
        "6u32",
        GROUP,
        host.target_name(),
        &["--compare-tests", "--report-file", "report.txt"],
    );
    assert!(!command_succeeded, "{output}");
    let failed = output
        .lines()
        .find(|row| row.contains("test `addition_is_correct`"))
        .unwrap_or_else(|| panic!("missing failed test: {output}"));
    assert!(failed.contains("crashed with Trap"), "{output}");
    assert!(failed.contains("native/Psi comparison agrees"), "{output}");
}

#[test]
fn a_build_with_no_groups_has_zero_comparisons() {
    let (command_succeeded, output) = build_with(
        "no_comparisons",
        "5u32",
        "",
        "linux_x86_64",
        &["--compare-tests"],
    );
    assert!(command_succeeded, "{output}");
    assert!(output.contains("0 registered test comparisons"), "{output}");
}

#[test]
fn an_artifact_only_build_runs_its_groups_before_publishing_files() {
    const BUILD: &str = include_str!("../../fixtures/build/run/artifact_only_group/build.omg");
    for (sum, should_publish) in [("5u32", true), ("6u32", false)] {
        let program = TESTS.replace("EXPECTED", sum);
        let scratch = project::stage(
            "artifact-group",
            &[("build.omg", BUILD), ("main.omg", &program)],
        );
        let root = scratch.path();
        let output = project::omega(
            root,
            &["build", "--tests", "--target", "linux_arm64", "build.omg"],
        );
        let report = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), should_publish, "{report}");
        let completed = root.join("build/completed");
        if should_publish {
            assert!(report.contains("passed on Psi interpreter"), "{report}");
            let publication = std::fs::read_dir(completed)
                .unwrap()
                .next()
                .unwrap()
                .unwrap();
            assert_eq!(
                std::fs::read(publication.path().join("files/blob.bin")).unwrap(),
                b"blobdata\n"
            );
        } else {
            assert!(
                report.contains("test `addition_is_correct`")
                    && report.contains("crashed with Trap"),
                "{report}"
            );
            assert!(!completed.exists(), "a failing test published its artifact");
        }
    }
}

fn rejected_roster(source: &str, requirement: &str) -> [String; 2] {
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
        builder.product = BuildProduct::Application {{ name: "rejected_roster" }};
        Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
        _ = builder.tests.group::<|app|::{requirement}>();
    }}"#
    );
    let scratch = project::stage(
        "test-entry-location",
        &[("main.omg", source), ("build.omg", &build)],
    );
    let root = scratch.path();
    let output = project::omega(
        root,
        &[
            "build",
            "--tests",
            "--target",
            "linux_arm64",
            "--report-file",
            "report.txt",
            "build.omg",
        ],
    );
    assert!(!output.status.success());
    let report = std::fs::read_to_string(root.join("report.txt")).unwrap();
    [String::from_utf8(output.stderr).unwrap(), report]
}

#[test]
fn a_rejected_test_entry_keeps_the_location_of_its_declaration() {
    let source = "trait Checks { machine answer() -> u8; }\nmachine emits_byte() -> u8 satisfies Checks::answer { 7u8 }\nmachine main() {}";
    for text in rejected_roster(source, "Checks::answer") {
        assert!(
            text.contains("test `emits_byte` in group `Checks::answer` cannot be produced"),
            "{text}"
        );
        assert!(
            text.contains("entry machine `emits_byte` returns a value"),
            "{text}"
        );
        assert!(text.contains("main.omg:2:9"), "{text}");
    }
}

#[test]
fn discovery_reports_each_unrunnable_machine_in_roster_order() {
    let source = "trait Checks { machine check(value: u8); }\n\
machine zebra(value: u8) satisfies Checks::check {}\n\
machine alpha(value: u8) satisfies Checks::check {}\n\
machine main() {}";
    for text in rejected_roster(source, "Checks::check") {
        let (alpha, zebra) = text
            .split_once("test `zebra` in group `Checks::check` is not runnable")
            .unwrap_or_else(|| panic!("{text}"));
        assert!(
            alpha.contains("test `alpha` in group `Checks::check` is not runnable"),
            "{text}"
        );
        assert!(alpha.contains("main.omg:3:9"), "{text}");
        assert!(zebra.contains("main.omg:2:9"), "{text}");
        assert!(
            !text.contains("passed on") && !text.contains("registered with no tests"),
            "{text}"
        );
    }
}

#[test]
fn a_batch_build_announces_both_targets_before_any_test_verdict() {
    let registration = format!(
        r"Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
{GROUP}"
    );
    let (command_succeeded, output) = build_with(
        "batch_schedule",
        "6u32",
        &registration,
        "linux_x86_64",
        &["--target", "linux_arm64", "--report-file", "report.txt"],
    );
    assert!(!command_succeeded, "{output}");
    let first_verdict = output
        .find("failed on the Psi interpreter engine")
        .unwrap_or_else(|| panic!("{output}"));
    let before = &output[..first_verdict];
    for target in ["linux_arm64", "linux_x86_64"] {
        for test in ["addition_is_correct", "subtraction_is_correct"] {
            let plan =
                format!("test plan for `{test}` in group `Tests::arithmetic` (target `{target}`)");
            assert!(before.contains(&plan), "{output}");
        }
    }
}

#[test]
fn a_required_native_engine_on_another_target_leaves_the_build_incomplete() {
    let target =
        if target::TargetProfile::host_if_supported() == Some(target::TargetProfile::LinuxArm64) {
            "linux_x86_64"
        } else {
            "linux_arm64"
        };
    let (command_succeeded, output) = build_with(
        "foreign_comparison",
        "5u32",
        GROUP,
        target,
        &["--compare-tests"],
    );
    assert!(!command_succeeded, "{output}");
    assert_eq!(
        output.matches("passed on Psi interpreter").count(),
        2,
        "{output}"
    );
    assert!(
        output.contains("its target does not execute on this host"),
        "{output}"
    );
    assert!(
        output.contains("native/Psi comparison unavailable"),
        "{output}"
    );
}

#[test]
fn a_group_selects_engines_for_one_target_without_weakening_required_runs() {
    let host = target::TargetProfile::host_if_supported();
    let cross = if host == Some(target::TargetProfile::LinuxArm64) {
        "linux_x86_64"
    } else {
        "linux_arm64"
    };
    let group = "let group: TestGroup = builder.tests.group::<|app|::Tests::arithmetic>();";
    let choose = |target, engine, policy| {
        format!(
            "TestGroup::engine(group, {target}, TestEngine::{engine}, TestEnginePolicy::{policy});"
        )
    };
    let required = choose(cross, "Native", "Required");
    let registration = format!("{group}\n{required}");
    let (command_succeeded, report) =
        build_with("required_native", "5u32", &registration, cross, &[]);
    assert!(!command_succeeded, "{report}");
    assert!(report.contains("native unavailable (required,"), "{report}");
    assert!(
        report.contains("required by the Build group but unavailable"),
        "{report}"
    );
    assert!(report.contains("passed on Psi interpreter"), "{report}");

    let optional = choose(cross, "Native", "IfAvailable");
    let registration = format!("{registration}\n{optional}");
    let (command_succeeded, report) =
        build_with("optional_native", "5u32", &registration, cross, &[]);
    assert!(command_succeeded, "{report}");
    assert!(
        report.contains("native unavailable (if available,"),
        "{report}"
    );

    let exclude = choose(cross, "Psi", "Disabled");
    let registration = format!("{registration}\n{exclude}");
    let (command_succeeded, report) = build_with("no_engine", "5u32", &registration, cross, &[]);
    assert!(!command_succeeded, "{report}");
    assert!(
        report.contains("Psi interpreter explicitly disabled"),
        "{report}"
    );
    assert!(report.contains("has no runnable engine"), "{report}");

    if let Some(host) = host {
        let target = host.target_name();
        let exclude_native = choose(target, "Native", "Disabled");
        let registration = format!("{registration}\n{exclude_native}");
        let (command_succeeded, report) = build_with(
            "excluded_comparison",
            "5u32",
            &registration,
            target,
            &["--compare-tests"],
        );
        assert!(!command_succeeded, "{report}");
        assert!(
            report.contains("Psi interpreter scheduled (required)"),
            "{report}"
        );
        assert!(report.contains("native explicitly disabled"), "{report}");
        assert!(report.contains("passed on Psi interpreter"), "{report}");
        assert!(
            report.contains("native/Psi comparison unavailable"),
            "{report}"
        );
    }
}

#[test]
fn explicit_process_exit_is_observed_on_both_engines_and_never_passes_the_test() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let report = failing_registered_fixture("registered_process_exit", host, &["--compare-tests"]);
    for (name, code, agreed) in [
        ("exits_with_23", 23, cfg!(windows)),
        ("exits_with_zero", 0, false),
        ("exits_with_256", 256, cfg!(windows)),
    ] {
        let row = report
            .lines()
            .find(|row| row.contains(&format!("test `{name}`")))
            .unwrap_or_else(|| panic!("{report}"));
        assert!(
            row.contains(&format!("exited the process with status {code}")),
            "{row}"
        );
        if code == 0 || (cfg!(unix) && (code & 255) == 0) {
            assert!(row.contains("exit 0 cannot distinguish"), "{row}");
        } else {
            assert!(
                row.contains(&format!("terminated with status {code}")),
                "{row}"
            );
        }
        let expected = if agreed {
            "native/Psi comparison agrees"
        } else {
            "native/Psi comparison unavailable because the host"
        };
        assert!(row.contains(expected), "{row}");
    }

    // All three failures have the same cause. The ordinary concise report must
    // still name each test and preserve the exact status supplied by Psi.
    let report = failing_registered_fixture("registered_process_exit", host, &["--tests"]);
    for (name, code) in [
        ("exits_with_zero", 0),
        ("exits_with_23", 23),
        ("exits_with_256", 256),
    ] {
        assert!(
            report
                .lines()
                .any(|row| row.contains(&format!("test `{name}`"))
                    && row.contains(&format!("exited the process with status {code}"))),
            "{report}"
        );
    }
}

fn failing_registered_fixture(name: &str, host: target::TargetProfile, options: &[&str]) -> String {
    let scratch =
        platform_custody::temporary_directory::TemporaryDirectory::create("registered-test", false)
            .unwrap();
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/build/run")
        .join(name)
        .join("build.omg");
    let mut arguments = vec!["build"];
    arguments.extend(options);
    arguments.extend(["--target", host.target_name(), "--build-dir"]);
    arguments.extend([scratch.path().to_str().unwrap(), fixture.to_str().unwrap()]);
    let output = project::omega(scratch.path(), &arguments);
    let report = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(!output.status.success(), "{report}");
    let product = match name {
        "registered_process_exit" => "registered_process_exit",
        "registered_output_limit" => "test_output_allowance",
        _ => panic!("missing product name for {name}"),
    };
    for artifact in [
        product,
        &format!("{product}.exe"),
        "omega-program",
        "omega-program.exe",
    ] {
        assert!(
            !scratch.path().join(artifact).exists(),
            "{name} published {artifact}"
        );
    }
    report
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
#[test]
fn registered_output_ceiling_stops_only_the_exhausted_invocation() {
    let host = target::TargetProfile::host_if_supported().unwrap();
    let report = failing_registered_fixture("registered_output_limit", host, &["--compare-tests"]);
    let exhausted = report
        .lines()
        .find(|row| row.contains("test `fills_the_capture_buffer` in group"))
        .unwrap_or_else(|| panic!("{report}"));
    for engine in ["Psi interpreter", "native"] {
        let reason = format!(
            "has an incomplete result on the {engine} engine: stdout exceeded its 4194304-byte capture allowance"
        );
        assert!(exhausted.contains(&reason), "{exhausted}");
    }
    let returned = report
        .lines()
        .find(|row| row.contains("test `returns_normally` in group"))
        .unwrap_or_else(|| panic!("{report}"));
    assert!(
        returned.contains("passed on Psi interpreter, native")
            && returned.contains("native/Psi comparison agrees"),
        "{returned}"
    );
}

#[test]
fn a_package_runs_selected_psi_tests_without_an_application_entry() {
    let package = format!(
        "use main.omg as app;\nmachine build(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Package {{ name: \"library\" }}; {GROUP} }}"
    );
    for (expected_sum, should_pass) in [("5u32", true), ("6u32", false)] {
        let program = TESTS.replace("EXPECTED", expected_sum);
        let scratch = project::stage(
            "package-psi-tests",
            &[("main.omg", &program), ("build.omg", &package)],
        );
        let (success, report) = project::status(&project::omega(
            scratch.path(),
            &[
                "run",
                "--tests",
                "--group",
                "Tests::arithmetic",
                "--target",
                "linux_x86_64",
                "build.omg",
            ],
        ));
        assert_eq!(success, should_pass, "{report}");
        assert!(report.contains("test `addition_is_correct`"), "{report}");
        if should_pass {
            assert_eq!(
                report.matches("passed on Psi interpreter").count(),
                2,
                "{report}"
            );
        }
        assert!(!report.contains("native scheduled"), "{report}");
    }
}

#[test]
fn a_package_build_runs_registered_tests_without_an_application_entry() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let package = format!(
        "use main.omg as app;\nmachine build(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Package {{ name: \"library\" }}; {GROUP} }}"
    );
    let (command_succeeded, report) = build_project(
        &package,
        "5u32",
        target,
        &["--compare-tests", "--report-file", "report.txt"],
    );
    assert!(command_succeeded, "{report}");
    assert_eq!(
        report.matches("native/Psi comparison agrees").count(),
        2,
        "{report}"
    );
    assert!(!report.contains("published native output"), "{report}");

    let bound_package = format!(
        "use main.omg as app;
machine build(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Package {{ name: \"library\" }};
         Build::bind(builder, {target}::ProgramEntry, |app|::main); }}"
    );
    let (command_succeeded, report) = build_project(&bound_package, "5u32", target, &[]);
    assert!(
        !command_succeeded && report.contains("a package Product cannot bind an executable root"),
        "{report}"
    );
}

fn registered_run_slice() -> platform_custody::temporary_directory::TemporaryDirectory {
    project::stage(
        "registered-run-slice",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/build/run/registered_run_slice/build.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/build/run/registered_run_slice/main.omg"),
            ),
        ],
    )
}

#[test]
fn registered_run_slice_admits_target_sized_addresses_on_wasi() {
    for target in ["wasm32_wasi", "wasm64_wasi"] {
        let scratch = registered_run_slice();
        let (passed, report) = project::status(&project::omega(
            scratch.path(),
            &["run", "--tests", "--target", target, "build.omg"],
        ));
        assert!(
            passed
                && report.lines().any(|line| line
                    .contains("test `empty_buffer_has_no_capacity` in group `Checks::check`")
                    && line.contains("passed on Psi interpreter")),
            "{target}: {report}"
        );
        let (built, report) = project::status(&project::omega(
            scratch.path(),
            &["build", "--target", target, "build.omg"],
        ));
        assert!(built, "{target}: {report}");
    }
}

#[test]
fn registered_test_replays_an_inline_run_slice_with_a_distinct_specialization() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let scratch = registered_run_slice();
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
    let report = String::from_utf8_lossy(&result.stderr);
    assert!(result.status.success(), "{report}");
    assert!(
        report.lines().any(|line| line
            .contains("test `empty_buffer_has_no_capacity` in group `Checks::check`")
            && line.contains("passed on Psi interpreter, native")
            && line.contains("native/Psi comparison agrees")),
        "{report}"
    );
}

#[test]
fn registered_test_compares_pure_package_with_external_accessor_scalar_access() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "external_accessor_compare" };
    _ = builder.tests.group::<|app|::Checks::run>();
}
"#;
    let main_source = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data ByteCell {
    value: u8;
}
public domain ByteCell::Observable access ByteCellAccess;
public data ByteCellStorage = |layout|::LayoutStorage<ByteCell, ByteCellLayout>;

public ByteCellLayout satisfies |layout|::Layout<ByteCell> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry {
            key: schema.fields[0].key,
            representation: |layout|::FieldPlan::At { offset: 0 },
        };
        |layout|::LayoutPlan {
            entries: entries,
            entry_count: 1,
            size_fixed: 1,
            size_is_dynamic: false,
            align: 1,
        }
    }
}

public ByteCellAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(
            @mutable plan,
            |reflect|::field(ByteCell::value),
            |layout|::FieldAccess::External {
                read: |layout|::ExternalRead::Read,
                write: true,
                exposure: |layout|::Exposure::Exported,
            },
        );
        plan
    }
}

public trait Checks {
    machine run() crashes? Trap;
}

machine wipe_cell(cell: @mutable ByteCell)
reaches none {
    let view: @mutable ByteCellStorage in ByteCell::Observable =
        |access|::view_mut::<ByteCell, ByteCellStorage in ByteCell::Observable>(cell);
    |layout|::write::<|layout|::Accessor<u8>, u8>(@mutable view.value, 0u8);
}

public machine test_external_accessor_wipe()
satisfies Checks::run
reaches none
crashes? Trap {
    mutable cell: ByteCell = ByteCell { value: 0xA5u8 };
    wipe_cell(@mutable cell);
    let view: @ByteCellStorage in ByteCell::Observable =
        |access|::view::<ByteCell, ByteCellStorage in ByteCell::Observable>(@cell);
    let observed: u8 = |layout|::read::<|layout|::Accessor<u8>, u8>(@view.value);
    transition observed == 0u8 && cell.value == 0u8 {
        true -> ok(),
        false -> fail(),
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    let scratch = project::stage(
        "external-accessor-compare",
        &[("main.omg", main_source), ("build.omg", build)],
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
    let report = String::from_utf8_lossy(&result.stderr);
    assert!(result.status.success(), "{report}");
    assert!(
        report.lines().any(|line| line
            .contains("test `test_external_accessor_wipe` in group `Checks::run`")
            && line.contains("passed on Psi interpreter, native")
            && line.contains("native/Psi comparison agrees")),
        "{report}"
    );
}

#[test]
fn interleaved_engine_groups_keep_roster_order_across_psi_reload() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "interleaved_tests" }};
    _ = builder.tests.group::<|app|::Checks::first>();
    let second: TestGroup = builder.tests.group::<|app|::Checks::second>();
    _ = builder.tests.group::<|app|::Checks::third>();
    let fourth: TestGroup = builder.tests.group::<|app|::Checks::fourth>();
    TestGroup::engine(second, {target}, TestEngine::Native, TestEnginePolicy::Disabled);
    TestGroup::engine(fourth, {target}, TestEngine::Native, TestEnginePolicy::Disabled);
}}"#
    );
    let main_source = "trait Checks {
    machine first();
    machine second();
    machine third();
    machine fourth();
}
machine a() satisfies Checks::first {}
machine b() satisfies Checks::second {}
machine c() satisfies Checks::third {}
machine d() satisfies Checks::fourth {}
";
    let scratch = project::stage(
        "interleaved-tests",
        &[("main.omg", main_source), ("build.omg", &build)],
    );
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .env("OMEGA_TEST_TIMINGS", "1")
        .args(["build", "--tests", "--target", target, "build.omg"])
        .current_dir(scratch.path())
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{report}");
    assert!(
        report.contains("cohorts=2 cohort_tests=4 single_tests=0"),
        "{report}"
    );
    for prefix in ["test plan for `", "test `"] {
        let roster: Vec<_> = report
            .lines()
            .filter_map(|line| {
                let (_, test) = line.split_once(prefix)?;
                test.split_once("` in group `Checks::")
                    .map(|(name, _)| name)
            })
            .collect();
        assert_eq!(roster, ["a", "b", "c", "d"], "{report}");
    }
    assert_eq!(
        report.matches("passed on Psi interpreter, native").count(),
        2,
        "{report}"
    );
}

#[test]
fn configured_group_service_providers_apply_independently_on_both_engines() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let kit_build = r#"use main.omg as kit;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "test_provider_kit" };
    Build::select_provider::<|kit|::Reading, |kit|::DefaultReading>(builder, linux_x86_64);
    Build::select_provider::<|kit|::Reading, |kit|::DefaultReading>(builder, linux_arm64);
    Build::select_provider::<|kit|::Reading, |kit|::DefaultReading>(builder, macos_arm64);
    Build::select_provider::<|kit|::Reading, |kit|::DefaultReading>(builder, macos_x86_64);
    Build::select_provider::<|kit|::Reading, |kit|::DefaultReading>(builder, windows_x86_64);
    Build::select_provider::<|kit|::Reading, |kit|::DefaultReading>(builder, windows_arm64);
}"#;
    let kit_main = include_str!(
        "../../fixtures/providers/run/registered_test_provider_selection/kit/main.omg"
    );
    let application_main =
        include_str!("../../fixtures/providers/run/registered_test_provider_selection/main.omg");
    let application_build = format!(
        r#"use main.omg as app;
use {{test_provider_kit}}/main.omg as test_provider_kit;
use {{omega}}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "test_provider_selection" }};
    let kit: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: "kit" }}));
    Build::select_provider::<|test_provider_kit|::Reading, |test_provider_kit|::ApplicationReading>(builder, {target}, CompositionMode::Fused);
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
    let group: TestGroup = builder.tests.group::<|app|::Tests::reading>();
    _ = builder.tests.group::<|app|::Tests::sibling>();
    Build::select_provider::<|test_provider_kit|::Reading, |test_provider_kit|::GroupReading>(builder, {target}, group);
}}"#
    );
    let scratch = project::stage(
        "group-service-inputs",
        &[
            ("build.omg", &application_build),
            (
                "main.omg",
                &format!(
                    "{application_main}\nmachine other_override() satisfies Tests::reading reaches none crashes? Trap {{ expect(41u8); }}\nmachine other_default() satisfies Tests::sibling reaches none crashes? Trap {{ expect(17u8); }}"
                ),
            ),
            ("kit/build.omg", kit_build),
            ("kit/main.omg", kit_main),
        ],
    );
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .env("OMEGA_TEST_TIMINGS", "1")
        .args(["build", "--compare-tests", "--target", target, "build.omg"])
        .current_dir(scratch.path())
        .stdin(std::process::Stdio::null())
        .output()
        .expect("omega runs");
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{report}");
    assert!(
        report.contains("test `selected_group_uses_override` in group `Tests::reading`")
            && report.contains("test `sibling_uses_default` in group `Tests::sibling`")
            && report.matches("native/Psi comparison agrees").count() == 4
            && report.contains("cohorts=2 cohort_tests=4 single_tests=0"),
        "{report}"
    );
}

fn run_process_exit_cohort(
    target: &str,
    name: &str,
    application_main: &str,
) -> std::process::Output {
    let application_build = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "cohort_mixed_exit" }};
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(builder)];
    let adapter: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "exit_adapter" }});
    _ = |dependency|::add(builder, adapter, @allowed[..]);
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
    _ = builder.tests.group::<|app|::Tests::mixed>();
}}"#
    );
    let adapter_build =
        include_str!("../../fixtures/build/run/registered_process_exit/exit_adapter/build.omg");
    let adapter_main =
        include_str!("../../fixtures/build/run/registered_process_exit/exit_adapter/main.omg");
    let scratch = project::stage(
        name,
        &[
            ("build.omg", &application_build),
            ("main.omg", application_main),
            ("exit_adapter/build.omg", adapter_build),
            ("exit_adapter/main.omg", adapter_main),
        ],
    );
    std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .env("OMEGA_TEST_TIMINGS", "1")
        .args(["build", "--compare-tests", "--target", target, "build.omg"])
        .current_dir(scratch.path())
        .stdin(std::process::Stdio::null())
        .output()
        .expect("omega runs")
}

#[test]
fn returning_cohort_installs_the_dormant_application_exit_provider() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let application_main = r#"use {omega}/language/core/process/process_exit.omg;

trait Tests {
    machine mixed();
}

machine first() satisfies Tests::mixed {}

machine second() satisfies Tests::mixed {}

machine main() reaches |process_exit|::ProcessExit {
    |process_exit|::ProcessExit::exit_process(17);
}
"#;
    let single = application_main.replace("machine second() satisfies Tests::mixed {}", "");
    for (name, source, count, stats) in [
        ("single-dormant-exit", single.as_str(), 1, "single_tests=1"),
        (
            "cohort-dormant-exit",
            application_main,
            2,
            "cohorts=1 cohort_tests=2",
        ),
    ] {
        let output = run_process_exit_cohort(host.target_name(), name, source);
        let report = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{report}");
        assert!(report.contains(stats), "{report}");
        assert_eq!(
            report.matches("native/Psi comparison agrees").count(),
            count,
            "{report}"
        );
    }
}

#[test]
fn cohort_process_exit_does_not_taint_returning_sibling_test() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let application_main = r#"use {omega}/language/core/process/process_exit.omg;

trait Tests {
    machine mixed() reaches |process_exit|::ProcessExit;
}

machine exits_with_zero() satisfies Tests::mixed reaches |process_exit|::ProcessExit {
    |process_exit|::ProcessExit::exit_process(0);
}

machine returns_normally() satisfies Tests::mixed reaches |process_exit|::ProcessExit {}

machine main() {}
"#;
    let output = run_process_exit_cohort(target, "cohort-mixed-exit", application_main);
    assert!(!output.status.success());
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(
        report.contains("cohorts=1 cohort_tests=2"),
        "expected both tests in one shared cohort:\n{report}"
    );
    assert!(
        report.lines().any(|row| {
            row.contains("test `exits_with_zero`")
                && row.contains("exited the process with status 0")
                && row.contains("exit 0 cannot distinguish")
        }),
        "{report}"
    );
    assert!(
        report.lines().any(|row| {
            row.contains("test `returns_normally` in group `Tests::mixed`")
                && row.contains("passed on Psi interpreter, native; native/Psi comparison agrees")
        }),
        "{report}"
    );
}

#[test]
fn registered_test_group_admits_os_page_memory_on_windows_psi() {
    let application_build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "os_page_memory_tests" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|vm|::OsPageMemory>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    _ = builder.tests.group::<|app|::Tests::memory>();
}"#;
    let application_main = r#"use {system}/virtual_memory/virtual_memory.omg as vm;

trait Tests {
    machine memory()
        reaches |vm|::OsPageMemory
        crashes? Trap
        crashes? Abort;
}

machine allocates_and_frees_page()
satisfies Tests::memory
reaches |vm|::OsPageMemory
crashes? Trap
crashes? Abort
{
    match |vm|::VirtualMemoryHost::try_allocate(4096u64) {
        |vm|::VirtualMemoryResult::Ok { mapping } -> {
            |vm|::deallocate_zeroed(move mapping);
        },
        |vm|::VirtualMemoryResult::Failed { code } -> {
            let _ignored: i32 = code;
            crash Trap;
        }
    };
}
"#;
    let scratch = project::stage(
        "registered-test-os-page-memory-win64",
        &[
            ("build.omg", application_build),
            ("main.omg", application_main),
        ],
    );
    let output = project::omega(
        scratch.path(),
        &["run", "--tests", "--target", "windows_x86_64", "build.omg"],
    );
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{report}");
    assert!(
        report.contains("test `allocates_and_frees_page` in group `Tests::memory`"),
        "{report}"
    );
}

#[test]
fn application_with_external_process_exit_entry_runs_registered_test_group() {
    let application_build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app_with_exit_and_tests" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    _ = builder.tests.group::<|app|::Tests::unit>();
}"#;
    let application_main = r#"use {omega}/language/core/process/process_exit.omg;

trait Tests {
    machine unit()
        crashes? Trap;
}

machine first_unit_test()
satisfies Tests::unit
crashes? Trap
{
    transition 1u32 + 1u32 != 2u32 {
        true -> fail(),
        _ -> pass()
    }

    machine fail() crashes Trap { crash Trap; }
    machine pass() {}
}

machine second_unit_test()
satisfies Tests::unit
crashes? Trap
{
    transition 3u32 * 4u32 != 12u32 {
        true -> fail(),
        _ -> pass()
    }

    machine fail() crashes Trap { crash Trap; }
    machine pass() {}
}

machine main() reaches |process_exit|::ProcessExit {
    |process_exit|::ProcessExit::exit_process(0);
}
"#;
    let scratch = project::stage(
        "app-external-process-exit-unit-tests",
        &[
            ("build.omg", application_build),
            ("main.omg", application_main),
        ],
    );
    let output = project::omega(
        scratch.path(),
        &["run", "--tests", "--target", "windows_x86_64", "build.omg"],
    );
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{report}");
    assert!(
        report.contains("test `first_unit_test` in group `Tests::unit`")
            && report.contains("test `second_unit_test` in group `Tests::unit`"),
        "{report}"
    );
}
