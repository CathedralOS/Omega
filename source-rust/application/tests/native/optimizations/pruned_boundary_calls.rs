// Folding an impossible ARM probe on x86 removes the only caller of a
// builtin or an installed provider. Both programs must still lower and run.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

#[path = "../../support/project.rs"]
mod project;

fn run(build: &str, source: &str, expected: &[u8]) {
    let directory = project::stage(
        "pruned-boundary",
        &[("build.omg", build), ("main.omg", source)],
    );
    let output =
        project::build_and_run(directory.path(), &["--target", "linux_x86_64", "build.omg"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, expected);
}

#[test]
fn removes_the_only_use_of_a_float_builtin() {
    run(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "dispatch" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#,
        r#"use {omega}/language/core/hardware/aarch64.omg as arm;
use {omega}/language/core/float/float_operations.omg as fp;

machine main() {
    match |arm|::cpu_supports(|arm|::Feature::Sve) {
        true -> { _ = calc(81.0); },
        false -> {}
    };
}

machine calc(arg: f64) -> f64 {
    |fp|::F64::square_root(arg)
}
"#,
        b"",
    );
}

#[test]
fn installed_provider_is_required_only_by_surviving_calls() {
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "dispatch" };
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process|::StandardOutput>(builder)];
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "system" }), @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
    let source = r#"use {omega}/language/core/hardware/aarch64.omg as arm;
use {omega}/language/core/authority/process_authority.omg as process;
use {system}/console/console.omg;

machine main()
    reaches |process|::StandardOutput {
    match |arm|::cpu_supports(|arm|::Feature::Sve) {
        true -> announce(),
        false -> {}
    };
}

machine announce() reaches |process|::StandardOutput {
    |console|::Console::write_line("SVE")
}
"#;
    run(build, source, b"");
    let live = source.replace(
        "false -> {}",
        r#"false -> |console|::Console::write_line("x86")"#,
    );
    run(build, &live, b"x86\n");
}

#[test]
fn folding_a_probe_keeps_the_other_test_entry_in_the_same_image() {
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "dispatch" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    _ = builder.tests.group::<|app|::Tests::run>();
}
"#;
    let source = r#"use {omega}/language/core/hardware/aarch64.omg as arm;

trait Tests {
    machine run();
}

machine first() satisfies Tests::run crashes? Trap {
    match |arm|::cpu_supports(|arm|::Feature::Sve) {
        true -> { crash Trap; },
        false -> {}
    };
}

machine second() satisfies Tests::run {}
machine main() {}
"#;
    let directory = project::stage(
        "test-entry-roots",
        &[("build.omg", build), ("main.omg", source)],
    );
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(directory.path())
        .env("OMEGA_TEST_TIMINGS", "1")
        .args([
            "build",
            "--target",
            "linux_x86_64",
            "--compare-tests",
            "build.omg",
        ])
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{report}");
    assert!(
        report.contains("cohorts=1 cohort_tests=2 single_tests=0"),
        "{report}"
    );
    assert_eq!(
        report.matches("native/Psi comparison agrees").count(),
        2,
        "{report}"
    );
}
