//! End-to-end compilation, native/Psi execution, and diagnostics for deeply
//! nested Omega source on ordinary platform thread stacks (no 256 MiB worker
//! stack).

#[path = "support/project.rs"]
mod project;

fn build_file(application: &str) -> String {
    format!(
        "use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process_exit.omg;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: \"{application}\" }};
    let adapter: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: \"system\" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(builder)];
    _ = |dependency|::add(builder, adapter, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
}}
"
    )
}

#[test]
fn deeply_nested_accepted_source_builds_and_runs_natively_and_in_psi() {
    const GROUP_DEPTH: usize = 800;
    let grouped_three = format!("{}3{}", "(".repeat(GROUP_DEPTH), ")".repeat(GROUP_DEPTH));
    let mut sum_terms = vec!["1i32"; 39];
    sum_terms.push(&grouped_three);
    let expr = sum_terms.join(" + ");
    let main = format!(
        "use {{omega}}/language/core/process_exit.omg;
machine main() reaches |process_exit|::ProcessExit {{
    let code: i32 = {expr};
    |process_exit|::ProcessExit::exit_process(code);
}}
"
    );
    let build = build_file("deep_ordinary_stack");
    for command in ["build", "run"] {
        let scratch = project::stage(
            "deep-ordinary-stack",
            &[("build.omg", &build), ("main.omg", &main)],
        );
        let output = project::observe(scratch.path(), &[command, "build.omg"]);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            output.status.code(),
            Some(42),
            "{command} failed:\n{report}"
        );
    }
}

#[test]
fn deeply_nested_invalid_source_produces_diagnostics_on_ordinary_stacks() {
    let build = build_file("deep_ordinary_stack_diag");

    let too_deep_type = format!("{}u8{}", "[".repeat(1030), "]".repeat(1030));
    let main_parse_depth = format!(
        "use {{omega}}/language/core/process_exit.omg;
data TooDeep {{ value: {too_deep_type} }}
machine main() reaches |process_exit|::ProcessExit {{
    |process_exit|::ProcessExit::exit_process(0);
}}
"
    );
    let scratch = project::stage(
        "deep-ordinary-stack-parse-diag",
        &[("build.omg", &build), ("main.omg", &main_parse_depth)],
    );
    let output = project::observe(scratch.path(), &["build", "build.omg"]);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("nesting is too deep"),
        "expected depth diagnostic, got:\n{report}"
    );

    let grouped_bool = format!("{}true{}", "(".repeat(600), ")".repeat(600));
    let main_type_error = format!(
        "use {{omega}}/language/core/process_exit.omg;
machine main() reaches |process_exit|::ProcessExit {{
    let code: i32 = {grouped_bool};
    |process_exit|::ProcessExit::exit_process(code);
}}
"
    );
    let scratch = project::stage(
        "deep-ordinary-stack-type-diag",
        &[("build.omg", &build), ("main.omg", &main_type_error)],
    );
    let output = project::observe(scratch.path(), &["build", "build.omg"]);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("error:"),
        "expected typing diagnostic, got:\n{report}"
    );
}
