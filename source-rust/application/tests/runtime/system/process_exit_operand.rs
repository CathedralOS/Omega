// End-to-end Psi and native tests verifying canonical `ProcessExit::exit_process`
// operand propagation, unreachable continuations, linear abandonment, provider
// forwarding, and authority/Drop restrictions (`wiki/spec/language/process_exit.md`).

#[path = "../../support/project.rs"]
mod project;

/// Depend on the bundled system and bind the entry on every hosted target.
fn system_build(name: &str) -> String {
    let application = name.replace('-', "_");
    format!(
        "use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;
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
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}}
"
    )
}

fn run(name: &str, main: &str) -> [(Option<i32>, String); 2] {
    run_build(name, &system_build(name), main)
}

/// Stage `build` and `main` as one package, run it both ways, and return the
/// exit status and everything printed.
fn run_build(name: &str, build: &str, main: &str) -> [(Option<i32>, String); 2] {
    ["build", "run"].map(|command| {
        let scratch = project::stage(name, &[("build.omg", build), ("main.omg", main)]);
        let output = project::observe(scratch.path(), &[command, "build.omg"]);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        eprintln!("{report}");
        (output.status.code(), report)
    })
}

#[track_caller]
fn exits_with(code: i32, runs: [(Option<i32>, String); 2]) {
    for (status, report) in runs {
        assert_eq!(status, Some(code), "{report}");
    }
}

const QUIT: &str = "use {omega}/language/core/process/process_exit.omg;
machine quit(code: i32, other: i32) reaches |process_exit|::ProcessExit { |process_exit|::ProcessExit::exit_process(code); }
machine main() reaches |process_exit|::ProcessExit { quit(3, 5); }
";

/// `quit(3, 5)` exits with its first formal, 3; the twin that passes
/// `other` to the exit exits with 5.
#[test]
fn the_exit_ends_the_process_with_the_operand_written() {
    exits_with(3, run("exit-operand", QUIT));

    let other = QUIT.replace("exit_process(code)", "exit_process(other)");
    exits_with(5, run("exit-other-operand", &other));
}

#[test]
fn an_unused_exit_does_not_prevent_a_standalone_entry_from_returning() {
    let returning = r#"use {omega}/language/core/process/process_exit.omg as process;

public machine quit() reaches |process|::ProcessExit {
    |process|::ProcessExit::exit_process(9);
}

public machine main() {}
"#;
    exits_with(0, run("exit-unused", returning));

    let build = system_build("exit-saved");
    let saved = project::stage(
        "exit-saved",
        &[("build.omg", &build), ("main.omg", returning)],
    );
    let emit = project::observe(saved.path(), &["--emit-psi", "unused.psi", "build.omg"]);
    assert!(emit.status.success(), "{emit:?}");
    let replay = project::observe(saved.path(), &["run", "unused.psi"]);
    assert!(replay.status.success(), "{replay:?}");

    let exiting = returning.replace(
        "main() {}",
        "main() reaches |process|::ProcessExit { quit(); }",
    );
    exits_with(9, run("exit-called", &exiting));
}

/// Nothing after a grouped exit statement runs: `quit` would return 7, and
/// the process instead ends with the 4 passed to the exit.
#[test]
fn nothing_after_an_exit_runs() {
    exits_with(
        4,
        run(
            "exit-grouped",
            "use {omega}/language/core/process/process_exit.omg;
machine quit(code: i32) -> i32 reaches |process_exit|::ProcessExit { (|process_exit|::ProcessExit::exit_process(code)); 7 }
machine main() reaches |process_exit|::ProcessExit { let ignored: i32 = quit(4); }
",
        ),
    );
}

/// A boundary trait of the package's own, spelled like Core's, is an
/// ordinary requirement. Nothing provides it, so the program is refused
/// instead of exiting.
#[test]
fn a_same_spelled_local_requirement_is_not_the_exit() {
    for (status, report) in run(
        "exit-local-requirement",
        "boundary trait ProcessExit { machine exit_process(return_code: i32) -> i32 reaches ProcessExit; }
machine stop(code: i32) -> i32 reaches ProcessExit { ProcessExit::exit_process(code) }
machine main() reaches ProcessExit { let ignored: i32 = stop(6); }
",
    ) {
        assert_ne!(status, Some(0), "{report}");
        assert!(
            report.contains("boundary requirement `ProcessExit::exit_process` has no provider on target"),
            "{report}"
        );
    }
}

/// A package may provide the exit itself. Its provider stands for the
/// requirement, so it must end the process with the status its caller
/// passed: "the exact exit argument survive[s]" (process_exit.md). The twin
/// differs only in the argument the provider hands to the core primitive.
#[test]
fn a_provider_of_the_exit_passes_on_the_status_it_received() {
    let build = "use main.omg as app;
use {omega}/language/core/process/process_exit.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"exit_provider\" };
    Build::select_provider::<|process_exit|::ProcessExit, |app|::LocalExit>(builder, windows_x86_64);
    Build::select_provider::<|process_exit|::ProcessExit, |app|::LocalExit>(builder, windows_arm64);
    Build::select_provider::<|process_exit|::ProcessExit, |app|::LocalExit>(builder, linux_x86_64);
    Build::select_provider::<|process_exit|::ProcessExit, |app|::LocalExit>(builder, linux_arm64);
    Build::select_provider::<|process_exit|::ProcessExit, |app|::LocalExit>(builder, macos_arm64);
    Build::select_provider::<|process_exit|::ProcessExit, |app|::LocalExit>(builder, macos_x86_64);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
";
    let honest = "use {omega}/language/core/types/never.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/process/process_exit_native.omg;
LocalExit satisfies |process_exit|::ProcessExit {
    machine exit_process(return_code: i32) -> |never|::Never
    reaches |process_exit|::ProcessExit

 {
        |process_exit_native|::ProcessExitPrimitive(return_code);
    }
}
machine main() reaches |process_exit|::ProcessExit { |process_exit|::ProcessExit::exit_process(7); }
";
    exits_with(7, run_build("exit-provider", build, honest));

    let changed = honest.replace(
        "ProcessExitPrimitive(return_code)",
        "ProcessExitPrimitive(0)",
    );
    for (status, report) in run_build("exit-provider-changed", build, &changed) {
        assert!(
            report.contains("does not pass on the arguments the machine received"),
            "{report}"
        );
        assert_ne!(status, Some(0), "{report}");
        assert!(!report.contains("Psi exit 0"), "{report}");
    }
}

/// Every hosted target emits a native image through the selected `system`
/// `ProcessExit` provider.
#[test]
fn selected_process_exit_emits_native_images_for_every_hosted_target() {
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "exit_all_targets" };
    let adapter: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(builder)];
    _ = |dependency|::add(builder, adapter, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#;
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let scratch = project::stage(
            &format!("exit-target-{target}"),
            &[("build.omg", build), ("main.omg", QUIT)],
        );
        let output = project::omega(scratch.path(), &["build", "--target", target, "build.omg"]);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            output.status.code(),
            Some(0),
            "target {target} failed to emit native ProcessExit image:\n{report}"
        );
        let expected_artifact = if target.starts_with("windows_") {
            "exit_all_targets.exe"
        } else {
            "exit_all_targets"
        };
        assert!(
            scratch
                .path()
                .join("build")
                .join(expected_artifact)
                .is_file(),
            "target {target} did not publish {expected_artifact}:\n{report}"
        );
    }
}

/// Conditional exit abandons an outstanding linear value on the exit branch
/// without requiring cleanup, while the returning branch must still consume it
/// exactly once (`wiki/spec/language/process_exit.md#abandonment-and-survivors`).
#[test]
fn conditional_exit_abandons_linear_value_while_returning_branch_must_consume_it() {
    let source = |flag: &str, consume_on_return: bool| {
        let return_arm = if consume_on_return {
            "consume(token);"
        } else {
            ""
        };
        format!(
            r#"use {{omega}}/language/core/process/process_exit.omg;
data Ticket [linear] {{ id: u32; }}
machine consume(ticket: Ticket) {{ let {{ id }} = move ticket; let ignored: u32 = id; }}
machine step(abort_now: bool8, token: Ticket) reaches |process_exit|::ProcessExit {{
    match abort_now {{
        true -> {{ |process_exit|::ProcessExit::exit_process(11); }},
        false -> {{ {return_arm} }}
    }};
}}
machine main() reaches |process_exit|::ProcessExit {{
    let token: Ticket = Ticket {{ id: 1u32 }};
    step({flag}, token);
}}
"#
        )
    };

    // Positive twin 1: exit branch abandons `token` and ends with status 11 in both engines.
    exits_with(11, run("exit-linear-abandon", &source("true", true)));

    // Positive twin 2: returning branch consumes `token` and completes with status 0 in both engines.
    exits_with(0, run("exit-linear-return", &source("false", true)));

    // Negative twin: omitting consumption on the returning branch must be refused.
    for (status, report) in run("exit-linear-leak", &source("false", false)) {
        assert_ne!(
            status,
            Some(0),
            "leaking linear value on returning branch must fail:\n{report}"
        );
    }
}

/// Omitting `ProcessExit` reach or Build service permission rejects the program,
/// and automatic cleanup (`Drop`) cannot permit `ProcessExit`.
#[test]
fn missing_process_exit_reach_or_authority_and_cleanup_exit_reject() {
    // Negative twin 1: calling ProcessExit::exit_process without `reaches |process_exit|::ProcessExit`.
    let missing_reach = r#"use {omega}/language/core/process/process_exit.omg;
machine main() reaches none { |process_exit|::ProcessExit::exit_process(9); }
"#;
    for (status, report) in run("exit-missing-reach", missing_reach) {
        assert_ne!(
            status,
            Some(0),
            "missing ProcessExit reach must reject:\n{report}"
        );
    }

    // Negative twin 2: Build dependency without ProcessExit service permission rejects.
    let unauthorized_build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "exit_no_grant" };
    let adapter: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 0] = [];
    _ = |dependency|::add(builder, adapter, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#;
    for (status, report) in run_build("exit-no-grant", unauthorized_build, QUIT) {
        assert_ne!(
            status,
            Some(0),
            "dependency without ProcessExit grant must reject:\n{report}"
        );
    }

    // Negative twin 3: automatic cleanup (`Drop`) cannot call `ProcessExit::exit_process`.
    let cleanup_exit = r#"use {omega}/language/core/types/drop.omg;
use {omega}/language/core/process/process_exit.omg;
data Guard { id: u32; }
GuardDrop satisfies |drop|::Drop<Guard> {
    machine drop(value: Guard) reaches |process_exit|::ProcessExit {
        let ignored: u32 = value.id;
        |process_exit|::ProcessExit::exit_process(12);
    }
}
machine main() reaches |process_exit|::ProcessExit {
    let g: Guard = Guard { id: 1u32 };
    let ignored: u32 = g.id;
}
"#;
    for (status, report) in run("exit-in-drop", cleanup_exit) {
        assert_ne!(
            status,
            Some(0),
            "ProcessExit in Drop cleanup must reject:\n{report}"
        );
    }
}
