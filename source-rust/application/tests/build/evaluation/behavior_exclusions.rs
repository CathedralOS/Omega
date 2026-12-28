// Integration tests for crash, semantic service, and physical authority behavior exclusions from authored Build to installed product (`wiki/spec/build/behavior_exclusions.md`).

use super::project;

#[test]
fn exclusions_follow_each_selected_service_through_a_static_callback() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "excluded_services" }};
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::Allocation, |app|::Pool>(builder, {target});
    Build::select_provider::<|app|::FloatingPoint, |app|::Arithmetic>(builder, {target});
    Build::exclude_service::<|app|::Allocation>(builder);
    Build::exclude_crash(builder, CrashCause::Trap);
    Build::exclude_service::<|app|::FloatingPoint>(builder);
    Build::exclude_service::<|app|::Allocation>(builder);
}}
"#
    );
    let program = r#"
public boundary trait Allocation { machine reserve() reaches Allocation; }
public Pool satisfies Allocation { machine reserve() reaches none {} }
public boundary trait FloatingPoint { machine compute() reaches FloatingPoint; }
public Arithmetic satisfies FloatingPoint { machine compute() reaches none {} }
data Work = machine() reaches Allocation + FloatingPoint crashes? Trap;
machine clean() reaches Allocation + FloatingPoint crashes? Trap {}
machine allocate() reaches Allocation + FloatingPoint crashes? Trap { Allocation::reserve(); }
machine calculate() reaches Allocation + FloatingPoint crashes? Trap { FloatingPoint::compute(); }
machine fail() reaches Allocation + FloatingPoint crashes? Trap { crash Trap; }
machine invoke<const Selected: Work>() reaches Allocation + FloatingPoint crashes? Trap { Selected(); }
machine main() reaches Allocation + FloatingPoint crashes? Trap { invoke::<WORKER>(); }
"#;
    for (worker, violation) in [
        ("clean", None),
        ("allocate", Some("service `Allocation`")),
        ("calculate", Some("service `FloatingPoint`")),
        ("fail", Some("crash cause Trap")),
    ] {
        for command in ["build", "run"] {
            let (passed, report) = execute(
                "selected-worker-exclusions",
                &build,
                &program.replace("WORKER", worker),
                &[command, "build.omg"],
            );
            assert_eq!(passed, violation.is_none(), "{command} {worker}: {report}");
            if let Some(reason) = violation {
                assert!(
                    report.contains(&format!("behavior exclusion violated: {reason}")),
                    "{command} {worker}: {report}"
                );
            }
        }
    }
}

fn execute(name: &str, build: &str, program: &str, arguments: &[&str]) -> (bool, String) {
    let scratch = project::stage(name, &[("main.omg", program), ("build.omg", build)]);
    let output = project::observe(scratch.path(), arguments);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status.success(), report)
}

/// Same source and public Trap ceilings: selecting the checking provider fails
/// under a Trap exclusion, selecting the no-op provider passes without optional
/// optimizations, and an eager predicate Trap or unrelated helper Trap still
/// rejects. Excluding Trap alone does not falsely exclude Abort.
#[test]
fn assertion_selection_and_partial_crash_exclusions_match_spec_acceptance() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_name = host.target_name();
    let base_program = r#"
public boundary trait Assert {
    machine check(ok: bool8) reaches none crashes? Trap;
}
public Checking satisfies Assert {
    machine check(ok: bool8) reaches none crashes? Trap {
        transition ok { true -> done(), false -> fail() }
        machine done() {}
        machine fail() crashes? Trap { crash Trap; }
    }
}
public NoOp satisfies Assert {
    machine check(ok: bool8) reaches none crashes? Trap {}
}
machine predicate_traps() -> bool8 crashes? Trap {
    crash Trap;
}
machine dormant_trap() crashes? Trap {
    crash Trap;
}
machine abort_only() crashes? Abort {
    crash Abort;
}
machine main() crashes? Trap crashes? Abort {
    BODY
}
"#;
    let build_for = |provider: &str, exclusions: &str| {
        format!(
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "assert_exclusions" }};
    Build::bind(builder, {host_name}::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::Assert, |app|::{provider}>(builder, {host_name});
    {exclusions}
}}
"#
        )
    };

    // 1. Checking provider selected under Trap exclusion -> rejected on both run and build.
    let checking_build = build_for(
        "Checking",
        "Build::exclude_crash(builder, CrashCause::Trap);",
    );
    let assert_body = base_program.replace("BODY", "Assert::check(true);");
    for command in ["run", "build"] {
        let (passed, report) = execute(
            "checking-assert-excluded",
            &checking_build,
            &assert_body,
            &[command, "build.omg"],
        );
        assert!(
            !passed
                && report.contains("behavior exclusion violated: crash cause Trap is reachable"),
            "{command}: {report}"
        );
    }

    // 2. No-op provider selected under Trap exclusion (with dormant_trap present in module!)
    // -> passes on both run and build without optional optimizations.
    let noop_build = build_for("NoOp", "Build::exclude_crash(builder, CrashCause::Trap);");
    for command in ["run", "build"] {
        let (passed, report) = execute(
            "noop-assert-excluded",
            &noop_build,
            &assert_body,
            &[command, "build.omg"],
        );
        assert!(passed, "{command}: {report}");
    }

    // 3. No-op provider selected, but eager argument evaluation can Trap -> rejected.
    let eager_argument_body = base_program.replace("BODY", "Assert::check(predicate_traps());");
    let (passed, report) = execute(
        "noop-eager-predicate-trap",
        &noop_build,
        &eager_argument_body,
        &["build", "build.omg"],
    );
    assert!(
        !passed && report.contains("behavior exclusion violated: crash cause Trap is reachable"),
        "{report}"
    );

    // 4. Only Trap is excluded while Abort remains reachable -> accepted under Trap-only ban,
    // rejected when Abort is also excluded.
    let abort_body = base_program.replace(
        "BODY",
        "transition true { true -> done(), false -> abort_only() }\n    machine done() {}",
    );
    let (passed, report) = execute(
        "trap-only-allows-abort",
        &noop_build,
        &abort_body,
        &["build", "build.omg"],
    );
    assert!(passed, "{report}");

    let trap_and_abort = build_for(
        "NoOp",
        "Build::exclude_crash(builder, CrashCause::Abort);\nBuild::exclude_crash(builder, CrashCause::Trap);\nBuild::exclude_crash(builder, CrashCause::Trap);",
    );
    let (passed, report) = execute(
        "abort-excluded-rejects-abort",
        &trap_and_abort,
        &abort_body,
        &["build", "build.omg"],
    );
    assert!(
        !passed && report.contains("behavior exclusion violated: crash cause Abort is reachable"),
        "{report}"
    );
}

/// Dormant bodies containing excluded behavior must be accepted, while selected
/// callbacks (static callback parameters or runtime `SelectMachine` callbacks)
/// containing excluded behavior must be rejected.
#[test]
fn dormant_bodies_are_distinguished_from_selected_callbacks() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_name = host.target_name();
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "callbacks" }};
    Build::bind(builder, {host_name}::ProgramEntry, |app|::main);
    Build::exclude_crash(builder, CrashCause::Trap);
    Build::exclude_service::<|app|::Console>(builder);
}}
"#
    );
    let template = r#"
public boundary trait Console {
    machine write() reaches Console;
}
public SilentConsole satisfies Console {
    machine write() reaches none {}
}
data Step = machine() reaches Console crashes? Trap;
machine dormant_trap() crashes? Trap {
    crash Trap;
}
machine dormant_console() reaches Console {
    Console::write();
}
machine clean_cb() reaches Console crashes? Trap {}
machine trapping_cb() reaches Console crashes? Trap {
    crash Trap;
}
machine console_cb() reaches Console crashes? Trap {
    Console::write();
}
machine invoke_static<const Worker: Step>() reaches Console crashes? Trap {
    Worker();
}
machine main() reaches Console crashes? Trap {
    BODY
}
"#;
    let build_with_console = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "callbacks" }};
    Build::bind(builder, {host_name}::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::Console, |app|::SilentConsole>(builder, {host_name});
    Build::exclude_crash(builder, CrashCause::Trap);
    Build::exclude_service::<|app|::Console>(builder);
}}
"#
    );

    // Selected clean callback + dormant trapping/console bodies -> accepted on run & build.
    let clean_program = template.replace("BODY", "invoke_static::<clean_cb>();");
    for command in ["run", "build"] {
        let (passed, report) = execute(
            "dormant-ok-clean-callback",
            &build_with_console,
            &clean_program,
            &[command, "build.omg"],
        );
        assert!(passed, "{command}: {report}");
    }

    // Selected callback that Traps -> rejected on run & build.
    let trapping_program = template.replace("BODY", "invoke_static::<trapping_cb>();");
    for command in ["run", "build"] {
        let (passed, report) = execute(
            "selected-callback-traps",
            &build_with_console,
            &trapping_program,
            &[command, "build.omg"],
        );
        assert!(
            !passed
                && report.contains("behavior exclusion violated: crash cause Trap is reachable"),
            "{command}: {report}"
        );
    }

    // Selected callback that invokes excluded Console -> rejected on run & build.
    let console_program = template.replace("BODY", "invoke_static::<console_cb>();");
    for command in ["run", "build"] {
        let (passed, report) = execute(
            "selected-callback-console",
            &build_with_console,
            &console_program,
            &[command, "build.omg"],
        );
        assert!(
            !passed && report.contains("behavior exclusion violated: service `Console`"),
            "{command}: {report}"
        );
    }

    // Clean program that never mentions Console still resolves `Build::exclude_service::<Console>`.
    let unused_service_program = r#"
public boundary trait Console {
    machine write() reaches Console;
}
machine main() reaches none {}
"#;
    let (passed, report) = execute(
        "unused-excluded-service",
        &build,
        unused_service_program,
        &["build", "build.omg"],
    );
    assert!(passed, "{report}");
}

/// Distinguish semantic service invocations from physical effects:
/// - A silent checked adapter for an installation-bound `reaches <= Console`
///   boundary passes `Build::exclude_service::<Console>`.
/// - A silent checked adapter for an explicit `reaches Console` boundary passes
///   `Build::exclude_physical_authority(ProcessOutput)` while failing
///   `Build::exclude_service::<Console>`.
/// - Boundary-parent closure propagates exclusions from child services to parents.
/// - An uncalled Build helper calling `Build::exclude_service` imposes no exclusion.
#[test]
fn semantic_service_calls_are_distinguished_from_physical_effects() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_name = host.target_name();
    let program = r#"
public boundary trait OutputParent {}
public boundary trait Console: OutputParent {
    machine write() reaches Console;
}
public boundary trait Logger {
    machine log() reaches <= Console;
}
public SilentConsole satisfies Console {
    machine write() reaches none {}
}
public SilentLogger satisfies Logger {
    machine log() reaches none {}
}
public ActiveLogger satisfies Logger {
    machine log() reaches Console {
        Console::write();
    }
}
machine main() reaches Console {
    BODY
}
"#;
    let build_for = |logger: &str, exclusions: &str| {
        format!(
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "service_vs_physical" }};
    Build::bind(builder, {host_name}::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::Console, |app|::SilentConsole>(builder, {host_name});
    Build::select_provider::<|app|::Logger, |app|::{logger}>(builder, {host_name});
    {exclusions}
}}
machine unused_exclusion(builder: @mutable BuildPlan) {{
    Build::exclude_service::<|app|::Console>(builder);
}}
"#
        )
    };

    // 1. SilentLogger on `reaches <= Console` passes `exclude_service::<Console>`.
    let logger_program = program.replace("BODY", "Logger::log();");
    let exclude_console = build_for(
        "SilentLogger",
        "Build::exclude_service::<|app|::Console>(builder);",
    );
    let (reviewed, report) = execute(
        "review-silent-logger-service-exclusion",
        &exclude_console,
        &logger_program,
        &["packages", "update", "--target", host_name],
    );
    assert!(reviewed, "{report}");
    for command in ["run", "build"] {
        let (passed, report) = execute(
            "silent-logger-passes-service-exclusion",
            &exclude_console,
            &logger_program,
            &[command, "build.omg"],
        );
        assert!(passed, "{command}: {report}");
    }

    // 2. ActiveLogger calling Console::write() rejects `exclude_service::<Console>`.
    let active_exclude_console = build_for(
        "ActiveLogger",
        "Build::exclude_service::<|app|::Console>(builder);",
    );
    let (passed, report) = execute(
        "active-logger-fails-service-exclusion",
        &active_exclude_console,
        &logger_program,
        &["build", "build.omg"],
    );
    assert!(
        !passed && report.contains("behavior exclusion violated: service `Console`"),
        "{report}"
    );

    // 3. Direct semantic Console::write() backed by SilentConsole (no physical ProcessOutput):
    //    - physical ProcessOutput exclusion PASSES;
    //    - semantic Console exclusion REJECTS;
    //    - semantic OutputParent exclusion REJECTS via boundary-parent closure;
    //    - uncalled `unused_exclusion` imposes NO ban so Console::write() PASSES.
    let direct_console_program = program.replace("BODY", "Console::write();");

    let physical_only = build_for(
        "SilentLogger",
        "Build::exclude_physical_authority(builder, PhysicalAuthorityClass::ProcessOutput);",
    );
    for command in ["run", "build"] {
        let (passed, report) = execute(
            "silent-console-passes-physical-exclusion",
            &physical_only,
            &direct_console_program,
            &[command, "build.omg"],
        );
        assert!(passed, "{command}: {report}");
    }

    let (passed, report) = execute(
        "silent-console-fails-semantic-exclusion",
        &exclude_console,
        &direct_console_program,
        &["build", "build.omg"],
    );
    assert!(
        !passed && report.contains("behavior exclusion violated: service `Console`"),
        "{report}"
    );

    let exclude_parent = build_for(
        "SilentLogger",
        "Build::exclude_service::<|app|::OutputParent>(builder);",
    );
    let (passed, report) = execute(
        "console-fails-parent-service-exclusion",
        &exclude_parent,
        &direct_console_program,
        &["build", "build.omg"],
    );
    assert!(
        !passed && report.contains("behavior exclusion violated: service `OutputParent`"),
        "{report}"
    );

    let no_executed_ban = build_for("SilentLogger", "");
    let (passed, report) = execute(
        "uncalled-service-exclusion-imposes-nothing",
        &no_executed_ban,
        &direct_console_program,
        &["build", "build.omg"],
    );
    assert!(passed, "{report}");
}

/// Physical authority exclusions distinguish dormant bodies from selected
/// runtime callbacks (`SelectMachine`): a dormant foreign socket call passes
/// while a selected callback invoking the same socket rejects.
#[test]
fn physical_exclusions_distinguish_dormant_bodies_from_selected_callbacks() {
    let build = r#"use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/memory/unsafe.omg as trust;
use main.omg as app;
machine build(b: @mutable BuildPlan) {
    b.product = BuildProduct::Application { name: "physical_callbacks" };
    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(b);
    Build::bind(b, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::Transport::open>(b, linux_x86_64, |native|::ForeignBinding::DllImport {
        import: |native|::DllImport::ElfVersioned {
            object: "libc.so.6",
            symbol: "socket",
            version: "GLIBC_2.2.5"
        }
    });
    Build::exclude_physical_authority(b, PhysicalAuthorityClass::HostNetworkStack);
}
"#;
    let template = r#"use {omega}/language/core/memory/unsafe.omg as trust;
boundary trait Transport {
    machine open(family: i32, kind: i32, protocol: i32) -> i32 reaches |trust|::ForeignCodeExecution;
}
data Callback = machine() reaches |trust|::ForeignCodeExecution invokes Transport;
machine dormant_socket() reaches |trust|::ForeignCodeExecution invokes Transport {
    _ = Transport::open(2i32, 2i32, 0i32);
}
machine pure_cb() reaches |trust|::ForeignCodeExecution invokes Transport {}
machine socket_cb() reaches |trust|::ForeignCodeExecution invokes Transport {
    _ = Transport::open(2i32, 2i32, 0i32);
}
machine run_cb(cb: Callback) reaches |trust|::ForeignCodeExecution invokes cb invokes Transport {
    invoke cb();
}
machine main() reaches |trust|::ForeignCodeExecution invokes Transport {
    let f: Callback = SELECTED;
    run_cb(f);
}
"#;
    let arguments = ["build", "--target", "linux_x86_64", "build.omg"];

    // Dormant socket body is untouched; selected pure callback passes HostNetworkStack exclusion.
    let (passed, report) = project::check(
        "dormant-socket-ok",
        &[
            ("main.omg", &template.replace("SELECTED", "pure_cb")),
            ("build.omg", build),
        ],
        &arguments,
    );
    assert!(passed, "{report}");

    // Selected runtime callback opening a socket exercises HostNetworkStack and is refused.
    let (passed, report) = project::check(
        "selected-callback-socket-refused",
        &[
            ("main.omg", &template.replace("SELECTED", "socket_cb")),
            ("build.omg", build),
        ],
        &arguments,
    );
    assert!(
        !passed && report.contains("exercises excluded physical authority class HostNetworkStack"),
        "{report}"
    );
}

/// Receiver-style `builder.exclude_service::<...>()` calls are parsed as ordinary
/// member calls and rejected semantically during Build compilation without relying
/// on a parser-level retired-spelling stub.
#[test]
fn receiver_style_service_exclusion_calls_are_rejected() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_name = host.target_name();
    let program = r#"
public boundary trait Console {
    machine write() reaches Console;
}
public boundary trait Log {
    machine log() reaches Log;
}
machine main() reaches none {}
"#;
    let build_for = |exclusion_call: &str| {
        format!(
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "receiver_exclude_service" }};
    Build::bind(builder, {host_name}::ProgramEntry, |app|::main);
    {exclusion_call}
}}
"#
        )
    };

    for (case_name, exclusion_call) in [
        (
            "receiver-style-exclude-service-two-args",
            "builder.exclude_service::<|app|::Console, |app|::Log>();",
        ),
        (
            "receiver-style-exclude-service-extra-arg",
            "builder.exclude_service::<|app|::Console>(1);",
        ),
    ] {
        let build = build_for(exclusion_call);
        let (passed, report) = execute(case_name, &build, program, &["build", "build.omg"]);
        assert!(
            !passed
                && !report.trim().is_empty()
                && !report.to_ascii_lowercase().contains("is retired")
                && report.contains("this call has no visible declaration in its source scope"),
            "{case_name}: {report}"
        );
    }
}
