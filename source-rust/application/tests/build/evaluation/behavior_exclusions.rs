// Integration tests for crash, semantic service, and physical authority behavior exclusions from
// authored Build to installed product (`wiki/spec/build/behavior_exclusions.md`).

use super::{build_manifest, project};

fn execute(
    case_name: &str,
    build_source: &str,
    program_source: &str,
    arguments: &[&str],
) -> (bool, String) {
    let scratch_directory = project::stage(
        case_name,
        &[("main.omg", program_source), ("build.omg", build_source)],
    );
    let output = project::observe(scratch_directory.path(), arguments);
    (output.status.success(), project::combined_output(&output))
}

#[track_caller]
fn assert_commands_outcome(
    case_name: &str,
    build_source: &str,
    program_source: &str,
    commands: &[&str],
    expected_refusal: Option<&str>,
) {
    for &command in commands {
        let (passed, report) = execute(
            case_name,
            build_source,
            program_source,
            &[command, "build.omg"],
        );
        assert_eq!(
            passed,
            expected_refusal.is_none(),
            "{case_name} ({command}): {report}"
        );
        if let Some(fragment) = expected_refusal {
            assert!(
                report.contains(fragment),
                "{case_name} ({command}): {report}"
            );
        }
    }
}

fn exclusion_manifest(product_name: &str, target_name: &str, extra_statements: &str) -> String {
    build_manifest::hosted_application_manifest(
        product_name,
        "|app|::main",
        &[target_name],
        &[],
        &[],
        &[],
        extra_statements,
    )
}

#[test]
fn exclusions_follow_each_selected_service_through_a_static_callback() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let build_source = exclusion_manifest(
        "excluded_services",
        host_target,
        &format!(
            "    Build::select_provider::<|app|::Allocation, |app|::Pool>(builder, {host_target});\n\
    Build::select_provider::<|app|::FloatingPoint, |app|::Arithmetic>(builder, {host_target});\n\
    Build::exclude_service::<|app|::Allocation>(builder);\n\
    Build::exclude_crash(builder, CrashCause::Trap);\n\
    Build::exclude_service::<|app|::FloatingPoint>(builder);\n\
    Build::exclude_service::<|app|::Allocation>(builder);"
        ),
    );
    let program_template = "public boundary trait Allocation { machine reserve() reaches Allocation; }\n\
public Pool satisfies Allocation { machine reserve() reaches none {} }\n\
public boundary trait FloatingPoint { machine compute() reaches FloatingPoint; }\n\
public Arithmetic satisfies FloatingPoint { machine compute() reaches none {} }\n\
data Work = machine() reaches Allocation + FloatingPoint crashes? Trap;\n\
machine clean() reaches Allocation + FloatingPoint crashes? Trap {}\n\
machine allocate() reaches Allocation + FloatingPoint crashes? Trap { Allocation::reserve(); }\n\
machine calculate() reaches Allocation + FloatingPoint crashes? Trap { FloatingPoint::compute(); }\n\
machine fail() reaches Allocation + FloatingPoint crashes? Trap { crash Trap; }\n\
machine invoke<const Selected: Work>() reaches Allocation + FloatingPoint crashes? Trap { Selected(); }\n\
machine main() reaches Allocation + FloatingPoint crashes? Trap { invoke::<WORKER>(); }\n";

    for (worker_name, violation) in [
        ("clean", None),
        (
            "allocate",
            Some("behavior exclusion violated: service `Allocation`"),
        ),
        (
            "calculate",
            Some("behavior exclusion violated: service `FloatingPoint`"),
        ),
        (
            "fail",
            Some("behavior exclusion violated: crash cause Trap"),
        ),
    ] {
        assert_commands_outcome(
            "selected-worker-exclusions",
            &build_source,
            &program_template.replace("WORKER", worker_name),
            &["build", "run"],
            violation,
        );
    }
}

/// Same source and public Trap ceilings: selecting the checking provider fails
/// under a Trap exclusion, selecting the no-op provider passes without optional
/// optimizations, and an eager predicate Trap or unrelated helper Trap still
/// rejects. Excluding Trap alone does not falsely exclude Abort.
#[test]
fn assertion_selection_and_partial_crash_exclusions_match_spec_acceptance() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let base_program = "public boundary trait Assert {\n\
    machine check(ok: bool8) reaches none crashes? Trap;\n\
}\n\
public Checking satisfies Assert {\n\
    machine check(ok: bool8) reaches none crashes? Trap {\n\
        transition ok { true -> done(), false -> fail() }\n\
        machine done() {}\n\
        machine fail() crashes? Trap { crash Trap; }\n\
    }\n\
}\n\
public NoOp satisfies Assert {\n\
    machine check(ok: bool8) reaches none crashes? Trap {}\n\
}\n\
machine predicate_traps() -> bool8 crashes? Trap { crash Trap; }\n\
machine dormant_trap() crashes? Trap { crash Trap; }\n\
machine abort_only() crashes? Abort { crash Abort; }\n\
machine main() crashes? Trap crashes? Abort {\n\
    BODY\n\
}\n";
    let build_for = |provider: &str, exclusions: &str| {
        exclusion_manifest(
            "assert_exclusions",
            host_target,
            &format!(
                "    Build::select_provider::<|app|::Assert, |app|::{provider}>(builder, {host_target});\n    {exclusions}"
            ),
        )
    };

    let checking_build = build_for(
        "Checking",
        "Build::exclude_crash(builder, CrashCause::Trap);",
    );
    let noop_build = build_for("NoOp", "Build::exclude_crash(builder, CrashCause::Trap);");
    let trap_and_abort_build = build_for(
        "NoOp",
        "Build::exclude_crash(builder, CrashCause::Abort);\n\
         Build::exclude_crash(builder, CrashCause::Trap);\n\
         Build::exclude_crash(builder, CrashCause::Trap);",
    );
    let assert_body = base_program.replace("BODY", "Assert::check(true);");
    let eager_arg_body = base_program.replace("BODY", "Assert::check(predicate_traps());");
    let abort_body = base_program.replace(
        "BODY",
        "transition true { true -> done(), false -> abort_only() }\n    machine done() {}",
    );

    // 1. Checking provider selected under Trap exclusion -> rejected on both run and build.
    assert_commands_outcome(
        "checking-assert-excluded",
        &checking_build,
        &assert_body,
        &["run", "build"],
        Some("behavior exclusion violated: crash cause Trap is reachable"),
    );
    // 2. No-op provider selected under Trap exclusion (with dormant_trap present in module!)
    // -> passes on both run and build without optional optimizations.
    assert_commands_outcome(
        "noop-assert-excluded",
        &noop_build,
        &assert_body,
        &["run", "build"],
        None,
    );
    // 3. No-op provider selected, but eager argument evaluation can Trap -> rejected.
    assert_commands_outcome(
        "noop-eager-predicate-trap",
        &noop_build,
        &eager_arg_body,
        &["build"],
        Some("behavior exclusion violated: crash cause Trap is reachable"),
    );
    // 4. Only Trap is excluded while Abort remains reachable -> accepted under Trap-only ban,
    // rejected when Abort is also excluded.
    assert_commands_outcome(
        "trap-only-allows-abort",
        &noop_build,
        &abort_body,
        &["build"],
        None,
    );
    assert_commands_outcome(
        "abort-excluded-rejects-abort",
        &trap_and_abort_build,
        &abort_body,
        &["build"],
        Some("behavior exclusion violated: crash cause Abort is reachable"),
    );
}

/// Dormant bodies containing excluded behavior must be accepted, while selected
/// callbacks (static callback parameters or runtime `SelectMachine` callbacks)
/// containing excluded behavior must be rejected.
#[test]
fn dormant_bodies_are_distinguished_from_selected_callbacks() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let base_exclusions = "    Build::exclude_crash(builder, CrashCause::Trap);\n\
    Build::exclude_service::<|app|::Console>(builder);";
    let build_source = exclusion_manifest("callbacks", host_target, base_exclusions);
    let build_with_console = exclusion_manifest(
        "callbacks",
        host_target,
        &format!(
            "    Build::select_provider::<|app|::Console, |app|::SilentConsole>(builder, {host_target});\n{base_exclusions}"
        ),
    );
    let template = "public boundary trait Console { machine write() reaches Console; }\n\
public SilentConsole satisfies Console { machine write() reaches none {} }\n\
data Step = machine() reaches Console crashes? Trap;\n\
machine dormant_trap() crashes? Trap { crash Trap; }\n\
machine dormant_console() reaches Console { Console::write(); }\n\
machine clean_cb() reaches Console crashes? Trap {}\n\
machine trapping_cb() reaches Console crashes? Trap { crash Trap; }\n\
machine console_cb() reaches Console crashes? Trap { Console::write(); }\n\
machine invoke_static<const Worker: Step>() reaches Console crashes? Trap { Worker(); }\n\
machine main() reaches Console crashes? Trap {\n\
    BODY\n\
}\n";

    for (case_name, body, expected_refusal) in [
        (
            "dormant-ok-clean-callback",
            "invoke_static::<clean_cb>();",
            None,
        ),
        (
            "selected-callback-traps",
            "invoke_static::<trapping_cb>();",
            Some("behavior exclusion violated: crash cause Trap is reachable"),
        ),
        (
            "selected-callback-console",
            "invoke_static::<console_cb>();",
            Some("behavior exclusion violated: service `Console`"),
        ),
    ] {
        assert_commands_outcome(
            case_name,
            &build_with_console,
            &template.replace("BODY", body),
            &["run", "build"],
            expected_refusal,
        );
    }

    // Clean program that never mentions Console still resolves `Build::exclude_service::<Console>`.
    let unused_service_program = "public boundary trait Console { machine write() reaches Console; }\nmachine main() reaches none {}\n";
    assert_commands_outcome(
        "unused-excluded-service",
        &build_source,
        unused_service_program,
        &["build"],
        None,
    );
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
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let program = "public boundary trait OutputParent {}\n\
public boundary trait Console: OutputParent { machine write() reaches Console; }\n\
public boundary trait Logger { machine log() reaches <= Console; }\n\
public SilentConsole satisfies Console { machine write() reaches none {} }\n\
public SilentLogger satisfies Logger { machine log() reaches none {} }\n\
public ActiveLogger satisfies Logger { machine log() reaches Console { Console::write(); } }\n\
machine main() reaches Console {\n\
    BODY\n\
}\n";
    let build_for = |logger: &str, exclusions: &str| {
        format!(
            "{}machine unused_exclusion(builder: @mutable BuildPlan) {{\n    Build::exclude_service::<|app|::Console>(builder);\n}}\n",
            exclusion_manifest(
                "service_vs_physical",
                host_target,
                &format!(
                    "    Build::select_provider::<|app|::Console, |app|::SilentConsole>(builder, {host_target});\n\
                     \x20   Build::select_provider::<|app|::Logger, |app|::{logger}>(builder, {host_target});\n\
                     \x20   {exclusions}"
                ),
            )
        )
    };

    let logger_program = program.replace("BODY", "Logger::log();");
    let direct_console_program = program.replace("BODY", "Console::write();");
    let exclude_console = build_for(
        "SilentLogger",
        "Build::exclude_service::<|app|::Console>(builder);",
    );
    let active_exclude_console = build_for(
        "ActiveLogger",
        "Build::exclude_service::<|app|::Console>(builder);",
    );
    let physical_only = build_for(
        "SilentLogger",
        "Build::exclude_physical_authority(builder, PhysicalAuthorityClass::ProcessOutput);",
    );
    let exclude_parent = build_for(
        "SilentLogger",
        "Build::exclude_service::<|app|::OutputParent>(builder);",
    );
    let no_executed_ban = build_for("SilentLogger", "");

    // 1. SilentLogger on `reaches <= Console` passes `exclude_service::<Console>`.
    let (reviewed, report) = execute(
        "review-silent-logger-service-exclusion",
        &exclude_console,
        &logger_program,
        &["packages", "update", "--target", host_target],
    );
    assert!(reviewed, "{report}");
    assert_commands_outcome(
        "silent-logger-passes-service-exclusion",
        &exclude_console,
        &logger_program,
        &["run", "build"],
        None,
    );
    // 2. ActiveLogger calling Console::write() rejects `exclude_service::<Console>`.
    assert_commands_outcome(
        "active-logger-fails-service-exclusion",
        &active_exclude_console,
        &logger_program,
        &["build"],
        Some("behavior exclusion violated: service `Console`"),
    );
    // 3. Direct semantic Console::write() backed by SilentConsole (no physical ProcessOutput):
    assert_commands_outcome(
        "silent-console-passes-physical-exclusion",
        &physical_only,
        &direct_console_program,
        &["run", "build"],
        None,
    );
    assert_commands_outcome(
        "silent-console-fails-semantic-exclusion",
        &exclude_console,
        &direct_console_program,
        &["build"],
        Some("behavior exclusion violated: service `Console`"),
    );
    assert_commands_outcome(
        "console-fails-parent-service-exclusion",
        &exclude_parent,
        &direct_console_program,
        &["build"],
        Some("behavior exclusion violated: service `OutputParent`"),
    );
    assert_commands_outcome(
        "uncalled-service-exclusion-imposes-nothing",
        &no_executed_ban,
        &direct_console_program,
        &["build"],
        None,
    );
}

/// Physical authority exclusions distinguish dormant bodies from selected
/// runtime callbacks (`SelectMachine`): a dormant foreign socket call passes
/// while a selected callback invoking the same socket rejects.
#[test]
fn physical_exclusions_distinguish_dormant_bodies_from_selected_callbacks() {
    let build_source = "use {omega}/language/core/process/external_binding.omg as native;\n\
use {omega}/language/core/memory/unsafe.omg as trust;\n\
use main.omg as app;\n\
machine build(builder: @mutable BuildPlan) {\n\
    builder.product = BuildProduct::Application { name: \"physical_callbacks\" };\n\
    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(builder);\n\
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
    Build::bind_native::<|app|::Transport::open>(builder, linux_x86_64, |native|::ForeignBinding::DllImport {\n\
        import: |native|::DllImport::ElfVersioned {\n\
            object: \"libc.so.6\",\n\
            symbol: \"socket\",\n\
            version: \"GLIBC_2.2.5\"\n\
        }\n\
    });\n\
    Build::exclude_physical_authority(builder, PhysicalAuthorityClass::HostNetworkStack);\n\
}\n";
    let template = "use {omega}/language/core/memory/unsafe.omg as trust;\n\
boundary trait Transport {\n\
    machine open(family: i32, kind: i32, protocol: i32) -> i32 reaches |trust|::ForeignCodeExecution;\n\
}\n\
data Callback = machine() reaches |trust|::ForeignCodeExecution invokes Transport;\n\
machine dormant_socket() reaches |trust|::ForeignCodeExecution invokes Transport { _ = Transport::open(2i32, 2i32, 0i32); }\n\
machine pure_cb() reaches |trust|::ForeignCodeExecution invokes Transport {}\n\
machine socket_cb() reaches |trust|::ForeignCodeExecution invokes Transport { _ = Transport::open(2i32, 2i32, 0i32); }\n\
machine run_cb(callback: Callback) reaches |trust|::ForeignCodeExecution invokes callback invokes Transport { invoke callback(); }\n\
machine main() reaches |trust|::ForeignCodeExecution invokes Transport {\n\
    let selected: Callback = SELECTED;\n\
    run_cb(selected);\n\
}\n";
    let arguments = ["build", "--target", "linux_x86_64", "build.omg"];

    project::stage_and_assert_omega_succeeds(
        "dormant-socket-ok",
        &[
            ("main.omg", &template.replace("SELECTED", "pure_cb")),
            ("build.omg", build_source),
        ],
        &arguments,
    );
    project::stage_and_assert_omega_refused(
        "selected-callback-socket-refused",
        &[
            ("main.omg", &template.replace("SELECTED", "socket_cb")),
            ("build.omg", build_source),
        ],
        &arguments,
        &["exercises excluded physical authority class HostNetworkStack"],
    );
}

/// Receiver-style `builder.exclude_service::<...>()` calls are parsed as ordinary
/// member calls and rejected semantically during Build compilation without relying
/// on a parser-level retired-spelling stub.
#[test]
fn receiver_style_service_exclusion_calls_are_rejected() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let host_target = host_profile.target_name();
    let program = "public boundary trait Console { machine write() reaches Console; }\n\
public boundary trait Log { machine log() reaches Log; }\n\
machine main() reaches none {}\n";

    for (case_name, exclusion_call) in [
        (
            "receiver-style-exclude-service-two-args",
            "    builder.exclude_service::<|app|::Console, |app|::Log>();",
        ),
        (
            "receiver-style-exclude-service-extra-arg",
            "    builder.exclude_service::<|app|::Console>(1);",
        ),
    ] {
        let build_source =
            exclusion_manifest("receiver_exclude_service", host_target, exclusion_call);
        let (passed, report) = execute(case_name, &build_source, program, &["build", "build.omg"]);
        assert!(
            !passed
                && !report.trim().is_empty()
                && !report.to_ascii_lowercase().contains("is retired")
                && report.contains("this call has no visible declaration in its source scope"),
            "{case_name}: {report}"
        );
    }
}
