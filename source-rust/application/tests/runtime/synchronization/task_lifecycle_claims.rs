// End-to-end tests verifying that `TaskLifecycle` and `TaskRuntime` enforce
// issued membership claims, explicit runtime authority, and selected providers
// across `--check`, Psi, and native execution.

#[path = "../../support/project.rs"]
mod project;

fn check(source: &str) -> (bool, String) {
    let project = project::stage("task-lifecycle-claim", &[("main.omg", source)]);
    let output = project::observe(project.path(), &["--check", "main.omg"]);
    (
        output.status.success(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
    )
}

const FORWARD: &str = r#"
use {omega}/language/core/types/option.omg;
use {omega}/language/core/concurrency/task.omg;
machine complete(task: |task|::Task<u32> in |task|::Task::Live<u32>) -> |task|::TaskOutcome<u32>
reaches |task|::TaskLifecycle invokes |task|::TaskLifecycle suspends? blocks? {
    |task|::TaskLifecycle::request_cancel::<u32>(@task);
    suspends? blocks? |task|::TaskLifecycle::finish::<u32>(task)
}
machine main() {}
"#;

#[test]
fn runtime_authorization_only_traps_on_invalid_ids() {
    let valid = r#"use {omega}/language/core/concurrency/task.omg;
public machine get(runtime: u64, context: u64) -> |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized
    reaches |task|::TaskRuntimeAuthorityIssuer
    invokes |task|::TaskRuntimeAuthorityIssuer
    requires runtime != 0u64, context != 0u64 {
    |task|::TaskRuntimeAuthorityIssuer::authorize(runtime, context)
}
machine main() {}"#;
    let (accepted, report) = check(valid);
    assert!(accepted, "{report}");
    for arguments in ["0u64, context", "runtime, 0u64"] {
        let invalid = valid.replace(
            "authorize(runtime, context)",
            &format!("authorize({arguments})"),
        );
        let (accepted, report) = check(&invalid);
        assert!(
            !accepted && report.contains("uncovered Trap crash"),
            "{report}"
        );
    }
}

#[test]
fn an_issued_task_can_be_borrowed_then_consumed_by_its_lifecycle() {
    let (accepted, report) = check(FORWARD);
    assert!(accepted, "{report}");
}

#[test]
fn matching_task_fields_do_not_supply_an_activation() {
    let forged = FORWARD
        .replace("task: |task|::Task<u32> in |task|::Task::Live<u32>", "")
        .replace(
            "    |task|::TaskLifecycle::request_cancel",
            "    let task: |task|::Task<u32> = |task|::Task { provider: 1, activation: 7, outcome: |option|::Optional::None };\n    |task|::TaskLifecycle::request_cancel",
        );
    // Check both operations independently. A failure at request_cancel must
    // not hide a finish that still accepts manufactured claim fields.
    for source in [
        forged.clone(),
        forged.replace(
            "    |task|::TaskLifecycle::request_cancel::<u32>(@task);",
            "",
        ),
    ] {
        let (accepted, report) = check(&source);
        assert!(!accepted && report.contains("Task::Live"), "{report}");
        assert!(!report.contains("defect of the checker"), "{report}");
    }
}

#[test]
fn a_numeric_task_cannot_issue_its_own_membership() {
    let (accepted, report) = check(
        r#"
use {omega}/language/core/types/option.omg;
use {omega}/language/core/concurrency/task.omg;
machine mint() -> |task|::Task<u32> in |task|::Task::Live<u32> {
    let task: |task|::Task<u32> = |task|::Task { provider: 1, activation: 2, outcome: |option|::Optional::None };
    task as +Live<u32>
}
machine main() {}
"#,
    );
    assert!(
        !accepted
            && (report.contains("authorized issuer route")
                || report.contains("establishment routes")),
        "{report}"
    );
}

#[test]
fn a_same_spelled_machine_accepts_its_own_argument() {
    let (accepted, report) = check(
        r#"
use {omega}/language/core/concurrency/task.omg;
data Token { id: u32; }
machine finish(token: Token) -> u32 { token.id }
machine main() {}
"#,
    );
    assert!(accepted, "{report}");
}

#[test]
fn a_generic_result_checks_the_claim_on_its_exact_payload() {
    let source = r#"
data Claim<T> { number: u64; }
domain<T> Claim<T>::Issued<T>;
data Outcome<T> { case Started(claim: Claim<T> in Issued<T>); case Rejected; }
boundary trait Producer { machine start<T>() -> Outcome<T> reaches none; }
machine select(witness: Claim<u32> in Claim::Issued<u32>) -> Outcome<u32> {
    Outcome::Started { claim: witness }
}
machine main() {}
"#;
    let (accepted, report) = check(source);
    assert!(accepted, "{report}");
    let (accepted, report) = check(&source.replace(
        "witness: Claim<u32> in Claim::Issued<u32>",
        "witness: Claim<u32>",
    ));
    assert!(!accepted && report.contains("Claim::Issued"), "{report}");
}

fn host_target_name() -> &'static str {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        "macos_arm64"
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        "macos_x86_64"
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        "linux_arm64"
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        "linux_x86_64"
    } else if cfg!(all(target_os = "windows", target_arch = "aarch64")) {
        "windows_arm64"
    } else if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        "windows_x86_64"
    } else {
        panic!("unsupported host target")
    }
}

fn task_runtime_build_file(select_runtime: bool) -> String {
    let target = host_target_name();
    let system_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../source/library/system")
        .canonicalize()
        .expect("bundled system library path");
    let system_location = project::omega_path_literal(&system_path);
    let runtime_selection = if select_runtime {
        format!(
            "    Build::select_provider::<|task|::TaskRuntime, |task_scheduler|::FixedTaskRuntime>(plan, {target});\n"
        )
    } else {
        String::new()
    };
    format!(
        r#"
use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{omega}}/language/core/concurrency/task.omg;
use {{omega}}/language/core/concurrency/task_scheduler.omg as task_scheduler;

machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "task_runtime_probe" }};
    let standard: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{system_location}" }});
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(plan)];
    _ = |dependency|::add(plan, standard, @allowed[..]);
    Build::select_provider::<|task|::TaskRuntimeAuthorityIssuer, |task_scheduler|::CheckedTaskRuntimeAuthorityIssuer>(plan, {target});
{runtime_selection}    Build::select_provider::<|task|::TaskLifecycle, |task_scheduler|::FixedTaskLifecycle>(plan, {target});
    Build::bind(plan, {target}::ProgramEntry, |app|::main);
}}
"#
    )
}

#[test]
fn selected_task_runtime_provider_runs_fixed_activation_with_explicit_authority() {
    let target = host_target_name();
    let build = task_runtime_build_file(true);
    let main = r#"
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/concurrency/task.omg;

machine worker(x: u32) -> u32 reaches none {
    x *% 2u32 +% 1u32
}

public machine main()
reaches |process_exit|::ProcessExit + |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 41u64);
    let first_task: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, worker, |task|::ActivationStorage::Fixed>(auth, 20u32);
    |task|::TaskLifecycle::request_cancel::<u32>(@first_task);
    let first_outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move first_task);
    let second_value: u32 = match blocks? |task|::TaskRuntime::try_start::<u32, u32, worker, |task|::ActivationStorage::Fixed>(auth, 10u32) {
        |task|::StartOutcome::Started { task } -> {
            let second_outcome: |task|::TaskOutcome<u32> =
                suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
            match second_outcome {
                |task|::TaskOutcome::Returned { value } -> value,
                |task|::TaskOutcome::Failed { .. } -> 0u32,
                |task|::TaskOutcome::Cancelled -> 0u32
            }
        },
        |task|::StartOutcome::Rejected { .. } -> 0u32
    };
    let split_unconsumed: u32 = match blocks? |task|::TaskRuntime::try_start::<u32, u32, worker, |task|::ActivationStorage::Split>(auth, 7u32) {
        |task|::StartOutcome::Started { task } -> {
            let _ignored: |task|::TaskOutcome<u32> = suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
            0u32
        },
        |task|::StartOutcome::Rejected { arguments, reason } -> arguments
    };
    let code: i32 = match first_outcome {
        |task|::TaskOutcome::Returned { value } -> match value == 41u32 && second_value == 21u32 && split_unconsumed == 7u32 {
            true -> 41i32,
            false -> 1i32
        },
        |task|::TaskOutcome::Failed { .. } -> 2i32,
        |task|::TaskOutcome::Cancelled -> 3i32
    };
    |process_exit|::ProcessExit::exit_process(code);
}
"#;
    let project = project::stage(
        "task-runtime-selected-provider",
        &[("build.omg", &build), ("main.omg", main)],
    );
    let psi = project::observe(
        project.path(),
        &[
            "run",
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert_eq!(
        psi.status.code(),
        Some(41),
        "Psi failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr)
    );
    let native = project::build_and_run(
        project.path(),
        &[
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert_eq!(
        native.status.code(),
        Some(41),
        "native failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr)
    );
}

#[test]
fn selected_task_runtime_provider_works_when_only_start_is_reached() {
    let target = host_target_name();
    let build = task_runtime_build_file(true);
    let main = r#"
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/concurrency/task.omg;

machine worker(x: u32) -> u32 reaches none {
    x +% 5u32
}

public machine main()
reaches |process_exit|::ProcessExit + |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(2u64, 9u64);
    let task: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, worker, |task|::ActivationStorage::Fixed>(auth, 36u32);
    let outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
    let code: i32 = match outcome {
        |task|::TaskOutcome::Returned { value } -> match value == 41u32 {
            true -> 41i32,
            false -> 1i32
        },
        |task|::TaskOutcome::Failed { .. } -> 2i32,
        |task|::TaskOutcome::Cancelled -> 3i32
    };
    |process_exit|::ProcessExit::exit_process(code);
}
"#;
    let project = project::stage(
        "task-runtime-start-only",
        &[("build.omg", &build), ("main.omg", main)],
    );
    let psi = project::observe(
        project.path(),
        &[
            "run",
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert_eq!(
        psi.status.code(),
        Some(41),
        "Psi failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr)
    );
    let native = project::build_and_run(
        project.path(),
        &[
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert_eq!(
        native.status.code(),
        Some(41),
        "native failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr)
    );
}

#[test]
fn task_runtime_authority_cannot_be_forged_outside_authorized_issuer() {
    let (accepted, report) = check(
        r#"
use {omega}/language/core/concurrency/task.omg;
machine forge() -> |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized {
    let auth: |task|::TaskRuntimeAuthority = |task|::TaskRuntimeAuthority { runtime: 1u64, context: 2u64 };
    auth as +Authorized
}
machine main() {}
"#,
    );
    assert!(
        !accepted
            && (report.contains("authorized issuer route")
                || report.contains("establishment routes")),
        "{report}"
    );
}

#[test]
fn task_runtime_launch_requires_explicit_authorized_authority() {
    for (entry, outcome) in [
        ("start", "Task<u32>"),
        ("try_start", "StartOutcome<u32, u32>"),
    ] {
        let unqualified = format!(
            r#"
use {{omega}}/language/core/concurrency/task.omg;
machine worker(x: u32) -> u32 reaches none {{ x }}
machine launch(auth: |task|::TaskRuntimeAuthority) -> |task|::{outcome}
reaches |task|::TaskRuntime invokes |task|::TaskRuntime blocks? crashes? Trap crashes? Abort {{
    blocks? |task|::TaskRuntime::{entry}::<u32, u32, worker, |task|::ActivationStorage::Fixed>(auth, 1u32)
}}
machine main() {{}}
"#
        );
        let (accepted, report) = check(&unqualified);
        assert!(
            !accepted && report.contains("TaskRuntimeAuthority::Authorized"),
            "{entry} unqualified authority: {report}"
        );
    }
}

#[test]
fn task_runtime_launch_without_selected_provider_is_refused() {
    let target = host_target_name();
    let build = task_runtime_build_file(false);
    let main = r#"
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/concurrency/task.omg;

machine worker(x: u32) -> u32 reaches none { x }

public machine main()
reaches |process_exit|::ProcessExit + |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 1u64);
    let task: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, worker, |task|::ActivationStorage::Fixed>(auth, 1u32);
    let _outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
    |process_exit|::ProcessExit::exit_process(0i32);
}
"#;
    let project = project::stage(
        "task-runtime-missing-provider",
        &[("build.omg", &build), ("main.omg", main)],
    );
    let psi = project::observe(
        project.path(),
        &[
            "run",
            "--target",
            target,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr)
    );
    assert!(
        !psi.status.success() && report.contains("TaskRuntime"),
        "missing TaskRuntime provider should be refused:\n{report}"
    );
}
