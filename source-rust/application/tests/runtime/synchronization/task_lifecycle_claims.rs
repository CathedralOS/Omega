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
    let main_source = r#"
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
        &[("build.omg", &build), ("main.omg", main_source)],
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
    let main_source = r#"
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
        &[("build.omg", &build), ("main.omg", main_source)],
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
    let main_source = r#"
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
        &[("build.omg", &build), ("main.omg", main_source)],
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

fn check_psi(source: &str) -> (bool, String) {
    let project = project::stage("task-lifecycle-psi", &[("main.omg", source)]);
    let output = project::observe(
        project.path(),
        &["psi", "inspect", "--machine", "main", "main.omg"],
    );
    (
        output.status.success(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
    )
}

#[test]
fn task_pool_capacity_admits_distinct_pools_and_rejects_same_or_cyclic_pools() {
    let distinct_pools = r#"
use {omega}/language/core/concurrency/task.omg;
use {omega}/language/core/concurrency/synchronization.omg as sync;

data ChildJob {
    auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized;
}

machine leaf(x: u32) -> u32 reaches none {
    x +% 1u32
}

machine parent(job: ChildJob) -> u32
reaches |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let child: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |sync|::spawn::<u32, u32, leaf, |task|::ActivationStorage::Fixed>(job.auth, 41u32);
    let outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move child);
    transition outcome {
        |task|::TaskOutcome::Returned { value } -> value,
        |task|::TaskOutcome::Failed { .. } -> 0u32,
        |task|::TaskOutcome::Cancelled -> 0u32
    }
}

public machine main()
reaches |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let auth1: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 1u64);
    let auth2: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(2u64, 1u64);
    let job: ChildJob = ChildJob { auth: auth2 };
    let task: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, ChildJob, parent, |task|::ActivationStorage::Fixed>(auth1, move job);
    let _outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
}
"#;
    let (accepted, report) = check_psi(distinct_pools);
    assert!(
        accepted,
        "distinct parent/child pools should be admitted:\n{report}"
    );

    // Same-pool parent -> child wait exhausts finite worker-pool capacity.
    let same_pool = distinct_pools.replace("ChildJob { auth: auth2 }", "ChildJob { auth: auth1 }");
    let (accepted, report) = check_psi(&same_pool);
    assert!(
        !accepted && report.contains("exhaust the finite capacity"),
        "same-pool nested spawn/finish must report CapacityExhausted:\n{report}"
    );

    // Two-pool cycle: parent on auth1 awaits mid on auth2, which awaits leaf on auth1.
    let cyclic_pools = r#"
use {omega}/language/core/concurrency/task.omg;

data HopJob {
    next_auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized;
    return_auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized;
}

data LeafJob {
    auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized;
}

machine leaf(x: u32) -> u32 reaches none {
    x
}

machine mid(job: LeafJob) -> u32
reaches |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let t: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, leaf, |task|::ActivationStorage::Fixed>(job.auth, 1u32);
    let outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move t);
    transition outcome {
        |task|::TaskOutcome::Returned { value } -> value,
        |task|::TaskOutcome::Failed { .. } -> 0u32,
        |task|::TaskOutcome::Cancelled -> 0u32
    }
}

machine parent(job: HopJob) -> u32
reaches |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let inner: LeafJob = LeafJob { auth: job.return_auth };
    let t: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, LeafJob, mid, |task|::ActivationStorage::Fixed>(job.next_auth, move inner);
    let outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move t);
    transition outcome {
        |task|::TaskOutcome::Returned { value } -> value,
        |task|::TaskOutcome::Failed { .. } -> 0u32,
        |task|::TaskOutcome::Cancelled -> 0u32
    }
}

public machine main()
reaches |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let auth1: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 1u64);
    let auth2: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(2u64, 1u64);
    let hop: HopJob = HopJob { next_auth: auth2, return_auth: auth1 };
    let task: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, HopJob, parent, |task|::ActivationStorage::Fixed>(auth1, move hop);
    let _outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
}
"#;
    let (accepted, report) = check_psi(cyclic_pools);
    assert!(
        !accepted && report.contains("exhaust the finite capacity"),
        "two-pool cycle (auth1 -> auth2 -> auth1) must report CapacityExhausted:\n{report}"
    );
}

#[test]
fn task_circular_completion_and_lock_inversion_are_refused() {
    // Mutual completion cycle across distinct pools: task_a awaits task_b and task_b awaits task_a.
    let mutual_cycle = r#"
use {omega}/language/core/concurrency/task.omg;

data PairAuth {
    a: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized;
    b: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized;
}

machine task_a(pair: PairAuth) -> u32
reaches |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let next: PairAuth = PairAuth { a: pair.a, b: pair.b };
    let tb: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, PairAuth, task_b, |task|::ActivationStorage::Fixed>(pair.b, move next);
    let outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move tb);
    transition outcome {
        |task|::TaskOutcome::Returned { value } -> value,
        |task|::TaskOutcome::Failed { .. } -> 0u32,
        |task|::TaskOutcome::Cancelled -> 0u32
    }
}

machine task_b(pair: PairAuth) -> u32
reaches |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let next: PairAuth = PairAuth { a: pair.a, b: pair.b };
    let ta: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, PairAuth, task_a, |task|::ActivationStorage::Fixed>(pair.a, move next);
    let outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move ta);
    transition outcome {
        |task|::TaskOutcome::Returned { value } -> value,
        |task|::TaskOutcome::Failed { .. } -> 0u32,
        |task|::TaskOutcome::Cancelled -> 0u32
    }
}

public machine main()
reaches |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let auth_a: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 1u64);
    let auth_b: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(2u64, 1u64);
    let pair: PairAuth = PairAuth { a: auth_a, b: auth_b };
    let t: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, PairAuth, task_a, |task|::ActivationStorage::Fixed>(auth_a, move pair);
    let _outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move t);
}
"#;
    let (accepted, report) = check_psi(mutual_cycle);
    assert!(
        !accepted && report.contains("mutually dependent completion obligations"),
        "mutual task completion cycle must report CircularCompletion:\n{report}"
    );

    // Lock + TaskCompletion cycle: caller holds Guard(L) while finishing worker that acquires Lock(L).
    let lock_release_before_finish = r#"
use {omega}/language/core/concurrency/task.omg;
use {omega}/language/core/concurrency/synchronization.omg as sync;
use {omega}/language/core/concurrency/wait_wake.omg as ww;

data LockJob<'l> {
    lock: @'l |sync|::Lock<u64> in |sync|::Lock::Initialized<u64>;
}

machine lock_worker<'l>(job: LockJob<'l>) -> u64
reaches |ww|::WaitWake
blocks? {
    let guard: |sync|::Guard<'l, u64> in |sync|::Guard::Held<u64> =
        blocks? |sync|::acquire::<u64>(job.lock);
    let value: u64 = |sync|::protected_value::<u64>(@guard);
    |sync|::release::<u64>(move guard);
    value
}

machine run_with_lock<'l>(
    lock: @'l |sync|::Lock<u64> in |sync|::Lock::Initialized<u64>,
    auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized
)
reaches |ww|::WaitWake + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let job: LockJob<'l> = LockJob { lock: lock };
    let task: |task|::Task<u64> in |task|::Task::Live<u64> =
        blocks? |task|::TaskRuntime::start::<u64, LockJob<'l>, lock_worker, |task|::ActivationStorage::Fixed>(auth, move job);
    let guard: |sync|::Guard<'l, u64> in |sync|::Guard::Held<u64> =
        blocks? |sync|::acquire::<u64>(lock);
    // RELEASE_BEFORE_FINISH
    |sync|::release::<u64>(move guard);
    let _outcome: |task|::TaskOutcome<u64> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u64>(move task);
}

public machine main()
reaches |ww|::WaitWake + |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let lock: |sync|::Lock<u64> in |sync|::Lock::Initialized<u64> = |sync|::new_lock::<u64>(7u64);
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 1u64);
    suspends? blocks? run_with_lock(@lock, auth);
}
"#;
    let (accepted, report) = check_psi(lock_release_before_finish);
    assert!(
        accepted,
        "releasing Guard before TaskLifecycle::finish should be admitted:\n{report}"
    );

    let lock_held_across_finish = lock_release_before_finish.replace(
        "    // RELEASE_BEFORE_FINISH\n    |sync|::release::<u64>(move guard);\n    let _outcome: |task|::TaskOutcome<u64> =\n        suspends? blocks? |task|::TaskLifecycle::finish::<u64>(move task);",
        "    let _outcome: |task|::TaskOutcome<u64> =\n        suspends? blocks? |task|::TaskLifecycle::finish::<u64>(move task);\n    |sync|::release::<u64>(move guard);",
    );
    let (accepted, report) = check_psi(&lock_held_across_finish);
    assert!(
        !accepted && report.contains("mutually dependent completion obligations"),
        "holding Guard(L) across TaskLifecycle::finish when worker acquires Lock(L) must report CircularCompletion:\n{report}"
    );

    // try_start StartOutcome::Started.task preserves pool identity and rejects same-pool finish.
    let try_start_same_pool = r#"
use {omega}/language/core/concurrency/task.omg;

data ChildJob {
    auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized;
}

machine leaf(x: u32) -> u32 reaches none { x }

machine parent(job: ChildJob) -> u32
reaches |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let selected_outcome: u32 = match blocks? |task|::TaskRuntime::try_start::<u32, u32, leaf, |task|::ActivationStorage::Fixed>(job.auth, 1u32) {
        |task|::StartOutcome::Started { task } -> {
            let outcome: |task|::TaskOutcome<u32> =
                suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
            match outcome {
                |task|::TaskOutcome::Returned { value } -> value,
                |task|::TaskOutcome::Failed { .. } -> 0u32,
                |task|::TaskOutcome::Cancelled -> 0u32
            }
        },
        |task|::StartOutcome::Rejected { .. } -> 0u32
    };
    selected_outcome
}

public machine main()
reaches |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 1u64);
    let job: ChildJob = ChildJob { auth: auth };
    let task: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, ChildJob, parent, |task|::ActivationStorage::Fixed>(auth, move job);
    let _outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
}
"#;
    let (accepted, report) = check_psi(try_start_same_pool);
    assert!(
        !accepted && report.contains("exhaust the finite capacity"),
        "try_start Started.task on the same pool must report CapacityExhausted:\n{report}"
    );
}

#[test]
fn task_worker_trap_settlement_and_diverging_worker_progress_rules() {
    // A worker trapping without holding concrete sync tokens settles via TaskOutcome::Failed.
    let trapping_worker = r#"
use {omega}/language/core/concurrency/task.omg;

machine trap_worker(x: u32) -> u32
reaches none
crashes? Trap {
    transition x == 0u32 {
        true -> { crash Trap; },
        false -> x
    }
}

public machine main()
reaches |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 1u64);
    let task: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, trap_worker, |task|::ActivationStorage::Fixed>(auth, 0u32);
    let _outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
}
"#;
    let (accepted, report) = check_psi(trapping_worker);
    assert!(
        accepted,
        "trapping worker without held sync tokens should settle cleanly:\n{report}"
    );

    // A worker holding a concrete Guard across a recoverable Trap is still refused with TokenCrash.
    let guard_trap_worker = r#"
use {omega}/language/core/concurrency/task.omg;
use {omega}/language/core/concurrency/synchronization.omg as sync;
use {omega}/language/core/concurrency/wait_wake.omg as ww;

machine may_trap(v: u64) -> u64
reaches none
crashes? Trap {
    transition v == 0u64 {
        true -> { crash Trap; },
        false -> v
    }
}

machine bad_worker(x: u64) -> u64
reaches |ww|::WaitWake
blocks? crashes? Trap {
    let lock: |sync|::Lock<u64> in |sync|::Lock::Initialized<u64> = |sync|::new_lock::<u64>(x);
    let guard: |sync|::Guard<u64> in |sync|::Guard::Held<u64> = blocks? |sync|::acquire::<u64>(@lock);
    let v: u64 = may_trap(|sync|::protected_value::<u64>(@guard));
    |sync|::release::<u64>(move guard);
    v
}

public machine main()
reaches |ww|::WaitWake + |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 1u64);
    let task: |task|::Task<u64> in |task|::Task::Live<u64> =
        blocks? |task|::TaskRuntime::start::<u64, u64, bad_worker, |task|::ActivationStorage::Fixed>(auth, 0u64);
    let _outcome: |task|::TaskOutcome<u64> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u64>(move task);
}
"#;
    let (accepted, report) = check_psi(guard_trap_worker);
    assert!(
        !accepted && report.contains("recoverable crash can strand"),
        "worker trapping while holding Guard must report TokenCrash:\n{report}"
    );

    // An awaited worker with an unranked terminates? back-edge can hang finish forever.
    let diverging_worker = r#"
use {omega}/language/core/concurrency/task.omg;

machine spin(n: u32) -> u32
reaches none
terminates? {
    transition n == 0u32 {
        true -> done(),
        false -> spin(n)
    }

    machine done() -> u32 { 0u32 }
}

public machine main()
reaches |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 1u64);
    let task: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, spin, |task|::ActivationStorage::Fixed>(auth, 1u32);
    let _outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
}
"#;
    let (accepted, report) = check_psi(diverging_worker);
    assert!(
        !accepted && report.contains("unranked terminates? back-edge"),
        "diverging worker with unranked terminates? back-edge must be refused:\n{report}"
    );

    // Ranked worker twin is admitted.
    let ranked_worker = r#"
use {omega}/language/core/concurrency/task.omg;

machine countdown(n: u32) -> u32
reaches none
terminates by n {
    transition n == 0u32 {
        true -> done(),
        false -> countdown(n -% 1u32)
    }

    machine done() -> u32 { 0u32 }
}

public machine main()
reaches |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 1u64);
    let task: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, countdown, |task|::ActivationStorage::Fixed>(auth, 3u32);
    let _outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
}
"#;
    let (accepted, report) = check_psi(ranked_worker);
    assert!(
        accepted,
        "ranked terminating worker should be admitted:\n{report}"
    );
}

#[test]
fn task_runtime_start_and_activation_step_fixed_delegate_effects_from_worker() {
    let target = host_target_name();
    let build = task_runtime_build_file(true);

    // 1. Pure worker on `TaskRuntime::start`: caller omits `crashes? Abort` and runs on Psi + native.
    let pure_start_main = r#"
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/concurrency/task.omg;

machine pure_worker(x: u32) -> u32 reaches none {
    x *% 2u32 +% 1u32
}

public machine main()
reaches |process_exit|::ProcessExit + |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap {
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 41u64);
    let task: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, pure_worker, |task|::ActivationStorage::Fixed>(auth, 20u32);
    let outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
    let code: i32 = match outcome {
        |task|::TaskOutcome::Returned { value } -> match value == 41u32 {
            true -> 41i32,
            false -> 1i32
        },
        _ -> 2i32
    };
    |process_exit|::ProcessExit::exit_process(code);
}
"#;
    let project_pure = project::stage(
        "task-start-pure-no-abort",
        &[("build.omg", &build), ("main.omg", pure_start_main)],
    );
    let psi_pure = project::observe(
        project_pure.path(),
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
        psi_pure.status.code(),
        Some(41),
        "Psi failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi_pure.stdout),
        String::from_utf8_lossy(&psi_pure.stderr)
    );
    let native_pure = project::build_and_run(
        project_pure.path(),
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
        native_pure.status.code(),
        Some(41),
        "Native failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&native_pure.stdout),
        String::from_utf8_lossy(&native_pure.stderr)
    );

    // 2. Aborting worker on `TaskRuntime::start`: caller omitting `crashes? Abort` is refused.
    let abort_start_missing = r#"
use {omega}/language/core/concurrency/task.omg;

machine aborting_worker(x: u32) -> u32 reaches none crashes? Abort {
    crash Abort;
}

public machine main()
reaches |task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle
invokes |task|::TaskRuntimeAuthorityIssuer
invokes |task|::TaskRuntime
invokes |task|::TaskLifecycle
suspends? blocks? crashes? Trap {
    let auth: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeAuthorityIssuer::authorize(1u64, 41u64);
    let task: |task|::Task<u32> in |task|::Task::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, aborting_worker, |task|::ActivationStorage::Fixed>(auth, 20u32);
    let _outcome: |task|::TaskOutcome<u32> =
        suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);
}
"#;
    let project_abort_missing = project::stage(
        "task-start-abort-missing",
        &[("build.omg", &build), ("main.omg", abort_start_missing)],
    );
    let check_abort_missing = project::observe(
        project_abort_missing.path(),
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
    let abort_missing_stderr = String::from_utf8_lossy(&check_abort_missing.stderr);
    assert!(
        !check_abort_missing.status.success() && abort_missing_stderr.contains("Abort"),
        "TaskRuntime::start with aborting_worker must be refused when caller omits `crashes? Abort`:\n{abort_missing_stderr}"
    );

    // 3. Pure worker on `activation::step_fixed`: caller omits `blocks?`,
    // `crashes? Abort`, and `terminates?` — runs cleanly on Psi + native!
    let step_fixed_pure = r#"
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/task.omg;

machine pure_worker(x: u32) -> u32 reaches none {
    x +% 19u32
}

machine fail_step() -> |never|::Never
reaches none
crashes? Trap {
    crash Trap;
}

machine run_step<'back>(
    stack: @'back mutable [u8]
) -> u32
reaches none
crashes? Trap {
    let ready: |activation|::ReadyActivation<'back, u32, u32, pure_worker, |task|::ActivationStorage::Fixed> = match |activation|::prepare::<u32, u32, pure_worker, |task|::ActivationStorage::Fixed>(22u32, stack) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail_step()
    };
    let outcome: u32 = match |activation|::step_fixed::<u32, u32, pure_worker>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> value,
        |activation|::ActivationStep::Parked { .. } -> fail_step()
    };
    outcome
}

public machine main()
reaches |process_exit|::ProcessExit
crashes? Trap {
    mutable stack: [u8; 65536];
    let value: u32 = run_step(@mutable stack[..]);
    let code: i32 = match value == 41u32 {
        true -> 41i32,
        false -> 1i32
    };
    |process_exit|::ProcessExit::exit_process(code);
}
"#;
    let project_step_pure = project::stage(
        "step-fixed-pure-delegation",
        &[("build.omg", &build), ("main.omg", step_fixed_pure)],
    );
    let psi_step = project::observe(
        project_step_pure.path(),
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
        psi_step.status.code(),
        Some(41),
        "step_fixed pure Psi failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi_step.stdout),
        String::from_utf8_lossy(&psi_step.stderr)
    );
    let native_step = project::build_and_run(
        project_step_pure.path(),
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
        native_step.status.code(),
        Some(41),
        "step_fixed pure Native failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&native_step.stdout),
        String::from_utf8_lossy(&native_step.stderr)
    );

    // 4. Aborting worker on `activation::step_fixed`: caller omitting `crashes? Abort` is refused.
    let step_fixed_abort_missing = step_fixed_pure.replace(
        "machine pure_worker(x: u32) -> u32 reaches none {\n    x +% 19u32\n}",
        "machine pure_worker(x: u32) -> u32 reaches none crashes? Abort {\n    crash Abort;\n}",
    );
    let project_step_abort = project::stage(
        "step-fixed-abort-missing",
        &[
            ("build.omg", &build),
            ("main.omg", &step_fixed_abort_missing),
        ],
    );
    let check_step_abort = project::observe(
        project_step_abort.path(),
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
    let step_abort_stderr = String::from_utf8_lossy(&check_step_abort.stderr);
    assert!(
        !check_step_abort.status.success() && step_abort_stderr.contains("Abort"),
        "activation::step_fixed with aborting worker must be refused when caller omits `crashes? Abort`:\n{step_abort_stderr}"
    );
}
