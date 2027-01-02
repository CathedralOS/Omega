// End-to-end tests verifying that `TaskLifecycle` and `TaskRuntime` enforce
// issued membership claims, explicit runtime authority, and selected providers
// across `--check`, Psi, and native execution.

#[path = "../../support/project.rs"]
mod project;

const AUTHORIZED_TYPE: &str =
    "|task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized";
const FULL_TASK_EFFECTS: &str = "suspends? blocks? crashes? Trap crashes? Abort";
const TASK_WORKER_CLAUSES: &str = "reaches |task|::TaskRuntime + |task|::TaskLifecycle\n\
invokes |task|::TaskRuntime\n\
invokes |task|::TaskLifecycle\n\
suspends? blocks? crashes? Trap crashes? Abort";
const UNWRAP_U32_OUTCOME: &str = "transition outcome {\n\
        |task|::TaskOutcome::Returned { value } -> value,\n\
        |task|::TaskOutcome::Failed { .. } -> 0u32,\n\
        |task|::TaskOutcome::Cancelled -> 0u32\n\
    }";

fn check(source: &str) -> (bool, String) {
    let scratch_directory = project::stage("task-lifecycle-claim", &[("main.omg", source)]);
    let output = project::observe(scratch_directory.path(), &["--check", "main.omg"]);
    (output.status.success(), project::combined_output(&output))
}

fn check_psi(source: &str) -> (bool, String) {
    let scratch_directory = project::stage("task-lifecycle-psi", &[("main.omg", source)]);
    let output = project::observe(
        scratch_directory.path(),
        &["psi", "inspect", "--machine", "main", "main.omg"],
    );
    (output.status.success(), project::combined_output(&output))
}

fn assert_psi_accepted(source: &str, context: &str) {
    let (accepted, report) = check_psi(source);
    assert!(accepted, "{context}:\n{report}");
}

fn assert_psi_refused(source: &str, expected_fragment: &str, context: &str) {
    let (accepted, report) = check_psi(source);
    assert!(
        !accepted && report.contains(expected_fragment),
        "{context}:\n{report}"
    );
}

fn authorize_binding(binding_name: &str, runtime_id: u64, context_id: u64) -> String {
    format!(
        "    let {binding_name}: {AUTHORIZED_TYPE} = |task|::TaskRuntimeAuthorityIssuer::authorize({runtime_id}u64, {context_id}u64);"
    )
}

fn start_and_finish(
    result_type: &str,
    argument_type: &str,
    worker_name: &str,
    authority_expr: &str,
    argument_expr: &str,
    outcome_binding: &str,
) -> String {
    format!(
        "    let task: |task|::Task<{result_type}> in |task|::Task::Live<{result_type}> = \
         blocks? |task|::TaskRuntime::start::<{result_type}, {argument_type}, {worker_name}, |task|::ActivationStorage::Fixed>({authority_expr}, {argument_expr});\n\
         \x20   let {outcome_binding}: |task|::TaskOutcome<{result_type}> = \
         suspends? blocks? |task|::TaskLifecycle::finish::<{result_type}>(move task);"
    )
}

fn task_runtime_build_manifest(select_runtime: bool) -> String {
    let target_name = project::host_target_name();
    let system_path = project::library_root_directory()
        .join("system")
        .canonicalize()
        .expect("bundled system library path");
    let system_location = project::omega_path_literal(&system_path);
    let scheduler = project::package_dependency("plan", "task-scheduler");
    let runtime_selection = if select_runtime {
        format!(
            "    Build::select_provider::<|task|::TaskRuntime, |task_scheduler|::FixedTaskRuntime>(plan, {target_name});\n"
        )
    } else {
        String::new()
    };
    format!(
        "use main.omg as app;\n\
         use {{omega}}/build/dependency.omg;\n\
         use {{omega}}/language/core/process/process_exit.omg;\n\
         use {{omega}}/language/core/concurrency/task.omg;\n\
         use {{task_scheduler}}/task_scheduler.omg;\n\
         machine build(plan: @mutable BuildPlan) {{\n\
         \x20   plan.product = BuildProduct::Application {{ name: \"task_runtime_probe\" }};\n\
         {scheduler}\n\
         \x20   let standard: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"{system_location}\" }});\n\
         \x20   let allowed: [BoundaryServiceReference; 1] = [Build::service::<|process_exit|::ProcessExit>(plan)];\n\
         \x20   _ = |dependency|::add(plan, standard, @allowed[..]);\n\
         \x20   Build::select_provider::<|task|::TaskRuntimeAuthorityIssuer, |task_scheduler|::CheckedTaskRuntimeAuthorityIssuer>(plan, {target_name});\n\
         {runtime_selection}\
         \x20   Build::select_provider::<|task|::TaskLifecycle, |task_scheduler|::FixedTaskLifecycle>(plan, {target_name});\n\
         \x20   Build::bind(plan, {target_name}::ProgramEntry, |app|::main);\n\
         }}\n"
    )
}

fn assert_psi_and_native_exit(
    directory_prefix: &str,
    build_manifest: &str,
    main_source: &str,
    expected_exit_code: i32,
    context: &str,
) {
    let target_name = project::host_target_name();
    let scratch_directory = project::stage(
        directory_prefix,
        &[("build.omg", build_manifest), ("main.omg", main_source)],
    );
    let build_input_arguments = [
        "--target",
        target_name,
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "build.omg",
    ];
    let mut run_arguments = vec!["run"];
    run_arguments.extend_from_slice(&build_input_arguments);
    let psi_output = project::observe(scratch_directory.path(), &run_arguments);
    assert_eq!(
        psi_output.status.code(),
        Some(expected_exit_code),
        "{context} Psi failed:\n{}",
        project::combined_output(&psi_output)
    );
    let native_output = project::build_and_run(scratch_directory.path(), &build_input_arguments);
    assert_eq!(
        native_output.status.code(),
        Some(expected_exit_code),
        "{context} native failed:\n{}",
        project::combined_output(&native_output)
    );
}

fn assert_staged_run_refused(
    directory_prefix: &str,
    build_manifest: &str,
    main_source: &str,
    expected_fragment: &str,
    context: &str,
) {
    let target_name = project::host_target_name();
    let scratch_directory = project::stage(
        directory_prefix,
        &[("build.omg", build_manifest), ("main.omg", main_source)],
    );
    let output = project::observe(
        scratch_directory.path(),
        &[
            "run",
            "--target",
            target_name,
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    project::assert_output_refused(&output, &[expected_fragment], context);
}

fn task_main_program(
    extra_imports: &str,
    declarations: &str,
    extra_reaches: &str,
    effects: &str,
    body: &str,
) -> String {
    format!(
        "use {{omega}}/language/core/concurrency/task.omg;\n\
         {extra_imports}\n\
         {declarations}\n\
         public machine main()\n\
         reaches {extra_reaches}|task|::TaskRuntimeAuthorityIssuer + |task|::TaskRuntime + |task|::TaskLifecycle\n\
         invokes |task|::TaskRuntimeAuthorityIssuer\n\
         invokes |task|::TaskRuntime\n\
         invokes |task|::TaskLifecycle\n\
         {effects} {{\n\
         {body}\n\
         }}\n"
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
    let valid_source = format!(
        "use {{omega}}/language/core/concurrency/task.omg;\n\
         public machine get(runtime: u64, context: u64) -> {AUTHORIZED_TYPE}\n\
             reaches |task|::TaskRuntimeAuthorityIssuer\n\
             invokes |task|::TaskRuntimeAuthorityIssuer\n\
             requires runtime != 0u64, context != 0u64 {{\n\
             |task|::TaskRuntimeAuthorityIssuer::authorize(runtime, context)\n\
         }}\n\
         machine main() {{}}"
    );
    let (accepted, report) = check(&valid_source);
    assert!(accepted, "{report}");
    for arguments in ["0u64, context", "runtime, 0u64"] {
        let invalid = valid_source.replace(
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
        "use {omega}/language/core/types/option.omg;\n\
         use {omega}/language/core/concurrency/task.omg;\n\
         machine mint() -> |task|::Task<u32> in |task|::Task::Live<u32> {\n\
             let task: |task|::Task<u32> = |task|::Task { provider: 1, activation: 2, outcome: |option|::Optional::None };\n\
             task as +Live<u32>\n\
         }\n\
         machine main() {}\n",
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
        "use {omega}/language/core/concurrency/task.omg;\n\
         data Token { id: u32; }\n\
         machine finish(token: Token) -> u32 { token.id }\n\
         machine main() {}\n",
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
machine select(witness: Claim<u32> in Claim::Issued<u32>) -> Outcome<u32> { Outcome::Started { claim: witness } }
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

#[test]
fn selected_task_runtime_provider_runs_fixed_activation_with_explicit_authority() {
    let build_manifest = task_runtime_build_manifest(true);
    let main_source = task_main_program(
        "use {omega}/language/core/process/process_exit.omg;",
        "machine worker(x: u32) -> u32 reaches none { x *% 2u32 +% 1u32 }",
        "|process_exit|::ProcessExit + ",
        FULL_TASK_EFFECTS,
        &format!(
            "{}\n\
             \x20   let first_task: |task|::Task<u32> in |task|::Task::Live<u32> = blocks? |task|::TaskRuntime::start::<u32, u32, worker, |task|::ActivationStorage::Fixed>(auth, 20u32);\n\
             \x20   |task|::TaskLifecycle::request_cancel::<u32>(@first_task);\n\
             \x20   let first_outcome: |task|::TaskOutcome<u32> = suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move first_task);\n\
             \x20   let second_value: u32 = match blocks? |task|::TaskRuntime::try_start::<u32, u32, worker, |task|::ActivationStorage::Fixed>(auth, 10u32) {{\n\
             \x20       |task|::StartOutcome::Started {{ task }} -> {{\n\
             \x20           let outcome: |task|::TaskOutcome<u32> = suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);\n\
             \x20           match outcome {{ |task|::TaskOutcome::Returned {{ value }} -> value, |task|::TaskOutcome::Failed {{ .. }} -> 0u32, |task|::TaskOutcome::Cancelled -> 0u32 }}\n\
             \x20       }},\n\
             \x20       |task|::StartOutcome::Rejected {{ .. }} -> 0u32\n\
             \x20   }};\n\
             \x20   let split_unconsumed: u32 = match blocks? |task|::TaskRuntime::try_start::<u32, u32, worker, |task|::ActivationStorage::Split>(auth, 7u32) {{\n\
             \x20       |task|::StartOutcome::Started {{ task }} -> {{ let _ignored: |task|::TaskOutcome<u32> = suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task); 0u32 }},\n\
             \x20       |task|::StartOutcome::Rejected {{ arguments, reason }} -> arguments\n\
             \x20   }};\n\
             \x20   let code: i32 = match first_outcome {{\n\
             \x20       |task|::TaskOutcome::Returned {{ value }} -> match value == 41u32 && second_value == 21u32 && split_unconsumed == 7u32 {{ true -> 41i32, false -> 1i32 }},\n\
             \x20       |task|::TaskOutcome::Failed {{ .. }} -> 2i32,\n\
             \x20       |task|::TaskOutcome::Cancelled -> 3i32\n\
             \x20   }};\n\
             \x20   |process_exit|::ProcessExit::exit_process(code);",
            authorize_binding("auth", 1, 41),
        ),
    );
    assert_psi_and_native_exit(
        "task-runtime-selected-provider",
        &build_manifest,
        &main_source,
        41,
        "selected task runtime provider",
    );
}

#[test]
fn selected_task_runtime_provider_works_when_only_start_is_reached() {
    let build_manifest = task_runtime_build_manifest(true);
    let main_source = task_main_program(
        "use {omega}/language/core/process/process_exit.omg;",
        "machine worker(x: u32) -> u32 reaches none { x +% 5u32 }",
        "|process_exit|::ProcessExit + ",
        FULL_TASK_EFFECTS,
        &format!(
            "{}\n{}\n\
             \x20   let code: i32 = match outcome {{\n\
             \x20       |task|::TaskOutcome::Returned {{ value }} -> match value == 41u32 {{ true -> 41i32, false -> 1i32 }},\n\
             \x20       |task|::TaskOutcome::Failed {{ .. }} -> 2i32,\n\
             \x20       |task|::TaskOutcome::Cancelled -> 3i32\n\
             \x20   }};\n\
             \x20   |process_exit|::ProcessExit::exit_process(code);",
            authorize_binding("auth", 2, 9),
            start_and_finish("u32", "u32", "worker", "auth", "36u32", "outcome"),
        ),
    );
    assert_psi_and_native_exit(
        "task-runtime-start-only",
        &build_manifest,
        &main_source,
        41,
        "start-only task runtime provider",
    );
}

#[test]
fn task_runtime_authority_cannot_be_forged_outside_authorized_issuer() {
    let (accepted, report) = check(&format!(
        "use {{omega}}/language/core/concurrency/task.omg;\n\
         machine forge() -> {AUTHORIZED_TYPE} {{\n\
             let auth: |task|::TaskRuntimeAuthority = |task|::TaskRuntimeAuthority {{ runtime: 1u64, context: 2u64 }};\n\
             auth as +Authorized\n\
         }}\n\
         machine main() {{}}\n"
    ));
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
            "use {{omega}}/language/core/concurrency/task.omg;\n\
             machine worker(x: u32) -> u32 reaches none {{ x }}\n\
             machine launch(auth: |task|::TaskRuntimeAuthority) -> |task|::{outcome}\n\
             reaches |task|::TaskRuntime invokes |task|::TaskRuntime blocks? crashes? Trap crashes? Abort {{\n\
                 blocks? |task|::TaskRuntime::{entry}::<u32, u32, worker, |task|::ActivationStorage::Fixed>(auth, 1u32)\n\
             }}\n\
             machine main() {{}}\n"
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
    let build_manifest = task_runtime_build_manifest(false);
    let main_source = task_main_program(
        "use {omega}/language/core/process/process_exit.omg;",
        "machine worker(x: u32) -> u32 reaches none { x }",
        "|process_exit|::ProcessExit + ",
        FULL_TASK_EFFECTS,
        &format!(
            "{}\n{}\n    |process_exit|::ProcessExit::exit_process(0i32);",
            authorize_binding("auth", 1, 1),
            start_and_finish("u32", "u32", "worker", "auth", "1u32", "_outcome"),
        ),
    );
    assert_staged_run_refused(
        "task-runtime-missing-provider",
        &build_manifest,
        &main_source,
        "TaskRuntime",
        "missing TaskRuntime provider should be refused",
    );
}

#[test]
fn task_pool_capacity_admits_distinct_pools_and_rejects_same_or_cyclic_pools() {
    let distinct_pools = task_main_program(
        "use {omega}/language/core/concurrency/synchronization.omg as sync;",
        &format!(
            "data ChildJob {{ auth: {AUTHORIZED_TYPE}; }}\n\
             machine leaf(x: u32) -> u32 reaches none {{ x +% 1u32 }}\n\
             machine parent(job: ChildJob) -> u32 {TASK_WORKER_CLAUSES} {{\n\
                 let child: |task|::Task<u32> in |task|::Task::Live<u32> = blocks? |sync|::spawn::<u32, u32, leaf, |task|::ActivationStorage::Fixed>(job.auth, 41u32);\n\
                 let outcome: |task|::TaskOutcome<u32> = suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move child);\n\
                 {UNWRAP_U32_OUTCOME}\n\
             }}"
        ),
        "",
        FULL_TASK_EFFECTS,
        &format!(
            "{}\n{}\n    let job: ChildJob = ChildJob {{ auth: auth2 }};\n{}",
            authorize_binding("auth1", 1, 1),
            authorize_binding("auth2", 2, 1),
            start_and_finish("u32", "ChildJob", "parent", "auth1", "move job", "_outcome"),
        ),
    );
    assert_psi_accepted(
        &distinct_pools,
        "distinct parent/child pools should be admitted",
    );

    // Same-pool parent -> child wait exhausts finite worker-pool capacity.
    assert_psi_refused(
        &distinct_pools.replace("ChildJob { auth: auth2 }", "ChildJob { auth: auth1 }"),
        "exhaust the finite capacity",
        "same-pool nested spawn/finish must report CapacityExhausted",
    );

    // Two-pool cycle: parent on auth1 awaits mid on auth2, which awaits leaf on auth1.
    let cyclic_pools = task_main_program(
        "",
        &format!(
            "data HopJob {{ next_auth: {AUTHORIZED_TYPE}; return_auth: {AUTHORIZED_TYPE}; }}\n\
             data LeafJob {{ auth: {AUTHORIZED_TYPE}; }}\n\
             machine leaf(x: u32) -> u32 reaches none {{ x }}\n\
             machine mid(job: LeafJob) -> u32 {TASK_WORKER_CLAUSES} {{\n{}\n    {UNWRAP_U32_OUTCOME}\n}}\n\
             machine parent(job: HopJob) -> u32 {TASK_WORKER_CLAUSES} {{\n\
                 let inner: LeafJob = LeafJob {{ auth: job.return_auth }};\n{}\n    {UNWRAP_U32_OUTCOME}\n}}",
            start_and_finish("u32", "u32", "leaf", "job.auth", "1u32", "outcome"),
            start_and_finish(
                "u32",
                "LeafJob",
                "mid",
                "job.next_auth",
                "move inner",
                "outcome"
            ),
        ),
        "",
        FULL_TASK_EFFECTS,
        &format!(
            "{}\n{}\n    let hop: HopJob = HopJob {{ next_auth: auth2, return_auth: auth1 }};\n{}",
            authorize_binding("auth1", 1, 1),
            authorize_binding("auth2", 2, 1),
            start_and_finish("u32", "HopJob", "parent", "auth1", "move hop", "_outcome"),
        ),
    );
    assert_psi_refused(
        &cyclic_pools,
        "exhaust the finite capacity",
        "two-pool cycle (auth1 -> auth2 -> auth1) must report CapacityExhausted",
    );
}

#[test]
fn task_circular_completion_and_lock_inversion_are_refused() {
    // Mutual completion cycle across distinct pools: task_a awaits task_b and task_b awaits task_a.
    let mutual_cycle = task_main_program(
        "",
        &format!(
            "data PairAuth {{ a: {AUTHORIZED_TYPE}; b: {AUTHORIZED_TYPE}; }}\n\
             machine task_a(pair: PairAuth) -> u32 {TASK_WORKER_CLAUSES} {{\n\
                 let next: PairAuth = PairAuth {{ a: pair.a, b: pair.b }};\n{}\n    {UNWRAP_U32_OUTCOME}\n}}\n\
             machine task_b(pair: PairAuth) -> u32 {TASK_WORKER_CLAUSES} {{\n\
                 let next: PairAuth = PairAuth {{ a: pair.a, b: pair.b }};\n{}\n    {UNWRAP_U32_OUTCOME}\n}}",
            start_and_finish(
                "u32",
                "PairAuth",
                "task_b",
                "pair.b",
                "move next",
                "outcome"
            ),
            start_and_finish(
                "u32",
                "PairAuth",
                "task_a",
                "pair.a",
                "move next",
                "outcome"
            ),
        ),
        "",
        FULL_TASK_EFFECTS,
        &format!(
            "{}\n{}\n    let pair: PairAuth = PairAuth {{ a: auth_a, b: auth_b }};\n{}",
            authorize_binding("auth_a", 1, 1),
            authorize_binding("auth_b", 2, 1),
            start_and_finish(
                "u32",
                "PairAuth",
                "task_a",
                "auth_a",
                "move pair",
                "_outcome"
            ),
        ),
    );
    assert_psi_refused(
        &mutual_cycle,
        "mutually dependent completion obligations",
        "mutual task completion cycle must report CircularCompletion",
    );

    // Lock + TaskCompletion cycle: caller holds Guard(L) while finishing worker that acquires Lock(L).
    let lock_release_before_finish = task_main_program(
        "use {omega}/language/core/concurrency/synchronization.omg as sync;\n\
         use {omega}/language/core/concurrency/wait_wake.omg as ww;",
        &format!(
            "data LockJob<'l> {{ lock: @'l |sync|::Lock<u64> in |sync|::Lock::Initialized<u64>; }}\n\
             machine lock_worker<'l>(job: LockJob<'l>) -> u64 reaches |ww|::WaitWake blocks? {{\n\
                 let guard: |sync|::Guard<'l, u64> in |sync|::Guard::Held<u64> = blocks? |sync|::acquire::<u64>(job.lock);\n\
                 let value: u64 = |sync|::protected_value::<u64>(@guard);\n\
                 |sync|::release::<u64>(move guard);\n\
                 value\n\
             }}\n\
             machine run_with_lock<'l>(lock: @'l |sync|::Lock<u64> in |sync|::Lock::Initialized<u64>, auth: {AUTHORIZED_TYPE})\n\
             reaches |ww|::WaitWake + |task|::TaskRuntime + |task|::TaskLifecycle\n\
             invokes |task|::TaskRuntime invokes |task|::TaskLifecycle {FULL_TASK_EFFECTS} {{\n\
                 let job: LockJob<'l> = LockJob {{ lock: lock }};\n\
                 let task: |task|::Task<u64> in |task|::Task::Live<u64> = blocks? |task|::TaskRuntime::start::<u64, LockJob<'l>, lock_worker, |task|::ActivationStorage::Fixed>(auth, move job);\n\
                 let guard: |sync|::Guard<'l, u64> in |sync|::Guard::Held<u64> = blocks? |sync|::acquire::<u64>(lock);\n\
                 // RELEASE_BEFORE_FINISH\n\
                 |sync|::release::<u64>(move guard);\n\
                 let _outcome: |task|::TaskOutcome<u64> = suspends? blocks? |task|::TaskLifecycle::finish::<u64>(move task);\n\
             }}"
        ),
        "|ww|::WaitWake + ",
        FULL_TASK_EFFECTS,
        &format!(
            "    let lock: |sync|::Lock<u64> in |sync|::Lock::Initialized<u64> = |sync|::new_lock::<u64>(7u64);\n\
             {}\n\
             \x20   suspends? blocks? run_with_lock(@lock, auth);",
            authorize_binding("auth", 1, 1),
        ),
    );
    assert_psi_accepted(
        &lock_release_before_finish,
        "releasing Guard before TaskLifecycle::finish should be admitted",
    );

    let lock_held_across_finish = lock_release_before_finish.replace(
        "// RELEASE_BEFORE_FINISH\n|sync|::release::<u64>(move guard);\nlet _outcome: |task|::TaskOutcome<u64> = suspends? blocks? |task|::TaskLifecycle::finish::<u64>(move task);",
        "let _outcome: |task|::TaskOutcome<u64> = suspends? blocks? |task|::TaskLifecycle::finish::<u64>(move task);\n|sync|::release::<u64>(move guard);",
    );
    assert_ne!(lock_release_before_finish, lock_held_across_finish);
    assert_psi_refused(
        &lock_held_across_finish,
        "mutually dependent completion obligations",
        "holding Guard(L) across TaskLifecycle::finish when worker acquires Lock(L) must report CircularCompletion",
    );

    // try_start StartOutcome::Started.task preserves pool identity and rejects same-pool finish.
    let try_start_same_pool = task_main_program(
        "",
        &format!(
            "data ChildJob {{ auth: {AUTHORIZED_TYPE}; }}\n\
             machine leaf(x: u32) -> u32 reaches none {{ x }}\n\
             machine parent(job: ChildJob) -> u32 {TASK_WORKER_CLAUSES} {{\n\
                 let selected_outcome: u32 = match blocks? |task|::TaskRuntime::try_start::<u32, u32, leaf, |task|::ActivationStorage::Fixed>(job.auth, 1u32) {{\n\
                     |task|::StartOutcome::Started {{ task }} -> {{\n\
                         let outcome: |task|::TaskOutcome<u32> = suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task);\n\
                         match outcome {{ |task|::TaskOutcome::Returned {{ value }} -> value, |task|::TaskOutcome::Failed {{ .. }} -> 0u32, |task|::TaskOutcome::Cancelled -> 0u32 }}\n\
                     }},\n\
                     |task|::StartOutcome::Rejected {{ .. }} -> 0u32\n\
                 }};\n\
                 selected_outcome\n\
             }}"
        ),
        "",
        FULL_TASK_EFFECTS,
        &format!(
            "{}\n    let job: ChildJob = ChildJob {{ auth: auth }};\n{}",
            authorize_binding("auth", 1, 1),
            start_and_finish("u32", "ChildJob", "parent", "auth", "move job", "_outcome"),
        ),
    );
    assert_psi_refused(
        &try_start_same_pool,
        "exhaust the finite capacity",
        "try_start Started.task on the same pool must report CapacityExhausted",
    );
}

#[test]
fn task_worker_trap_settlement_and_diverging_worker_progress_rules() {
    let run_single_u32_worker = |worker_declaration: &str, worker_name: &str, argument: &str| {
        task_main_program(
            "",
            worker_declaration,
            "",
            FULL_TASK_EFFECTS,
            &format!(
                "{}\n{}",
                authorize_binding("auth", 1, 1),
                start_and_finish("u32", "u32", worker_name, "auth", argument, "_outcome"),
            ),
        )
    };

    // A worker trapping without holding concrete sync tokens settles via TaskOutcome::Failed.
    assert_psi_accepted(
        &run_single_u32_worker(
            "machine trap_worker(x: u32) -> u32 reaches none crashes? Trap { transition x == 0u32 { true -> { crash Trap; }, false -> x } }",
            "trap_worker",
            "0u32",
        ),
        "trapping worker without held sync tokens should settle cleanly",
    );

    // A worker holding a concrete Guard across a recoverable Trap is still refused with TokenCrash.
    let guard_trap_worker = task_main_program(
        "use {omega}/language/core/concurrency/synchronization.omg as sync;\n\
         use {omega}/language/core/concurrency/wait_wake.omg as ww;",
        "machine may_trap(v: u64) -> u64 reaches none crashes? Trap { transition v == 0u64 { true -> { crash Trap; }, false -> v } }\n\
         machine bad_worker(x: u64) -> u64 reaches |ww|::WaitWake blocks? crashes? Trap {\n\
             let lock: |sync|::Lock<u64> in |sync|::Lock::Initialized<u64> = |sync|::new_lock::<u64>(x);\n\
             let guard: |sync|::Guard<u64> in |sync|::Guard::Held<u64> = blocks? |sync|::acquire::<u64>(@lock);\n\
             let v: u64 = may_trap(|sync|::protected_value::<u64>(@guard));\n\
             |sync|::release::<u64>(move guard);\n\
             v\n\
         }",
        "|ww|::WaitWake + ",
        FULL_TASK_EFFECTS,
        &format!(
            "{}\n{}",
            authorize_binding("auth", 1, 1),
            start_and_finish("u64", "u64", "bad_worker", "auth", "0u64", "_outcome"),
        ),
    );
    assert_psi_refused(
        &guard_trap_worker,
        "recoverable crash can strand",
        "worker trapping while holding Guard must report TokenCrash",
    );

    // An awaited worker with an unranked terminates? back-edge can hang finish forever.
    assert_psi_refused(
        &run_single_u32_worker(
            "machine spin(n: u32) -> u32 reaches none terminates? { transition n == 0u32 { true -> done(), false -> spin(n) } machine done() -> u32 { 0u32 } }",
            "spin",
            "1u32",
        ),
        "unranked terminates? back-edge",
        "diverging worker with unranked terminates? back-edge must be refused",
    );

    // Ranked worker twin is admitted.
    assert_psi_accepted(
        &run_single_u32_worker(
            "machine countdown(n: u32) -> u32 reaches none terminates by n { transition n == 0u32 { true -> done(), false -> countdown(n -% 1u32) } machine done() -> u32 { 0u32 } }",
            "countdown",
            "3u32",
        ),
        "ranked terminating worker should be admitted",
    );
}

#[test]
fn task_runtime_start_and_activation_step_fixed_delegate_effects_from_worker() {
    let build_manifest = task_runtime_build_manifest(true);

    // 1. Pure worker on `TaskRuntime::start`: caller omits `crashes? Abort` and runs on Psi + native.
    let pure_start_main = task_main_program(
        "use {omega}/language/core/process/process_exit.omg;",
        "machine pure_worker(x: u32) -> u32 reaches none { x *% 2u32 +% 1u32 }",
        "|process_exit|::ProcessExit + ",
        "suspends? blocks? crashes? Trap",
        &format!(
            "{}\n{}\n\
             \x20   let code: i32 = match outcome {{ |task|::TaskOutcome::Returned {{ value }} -> match value == 41u32 {{ true -> 41i32, false -> 1i32 }}, _ -> 2i32 }};\n\
             \x20   |process_exit|::ProcessExit::exit_process(code);",
            authorize_binding("auth", 1, 41),
            start_and_finish("u32", "u32", "pure_worker", "auth", "20u32", "outcome"),
        ),
    );
    assert_psi_and_native_exit(
        "task-start-pure-no-abort",
        &build_manifest,
        &pure_start_main,
        41,
        "pure worker TaskRuntime::start",
    );

    // 2. Aborting worker on `TaskRuntime::start`: caller omitting `crashes? Abort` is refused.
    let abort_start_missing = task_main_program(
        "",
        "machine aborting_worker(x: u32) -> u32 reaches none crashes? Abort { crash Abort; }",
        "",
        "suspends? blocks? crashes? Trap",
        &format!(
            "{}\n{}",
            authorize_binding("auth", 1, 41),
            start_and_finish("u32", "u32", "aborting_worker", "auth", "20u32", "_outcome"),
        ),
    );
    assert_staged_run_refused(
        "task-start-abort-missing",
        &build_manifest,
        &abort_start_missing,
        "Abort",
        "TaskRuntime::start with aborting_worker must be refused when caller omits `crashes? Abort`",
    );

    // 3. Pure worker on `activation::step_fixed`: caller omits `blocks?`,
    // `crashes? Abort`, and `terminates?` — runs cleanly on Psi + native!
    let step_fixed_pure = r#"
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/types/never.omg;
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/task.omg;

machine pure_worker(x: u32) -> u32 reaches none { x +% 19u32 }
machine fail_step() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine run_step<'back>(stack: @'back mutable [u8]) -> u32 reaches none crashes? Trap {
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
public machine main() reaches |process_exit|::ProcessExit crashes? Trap {
    mutable stack: [u8; 65536];
    let value: u32 = run_step(@mutable stack[..]);
    let code: i32 = match value == 41u32 { true -> 41i32, false -> 1i32 };
    |process_exit|::ProcessExit::exit_process(code);
}
"#;
    assert_psi_and_native_exit(
        "step-fixed-pure-delegation",
        &build_manifest,
        step_fixed_pure,
        41,
        "step_fixed pure",
    );

    // 4. Aborting worker on `activation::step_fixed`: caller omitting `crashes? Abort` is refused.
    let step_fixed_abort_missing = step_fixed_pure.replace(
        "machine pure_worker(x: u32) -> u32 reaches none { x +% 19u32 }",
        "machine pure_worker(x: u32) -> u32 reaches none crashes? Abort { crash Abort; }",
    );
    assert_staged_run_refused(
        "step-fixed-abort-missing",
        &build_manifest,
        &step_fixed_abort_missing,
        "Abort",
        "activation::step_fixed with aborting worker must be refused when caller omits `crashes? Abort`",
    );
}
