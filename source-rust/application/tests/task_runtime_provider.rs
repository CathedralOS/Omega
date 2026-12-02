//! End-to-end verification of a selected `TaskRuntime` + `TaskLifecycle` +
//! `TaskRuntimeProvision` boundary provider built over owned activations
//! (`prepare`, `step_fixed_progress`, `step_split_progress`), with explicit
//! `TaskRuntimeAuthority::Authorized` pre-call authority, `Fixed` and `Split`
//! storage plans, transactional `try_start` rejection, and negative twins.

#[path = "support/declared_exit.rs"]
mod declared_exit;
#[path = "support/project.rs"]
mod project;

fn runtime_provider_program() -> &'static str {
    r#"use {omega}/language/core/activation.omg;
use {omega}/language/core/never.omg;
use {omega}/language/core/process_exit.omg;
use {omega}/language/core/task.omg;

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }
machine expect(ok: bool) reaches none crashes? Trap {
    transition ok { true -> done(), false -> failed() }
    machine done() {}
}

// Ordinary selected provider for `TaskRuntimeProvision`: establishes an
// authorized runtime handle carrying provider identity and admitted capacity.
public OwnedActivationProvision satisfies |task|::TaskRuntimeProvision {
    machine open(capacity: u64) -> |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized
    ensures result in |task|::TaskRuntimeAuthority::Authorized
    reaches none
    crashes? Trap crashes? Abort {
        let handle: |task|::TaskRuntimeAuthority = |task|::TaskRuntimeAuthority {
            provider: 7u64,
            instance: capacity
        };
        move handle as +Authorized
    }
}

machine run_fixed_activation<T, Arguments, const Target: |task|::TaskWorker<Arguments, T>>(
    arguments: Arguments
) -> T
reaches none blocks? crashes? Trap crashes? Abort {
    let mutable retained: [u8; 2048];
    match |activation|::prepare::<Arguments, T, Target, |task|::ActivationStorage::Fixed>(
        move arguments,
        @mutable retained[..]
    ) {
        |activation|::ActivationPreparation::Ready { owner } -> step_fixed_done(move owner),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    }
    machine step_fixed_done<'back, T, Arguments, const Target: |task|::TaskWorker<Arguments, T>>(
        owner: |activation|::ReadyActivation<'back, Arguments, T, Target, |task|::ActivationStorage::Fixed>
    ) -> T
    reaches none blocks? crashes? Trap crashes? Abort {
        match blocks? |activation|::step_fixed_progress::<Arguments, T, Target>(move owner) {
            |activation|::ActivationStep::Returned { value, retained } -> move value,
            |activation|::ActivationStep::Parked { owner } -> failed()
        }
    }
}

machine run_split_activation<T, Arguments, const Target: |task|::TaskWorker<Arguments, T>>(
    arguments: Arguments
) -> T
reaches none blocks? crashes? Trap crashes? Abort {
    let mutable retained: [u8; 512];
    let mutable execution: [u8; 2048];
    match |activation|::prepare::<Arguments, T, Target, |task|::ActivationStorage::Split>(
        move arguments,
        @mutable retained[..]
    ) {
        |activation|::ActivationPreparation::Ready { owner } -> step_split_done(move owner, @mutable execution[..]),
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    }
    machine step_split_done<'back, 'exec, T, Arguments, const Target: |task|::TaskWorker<Arguments, T>>(
        owner: |activation|::ReadyActivation<'back, Arguments, T, Target, |task|::ActivationStorage::Split>,
        execution: @'exec mutable [u8]
    ) -> T
    reaches none blocks? crashes? Trap crashes? Abort {
        match blocks? |activation|::step_split_progress::<Arguments, T, Target>(move owner, execution) {
            |activation|::SplitActivationStep::Returned { value, retained } -> move value,
            |activation|::SplitActivationStep::Parked { owner } -> failed(),
            |activation|::SplitActivationStep::Rejected { owner } -> failed()
        }
    }
}

// Ordinary selected provider for `TaskRuntime` built purely over owned
// activations (`Fixed` and `Split`), honoring explicit pre-call authority.
public OwnedActivationRuntime satisfies |task|::TaskRuntime {
    machine start<T, Arguments, const Target: |task|::TaskWorker<Arguments, T>, const Plan: |task|::ActivationStorage>(
        authority: @|task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized,
        arguments: Arguments
    ) -> |task|::Task<T> in |task|::Live<T>
    ensures true reaches none
    blocks? crashes? Trap crashes? Abort {
        expect(authority.provider == 7u64 && authority.instance > 0u64);
        let value: T = match Plan {
            |task|::ActivationStorage::Fixed -> blocks? run_fixed_activation::<T, Arguments, Target>(move arguments),
            |task|::ActivationStorage::Split -> blocks? run_split_activation::<T, Arguments, Target>(move arguments)
        };
        let task: |task|::Task<T> = |task|::Task {
            provider: authority.provider,
            activation: authority.instance,
            settlement: |task|::TaskSettlement::Completed {
                outcome: |task|::TaskOutcome::Returned { value: move value }
            }
        };
        move task as +Live<T>
    }

    machine try_start<T, Arguments, const Target: |task|::TaskWorker<Arguments, T>, const Plan: |task|::ActivationStorage>(
        authority: @|task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized,
        arguments: Arguments
    ) -> |task|::StartOutcome<T, Arguments>
    ensures true reaches none
    blocks? crashes? Trap crashes? Abort {
        match authority.provider == 7u64 && authority.instance > 0u64 {
            false -> |task|::StartOutcome::Rejected {
                arguments: move arguments,
                reason: |task|::StartRejection { code: 1i32 }
            },
            true -> start_ok::<T, Arguments, Target, Plan>(authority, move arguments)
        }
        machine start_ok<T, Arguments, const Target: |task|::TaskWorker<Arguments, T>, const Plan: |task|::ActivationStorage>(
            authority: @|task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized,
            arguments: Arguments
        ) -> |task|::StartOutcome<T, Arguments>
        reaches none blocks? crashes? Trap crashes? Abort {
            let value: T = match Plan {
                |task|::ActivationStorage::Fixed -> blocks? run_fixed_activation::<T, Arguments, Target>(move arguments),
                |task|::ActivationStorage::Split -> blocks? run_split_activation::<T, Arguments, Target>(move arguments)
            };
            let task: |task|::Task<T> = |task|::Task {
                provider: authority.provider,
                activation: authority.instance,
                settlement: |task|::TaskSettlement::Completed {
                    outcome: |task|::TaskOutcome::Returned { value: move value }
                }
            };
            |task|::StartOutcome::Started { task: move task as +Live<T> }
        }
    }
}

// Ordinary selected provider for `TaskLifecycle`: settles the linear claim.
public OwnedActivationLifecycle satisfies |task|::TaskLifecycle {
    machine request_cancel<T>(task: @|task|::Task<T> in |task|::Live<T>)
    reaches none crashes? Trap crashes? Abort {
        expect(task.provider == 7u64);
    }

    machine finish<T>(task: |task|::Task<T> in |task|::Live<T>) -> |task|::TaskOutcome<T>
    reaches none suspends? blocks? crashes? Trap crashes? Abort {
        let { provider, activation, settlement } = move task;
        expect(provider == 7u64 && activation > 0u64);
        match move settlement {
            |task|::TaskSettlement::Completed { outcome } -> move outcome,
            |task|::TaskSettlement::Pending -> |task|::TaskOutcome::Cancelled
        }
    }
}

data Job { seed: u32; add: u32; }

machine non_parking_helper(seed: u32, add: u32, pad: [u8; 128]) -> u32 reaches none {
    seed *% 3u32 +% add
}

machine worker(job: Job) -> u32 reaches none {
    let mutable pad: [u8; 128];
    pad[0] = 1u8;
    non_parking_helper(job.seed, job.add, move pad)
}

// Helper has NO `reaches TaskRuntimeProvision`; it can only start work using
// the forwarded `@TaskRuntimeAuthority in Authorized`.
machine run_with_authority(
    authority: @|task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized,
    empty_authority: @|task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized
) -> u32
reaches |task|::TaskRuntime reaches |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let t_fixed: |task|::Task<u32> in |task|::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, Job, worker, |task|::ActivationStorage::Fixed>(
            authority,
            Job { seed: 10u32, add: 12u32 }
        );
    |task|::TaskLifecycle::request_cancel::<u32>(@t_fixed);
    let r_fixed: u32 = match suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move t_fixed) {
        |task|::TaskOutcome::Returned { value } -> value,
        |task|::TaskOutcome::Cancelled -> failed(),
        |task|::TaskOutcome::Failed { receipt } -> failed()
    };

    let t_split: |task|::Task<u32> in |task|::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, Job, worker, |task|::ActivationStorage::Split>(
            authority,
            Job { seed: 7u32, add: 10u32 }
        );
    let r_split: u32 = match suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move t_split) {
        |task|::TaskOutcome::Returned { value } -> value,
        |task|::TaskOutcome::Cancelled -> failed(),
        |task|::TaskOutcome::Failed { receipt } -> failed()
    };

    // Transactional try_start rejection must return arguments intact without
    // fabricating a Task<T> in Live<T>.
    let rejected_seed: u32 = match blocks? |task|::TaskRuntime::try_start::<u32, Job, worker, |task|::ActivationStorage::Split>(
        empty_authority,
        Job { seed: 9u32, add: 1u32 }
    ) {
        |task|::StartOutcome::Rejected { arguments, reason } -> verify_reject(move arguments, reason),
        |task|::StartOutcome::Started { task } -> failed()
    };

    let r_try: u32 = match blocks? |task|::TaskRuntime::try_start::<u32, Job, worker, |task|::ActivationStorage::Split>(
        authority,
        Job { seed: 5u32, add: 3u32 }
    ) {
        |task|::StartOutcome::Started { task } -> finish_u32(move task),
        |task|::StartOutcome::Rejected { arguments, reason } -> failed()
    };

    expect(r_fixed == 42u32 && r_split == 31u32 && rejected_seed == 9u32 && r_try == 18u32);
    r_fixed +% r_split
}

machine verify_reject(arguments: Job, reason: |task|::StartRejection) -> u32 reaches none crashes? Trap {
    expect(reason.code == 1i32 && arguments.add == 1u32);
    arguments.seed
}

machine finish_u32(task: |task|::Task<u32> in |task|::Live<u32>) -> u32
reaches |task|::TaskLifecycle suspends? blocks? crashes? Trap crashes? Abort {
    match suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move task) {
        |task|::TaskOutcome::Returned { value } -> value,
        |task|::TaskOutcome::Cancelled -> failed(),
        |task|::TaskOutcome::Failed { receipt } -> failed()
    }
}

public machine main()
reaches |task|::TaskRuntimeProvision reaches |task|::TaskRuntime reaches |task|::TaskLifecycle
reaches |process_exit|::ProcessExit
suspends? blocks? crashes? Trap crashes? Abort {
    let authority: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeProvision::open(1u64);
    let empty_authority: |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized =
        |task|::TaskRuntimeProvision::open(0u64);
    let code: u32 = suspends? blocks? run_with_authority(@authority, @empty_authority);
    |process_exit|::ProcessExit::exit(code as i32);
}
"#
}

fn runtime_provider_build() -> String {
    let mut build = String::from(
        "use main.omg as app;\nuse {omega}/language/core/task.omg;\nmachine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Application { name: \"task_runtime_provider\" };\n",
    );
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        build.push_str(&format!(
            "    Build::select_provider::<|task|::TaskRuntimeProvision, |app|::OwnedActivationProvision>(builder, {target});\n"
        ));
        build.push_str(&format!(
            "    Build::select_provider::<|task|::TaskRuntime, |app|::OwnedActivationRuntime>(builder, {target});\n"
        ));
        build.push_str(&format!(
            "    Build::select_provider::<|task|::TaskLifecycle, |app|::OwnedActivationLifecycle>(builder, {target});\n"
        ));
        build.push_str(&format!(
            "    Build::bind(builder, {target}::ProgramEntry, |app|::main);\n"
        ));
    }
    build.push_str("}\n");
    build
}

#[test]
fn selected_task_runtime_provider_runs_fixed_and_split_in_psi_and_native() {
    let program = runtime_provider_program();
    let build = runtime_provider_build();
    let scratch = project::stage(
        "task-runtime-provider",
        &[("build.omg", &build), ("main.omg", program)],
    );
    std::fs::write(scratch.path().join("expected_native_exit.txt"), "73\n").unwrap();

    // 1. Native + Psi agreement on the host.
    declared_exit::assert_declared_exit(scratch.path(), "build.omg");

    // 2. Cross-target native builds across all five hosted targets.
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let (built, diagnostic) = project::check(
            &format!("native-task-runtime-provider-{target}"),
            &[("build.omg", &build), ("main.omg", program)],
            &["build", "--target", target, "build.omg"],
        );
        assert!(
            built,
            "selected TaskRuntime provider native build failed for {target}:\n{diagnostic}"
        );
    }
}

#[test]
fn task_runtime_authority_cannot_be_forged_or_bypassed() {
    // 1. Fabricated TaskRuntimeAuthority without Authorized is rejected.
    let forged = r#"
use {omega}/language/core/task.omg;
machine worker(x: u32) -> u32 reaches none { x }
public machine main()
reaches |task|::TaskRuntime reaches |task|::TaskLifecycle
suspends? blocks? crashes? Trap crashes? Abort {
    let fake: |task|::TaskRuntimeAuthority = |task|::TaskRuntimeAuthority { provider: 7u64, instance: 1u64 };
    let t: |task|::Task<u32> in |task|::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, worker, |task|::ActivationStorage::Fixed>(@fake, 1u32);
    let _o: |task|::TaskOutcome<u32> = suspends? blocks? |task|::TaskLifecycle::finish::<u32>(move t);
}
"#;
    let scratch = project::stage("forged-task-authority", &[("main.omg", forged)]);
    let output = project::observe(scratch.path(), &["--check", "main.omg"]);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        !output.status.success() && report.contains("TaskRuntimeAuthority::Authorized"),
        "fabricated authority must be rejected:\n{report}"
    );

    // 2. Casting TaskRuntimeAuthority as +Authorized outside TaskRuntimeProvision::open is rejected.
    let cast = r#"
use {omega}/language/core/task.omg;
machine mint() -> |task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized {
    let fake: |task|::TaskRuntimeAuthority = |task|::TaskRuntimeAuthority { provider: 7u64, instance: 1u64 };
    move fake as +Authorized
}
machine main() {}
"#;
    let scratch = project::stage("forged-task-authority-cast", &[("main.omg", cast)]);
    let output = project::observe(scratch.path(), &["--check", "main.omg"]);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        !output.status.success() && report.contains("authorized issuer route"),
        "casting TaskRuntimeAuthority as +Authorized outside TaskRuntimeProvision::open must be rejected:\n{report}"
    );

    // 3. Dropping a live Task<T> without calling TaskLifecycle::finish is rejected.
    let dropped = r#"
use {omega}/language/core/task.omg;
machine worker(x: u32) -> u32 reaches none { x }
public machine main(authority: @|task|::TaskRuntimeAuthority in |task|::TaskRuntimeAuthority::Authorized)
reaches |task|::TaskRuntime
blocks? crashes? Trap crashes? Abort {
    let t: |task|::Task<u32> in |task|::Live<u32> =
        blocks? |task|::TaskRuntime::start::<u32, u32, worker, |task|::ActivationStorage::Fixed>(authority, 1u32);
}
"#;
    let scratch = project::stage("dropped-live-task", &[("main.omg", dropped)]);
    let output = project::observe(scratch.path(), &["--check", "main.omg"]);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        !output.status.success(),
        "dropping a linear Task<T> without TaskLifecycle::finish must be rejected:\n{report}"
    );
}
