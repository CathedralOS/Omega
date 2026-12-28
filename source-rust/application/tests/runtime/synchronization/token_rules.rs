// Local effects are checked at the operation where a token is live.
use super::program;

fn inspect(source: &str, refusal: Option<&str>) {
    let (output, diagnostic) = program::invoke(source, &["psi", "inspect", "--machine", "work"]);
    if refusal.is_some() && output.status.success() {
        panic!("inspection admitted a live-token violation: expected {refusal:?}");
    }
    if let Some(reason) = refusal {
        assert!(
            !output.status.success()
                && !diagnostic.contains("internal compiler error")
                && diagnostic.contains(reason),
            "{diagnostic}"
        );
    } else {
        assert!(output.status.success(), "{diagnostic}");
    }
}

const MASK: &str = r#"
use {omega}/language/core/hardware/interrupt.omg;
use {omega}/language/core/hardware/assembly.omg;
public boundary trait Device {
    machine write(value: u64) reaches none blocks?;
}
public machine work() -> |interrupt|::InterruptMaskGuard in |interrupt|::InterruptMaskGuard::Active
    reaches |assembly|::InterruptControl + Device blocks? {
    blocks? Device::write(7u64);
    let controller: |interrupt|::InterruptMaskController in |interrupt|::InterruptMaskController::Authorized = |interrupt|::InterruptMaskAuthority::controller();
    let mask: |interrupt|::InterruptMaskGuard in |interrupt|::InterruptMaskGuard::Active = |interrupt|::InterruptMaskControl::save_and_mask(@controller);
    move mask
}
machine main() {}
"#;

#[test]
fn blocking_io_must_precede_masking_interrupts() {
    inspect(MASK, None);
    let write = "blocks? Device::write(7u64);";
    let masked = MASK
        .replace(write, "")
        .replace("move mask", &format!("{write}\n    move mask"));
    inspect(&masked, Some("blocking or suspension is forbidden"));
}

#[test]
fn interrupt_preemption_cannot_reenter_the_interrupted_lock() {
    use terminal_psi::{
        TargetMachineCallable, TerminalCallbackApplication, TerminalInstalledInterruptRegistration,
    };
    use terminal_semantics::synchronization::{ProgressFailure, ProgressScope, token_wait_failure};

    let source = r#"use {omega}/language/core/concurrency/synchronization.omg;
use {omega}/language/core/concurrency/wait_wake.omg;

public boundary trait Registrar {
    machine install() reaches none;
}
public machine work<'storage>(
    lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>
)
    reaches |wait_wake|::WaitWake + Registrar blocks? {
    Registrar::install();
    blocks? enter(lock);
}
machine enter<'storage>(
    lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>
)
    reaches |wait_wake|::WaitWake blocks? {
    let guard: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(lock);
    |synchronization|::release::<u64>(move guard);
}
machine main() {}"#;
    let scratch = program::project::stage("irq-token-wait", &[("main.omg", source)]);
    let (command_succeeded, report) = program::project::status(&program::project::omega(
        scratch.path(),
        &[
            "psi",
            "inspect",
            "--machine",
            "work",
            "--output",
            "work.psi",
            "main.omg",
        ],
    ));
    assert!(command_succeeded, "{report}");
    let bytes = std::fs::read(scratch.path().join("work.psi")).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let mut module = artifact.semantic_module().clone();
    let Some(TargetMachineCallable::Machine(entry)) = module.entry else {
        panic!("expected work entry")
    };
    let outcome = |program: &terminal_psi::TerminalModule| {
        token_wait_failure(
            program,
            Some(entry.into()),
            ProgressScope::Executable,
            |_| None,
        )
        .map(|failure| failure.cause)
    };
    assert_eq!(outcome(&module), None);

    // Model the installation on the inspected module, without needing a
    // hardware IRQ controller. The callback re-enters the same lock-taking
    // body. Its context argument may alias the interrupted activation's lock.
    let work = module.machine(entry).unwrap();
    let (operation, installer) = work
        .operations()
        .find_map(|operation| match operation.declared_invocation()?.callee {
            TargetMachineCallable::Boundary(boundary) => Some((operation.id, boundary)),
            TargetMachineCallable::Machine(_) => None,
        })
        .expect("registration call");
    let callback = work
        .operations()
        .find_map(|operation| match operation.declared_invocation()?.callee {
            TargetMachineCallable::Machine(target) => module.machine(target)?.declaration.clone(),
            TargetMachineCallable::Boundary(_) => None,
        })
        .expect("lock-taking body");
    let boundary = module.boundary_machine(installer).unwrap();
    let registration = TerminalInstalledInterruptRegistration {
        machine: entry,
        operation,
        installer,
        service: boundary.owning_service.unwrap(),
        registrar_boundary: installer,
        registrar: boundary.owner.clone(),
        registrar_owner: boundary.owner.clone(),
        registrar_application: "Registrar".into(),
        registrar_declaring_application: "Registrar".into(),
        registrar_arguments: vec![],
        registrar_lifetimes: vec![],
        registrar_requirement: "Registrar::install".into(),
        slot_declaration: callback.machine.clone(),
        slot_commitment: callback.contract,
        slot_encoding: vec![],
        callbacks: vec![TerminalCallbackApplication {
            application_index: 0,
            registrar_machine: entry,
            registrar: operation,
            static_machine_ordinal: 0,
            requirement: "enter".into(),
            calling_owner_application: "Registrar".into(),
            boundary: Some(installer),
            published_contract: callback.contract,
            entry_admitted: true,
            body: callback,
        }],
    };
    module
        .interfaces
        .installed_interrupt_registrations
        .push(registration);
    assert!(matches!(
        outcome(&module),
        Some(ProgressFailure::TokenAlias | ProgressFailure::LockOrderCycle)
    ));
}

const GUARD: &str = r#"
use {omega}/language/core/concurrency/synchronization.omg;
use {omega}/language/core/concurrency/wait_wake.omg;
public boundary trait Device {
    machine write(value: u64) reaches none blocks?;
}
public machine work<'storage>(guard: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64>, remaining: u64)
    reaches |wait_wake|::WaitWake + Device blocks? {
    blocks? Device::write(remaining);
    |synchronization|::release::<u64>(move guard);
}
machine main() {}
"#;

#[test]
fn a_guard_permits_blocking_external_io() {
    inspect(GUARD, None);
}

#[test]
fn a_guard_rejects_unchecked_raw_wait_wake() {
    let raw_wait = GUARD.replace(
        "machine write(value: u64) reaches none blocks?;",
        "machine write(value: u64) reaches |wait_wake|::WaitWake blocks?;",
    );
    inspect(
        &raw_wait,
        Some("no checked or admitted action establishes progress"),
    );
}

#[test]
fn an_unranked_back_edge_cannot_carry_a_guard() {
    let bounded = GUARD
        .replace(
            "Device blocks? {",
            "Device blocks? terminates by remaining {",
        )
        .replace(
            "blocks? Device::write(remaining);",
            "transition remaining == 0u64 { true ->",
        )
        .replace(
            "release::<u64>(move guard);",
            "release::<u64>(move guard), false -> blocks? work(move guard, remaining - 1u64) }",
        );
    inspect(&bounded, None);
    inspect(
        &bounded.replace("terminates by remaining", "terminates?"),
        Some("unranked terminates? back-edge"),
    );
}

#[test]
fn a_recoverable_trap_requires_releasing_the_guard_first() {
    let release = "|synchronization|::release::<u64>(move guard);";
    let risky = "Device::maybe_fail(remaining);";
    let source = GUARD.replace("Device blocks? {", "Device blocks? crashes? Trap {").replace(
        "machine write(value: u64)",
        "machine maybe_fail(value: u64) reaches none crashes? Trap;\n    machine write(value: u64)",
    );
    let after = source.replace(release, &format!("{release}\n    {risky}"));
    inspect(&after, None);
    let before = source.replace(release, &format!("{risky}\n    {release}"));
    inspect(&before, Some("recoverable crash"));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn foreign_write_can_borrow_a_scalar_but_not_a_live_guard() {
    use super::atomic_guard::{BUILD, SOURCE};
    let build = format!("use {{omega}}/language/core/process/external_binding.omg as native;\n{BUILD}").replace(
        "    Build::bind(",
        r#"    Build::bind_native::<|application|::Host::write>(builder, linux_x86_64, |native|::ForeignBinding::DllImport {
        import: |native|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "write", version: "GLIBC_2.2.5" },
    });
    Build::bind("#,
    );
    let (before, nested) = SOURCE.split_once("    let inner:").unwrap();
    let (_, after) = nested
        .split_once("|synchronization|::release::<u64>(move inner);")
        .unwrap();
    let scalar = format!("{before}    let word: u32 = 32u32;\n    let written: i64 = blocks? Host::write(1i32, @word, 0u64);{after}")
        .replace(
            "machine exercise",
            r#"public boundary trait Host {
    machine write(descriptor: i32, value: @u32, count: u64) -> i64 reaches none blocks?;
}

machine exercise"#,
        )
        .replacen(
            "reaches |wait_wake|::WaitWake",
            "reaches |wait_wake|::WaitWake + Host",
            2,
        );
    let escape = scalar.replace("machine write(", "machine write<'storage>(")
        .replace("value: @u32", "value: @|synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64>")
        .replace("@word,", "@outer,");
    for (source, allowed) in [(&scalar, true), (&escape, false)] {
        let (command_succeeded, report) = program::project::check(
            "foreign-guard",
            &[("main.omg", source), ("build.omg", &build)],
            &["build", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{report}");
        if !allowed {
            assert!(report.contains("synchronization token escapes"), "{report}");
        }
    }
}

#[test]
fn an_unverified_callback_cannot_run_with_a_live_guard() {
    let open = GUARD
        .replace(
            "public boundary trait Device",
            "data Callback = machine() reaches none blocks?;\npublic boundary trait Device",
        )
        .replace("remaining: u64", "callback: Callback")
        .replace("Device::write(remaining)", "invoke callback()");
    let known = open.replace(", callback: Callback", "").replace(
        "blocks? invoke callback();",
        "let callback: Callback = noop;\n    blocks? invoke callback();",
    ) + "\nmachine noop() reaches none blocks? {}";
    inspect(&known, None);
    inspect(
        &open,
        Some("callback has no checked synchronization contract"),
    );
}

#[test]
fn internal_activation_park_forbids_held_sync_tokens_while_external_suspend_allows_guard() {
    // Positive twin 1: external `suspends?` I/O boundary call while holding a Guard is permitted.
    let external_suspend = GUARD
        .replace(
            "machine write(value: u64) reaches none blocks?;",
            "machine write(value: u64) reaches none suspends?;",
        )
        .replace("Device blocks? {", "Device suspends? {")
        .replace(
            "blocks? Device::write(remaining);",
            "suspends? Device::write(remaining);",
        );
    inspect(&external_suspend, None);

    // Positive & negative twins for internal cooperative activation parking via `psi inspect`.
    // Note: standalone `suspends?` machines without a caller-owned root pass Stage 06 checking
    // (including the Token-Wait DAG) and only stop at post-check Psi publication (`tag 121`),
    // while invalid held-token parks fail closed inside Stage 06 with `TokenSuspend` or
    // `MaskedWait`.
    let work_base = r#"
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/synchronization.omg;
use {omega}/language/core/concurrency/wait_wake.omg;

machine helper_park<'storage>(
    request: |reply|::Publication<'storage> in |reply|::Issued<|reply|::RequestRole, u32>
) -> u32
    reaches none
    suspends? {
    suspends? |activation|::park::<u32>(move request)
}

public machine work<'storage>(
    slot: @'storage mutable |reply|::ReplySlot,
    lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>
) -> |reply|::Publication<'storage> in |reply|::Issued<|reply|::AnswerRole, u32>
    reaches |wait_wake|::WaitWake
    blocks?
    suspends? {
    let pair: |reply|::ReplyPair<'storage, u32> = |reply|::new_reply_pair::<u32>(slot);
    let guard: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> =
        blocks? |synchronization|::acquire::<u64>(lock);
    |synchronization|::release::<u64>(move guard);
    let _out: u32 = suspends? |activation|::park::<u32>(move pair.request);
    move pair.permit
}

machine main() {}
"#;
    // Positive twin: releasing Guard before `activation::park` passes Stage 06 checking cleanly.
    {
        let (output, diagnostic) =
            program::invoke(work_base, &["psi", "inspect", "--machine", "work"]);
        assert!(
            !diagnostic.contains("internal compiler error")
                && !diagnostic.contains("cannot be held across an internal activation park")
                && (output.status.success() || diagnostic.contains("tag 121")),
            "expected release-before-park to pass Stage 06 checking:\n{diagnostic}"
        );
    }

    // Negative twin 1: direct `activation::park` while holding Guard fails closed.
    let direct_park = work_base.replace(
        "    |synchronization|::release::<u64>(move guard);\n    let _out: u32 = suspends? |activation|::park::<u32>(move pair.request);",
        "    let _out: u32 = suspends? |activation|::park::<u32>(move pair.request);\n    |synchronization|::release::<u64>(move guard);",
    );
    inspect(
        &direct_park,
        Some("cannot be held across an internal activation park"),
    );

    // Negative twin 2: transitive helper calling `activation::park` while holding Guard fails closed.
    let transitive_park = work_base.replace(
        "    |synchronization|::release::<u64>(move guard);\n    let _out: u32 = suspends? |activation|::park::<u32>(move pair.request);",
        "    let _out: u32 = suspends? helper_park(move pair.request);\n    |synchronization|::release::<u64>(move guard);",
    );
    inspect(
        &transitive_park,
        Some("cannot be held across an internal activation park"),
    );

    // Negative twin 3: `activation::park` under `InterruptMaskGuard` reports `MaskedWait`
    // (precedence over `TokenSuspend`).
    let park_under_mask = r#"
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/interrupt.omg;

public machine work<'storage>(
    slot: @'storage mutable |reply|::ReplySlot
) -> |reply|::Publication<'storage> in |reply|::Issued<|reply|::AnswerRole, u32>
    reaches |assembly|::InterruptControl
    suspends? {
    let pair: |reply|::ReplyPair<'storage, u32> = |reply|::new_reply_pair::<u32>(slot);
    let controller: |interrupt|::InterruptMaskController in |interrupt|::InterruptMaskController::Authorized =
        |interrupt|::InterruptMaskAuthority::controller();
    let mask: |interrupt|::InterruptMaskGuard in |interrupt|::InterruptMaskGuard::Active =
        |interrupt|::InterruptMaskControl::save_and_mask(@controller);
    let _out: u32 = suspends? |activation|::park::<u32>(move pair.request);
    |interrupt|::InterruptMaskRestore::restore(move mask);
    move pair.permit
}

machine main() {}
"#;
    inspect(park_under_mask, Some("blocking or suspension is forbidden"));

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        // Positive twin 3: prepared worker releasing its Guard before `activation::park`
        // passes Stage 06 checking; its negative twins where the worker holds its Guard
        // across `park`, `park_shared`, or `park_mutable` are refused with `TokenSuspend`.
        let scheduler_base = r#"
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/synchronization.omg;
use {omega}/language/core/concurrency/task.omg;
use {omega}/language/core/concurrency/wait_wake.omg;
use {omega}/language/core/types/never.omg;

data Job<'slot> {
    request: |reply|::Publication<'slot> in |reply|::Issued<|reply|::RequestRole, u32>;
}

machine worker_body<'slot, 'storage>(
    request: |reply|::Publication<'slot> in |reply|::Issued<|reply|::RequestRole, u32>,
    lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>
) -> u32
    reaches |wait_wake|::WaitWake
    blocks?
    suspends? {
    let guard: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> =
        blocks? |synchronization|::acquire::<u64>(lock);
    |synchronization|::release::<u64>(move guard);
    suspends? |activation|::park::<u32>(move request)
}

machine worker<'slot>(job: Job<'slot>) -> u32
    reaches |wait_wake|::WaitWake
    blocks?
    suspends? {
    let lock: |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64> =
        |synchronization|::new_lock::<u64>(2u64);
    suspends? blocks? worker_body(move job.request, @lock)
}

data Ready<'back, 'slot> =
    |activation|::ReadyActivation<'back, Job<'slot>, u32, worker, |task|::ActivationStorage::Fixed>;
data Parked<'back, 'slot> =
    |activation|::SuspendedActivation<'back, Job<'slot>, u32, worker, |task|::ActivationStorage::Fixed>;

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }

machine start_checked<'back, 'slot>(
    job: Job<'slot>,
    stack: @'back mutable [u8]
) -> Ready<'back, 'slot>
    crashes? Trap {
    let outcome: Ready<'back, 'slot> = match |activation|::prepare::<Job<'slot>, u32, worker, |task|::ActivationStorage::Fixed>(move job, stack) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

machine step_park<'back, 'slot>(
    ready: Ready<'back, 'slot>
) -> Parked<'back, 'slot>
    reaches |wait_wake|::WaitWake
    blocks?
    crashes? Trap
    crashes? Abort {
    let outcome: Parked<'back, 'slot> = match blocks? |activation|::step_fixed_progress::<Job<'slot>, u32, worker>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> move owner,
        |activation|::ActivationStep::Returned { value, retained } -> failed()
    };
    outcome
}

machine resume_checked<'back, 'slot>(
    parked: Parked<'back, 'slot>,
    allowed: |reply|::Publication<'slot> in |reply|::Issued<|reply|::AnswerRole, u32>
) -> Ready<'back, 'slot>
    crashes? Trap {
    let outcome: Ready<'back, 'slot> = match |activation|::resume::<Job<'slot>, u32, u32, worker, |task|::ActivationStorage::Fixed>(move parked, move allowed, 42u32) {
        |activation|::ResumeAttempt::Ready { owner } -> move owner,
        |activation|::ResumeAttempt::Mismatch { owner, permit, value } -> failed()
    };
    outcome
}

machine step_finish<'back, 'slot>(
    ready: Ready<'back, 'slot>
) -> u32
    reaches |wait_wake|::WaitWake
    blocks?
    crashes? Trap
    crashes? Abort {
    let outcome: u32 = match blocks? |activation|::step_fixed_progress::<Job<'slot>, u32, worker>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> value,
        |activation|::ActivationStep::Parked { owner } -> failed()
    };
    outcome
}

machine drive<'back, 'slot, 'outer>(
    slot: @'slot mutable |reply|::ReplySlot,
    outer_lock: @'outer |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>,
    stack: @'back mutable [u8]
) -> u32
    reaches |wait_wake|::WaitWake
    blocks?
    crashes? Trap
    crashes? Abort {
    let pair: |reply|::ReplyPair<'slot, u32> = |reply|::new_reply_pair::<u32>(slot);
    let ready: Ready<'back, 'slot> = start_checked(Job { request: move pair.request }, stack);
    let outer: |synchronization|::Guard<'outer, u64> in |synchronization|::Guard::Held<u64> =
        blocks? |synchronization|::acquire::<u64>(outer_lock);
    |synchronization|::release::<u64>(move outer);
    let parked: Parked<'back, 'slot> = blocks? step_park(move ready);
    let resumed: Ready<'back, 'slot> = resume_checked(move parked, move pair.permit);
    blocks? step_finish(move resumed)
}

public machine main()
    reaches |wait_wake|::WaitWake
    blocks?
    crashes? Trap
    crashes? Abort {
    mutable slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    let lock_a: |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64> =
        |synchronization|::new_lock::<u64>(1u64);
    mutable stack: [u8; 65536];
    let _v: u32 = blocks? drive(@mutable slot, @lock_a, @mutable stack[..]);
}

public UncontendedWaitWake satisfies |synchronization|::AtomicParking {
    machine wait(
        word: @AtomicU64,
        expected: u64
    ) -> |wait_wake|::WaitOutcome
        reaches |wait_wake|::WaitWake
        blocks? {
        |wait_wake|::WaitOutcome::Woken
    }

    machine wake_one(
        word: @AtomicU64
    ) -> |wait_wake|::WakeCount
        reaches |wait_wake|::WaitWake {
        |wait_wake|::WakeCount::Known { count: 0u64 }
    }

    machine acquisition_progress() -> |synchronization|::SynchronizationAcquisition
        reaches none {
        |synchronization|::SynchronizationAcquisition {}
    }
}
"#;
        let (command_succeeded, report) = program::project::check(
            "scheduler-outer-guard-steps-parking-worker",
            &[
                ("main.omg", scheduler_base),
                ("build.omg", super::atomic_guard::BUILD),
            ],
            &["build", "--target", "linux_x86_64", "build.omg"],
        );
        assert!(
            !report.contains("internal compiler error")
                && !report.contains("cannot be held across an internal activation park")
                && (command_succeeded || report.contains("tag 122")),
            "expected outer-guard scheduler stepping cleanly-parking worker to pass Stage 06:\n{report}"
        );

        let worker_holds_lock = scheduler_base.replace(
            "    |synchronization|::release::<u64>(move guard);\n    suspends? |activation|::park::<u32>(move request)",
            "    let out: u32 = suspends? |activation|::park::<u32>(move request);\n    |synchronization|::release::<u64>(move guard);\n    out",
        );
        let (command_succeeded, report) = program::project::check(
            "scheduler-steps-worker-holding-own-guard-across-park",
            &[
                ("main.omg", worker_holds_lock.as_str()),
                ("build.omg", super::atomic_guard::BUILD),
            ],
            &["build", "--target", "linux_x86_64", "build.omg"],
        );
        assert!(
            !command_succeeded
                && !report.contains("internal compiler error")
                && report.contains("cannot be held across an internal activation park"),
            "expected worker holding its own guard across park to fail Stage 06, ok={command_succeeded}:\n{report}"
        );

        let lease_park_shared = r#"
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/reply.omg;
use {omega}/language/core/concurrency/synchronization.omg;
use {omega}/language/core/concurrency/task.omg;
use {omega}/language/core/concurrency/wait_wake.omg;
use {omega}/language/core/types/never.omg;

data Payload {
    value: u64;
}

data LeaseJob<'slot> {
    request: |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::SharedLease, Payload>, u32>;
}

machine lease_worker_body<'slot, 'storage>(
    request: |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseRequestRole<|reply|::SharedLease, Payload>, u32>,
    lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>
) -> u32
    reaches |wait_wake|::WaitWake
    blocks?
    suspends? {
    let guard: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> =
        blocks? |synchronization|::acquire::<u64>(lock);
    let payload: Payload = Payload { value: 7u64 };
    let out: u32 = suspends? |activation|::park_shared::<Payload, u32>(move request, @payload);
    |synchronization|::release::<u64>(move guard);
    out
}

machine lease_worker<'slot>(job: LeaseJob<'slot>) -> u32
    reaches |wait_wake|::WaitWake
    blocks?
    suspends? {
    let lock: |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64> =
        |synchronization|::new_lock::<u64>(2u64);
    suspends? blocks? lease_worker_body(move job.request, @lock)
}

data Ready<'back, 'slot> =
    |activation|::ReadyActivation<'back, LeaseJob<'slot>, u32, lease_worker, |task|::ActivationStorage::Fixed>;
data Parked<'back, 'slot> =
    |activation|::SuspendedActivation<'back, LeaseJob<'slot>, u32, lease_worker, |task|::ActivationStorage::Fixed>;
data SharedLease<'back, 'slot> =
    |activation|::SuspensionLease<'back, 'slot, LeaseJob<'slot>, u32, |reply|::SharedLease, Payload, u32, lease_worker, |task|::ActivationStorage::Fixed>;

machine failed() -> |never|::Never reaches none crashes? Trap { crash Trap; }

machine start_checked<'back, 'slot>(
    job: LeaseJob<'slot>,
    stack: @'back mutable [u8]
) -> Ready<'back, 'slot>
    crashes? Trap {
    let outcome: Ready<'back, 'slot> = match |activation|::prepare::<LeaseJob<'slot>, u32, lease_worker, |task|::ActivationStorage::Fixed>(move job, stack) {
        |activation|::ActivationPreparation::Ready { owner } -> move owner,
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> failed()
    };
    outcome
}

machine step_park<'back, 'slot>(
    ready: Ready<'back, 'slot>
) -> Parked<'back, 'slot>
    reaches |wait_wake|::WaitWake
    blocks?
    crashes? Trap
    crashes? Abort {
    let outcome: Parked<'back, 'slot> = match blocks? |activation|::step_fixed_progress::<LeaseJob<'slot>, u32, lease_worker>(move ready) {
        |activation|::ActivationStep::Parked { owner } -> move owner,
        |activation|::ActivationStep::Returned { value, retained } -> failed()
    };
    outcome
}

machine open_checked<'back, 'slot>(
    parked: Parked<'back, 'slot>,
    allowed: |reply|::Publication<'slot> in |reply|::Issued<|reply|::LeaseAnswerRole<|reply|::SharedLease, Payload>, u32>
) -> SharedLease<'back, 'slot>
    crashes? Trap {
    let outcome: SharedLease<'back, 'slot> = match |activation|::open_lease::<LeaseJob<'slot>, u32, |reply|::SharedLease, Payload, u32, lease_worker, |task|::ActivationStorage::Fixed>(move parked, move allowed) {
        |activation|::LeaseAttempt::Leased { lease } -> move lease,
        |activation|::LeaseAttempt::Mismatch { owner, permit } -> failed()
    };
    outcome
}

machine step_finish<'back, 'slot>(
    ready: Ready<'back, 'slot>
) -> u32
    reaches |wait_wake|::WaitWake
    blocks?
    crashes? Trap
    crashes? Abort {
    let outcome: u32 = match blocks? |activation|::step_fixed_progress::<LeaseJob<'slot>, u32, lease_worker>(move ready) {
        |activation|::ActivationStep::Returned { value, retained } -> value,
        |activation|::ActivationStep::Parked { owner } -> failed()
    };
    outcome
}

machine drive<'back, 'slot>(
    slot: @'slot mutable |reply|::ReplySlot,
    stack: @'back mutable [u8]
) -> u32
    reaches |wait_wake|::WaitWake
    blocks?
    crashes? Trap
    crashes? Abort {
    let pair: |reply|::LeasePair<'slot, |reply|::SharedLease, Payload, u32> =
        |reply|::new_lease_pair::<|reply|::SharedLease, Payload, u32>(slot);
    let ready: Ready<'back, 'slot> = start_checked(LeaseJob { request: move pair.request }, stack);
    let parked: Parked<'back, 'slot> = blocks? step_park(move ready);
    let lease: SharedLease<'back, 'slot> = open_checked(move parked, move pair.permit);
    let resumed: Ready<'back, 'slot> =
        |activation|::resume_lease::<LeaseJob<'slot>, u32, |reply|::SharedLease, Payload, u32, lease_worker, |task|::ActivationStorage::Fixed>(move lease, 42u32);
    blocks? step_finish(move resumed)
}

public machine main()
    reaches |wait_wake|::WaitWake
    blocks?
    crashes? Trap
    crashes? Abort {
    mutable slot: |reply|::ReplySlot = |reply|::ReplySlot { anchor: 0u8 };
    mutable stack: [u8; 65536];
    let _v: u32 = blocks? drive(@mutable slot, @mutable stack[..]);
}

public UncontendedWaitWake satisfies |synchronization|::AtomicParking {
    machine wait(
        word: @AtomicU64,
        expected: u64
    ) -> |wait_wake|::WaitOutcome
        reaches |wait_wake|::WaitWake
        blocks? {
        |wait_wake|::WaitOutcome::Woken
    }

    machine wake_one(
        word: @AtomicU64
    ) -> |wait_wake|::WakeCount
        reaches |wait_wake|::WaitWake {
        |wait_wake|::WakeCount::Known { count: 0u64 }
    }

    machine acquisition_progress() -> |synchronization|::SynchronizationAcquisition
        reaches none {
        |synchronization|::SynchronizationAcquisition {}
    }
}
"#;
        let lease_park_mutable = lease_park_shared
            .replace("SharedLease", "MutableLease")
            .replace(
                "let payload: Payload = Payload { value: 7u64 };",
                "mutable payload: Payload = Payload { value: 7u64 };",
            )
            .replace(
                "|activation|::park_shared::<Payload, u32>(move request, @payload)",
                "|activation|::park_mutable::<Payload, u32>(move request, @mutable payload)",
            );
        for (name, source) in [
            ("park-shared-under-guard", lease_park_shared),
            ("park-mutable-under-guard", lease_park_mutable.as_str()),
        ] {
            let (command_succeeded, report) = program::project::check(
                name,
                &[
                    ("main.omg", source),
                    ("build.omg", super::atomic_guard::BUILD),
                ],
                &["build", "--target", "linux_x86_64", "build.omg"],
            );
            assert!(
                !command_succeeded
                    && !report.contains("internal compiler error")
                    && report.contains("cannot be held across an internal activation park"),
                "{name}: expected TokenSuspend refusal, ok={command_succeeded}:\n{report}"
            );
        }
    }
}
