//! First-floor exclusive lock-order summaries, cycle detection, and polynomial
//! branching behavior on compiled Omega programs.

use super::reject_deadlock;
use crate::RouteVerdict;
use crate::tests::build_purpose::judge_build_published;
use terminal_semantics::synchronization::{
    LockResource, ProgressFailure, check_concurrent_lock_order, check_interrupt_preemption,
    lock_order_summary, lock_order_summary_masked,
};

const LOCK_PAIR: &str = r#"
data Lock { word: AtomicU32; }

machine acquire(lock: @Lock) terminates? {
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}

machine release(lock: @Lock) terminates? {
    lock.word.store(0, Publish);
}

machine ab(first: @Lock, second: @Lock) terminates? {
    acquire(first);
    acquire(second);
    release(second);
    release(first);
}

machine ba(first: @Lock, second: @Lock) terminates? {
    acquire(second);
    acquire(first);
    release(first);
    release(second);
}

machine build_entry() terminates? {
    let mutable a: Lock;
    let mutable b: Lock;
    ab(@a, @b);
    ba(@a, @b);
}
"#;

fn find_machine(
    module: &terminal_psi::TerminalModule,
    name: &str,
) -> semantic_vocabulary::MachineId {
    let matches_name = |text: &str| {
        text == name
            || text.ends_with(&format!("::{name}"))
            || text.contains(&format!("::{name}\\)"))
            || text.contains(&format!("::{name}<"))
            || text.contains(&format!("::{name}("))
    };
    module
        .machines
        .iter()
        .find(|m| {
            m.declaration
                .as_ref()
                .and_then(|d| module.identities.text(d.callable))
                .is_some_and(matches_name)
        })
        .map(|m| m.id)
        .unwrap_or_else(|| {
            let names: Vec<_> = module
                .machines
                .iter()
                .map(|m| {
                    (
                        m.id,
                        m.declaration
                            .as_ref()
                            .and_then(|d| module.identities.text(d.callable)),
                    )
                })
                .collect();
            panic!("machine `{name}` not found in module; available: {names:?}")
        })
}

// The two source arguments select the workers in both prepare and step.
fn reverse_steps(source: &str, first: &str, second: &str) -> String {
    source
        .replace(&format!("u8, {first}"), "u8, FIRST_WORKER")
        .replace(&format!("u8, {second}"), &format!("u8, {first}"))
        .replace("u8, FIRST_WORKER", &format!("u8, {second}"))
}

#[test]
fn lock_order_summaries_compose_across_concurrent_participants_and_aliases() {
    let RouteVerdict::Accepted(accepted) = judge_build_published(
        LOCK_PAIR,
        &[],
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap() else {
        panic!("sequential private LOCK_PAIR should be accepted");
    };
    let publication = accepted.publish().unwrap();
    let module = publication.artifact.semantic_module();

    let ab_id = find_machine(module, "ab");
    let ba_id = find_machine(module, "ba");

    let ab_summary = lock_order_summary(module, ab_id, |_| None).expect("ab summary");
    let ba_summary = lock_order_summary(module, ba_id, |_| None).expect("ba summary");

    assert_eq!(ab_summary.constraints.len(), 1, "{ab_summary:?}");
    assert_eq!(ab_summary.constraints[0].before.parameter, 0);
    assert_eq!(ab_summary.constraints[0].after.parameter, 1);

    assert_eq!(ba_summary.constraints.len(), 1, "{ba_summary:?}");
    assert_eq!(ba_summary.constraints[0].before.parameter, 1);
    assert_eq!(ba_summary.constraints[0].after.parameter, 0);

    let first = Some(LockResource::local(0, Vec::new()));
    let second = Some(LockResource::local(1, Vec::new()));

    // Same lock order (both acquire first before second): acyclic.
    assert_eq!(
        check_concurrent_lock_order(&[
            (&ab_summary, &[first.clone(), second.clone()]),
            (&ba_summary, &[second.clone(), first.clone()]),
        ]),
        None
    );

    // Opposite lock order (ab takes first < second, ba takes second < first): cycle.
    let cycle = check_concurrent_lock_order(&[
        (&ab_summary, &[first.clone(), second.clone()]),
        (&ba_summary, &[first.clone(), second]),
    ])
    .expect("expected AB-BA lock-order cycle");
    assert_eq!(cycle.cause, ProgressFailure::LockOrderCycle);

    // Aliased arguments (ab takes first < first): self-reacquisition deadlock.
    let aliased = check_concurrent_lock_order(&[(&ab_summary, &[first.clone(), first])])
        .expect("expected alias deadlock");
    assert_eq!(aliased.cause, ProgressFailure::Deadlock);
}

#[test]
fn polynomial_branching_detects_held_lock_reacquisition_without_path_explosion() {
    // 16 sequential independent branches produce 2^16 = 65,536 paths.
    // Union-join lock-order dataflow handles this in polynomial time.
    let mut branches = String::new();
    for i in 0..16 {
        branches.push_str(&format!("    branch_{i}(bit, @aux);\n"));
    }
    let mut helpers = String::new();
    for i in 0..16 {
        helpers.push_str(&format!(
            "machine branch_{i}(bit: bool, aux: @Lock) terminates? {{
                transition bit {{
                    true -> take_{i}(aux),
                    false -> skip_{i}()
                }}
                machine take_{i}(aux: @Lock) terminates? {{ acquire(aux); release(aux); }}
                machine skip_{i}() {{}}
            }}\n"
        ));
    }
    let source = format!(
        r#"
data Lock {{ word: AtomicU32; }}
machine acquire(lock: @Lock) terminates? {{
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1 {{
        true -> acquire(lock),
        _ -> done()
    }}
    machine done() {{}}
}}
machine release(lock: @Lock) terminates? {{
    lock.word.store(0, Publish);
}}
{helpers}
machine build_entry(bit: bool) terminates? {{
    let mutable primary: Lock;
    let mutable aux: Lock;
    acquire(@primary);
{branches}    acquire(@primary);
    release(@primary);
}}
"#
    );
    reject_deadlock(&source);
}

#[test]
fn owned_guard_cleanup_releases_exact_lock_in_lock_order_summary() {
    let source = r#"
data Lock { word: AtomicU32; }
data Guard<'s> dropped by unlock { lock: @'s Lock; }

machine acquire(lock: @Lock) terminates? {
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}

machine unlock<'s>(guard: Guard<'s>) terminates? {
    let { lock } = move guard;
    lock.word.store(0, Publish);
}

machine lock_guard<'s>(lock: @'s Lock) -> Guard<'s> terminates? {
    acquire(lock);
    Guard { lock: lock }
}

machine nested<'s>(first: @'s Lock, second: @'s Lock) terminates? {
    let outer: Guard<'s> = lock_guard(first);
    let inner: Guard<'s> = lock_guard(second);
    let retained: Guard<'s> = move outer;
}

machine sequential<'s>(first: @'s Lock, second: @'s Lock) terminates? {
    let outer: Guard<'s> = lock_guard(first);
    let inner: Guard<'s> = lock_guard(second);
}

machine build_entry() terminates? {
    let mutable a: Lock;
    let mutable b: Lock;
    nested(@a, @b);
    sequential(@a, @b);
}
"#;
    let verdict =
        judge_build_published(source, &[], terminal_codec::TerminalPublication::Portable).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("valid guard program should be accepted: {verdict:?}");
    };
    let publication = accepted.publish().unwrap();
    let module = publication.artifact.semantic_module();

    let nested = lock_order_summary(module, find_machine(module, "nested"), |_| None)
        .expect("nested summary");
    assert_eq!(nested.constraints.len(), 1, "{nested:?}");
    assert_eq!(nested.constraints[0].before.parameter, 0);
    assert_eq!(nested.constraints[0].after.parameter, 1);

    let sequential = lock_order_summary(module, find_machine(module, "sequential"), |_| None)
        .expect("sequential summary");
    assert!(
        sequential.constraints.is_empty(),
        "released guard must not constrain later lock: {sequential:?}"
    );
}

#[test]
fn synchronously_stepped_workers_can_acquire_released_locks_in_either_order() {
    let template = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;
use {omega}/language/core/never.omg;

data Lock { word: AtomicU32; }
data Pair { first: Lock; second: Lock; third: Lock; choice: bool; }
data Locks<'s> { first: @'s Lock; second: @'s Lock; }
data PairRef<'s> { pair: @'s Pair; }

machine acquire(lock: @Lock) reaches none terminates? {
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() reaches none {}
}

machine release(lock: @Lock) reaches none terminates? {
    lock.word.store(0, Publish);
}

machine worker_ab<'s>(arg: PairRef<'s>) -> u8 reaches none terminates? {
    let choose: bool = arg.pair.choice;
    let a: @Lock = @arg.pair.first;
    let b: @Lock = @arg.pair.second;
    let c: @Lock = @arg.pair.third;
    let selected: Locks<'s> = match choose {
        true -> Locks { first: a, second: b },
        _ -> Locks { first: b, second: c },
    };
    let forwarded: Locks<'s> = forward_pair(move selected);
    take_pair(move forwarded)
}

machine forward_pair<'s>(locks: Locks<'s>) -> Locks<'s> reaches none { move locks }

machine take_pair<'s>(locks: Locks<'s>) -> u8 reaches none terminates? {
    acquire(locks.first);
    acquire(locks.second);
    release(locks.second);
    release(locks.first);
    0u8
}

machine worker_ba<'s>(arg: PairRef<'s>) -> u8 reaches none terminates? {
    match SAME_ORDER {
        true -> {
            acquire(@arg.pair.first);
            acquire(@arg.pair.second);
            release(@arg.pair.second);
            release(@arg.pair.first);
        },
        _ -> {
            acquire(@arg.pair.second);
            acquire(@arg.pair.first);
            release(@arg.pair.first);
            release(@arg.pair.second);
        }
    };
    0u8
}

machine fail() -> |never|::Never reaches none crashes? Trap terminates? { crash Trap; }

machine run_pair<'s>(pair: @'s Pair, stack_a: @'s mutable [u8], stack_b: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let input_a: PairRef<'s> = PairRef { pair: pair };
    let a_res: u8 = match |activation|::prepare::<PairRef<'s>, u8, worker_ab, |task|::ActivationStorage::Fixed>(move input_a, stack_a) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, worker_ab>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let input_b: PairRef<'s> = PairRef { pair: pair };
    let b_res: u8 = match |activation|::prepare::<PairRef<'s>, u8, SECOND_WORKER, |task|::ActivationStorage::Fixed>(move input_b, stack_b) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, SECOND_WORKER>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    a_res +% b_res
}

machine build_entry() blocks? crashes? Abort crashes? Trap terminates? {
    let mutable pair: Pair;
    let mutable stack_a: [u8; 65536];
    let mutable stack_b: [u8; 65536];
    let _: u8 = blocks? run_pair(@pair, @mutable stack_a[0u64..65536u64], @mutable stack_b[0u64..65536u64]);
}
"#;

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("activation.omg"),
        core!("reply.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("interrupt.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("never.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("reply.omg"),
        core!("representation.omg"),
        core!("run.omg"),
        core!("task.omg"),
    ];

    let source = template.replace("SECOND_WORKER", "worker_ba");
    // Only the worker's selected arm can impose an acquisition order.
    let consistent = source.replace("SAME_ORDER", "true");
    let verdict = judge_build_published(
        &consistent,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "consistent lock order across prepared activations must pass: {verdict:?}"
    );

    let inverted = source.replace("SAME_ORDER", "false");
    let verdict = judge_build_published(
        &inverted,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "the first worker returns both locks before the second acquires either: {verdict:?}"
    );
}

#[test]
fn masked_interrupt_work_tracks_unmasked_locks_against_handler_preemption() {
    let source = r#"
use {omega}/language/core/assembly.omg;

data Context { lock: AtomicU32; }

machine acquire(ctx: @Context) terminates? {
    let previous: u32 = ctx.lock.swap(1, ReceivePublish);
    transition previous == 1 {
        true -> acquire(ctx),
        _ -> done()
    }
    machine done() {}
}

machine release(ctx: @Context) terminates? {
    ctx.lock.store(0, Publish);
}

machine handler(ctx: @Context) terminates? {
    acquire(ctx);
    release(ctx);
}

machine work_stays_masked(ctx: @Context) terminates? {
    acquire(ctx);
    release(ctx);
}

machine work_unmasked_lock(ctx: @Context) reaches MachineControl + |assembly|::InterruptControl terminates? {
    asm { sti; }
    acquire(ctx);
    release(ctx);
}

machine enable_helper() reaches MachineControl + |assembly|::InterruptControl terminates? {
    asm { sti; }
}

machine work_unmasked_via_helper(ctx: @Context) reaches MachineControl + |assembly|::InterruptControl terminates? {
    enable_helper();
    acquire(ctx);
    release(ctx);
}

machine work_masks_around_lock(ctx: @Context) reaches MachineControl + |assembly|::InterruptControl terminates? {
    asm { sti; }
    asm { cli; }
    acquire(ctx);
    release(ctx);
    asm { sti; }
}

machine build_entry() reaches MachineControl + |assembly|::InterruptControl terminates? {
    let mutable ctx: Context;
    handler(@ctx);
    work_stays_masked(@ctx);
    work_unmasked_lock(@ctx);
    work_unmasked_via_helper(@ctx);
    work_masks_around_lock(@ctx);
}
"#;
    let core = [(
        "assembly.omg",
        "",
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../source/library/core/assembly.omg"
        )),
    )];
    let verdict =
        judge_build_published(source, &core, terminal_codec::TerminalPublication::Portable)
            .unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("interrupt-mask test program should be accepted: {verdict:?}");
    };
    let publication = accepted.publish().unwrap();
    let module = publication.artifact.semantic_module();

    let handler = lock_order_summary_masked(module, find_machine(module, "handler"), |_| None)
        .expect("handler summary");
    let stays_masked =
        lock_order_summary_masked(module, find_machine(module, "work_stays_masked"), |_| None)
            .expect("stays_masked summary");
    let unmasked =
        lock_order_summary_masked(module, find_machine(module, "work_unmasked_lock"), |_| None)
            .expect("unmasked summary");
    let unmasked_helper = lock_order_summary_masked(
        module,
        find_machine(module, "work_unmasked_via_helper"),
        |_| None,
    )
    .expect("unmasked_helper summary");
    let masks_around = lock_order_summary_masked(
        module,
        find_machine(module, "work_masks_around_lock"),
        |_| None,
    )
    .expect("masks_around summary");

    assert_eq!(check_interrupt_preemption(&stays_masked, &[&handler]), None);
    assert_eq!(check_interrupt_preemption(&masks_around, &[&handler]), None);
    let failure = check_interrupt_preemption(&unmasked, &[&handler])
        .expect("unmasked shared lock must reject preemption");
    assert_eq!(failure.cause, ProgressFailure::Deadlock);
    let helper_failure = check_interrupt_preemption(&unmasked_helper, &[&handler])
        .expect("helper-enabled unmasked shared lock must reject preemption");
    assert_eq!(helper_failure.cause, ProgressFailure::Deadlock);
}

#[test]
fn helper_mapped_compare_exchange_outcome_detects_missing_release() {
    let source = r#"
use {omega}/language/core/layout.omg;

data WaitCell { state: AtomicU32; }

machine try_claim(cell: @WaitCell) -> u32 terminates? {
    let attempt: |layout|::AtomicCompareExchangeOutcome<u32> =
        cell.state.compare_exchange(0, 1, ReceivePublish, Receive);
    transition attempt {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> claimed(),
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> busy(observed)
    }
    machine claimed() -> u32 terminates? { 0 }
    machine busy(observed: u32) -> u32 terminates? { observed }
}

machine acquire(cell: @WaitCell) terminates? {
    let prior: u32 = try_claim(cell);
    transition prior == 0 {
        true -> done(),
        _ -> acquire(cell)
    }
    machine done() {}
}

machine build_entry() terminates? {
    let mutable cell: WaitCell;
    acquire(@cell);
    acquire(@cell);
}
"#;
    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("foundation.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("run.omg"),
    ];
    let verdict =
        judge_build_published(source, &core, terminal_codec::TerminalPublication::Portable)
            .unwrap();
    assert!(
        !matches!(verdict, RouteVerdict::Accepted(_)),
        "missing release with helper-mapped compare_exchange must be refused: {verdict:?}"
    );
}

#[test]
fn unmodeled_atomic_spin_loop_fails_closed_instead_of_silently_passing() {
    // An atomic spin loop whose retry condition uses an unmodeled arithmetic
    // transformation (mul + add) must fail closed when progress cannot be proved.
    let source = r#"
data Flag { held: AtomicU32; }

machine spin_opaque(flag: @Flag) terminates? {
    let observed: u32 = flag.held.load(Receive);
    let transformed: u32 = (observed * 3u32) + 7u32;
    transition transformed == 10u32 {
        true -> spin_opaque(flag),
        _ -> done()
    }
    machine done() {}
}

machine build_entry() terminates? {
    let mutable flag: Flag;
    flag.held.store(1, Publish);
    spin_opaque(@flag);
}
"#;
    let verdict =
        judge_build_published(source, &[], terminal_codec::TerminalPublication::Portable).unwrap();
    assert!(
        !matches!(verdict, RouteVerdict::Accepted(_)),
        "unmodeled atomic spin loop must fail closed: {verdict:?}"
    );
}

#[test]
fn stepped_workers_require_the_signal_before_the_waiting_step() {
    let template = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Signal { ready: AtomicU32; }
data Pair { a: Signal; b: Signal; }
data PairRef<'s> { pair: @'s Pair; }

machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}

machine publish_signal(sig: @Signal) terminates? {
    sig.ready.store(1, Publish);
}

machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine wait_b_then_pub_a<'s>(input: PairRef<'s>) -> u8 terminates? {
    await_signal(@input.pair.b);
    publish_signal(@input.pair.a);
    1
}

machine pub_a_then_wait_b<'s>(input: PairRef<'s>) -> u8 terminates? {
    publish_signal(@input.pair.a);
    await_signal(@input.pair.b);
    1
}

machine wait_a_then_pub_b<'s>(input: PairRef<'s>) -> u8 terminates? {
    await_signal(@input.pair.a);
    publish_signal(@input.pair.b);
    2
}

machine run_pair<'s>(pair: @'s Pair, stack_a: @'s mutable [u8], stack_b: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let input_a: PairRef<'s> = PairRef { pair: pair };
    let a_res: u8 = match |activation|::prepare::<PairRef<'s>, u8, FIRST_WORKER, |task|::ActivationStorage::Fixed>(move input_a, stack_a) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, FIRST_WORKER>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let input_b: PairRef<'s> = PairRef { pair: pair };
    let b_res: u8 = match |activation|::prepare::<PairRef<'s>, u8, wait_a_then_pub_b, |task|::ActivationStorage::Fixed>(move input_b, stack_b) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, wait_a_then_pub_b>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    a_res +% b_res
}

machine build_entry() blocks? crashes? Abort crashes? Trap terminates? {
    let mutable pair: Pair;
    pair.a.ready.store(0, Publish);
    pair.b.ready.store(INITIAL_B, Publish);
    let mutable stack_a: [u8; 65536];
    let mutable stack_b: [u8; 65536];
    let _: u8 = blocks? run_pair(@pair, @mutable stack_a[0u64..65536u64], @mutable stack_b[0u64..65536u64]);
}
"#;

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("activation.omg"),
        core!("reply.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("foundation.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("never.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("run.omg"),
        core!("task.omg"),
    ];

    // 1. Mutual circular completion promises (W1 waits b then publishes a; W2 waits a then publishes b; both 0) -> REJECTED.
    let mutual = template
        .replace("INITIAL_B", "0")
        .replace("FIRST_WORKER", "wait_b_then_pub_a");
    let verdict = judge_build_published(
        &mutual,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "mutually dependent completion promises across prepared activations must reject with unproved progress: {verdict:?}"
    );

    // The requester waits for its reply before the caller can step the responder.
    let request_reply = template
        .replace("INITIAL_B", "0")
        .replace("FIRST_WORKER", "pub_a_then_wait_b");
    let verdict = judge_build_published(
        &request_reply,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if unproved.iter().any(|fact| matches!(fact.source, crate::ObligationSource::SynchronizationProgress(_)))),
        "the later step cannot publish a reply before the requester returns: {verdict:?}"
    );

    // 3. Pre-initialized signal (b initialized to 1 before preparing W1 and W2) -> ACCEPTED.
    let pre_init = template
        .replace("INITIAL_B", "1")
        .replace("FIRST_WORKER", "wait_b_then_pub_a");
    let verdict = judge_build_published(
        &pre_init,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "pre-initialized signal enabling W1 must pass: {verdict:?}"
    );

    // The same initial state enables only the worker that waits for b.
    let reversed = template
        .replace("INITIAL_B", "1")
        .replace("u8, wait_a_then_pub_b", "u8, wait_b_then_pub_a")
        .replace("FIRST_WORKER", "wait_a_then_pub_b");
    let verdict = judge_build_published(
        &reversed,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if unproved.iter().any(|fact| matches!(fact.source, crate::ObligationSource::SynchronizationProgress(_)))),
        "the first worker waits on a, which the second worker has yet to publish: {verdict:?}"
    );
    // A split step that rejects its execution backing has not run the worker.
    // Only its Returned case can establish the signal used by the next step.
    let split = include_str!(
        "../../../../tests/fixtures/synchronization/pass/split_worker_order/build.omg"
    );
    let reversed = reverse_steps(split, "signaler", "waiter");
    let check = |source| {
        judge_build_published(source, &core, terminal_codec::TerminalPublication::Portable).unwrap()
    };
    assert!(
        matches!(check(split), RouteVerdict::Accepted(_)),
        "a returned split step published the signal"
    );
    assert!(
        matches!(check(&reversed), RouteVerdict::Rejected { ref unproved, .. } if unproved.iter().any(|fact| matches!(fact.source, crate::ObligationSource::SynchronizationProgress(_)))),
        "the waiting split step cannot reach its signaler"
    );
}

#[test]
fn redteam_diabolical_deadlocks() {
    let assert_sync_rejected = |name: &str, verdict: &RouteVerdict| match verdict {
        RouteVerdict::Rejected {
            violations,
            unproved,
            ..
        } if !violations.is_empty() || !unproved.is_empty() => {}
        other => panic!("{name} must be rejected as a deadlock or unproved wait: {other:?}"),
    };

    // Attack 1: Mutual tail-call recursion ping <-> pong on held atomic flag.
    let attack_1 = r#"
data Flag { held: AtomicU32; }
machine ping(flag: @Flag) terminates? {
    transition flag.held.load(Receive) == 1u32 {
        true -> pong(flag),
        _ -> done()
    }
    machine done() {}
}
machine pong(flag: @Flag) terminates? {
    transition flag.held.load(Receive) == 1u32 {
        true -> ping(flag),
        _ -> done()
    }
    machine done() {}
}
machine build_entry() terminates? {
    let mutable flag: Flag;
    flag.held.store(1, Publish);
    ping(@flag);
}
"#;
    let v1 = judge_build_published(attack_1, &[], terminal_codec::TerminalPublication::Portable)
        .unwrap();
    assert_sync_rejected("Attack 1: mutual recursion ping<->pong", &v1);

    // Attack 2: Counter-incrementing infinite spin loop (changing scalar arg on retry).
    let attack_2 = r#"
data Flag { held: AtomicU32; }
machine spin(flag: @Flag, ticks: u32) terminates? {
    transition flag.held.load(Receive) == 1u32 {
        true -> spin(flag, ticks +% 1u32),
        _ -> done()
    }
    machine done() {}
}
machine build_entry() terminates? {
    let mutable flag: Flag;
    flag.held.store(1, Publish);
    spin(@flag, 0u32);
}
"#;
    let v2 = judge_build_published(attack_2, &[], terminal_codec::TerminalPublication::Portable)
        .unwrap();
    assert_sync_rejected("Attack 2: counter-incrementing spin(flag, ticks +% 1)", &v2);

    // Attack 3: Unmodeled wrapping expression + counter-incrementing spin loop.
    let attack_3 = r#"
data Flag { held: AtomicU32; }
machine spin(flag: @Flag, ticks: u32) terminates? {
    let observed: u32 = flag.held.load(Receive);
    let transformed: u32 = (observed *% 3u32) +% 7u32;
    transition transformed == 10u32 {
        true -> spin(flag, ticks +% 1u32),
        _ -> done()
    }
    machine done() {}
}
machine build_entry() terminates? {
    let mutable flag: Flag;
    flag.held.store(1, Publish);
    spin(@flag, 0u32);
}
"#;
    let v3 = judge_build_published(attack_3, &[], terminal_codec::TerminalPublication::Portable)
        .unwrap();
    assert_sync_rejected("Attack 3: unmodeled wrapping expr + counter spin", &v3);

    // Attack 4: Aliased same-lock reacquisition acquire_two(@lock, @lock).
    let attack_4 = r#"
data Lock { word: AtomicU32; }
machine acquire(lock: @Lock) terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}
machine release(lock: @Lock) terminates? {
    lock.word.store(0, Publish);
}
machine acquire_two(a: @Lock, b: @Lock) terminates? {
    acquire(a);
    acquire(b);
    release(b);
    release(a);
}
machine build_entry() terminates? {
    let mutable lock: Lock;
    lock.word.store(0, Publish);
    acquire_two(@lock, @lock);
}
"#;
    let v4 = judge_build_published(attack_4, &[], terminal_codec::TerminalPublication::Portable)
        .unwrap();
    assert_sync_rejected("Attack 4: aliased acquire_two(@lock, @lock)", &v4);

    // Attack 5: Double acquire via mixed swap + bit-test on same lock.
    let attack_5 = r#"
data Lock { word: AtomicU32; }
machine acquire_swap(lock: @Lock) terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire_swap(lock),
        _ -> done()
    }
    machine done() {}
}
machine acquire_bit(lock: @Lock) terminates? {
    transition (lock.word.load(Receive) & 1u32) != 0u32 {
        true -> acquire_bit(lock),
        _ -> done()
    }
    machine done() {}
}
machine build_entry() terminates? {
    let mutable lock: Lock;
    lock.word.store(0, Publish);
    acquire_swap(@lock);
    acquire_bit(@lock);
}
"#;
    let v5 = judge_build_published(attack_5, &[], terminal_codec::TerminalPublication::Portable)
        .unwrap();
    assert_sync_rejected("Attack 5: mixed swap + bit-test acquire on same lock", &v5);

    // Attack 6: Indirect/unmodeled retry via two-step swap helper returning a wrapped struct.
    let attack_6 = r#"
data Flag { held: AtomicU32; }
data Wrap { busy: bool; }
machine check_busy(flag: @Flag) -> Wrap terminates? {
    let v: u32 = flag.held.load(Receive);
    Wrap { busy: v == 1u32 }
}
machine spin_wrap(flag: @Flag) terminates? {
    let w: Wrap = check_busy(flag);
    transition w.busy {
        true -> spin_wrap(flag),
        _ -> done()
    }
    machine done() {}
}
machine build_entry() terminates? {
    let mutable flag: Flag;
    flag.held.store(1, Publish);
    spin_wrap(@flag);
}
"#;
    let v6 = judge_build_published(attack_6, &[], terminal_codec::TerminalPublication::Portable)
        .unwrap();
    assert_sync_rejected("Attack 6: helper returning struct Wrap { busy: bool }", &v6);

    // Attack 7: 3-way circular completion promise across 3 prepared activations.
    let attack_7 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Signal { ready: AtomicU32; }
data Trio { a: Signal; b: Signal; c: Signal; }
data TrioRef<'s> { trio: @'s Trio; }

machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine publish_signal(sig: @Signal) terminates? { sig.ready.store(1, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine w1<'s>(input: TrioRef<'s>) -> u8 terminates? { await_signal(@input.trio.b); publish_signal(@input.trio.a); 1 }
machine w2<'s>(input: TrioRef<'s>) -> u8 terminates? { await_signal(@input.trio.c); publish_signal(@input.trio.b); 2 }
machine w3<'s>(input: TrioRef<'s>) -> u8 terminates? { await_signal(@input.trio.a); publish_signal(@input.trio.c); 3 }

machine run_trio<'s>(trio: @'s Trio, s1: @'s mutable [u8], s2: @'s mutable [u8], s3: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: TrioRef<'s> = TrioRef { trio: trio };
    let r1: u8 = match |activation|::prepare::<TrioRef<'s>, u8, w1, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<TrioRef<'s>, u8, w1>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: TrioRef<'s> = TrioRef { trio: trio };
    let r2: u8 = match |activation|::prepare::<TrioRef<'s>, u8, w2, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<TrioRef<'s>, u8, w2>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i3: TrioRef<'s> = TrioRef { trio: trio };
    let r3: u8 = match |activation|::prepare::<TrioRef<'s>, u8, w3, |task|::ActivationStorage::Fixed>(move i3, s3) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<TrioRef<'s>, u8, w3>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2 +% r3
}

machine build_entry() blocks? crashes? Abort crashes? Trap terminates? {
    let mutable trio: Trio;
    trio.a.ready.store(0, Publish);
    trio.b.ready.store(0, Publish);
    trio.c.ready.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let mutable s3: [u8; 65536];
    let _: u8 = blocks? run_trio(@trio, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64], @mutable s3[0u64..65536u64]);
}
"#;
    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("activation.omg"),
        core!("reply.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("foundation.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("run.omg"),
        core!("task.omg"),
    ];
    let v7 = judge_build_published(
        attack_7,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected("Attack 7: 3-way circular completion promise", &v7);
}

#[test]
fn redteam_round2_literature_deadlocks() {
    let assert_sync_rejected = |name: &str, verdict: &RouteVerdict| match verdict {
        RouteVerdict::Rejected {
            violations,
            unproved,
            ..
        } if !violations.is_empty() || !unproved.is_empty() => {}
        other => panic!("{name} must be rejected as a deadlock or unproved wait: {other:?}"),
    };

    // Attack 8: RWLock read-to-write upgrade deadlock (reader increments count, then spins for 0 to write).
    let attack_8 = r#"
data RwLock { state: AtomicU32; }
machine read_lock(rw: @RwLock) terminates? {
    let _: u32 = rw.state.fetch_add(1u32, ReceivePublish);
}
machine write_lock(rw: @RwLock) terminates? {
    transition rw.state.load(Receive) != 0u32 {
        true -> write_lock(rw),
        _ -> done()
    }
    machine done() {}
}
machine build_entry() terminates? {
    let mutable rw: RwLock;
    rw.state.store(0, Publish);
    read_lock(@rw);
    write_lock(@rw);
}
"#;
    let v8 = judge_build_published(attack_8, &[], terminal_codec::TerminalPublication::Portable)
        .unwrap();
    assert_sync_rejected("Attack 8: RWLock read->write upgrade deadlock", &v8);

    // Attack 9: Ticket lock double-acquire self-deadlock.
    let attack_9 = r#"
data TicketLock { next: AtomicU32; serving: AtomicU32; }
machine spin_ticket(lock: @TicketLock, my_ticket: u32) terminates? {
    transition lock.serving.load(Receive) != my_ticket {
        true -> spin_ticket(lock, my_ticket),
        _ -> done()
    }
    machine done() {}
}
machine ticket_lock(lock: @TicketLock) terminates? {
    let my_ticket: u32 = lock.next.fetch_add(1u32, ReceivePublish);
    spin_ticket(lock, my_ticket);
}
machine build_entry() terminates? {
    let mutable lock: TicketLock;
    lock.next.store(0, Publish);
    lock.serving.store(0, Publish);
    ticket_lock(@lock);
    ticket_lock(@lock);
}
"#;
    let v9 = judge_build_published(attack_9, &[], terminal_codec::TerminalPublication::Portable)
        .unwrap();
    assert_sync_rejected("Attack 9: Ticket lock double-acquire deadlock", &v9);

    // Attack 10: Seqlock writer-calls-reader reentrancy deadlock.
    let attack_10 = r#"
data SeqLock { seq: AtomicU32; }
machine seq_read_wait(s: @SeqLock) terminates? {
    transition (s.seq.load(Receive) & 1u32) != 0u32 {
        true -> seq_read_wait(s),
        _ -> done()
    }
    machine done() {}
}
machine build_entry() terminates? {
    let mutable s: SeqLock;
    s.seq.store(0, Publish);
    let _: u32 = s.seq.fetch_add(1u32, ReceivePublish);
    seq_read_wait(@s);
}
"#;
    let v10 = judge_build_published(
        attack_10,
        &[],
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected("Attack 10: Seqlock writer->reader reentrancy", &v10);

    // Attack 11: Dynamic array-index lock aliasing without i != j precondition.
    let attack_11 = r#"
data Lock { word: AtomicU32; }
data Table { locks: [Lock; 4]; }
machine acquire(lock: @Lock) terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}
machine release(lock: @Lock) terminates? { lock.word.store(0, Publish); }
machine acquire_pair(t: @Table, i: u64, j: u64) requires i < 4u64 requires j < 4u64 terminates? {
    acquire(@t.locks[i]);
    acquire(@t.locks[j]);
    release(@t.locks[j]);
    release(@t.locks[i]);
}
machine build_entry(i: u64, j: u64) requires i < 4u64 requires j < 4u64 terminates? {
    let mutable t: Table;
    t.locks[0u64].word.store(0, Publish);
    t.locks[1u64].word.store(0, Publish);
    t.locks[2u64].word.store(0, Publish);
    t.locks[3u64].word.store(0, Publish);
    acquire_pair(@t, i, j);
}
"#;
    let v11 = judge_build_published(
        attack_11,
        &[],
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 11: Dynamic array-index lock aliasing locks[i]/locks[j]",
        &v11,
    );
}

#[test]
fn redteam_round3_concurrent_and_guard_deadlocks() {
    let assert_sync_rejected = |name: &str, verdict: &RouteVerdict| match verdict {
        RouteVerdict::Rejected {
            violations,
            unproved,
            ..
        } if !violations.is_empty() || !unproved.is_empty() => {}
        other => panic!("{name} must be rejected as a deadlock or unproved wait: {other:?}"),
    };
    let assert_accepted = |name: &str, verdict: &RouteVerdict| {
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "{name} positive twin must be accepted: {verdict:?}"
        );
    };

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("activation.omg"),
        core!("reply.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("foundation.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("run.omg"),
        core!("task.omg"),
    ];

    // Each philosopher releases both locks before the caller steps the next.
    let dining_template = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Lock { word: AtomicU32; }
data Table { a: Lock; b: Lock; c: Lock; }
data TableRef<'s> { table: @'s Table; }

machine acquire(lock: @Lock) terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}
machine release(lock: @Lock) terminates? { lock.word.store(0, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine phil1<'s>(r: TableRef<'s>) -> u8 terminates? {
    acquire(@r.table.a); acquire(@r.table.b); release(@r.table.b); release(@r.table.a); 1
}
machine phil2<'s>(r: TableRef<'s>) -> u8 terminates? {
    acquire(@r.table.b); acquire(@r.table.c); release(@r.table.c); release(@r.table.b); 2
}
machine phil3_cycle<'s>(r: TableRef<'s>) -> u8 terminates? {
    acquire(@r.table.c); acquire(@r.table.a); release(@r.table.a); release(@r.table.c); 3
}
machine phil3_ordered<'s>(r: TableRef<'s>) -> u8 terminates? {
    acquire(@r.table.a); acquire(@r.table.c); release(@r.table.c); release(@r.table.a); 3
}

machine run_dining<'s>(t: @'s Table, s1: @'s mutable [u8], s2: @'s mutable [u8], s3: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: TableRef<'s> = TableRef { table: t };
    let r1: u8 = match |activation|::prepare::<TableRef<'s>, u8, phil1, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<TableRef<'s>, u8, phil1>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: TableRef<'s> = TableRef { table: t };
    let r2: u8 = match |activation|::prepare::<TableRef<'s>, u8, phil2, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<TableRef<'s>, u8, phil2>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i3: TableRef<'s> = TableRef { table: t };
    let r3: u8 = match |activation|::prepare::<TableRef<'s>, u8, THIRD_PHIL, |task|::ActivationStorage::Fixed>(move i3, s3) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<TableRef<'s>, u8, THIRD_PHIL>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2 +% r3
}

machine build_entry() blocks? crashes? Abort crashes? Trap terminates? {
    let mutable t: Table;
    t.a.word.store(0, Publish);
    t.b.word.store(0, Publish);
    t.c.word.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let mutable s3: [u8; 65536];
    let _: u8 = blocks? run_dining(@t, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64], @mutable s3[0u64..65536u64]);
}
"#;
    let circular_order = judge_build_published(
        &dining_template.replace("THIRD_PHIL", "phil3_cycle"),
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_accepted(
        "three sequential workers can acquire AB, BC, then CA",
        &circular_order,
    );
    let v12_pos = judge_build_published(
        &dining_template.replace("THIRD_PHIL", "phil3_ordered"),
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_accepted("Attack 12: ordered Dining Philosophers", &v12_pos);

    // Attack 13: Mixed Lock + Signal wait-while-holding-lock deadlock in BOTH worker orders.
    let mixed_template = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Lock { word: AtomicU32; }
data Signal { ready: AtomicU32; }
data Shared { lock: Lock; done: Signal; }
data SharedRef<'s> { shared: @'s Shared; }

machine acquire(lock: @Lock) terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}
machine release(lock: @Lock) terminates? { lock.word.store(0, Publish); }
machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine publish_signal(sig: @Signal) terminates? { sig.ready.store(1, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine waiter_holding<'s>(r: SharedRef<'s>) -> u8 terminates? {
    acquire(@r.shared.lock);
    await_signal(@r.shared.done);
    release(@r.shared.lock);
    1
}
machine waiter_released<'s>(r: SharedRef<'s>) -> u8 terminates? {
    acquire(@r.shared.lock);
    release(@r.shared.lock);
    await_signal(@r.shared.done);
    1
}
machine notifier<'s>(r: SharedRef<'s>) -> u8 terminates? {
    acquire(@r.shared.lock);
    publish_signal(@r.shared.done);
    release(@r.shared.lock);
    2
}

machine run_pair<'s>(sh: @'s Shared, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: SharedRef<'s> = SharedRef { shared: sh };
    let r1: u8 = match |activation|::prepare::<SharedRef<'s>, u8, FIRST_W, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SharedRef<'s>, u8, FIRST_W>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: SharedRef<'s> = SharedRef { shared: sh };
    let r2: u8 = match |activation|::prepare::<SharedRef<'s>, u8, SECOND_W, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SharedRef<'s>, u8, SECOND_W>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry() blocks? crashes? Abort crashes? Trap terminates? {
    let mutable sh: Shared;
    sh.lock.word.store(0, Publish);
    sh.done.ready.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@sh, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;
    let v13_wn = judge_build_published(
        &mixed_template
            .replace("FIRST_W", "waiter_holding")
            .replace("SECOND_W", "notifier"),
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 13a: Mixed Lock+Signal deadlock [waiter, notifier]",
        &v13_wn,
    );
    let v13_nw = judge_build_published(
        &mixed_template
            .replace("FIRST_W", "notifier")
            .replace("SECOND_W", "waiter_holding"),
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_accepted(
        "the notifier returns after publishing and releasing the lock",
        &v13_nw,
    );
    let v13_pos = judge_build_published(
        &mixed_template
            .replace("FIRST_W", "waiter_released")
            .replace("SECOND_W", "notifier"),
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "releasing the lock cannot start the later notifier",
        &v13_pos,
    );

    // Attack 14: Transitive 3-worker Lock-Signal-Lock deadlock:
    // W1: acquire(L1); await(S1); release(L1)
    // W2: await(S2); pub(S1)
    // W3: acquire(L1); pub(S2); release(L1)
    let attack_14 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Lock { word: AtomicU32; }
data Signal { ready: AtomicU32; }
data Chain { lock: Lock; s1: Signal; s2: Signal; }
data ChainRef<'s> { chain: @'s Chain; }

machine acquire(lock: @Lock) terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}
machine release(lock: @Lock) terminates? { lock.word.store(0, Publish); }
machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine publish_signal(sig: @Signal) terminates? { sig.ready.store(1, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine w1<'s>(r: ChainRef<'s>) -> u8 terminates? {
    acquire(@r.chain.lock);
    await_signal(@r.chain.s1);
    release(@r.chain.lock);
    1
}
machine w2<'s>(r: ChainRef<'s>) -> u8 terminates? {
    await_signal(@r.chain.s2);
    publish_signal(@r.chain.s1);
    2
}
machine w3<'s>(r: ChainRef<'s>) -> u8 terminates? {
    acquire(@r.chain.lock);
    publish_signal(@r.chain.s2);
    release(@r.chain.lock);
    3
}

machine run_chain<'s>(c: @'s Chain, s1: @'s mutable [u8], s2: @'s mutable [u8], s3: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: ChainRef<'s> = ChainRef { chain: c };
    let r1: u8 = match |activation|::prepare::<ChainRef<'s>, u8, w1, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<ChainRef<'s>, u8, w1>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: ChainRef<'s> = ChainRef { chain: c };
    let r2: u8 = match |activation|::prepare::<ChainRef<'s>, u8, w2, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<ChainRef<'s>, u8, w2>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i3: ChainRef<'s> = ChainRef { chain: c };
    let r3: u8 = match |activation|::prepare::<ChainRef<'s>, u8, w3, |task|::ActivationStorage::Fixed>(move i3, s3) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<ChainRef<'s>, u8, w3>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2 +% r3
}

machine build_entry() blocks? crashes? Abort crashes? Trap terminates? {
    let mutable c: Chain;
    c.lock.word.store(0, Publish);
    c.s1.ready.store(0, Publish);
    c.s2.ready.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let mutable s3: [u8; 65536];
    let _: u8 = blocks? run_chain(@c, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64], @mutable s3[0u64..65536u64]);
}
"#;
    let v14 = judge_build_published(
        attack_14,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 14: Transitive 3-worker Lock-Signal-Lock deadlock",
        &v14,
    );

    // Attack 15: Reentrant lock via owned Guard<'s> kept live across re-acquire
    // (both direct `reentrant(@a)` and aliased `nested(@a, @a)`).
    let guard_reentrant_neg = r#"
data Lock { word: AtomicU32; }
data Guard<'s> dropped by unlock { lock: @'s Lock; }

machine acquire(lock: @Lock) terminates? {
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}
machine unlock<'s>(guard: Guard<'s>) terminates? {
    let { lock } = move guard;
    lock.word.store(0, Publish);
}
machine lock_guard<'s>(lock: @'s Lock) -> Guard<'s> terminates? {
    acquire(lock);
    Guard { lock: lock }
}
machine nested<'s>(first: @'s Lock, second: @'s Lock) terminates? {
    let g1: Guard<'s> = lock_guard(first);
    let g2: Guard<'s> = lock_guard(second);
    let _keep: Guard<'s> = move g1;
}
machine build_entry() terminates? {
    let mutable a: Lock;
    a.word.store(0, Publish);
    nested(@a, @a);
}
"#;
    let v15_neg = judge_build_published(
        guard_reentrant_neg,
        &[],
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 15: Aliased reentrant lock via live owned Guard",
        &v15_neg,
    );

    let guard_reentrant_pos = r#"
data Lock { word: AtomicU32; }
data Guard<'s> dropped by unlock { lock: @'s Lock; }

machine acquire(lock: @Lock) terminates? {
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}
machine unlock<'s>(guard: Guard<'s>) terminates? {
    let { lock } = move guard;
    lock.word.store(0, Publish);
}
machine lock_guard<'s>(lock: @'s Lock) -> Guard<'s> terminates? {
    acquire(lock);
    Guard { lock: lock }
}
machine sequential<'s>(lock: @'s Lock) terminates? {
    let g1: Guard<'s> = lock_guard(lock);
    let g2: Guard<'s> = lock_guard(lock);
}
machine build_entry() terminates? {
    let mutable a: Lock;
    a.word.store(0, Publish);
    sequential(@a);
}
"#;
    let v15_pos = judge_build_published(
        guard_reentrant_pos,
        &[],
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_accepted("Attack 15: Sequential dropped owned Guard", &v15_pos);

    // Attack 16: Conditional-branch lock leak across join before re-acquire.
    let attack_16 = r#"
data Lock { word: AtomicU32; }
machine acquire(lock: @Lock) terminates? {
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}
machine release(lock: @Lock) terminates? { lock.word.store(0, Publish); }
machine build_entry(cond: bool) terminates? {
    let mutable a: Lock;
    a.word.store(0, Publish);
    match cond {
        true -> { acquire(@a); },
        false -> {},
    };
    acquire(@a);
    release(@a);
}
"#;
    let v16 = judge_build_published(
        attack_16,
        &[],
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 16: Conditional-branch lock leak across join before re-acquire",
        &v16,
    );
}

#[test]
fn redteam_round4_conditional_and_mutual_recursion_deadlocks() {
    let assert_sync_rejected = |name: &str, verdict: &RouteVerdict| match verdict {
        RouteVerdict::Rejected {
            violations,
            unproved,
            ..
        } if !violations.is_empty() || !unproved.is_empty() => {}
        other => panic!("{name} must be rejected as a deadlock or unproved wait: {other:?}"),
    };

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("activation.omg"),
        core!("reply.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("foundation.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("run.omg"),
        core!("task.omg"),
    ];

    // Attack 17: Conditional PublishSignal (notifier only publishes on `cond == true`;
    // when `cond == false`, waiter deadlocks forever).
    let attack_17 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Signal { ready: AtomicU32; }
data PairRef<'s> { sig: @'s Signal; cond: bool; }

machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine publish_signal(sig: @Signal) terminates? { sig.ready.store(1, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine waiter<'s>(r: PairRef<'s>) -> u8 terminates? {
    await_signal(r.sig);
    1
}
machine maybe_notifier<'s>(r: PairRef<'s>) -> u8 terminates? {
    match r.cond {
        true -> { publish_signal(r.sig); },
        false -> {},
    };
    2
}

machine run_pair<'s>(sig: @'s Signal, cond: bool, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: PairRef<'s> = PairRef { sig: sig, cond: cond };
    let r1: u8 = match |activation|::prepare::<PairRef<'s>, u8, waiter, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, waiter>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: PairRef<'s> = PairRef { sig: sig, cond: cond };
    let r2: u8 = match |activation|::prepare::<PairRef<'s>, u8, maybe_notifier, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, maybe_notifier>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry(cond: bool) blocks? crashes? Abort crashes? Trap terminates? {
    let mutable sig: Signal;
    sig.ready.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@sig, cond, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;

    // Attack 18: Early crash before PublishSignal (notifier may abort before publishing).
    let attack_18 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Signal { ready: AtomicU32; }
data PairRef<'s> { sig: @'s Signal; cond: bool; }

machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine publish_signal(sig: @Signal) terminates? { sig.ready.store(1, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }
machine maybe_crash(cond: bool) crashes? Abort terminates? {
    match cond {
        true -> { crash Abort; },
        false -> {},
    };
}

machine waiter<'s>(r: PairRef<'s>) -> u8 terminates? {
    await_signal(r.sig);
    1
}
machine crashing_notifier<'s>(r: PairRef<'s>) -> u8 crashes? Abort terminates? {
    maybe_crash(r.cond);
    publish_signal(r.sig);
    2
}

machine run_pair<'s>(sig: @'s Signal, cond: bool, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: PairRef<'s> = PairRef { sig: sig, cond: cond };
    let r1: u8 = match |activation|::prepare::<PairRef<'s>, u8, waiter, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, waiter>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: PairRef<'s> = PairRef { sig: sig, cond: cond };
    let r2: u8 = match |activation|::prepare::<PairRef<'s>, u8, crashing_notifier, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, crashing_notifier>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry(cond: bool) blocks? crashes? Abort crashes? Trap terminates? {
    let mutable sig: Signal;
    sig.ready.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@sig, cond, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;

    // Attack 19: Conditional lock release before WaitSignal (waiter only releases L on `cond == true`,
    // then awaits `done` which notifier needs L to publish).
    let attack_19 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Lock { word: AtomicU32; }
data Signal { ready: AtomicU32; }
data Shared { lock: Lock; done: Signal; }
data SharedRef<'s> { shared: @'s Shared; cond: bool; }

machine acquire(lock: @Lock) terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}
machine release(lock: @Lock) terminates? { lock.word.store(0, Publish); }
machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine publish_signal(sig: @Signal) terminates? { sig.ready.store(1, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine maybe_release_waiter<'s>(r: SharedRef<'s>) -> u8 terminates? {
    acquire(@r.shared.lock);
    match r.cond {
        true -> { release(@r.shared.lock); },
        false -> {},
    };
    await_signal(@r.shared.done);
    match r.cond {
        true -> {},
        false -> { release(@r.shared.lock); },
    };
    1
}
machine notifier<'s>(r: SharedRef<'s>) -> u8 terminates? {
    acquire(@r.shared.lock);
    publish_signal(@r.shared.done);
    release(@r.shared.lock);
    2
}

machine run_pair<'s>(sh: @'s Shared, cond: bool, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: SharedRef<'s> = SharedRef { shared: sh, cond: cond };
    let r1: u8 = match |activation|::prepare::<SharedRef<'s>, u8, maybe_release_waiter, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SharedRef<'s>, u8, maybe_release_waiter>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: SharedRef<'s> = SharedRef { shared: sh, cond: cond };
    let r2: u8 = match |activation|::prepare::<SharedRef<'s>, u8, notifier, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SharedRef<'s>, u8, notifier>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry(cond: bool) blocks? crashes? Abort crashes? Trap terminates? {
    let mutable sh: Shared;
    sh.lock.word.store(0, Publish);
    sh.done.ready.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@sh, cond, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;

    // Attack 20: Two-state ping<->pong unmodeled atomic spin loop (nested machine cycle).
    let attack_20 = r#"
data Flag { held: AtomicU32; }
machine ping(flag: @Flag) terminates? {
    let observed: u32 = flag.held.load(Receive);
    let transformed: u32 = (observed * 3u32) + 7u32;
    transition transformed == 10u32 {
        true -> pong(flag),
        _ -> done()
    }
    machine pong(flag: @Flag) terminates? {
        transition true {
            true -> ping(flag),
            _ -> done()
        }
    }
    machine done() {}
}
machine build_entry() terminates? {
    let mutable flag: Flag;
    flag.held.store(1, Publish);
    ping(@flag);
}
"#;

    let v17 = judge_build_published(
        attack_17,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected("Attack 17: Conditional PublishSignal", &v17);

    // The notifier must execute before its publication can reach the waiter.
    let unconditional = attack_17.replace(
        "match r.cond {\n        true -> { publish_signal(r.sig); },\n        false -> {},\n    };",
        "publish_signal(r.sig);",
    );
    let later = judge_build_published(
        &unconditional,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "a later publication cannot release the current worker",
        &later,
    );
    let notifier_first = reverse_steps(attack_17, "waiter", "maybe_notifier");
    let verdict = judge_build_published(
        &notifier_first,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected("the notifier can leave the signal clear", &verdict);
    let v17_pos = judge_build_published(
        &reverse_steps(&unconditional, "waiter", "maybe_notifier"),
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(v17_pos, RouteVerdict::Accepted(_)),
        "Attack 17 positive twin (unconditional publish) must pass: {v17_pos:?}"
    );

    let v18 = judge_build_published(
        attack_18,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected("Attack 18: Early crash before PublishSignal", &v18);

    let v19 = judge_build_published(
        attack_19,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 19: Conditional lock release before WaitSignal",
        &v19,
    );

    let v20 = judge_build_published(
        attack_20,
        &[],
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 20: Mutual-recursion unmodeled spin (ping->pong->ping)",
        &v20,
    );
}

#[test]
fn redteam_round5_signal_reset_and_callback_deadlocks() {
    let assert_sync_rejected = |name: &str, verdict: &RouteVerdict| match verdict {
        RouteVerdict::Rejected {
            violations,
            unproved,
            ..
        } if !violations.is_empty() || !unproved.is_empty() => {}
        other => panic!("{name} must be rejected as a deadlock or unproved wait: {other:?}"),
    };

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("activation.omg"),
        core!("reply.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("foundation.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("run.omg"),
        core!("task.omg"),
    ];

    // Attack 21: Signal flicker/reset (notifier publishes 1 then immediately resets to 0;
    // if notifier runs before waiter checks, waiter deadlocks forever).
    let attack_21 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Signal { ready: AtomicU32; }
data SigRef<'s> { sig: @'s Signal; }

machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine publish_signal(sig: @Signal) terminates? { sig.ready.store(1, Publish); }
machine reset_signal(sig: @Signal) terminates? { sig.ready.store(0, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine waiter<'s>(r: SigRef<'s>) -> u8 terminates? { await_signal(r.sig); 1 }
machine flicker<'s>(r: SigRef<'s>) -> u8 terminates? {
    publish_signal(r.sig);
    reset_signal(r.sig);
    2
}

machine run_pair<'s>(sig: @'s Signal, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: SigRef<'s> = SigRef { sig: sig };
    let r1: u8 = match |activation|::prepare::<SigRef<'s>, u8, waiter, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SigRef<'s>, u8, waiter>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: SigRef<'s> = SigRef { sig: sig };
    let r2: u8 = match |activation|::prepare::<SigRef<'s>, u8, flicker, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SigRef<'s>, u8, flicker>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry() blocks? crashes? Abort crashes? Trap terminates? {
    let mutable sig: Signal;
    sig.ready.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@sig, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;

    // Attack 22: Reset of a pre-initialized signal (signal starts at 1, but W2 resets it to 0).
    let attack_22 = attack_21
        .replace(
            "let mutable sig: Signal;\n    sig.ready.store(0, Publish);",
            "let mutable sig: Signal;\n    sig.ready.store(1, Publish);",
        )
        .replace(
            "publish_signal(r.sig);\n    reset_signal(r.sig);",
            "reset_signal(r.sig);",
        );

    // Attack 23: Owned Guard<'s> held across WaitSignal (mixed Guard + Signal deadlock).
    let attack_23 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Lock { word: AtomicU32; }
data Signal { ready: AtomicU32; }
data SharedRef<'s> { lock: @'s Lock; done: @'s Signal; }
data Guard<'s> dropped by unlock { lock: @'s Lock; }

machine acquire(lock: @Lock) terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}
machine release(lock: @Lock) terminates? { lock.word.store(0, Publish); }
machine unlock<'s>(guard: Guard<'s>) terminates? {
    let { lock } = move guard;
    lock.word.store(0, Publish);
}
machine lock_guard<'s>(lock: @'s Lock) -> Guard<'s> terminates? {
    acquire(lock);
    Guard { lock: lock }
}
machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine publish_signal(sig: @Signal) terminates? { sig.ready.store(1, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine guard_waiter<'s>(r: SharedRef<'s>) -> u8 terminates? {
    let { lock, done } = move r;
    let g: Guard<'s> = lock_guard(lock);
    await_signal(done);
    unlock(move g);
    1
}
machine notifier<'s>(r: SharedRef<'s>) -> u8 terminates? {
    let { lock, done } = move r;
    acquire(lock);
    publish_signal(done);
    release(lock);
    2
}

machine run_pair<'s>(lock: @'s Lock, done: @'s Signal, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: SharedRef<'s> = SharedRef { lock: lock, done: done };
    let r1: u8 = match |activation|::prepare::<SharedRef<'s>, u8, guard_waiter, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SharedRef<'s>, u8, guard_waiter>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: SharedRef<'s> = SharedRef { lock: lock, done: done };
    let r2: u8 = match |activation|::prepare::<SharedRef<'s>, u8, notifier, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SharedRef<'s>, u8, notifier>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry() blocks? crashes? Abort crashes? Trap terminates? {
    let mutable lock: Lock;
    let mutable done: Signal;
    lock.word.store(0, Publish);
    done.ready.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@lock, @done, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;

    // Attack 24: Runtime callback (`callable`) hiding an AB-BA lock cycle while no lock is
    // held at the call site.
    let attack_24 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Lock { word: AtomicU32; }
data Pair { first: Lock; second: Lock; }
data PairRef<'s> { pair: @'s Pair; }
data PairOp = machine(pair: @Pair) -> u8 reaches none terminates?;

machine acquire(lock: @Lock) reaches none terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() reaches none {}
}
machine release(lock: @Lock) reaches none terminates? { lock.word.store(0, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine do_ba(pair: @Pair) -> u8 reaches none terminates? {
    acquire(@pair.second);
    acquire(@pair.first);
    release(@pair.first);
    release(@pair.second);
    2
}
machine worker_ab<'s>(r: PairRef<'s>) -> u8 reaches none terminates? {
    acquire(@r.pair.first);
    acquire(@r.pair.second);
    release(@r.pair.second);
    release(@r.pair.first);
    1
}
machine worker_ba_via_cb<'s>(r: PairRef<'s>) -> u8 reaches none terminates? {
    let cb: PairOp = do_ba;
    cb(r.pair)
}

machine run_pair<'s>(pair: @'s Pair, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: PairRef<'s> = PairRef { pair: pair };
    let r1: u8 = match |activation|::prepare::<PairRef<'s>, u8, worker_ab, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, worker_ab>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: PairRef<'s> = PairRef { pair: pair };
    let r2: u8 = match |activation|::prepare::<PairRef<'s>, u8, worker_ba_via_cb, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, worker_ba_via_cb>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry() blocks? crashes? Abort crashes? Trap terminates? {
    let mutable pair: Pair;
    pair.first.word.store(0, Publish);
    pair.second.word.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@pair, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;

    let v21 = judge_build_published(
        attack_21,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected("Attack 21: Signal flicker/reset", &v21);

    let unconditional = attack_21.replace(
        "publish_signal(r.sig);\n    reset_signal(r.sig);",
        "publish_signal(r.sig);",
    );
    let later = judge_build_published(
        &unconditional,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "a later publication cannot release the current worker",
        &later,
    );
    let notifier_first = reverse_steps(attack_21, "waiter", "flicker");
    let verdict = judge_build_published(
        &notifier_first,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected("the notifier can leave the signal clear", &verdict);
    let v21_pos = judge_build_published(
        &reverse_steps(&unconditional, "waiter", "flicker"),
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(v21_pos, RouteVerdict::Accepted(_)),
        "Attack 21 positive twin (publish without reset) must pass: {v21_pos:?}"
    );

    let v22 = judge_build_published(
        &attack_22,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(v22, RouteVerdict::Accepted(_)),
        "the first waiter reads the pre-initialized signal"
    );
    let reset_first = reverse_steps(&attack_22, "waiter", "flicker");
    let v22 = judge_build_published(
        &reset_first,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected("the reset clears the signal before the waiter runs", &v22);

    let v23 = judge_build_published(
        attack_23,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected("Attack 23: Owned Guard held across WaitSignal", &v23);

    let v24 = judge_build_published(
        attack_24,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(v24, RouteVerdict::Accepted(_)),
        "the selected callback acquires two locks already released by the first step"
    );

    let v24_pos = judge_build_published(
        &attack_24.replace(
            "acquire(@pair.second);\n    acquire(@pair.first);\n    release(@pair.first);\n    release(@pair.second);",
            "acquire(@pair.first);\n    acquire(@pair.second);\n    release(@pair.second);\n    release(@pair.first);",
        ),
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(v24_pos, RouteVerdict::Accepted(_)),
        "Attack 24 positive twin (consistent-order callback) must pass: {v24_pos:?}"
    );
}

#[test]
fn redteam_round6_structural_soundness_boundaries() {
    let assert_sync_rejected = |name: &str, verdict: &RouteVerdict| match verdict {
        RouteVerdict::Rejected {
            violations,
            unproved,
            ..
        } if !violations.is_empty() || !unproved.is_empty() => {}
        other => panic!("{name} must be rejected as a deadlock or unproved wait: {other:?}"),
    };

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("activation.omg"),
        core!("reply.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("foundation.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("run.omg"),
        core!("task.omg"),
    ];

    // Attack 25: Opaque parameterized runtime callback passed into a concurrent worker
    // (resolve_callback_targets cannot see the target, so concurrent composition must fail closed).
    let attack_25 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Lock { word: AtomicU32; }
data Pair { first: Lock; second: Lock; }
data PairOp = machine(pair: @Pair) -> u8 reaches none terminates?;
data PairRef<'s> { pair: @'s Pair; op: PairOp; }

machine acquire(lock: @Lock) reaches none terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() reaches none {}
}
machine release(lock: @Lock) reaches none terminates? { lock.word.store(0, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine do_ab(pair: @Pair) -> u8 reaches none terminates? {
    acquire(@pair.first);
    acquire(@pair.second);
    release(@pair.second);
    release(@pair.first);
    1
}
machine do_ba(pair: @Pair) -> u8 reaches none terminates? {
    acquire(@pair.second);
    acquire(@pair.first);
    release(@pair.first);
    release(@pair.second);
    2
}

machine worker_ab<'s>(r: PairRef<'s>) -> u8 reaches none terminates? {
    acquire(@r.pair.first);
    acquire(@r.pair.second);
    release(@r.pair.second);
    release(@r.pair.first);
    1
}
machine worker_opaque_cb<'s>(r: PairRef<'s>) -> u8 reaches none terminates? {
    let cb: PairOp = r.op;
    cb(r.pair)
}

machine run_pair<'s>(pair: @'s Pair, op: PairOp, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: PairRef<'s> = PairRef { pair: pair, op: op };
    let r1: u8 = match |activation|::prepare::<PairRef<'s>, u8, worker_ab, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, worker_ab>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: PairRef<'s> = PairRef { pair: pair, op: op };
    let r2: u8 = match |activation|::prepare::<PairRef<'s>, u8, worker_opaque_cb, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, worker_opaque_cb>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry(cond: bool) blocks? crashes? Abort crashes? Trap terminates? {
    let mutable pair: Pair;
    pair.first.word.store(0, Publish);
    pair.second.word.store(0, Publish);
    let op: PairOp = match cond {
        true -> do_ab,
        false -> do_ba,
    };
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@pair, op, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;
    let v25 = judge_build_published(
        attack_25,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 25: Opaque parameterized runtime callback in concurrent worker",
        &v25,
    );

    // Attack 26: Non-literal runtime store resetting a pre-initialized completion signal.
    let attack_26 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Signal { ready: AtomicU32; }
data SigRef<'s> { sig: @'s Signal; val: u32; }

machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine write_runtime(sig: @Signal, v: u32) terminates? { sig.ready.store(v, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine waiter<'s>(r: SigRef<'s>) -> u8 terminates? { await_signal(r.sig); 1 }
machine writer<'s>(r: SigRef<'s>) -> u8 terminates? { write_runtime(r.sig, r.val); 2 }

machine run_pair<'s>(sig: @'s Signal, val: u32, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: SigRef<'s> = SigRef { sig: sig, val: val };
    let r1: u8 = match |activation|::prepare::<SigRef<'s>, u8, waiter, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SigRef<'s>, u8, waiter>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: SigRef<'s> = SigRef { sig: sig, val: val };
    let r2: u8 = match |activation|::prepare::<SigRef<'s>, u8, writer, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SigRef<'s>, u8, writer>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry(val: u32) blocks? crashes? Abort crashes? Trap terminates? {
    let mutable sig: Signal;
    sig.ready.store(1, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@sig, val, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;
    let v26 = judge_build_published(
        attack_26,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 26: Non-literal runtime store resetting pre-initialized signal",
        &v26,
    );

    // Attack 27: Atomic RMW (`swap`) resetting a pre-initialized completion signal.
    let attack_27 = attack_26.replace(
        "sig.ready.store(v, Publish);",
        "let _: u32 = sig.ready.swap(0u32, ReceivePublish);",
    );
    let v27 = judge_build_published(
        &attack_27,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 27: Atomic RMW swap resetting pre-initialized signal",
        &v27,
    );
}

#[test]
fn redteam_round7_final_verification_deadlocks() {
    let assert_sync_rejected = |name: &str, verdict: &RouteVerdict| match verdict {
        RouteVerdict::Rejected {
            violations,
            unproved,
            ..
        } if !violations.is_empty() || !unproved.is_empty() => {}
        other => panic!("{name} must be rejected as a deadlock or unproved wait: {other:?}"),
    };

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("access/access.omg"),
        core!("activation.omg"),
        core!("reply.omg"),
        core!("algebra.omg"),
        core!("assembly.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("foundation.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("run.omg"),
        core!("task.omg"),
    ];

    // Attack 28: Branch-local WaitSignal while holding L on one branch while sibling branch
    // releases L (tests CFG-exact held_locks on WaitSignal + RPO ordering).
    let attack_28 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Lock { word: AtomicU32; }
data Signal { ready: AtomicU32; }
data Shared { lock: Lock; done: Signal; }
data SharedRef<'s> { shared: @'s Shared; cond: bool; }

machine acquire(lock: @Lock) terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() {}
}
machine release(lock: @Lock) terminates? { lock.word.store(0, Publish); }
machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine publish_signal(sig: @Signal) terminates? { sig.ready.store(1, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine branch_waiter<'s>(r: SharedRef<'s>) -> u8 terminates? {
    acquire(@r.shared.lock);
    match r.cond {
        false -> { release(@r.shared.lock); },
        true -> {
            await_signal(@r.shared.done);
            release(@r.shared.lock);
        },
    };
    1
}
machine notifier<'s>(r: SharedRef<'s>) -> u8 terminates? {
    acquire(@r.shared.lock);
    publish_signal(@r.shared.done);
    release(@r.shared.lock);
    2
}

machine run_pair<'s>(sh: @'s Shared, cond: bool, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: SharedRef<'s> = SharedRef { shared: sh, cond: cond };
    let r1: u8 = match |activation|::prepare::<SharedRef<'s>, u8, branch_waiter, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SharedRef<'s>, u8, branch_waiter>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: SharedRef<'s> = SharedRef { shared: sh, cond: cond };
    let r2: u8 = match |activation|::prepare::<SharedRef<'s>, u8, notifier, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SharedRef<'s>, u8, notifier>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry(cond: bool) blocks? crashes? Abort crashes? Trap terminates? {
    let mutable sh: Shared;
    sh.lock.word.store(0, Publish);
    sh.done.ready.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@sh, cond, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;
    let v28 = judge_build_published(
        attack_28,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 28: Branch-local WaitSignal while holding L against sibling release",
        &v28,
    );

    // Attack 29: 2-level helper calling maybe_crash before publish_signal.
    let attack_29 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Signal { ready: AtomicU32; }
data SigRef<'s> { sig: @'s Signal; cond: bool; }

machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine publish_signal(sig: @Signal) terminates? { sig.ready.store(1, Publish); }
machine maybe_crash(cond: bool) crashes? Abort terminates? {
    match cond {
        true -> { crash Abort; },
        false -> {},
    };
}
machine helper_publish(sig: @Signal, cond: bool) crashes? Abort terminates? {
    maybe_crash(cond);
    publish_signal(sig);
}
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine waiter<'s>(r: SigRef<'s>) -> u8 terminates? { await_signal(r.sig); 1 }
machine notifier<'s>(r: SigRef<'s>) -> u8 crashes? Abort terminates? {
    helper_publish(r.sig, r.cond);
    2
}

machine run_pair<'s>(sig: @'s Signal, cond: bool, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: SigRef<'s> = SigRef { sig: sig, cond: cond };
    let r1: u8 = match |activation|::prepare::<SigRef<'s>, u8, waiter, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SigRef<'s>, u8, waiter>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: SigRef<'s> = SigRef { sig: sig, cond: cond };
    let r2: u8 = match |activation|::prepare::<SigRef<'s>, u8, notifier, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SigRef<'s>, u8, notifier>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry(cond: bool) blocks? crashes? Abort crashes? Trap terminates? {
    let mutable sig: Signal;
    sig.ready.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@sig, cond, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;
    let v29 = judge_build_published(
        attack_29,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 29: 2-level helper crashing before publish_signal",
        &v29,
    );

    // Attack 30: Conditional reset of a pre-initialized signal.
    let attack_30 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Signal { ready: AtomicU32; }
data SigRef<'s> { sig: @'s Signal; cond: bool; }

machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine reset_signal(sig: @Signal) terminates? { sig.ready.store(0, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine waiter<'s>(r: SigRef<'s>) -> u8 terminates? { await_signal(r.sig); 1 }
machine maybe_reset<'s>(r: SigRef<'s>) -> u8 terminates? {
    match r.cond {
        true -> { reset_signal(r.sig); },
        false -> {},
    };
    2
}

machine run_pair<'s>(sig: @'s Signal, cond: bool, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: SigRef<'s> = SigRef { sig: sig, cond: cond };
    let r1: u8 = match |activation|::prepare::<SigRef<'s>, u8, waiter, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SigRef<'s>, u8, waiter>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: SigRef<'s> = SigRef { sig: sig, cond: cond };
    let r2: u8 = match |activation|::prepare::<SigRef<'s>, u8, maybe_reset, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SigRef<'s>, u8, maybe_reset>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

machine build_entry(cond: bool) blocks? crashes? Abort crashes? Trap terminates? {
    let mutable sig: Signal;
    sig.ready.store(1, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@sig, cond, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;
    let v30 = judge_build_published(
        attack_30,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 30: Conditional reset of pre-initialized signal",
        &v30,
    );

    // Attack 31: Single-worker self-deadlock (L < L) through a runtime callback.
    let attack_31 = r#"
data Lock { word: AtomicU32; }
data LockOp = machine(lock: @Lock) reaches none terminates?;

machine acquire(lock: @Lock) reaches none terminates? {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() reaches none {}
}
machine release(lock: @Lock) reaches none terminates? { lock.word.store(0, Publish); }
machine build_entry() reaches none terminates? {
    let mutable a: Lock;
    a.word.store(0, Publish);
    let cb: LockOp = acquire;
    acquire(@a);
    cb(@a);
    release(@a);
}
"#;
    let v31 = judge_build_published(
        attack_31,
        &[],
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 31: Single-worker self-deadlock through runtime callback",
        &v31,
    );

    // Attack 32: 3-worker asymmetric chained deadlock (W1: await S1; W2: await S2, pub S1; W3: await S1, pub S2).
    let attack_32 = r#"
use {omega}/language/core/activation.omg;
use {omega}/language/core/task.omg;

data Signal { ready: AtomicU32; }
data Pair { s1: Signal; s2: Signal; }
data PairRef<'s> { pair: @'s Pair; }

machine await_signal(sig: @Signal) terminates? {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() {}
}
machine publish_signal(sig: @Signal) terminates? { sig.ready.store(1, Publish); }
machine fail() -> u8 crashes? Abort terminates? { crash Abort; }

machine w1<'s>(r: PairRef<'s>) -> u8 terminates? { await_signal(@r.pair.s1); 1 }
machine w2<'s>(r: PairRef<'s>) -> u8 terminates? { await_signal(@r.pair.s2); publish_signal(@r.pair.s1); 2 }
machine w3<'s>(r: PairRef<'s>) -> u8 terminates? { await_signal(@r.pair.s1); publish_signal(@r.pair.s2); 3 }

machine run_trio<'s>(p: @'s Pair, s1: @'s mutable [u8], s2: @'s mutable [u8], s3: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: PairRef<'s> = PairRef { pair: p };
    let r1: u8 = match |activation|::prepare::<PairRef<'s>, u8, w1, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, w1>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: PairRef<'s> = PairRef { pair: p };
    let r2: u8 = match |activation|::prepare::<PairRef<'s>, u8, w2, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, w2>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i3: PairRef<'s> = PairRef { pair: p };
    let r3: u8 = match |activation|::prepare::<PairRef<'s>, u8, w3, |task|::ActivationStorage::Fixed>(move i3, s3) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, w3>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2 +% r3
}

machine build_entry() blocks? crashes? Abort crashes? Trap terminates? {
    let mutable p: Pair;
    p.s1.ready.store(0, Publish);
    p.s2.ready.store(0, Publish);
    let mutable s1: [u8; 65536];
    let mutable s2: [u8; 65536];
    let mutable s3: [u8; 65536];
    let _: u8 = blocks? run_trio(@p, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64], @mutable s3[0u64..65536u64]);
}
"#;
    let v32 = judge_build_published(
        attack_32,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert_sync_rejected(
        "Attack 32: 3-worker asymmetric chained signal deadlock",
        &v32,
    );
}
