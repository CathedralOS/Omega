// Each negative program is checked before execution so a missed cycle cannot hang the test.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::program::project;

pub(super) const SOURCE: &str =
    include_str!("../../fixtures/synchronization/positive/linear_waits/main.omg");
pub(super) const BUILD: &str =
    include_str!("../../fixtures/synchronization/positive/linear_waits/build.omg");
pub(super) const ENTER: &str = "blocks? exercise(@first, @second, @mutable slot);";
const RELEASE: &str = "|synchronization|::release::<u64>(move outer);";
const INNER: &str = "let inner:";

pub(super) fn check(source: &str, refusal: Option<&str>) {
    check_with_build(source, BUILD, refusal);
}

fn check_with_build(source: &str, build: &str, refusal: Option<&str>) {
    let scratch = project::stage(
        "linear-guards",
        &[("main.omg", source), ("build.omg", build)],
    );
    let root = scratch.path();
    let (built, report) = project::status(&project::omega(
        root,
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    ));
    if let Some(reason) = refusal {
        assert!(
            !built
                && !report.contains("internal compiler error")
                && (report.contains(reason)
                    || (reason == "linear value is still held"
                        && report
                            .contains("component disposition needs an established active case"))),
            "expected rejection containing {reason:?}, built={built}: {report}"
        );
        return;
    }
    assert!(built, "{report}");
    let (ran, report) = project::status(&project::omega(
        root,
        &[
            "run",
            "--target",
            "linux_x86_64",
            "--psi-work-budget",
            "100000",
            "build.omg",
        ],
    ));
    assert!(ran, "{report}");
    project::assert_native_returns(&root.join("out/linear_waits"), "linear guards");
}

#[test]
fn returning_after_release_allows_reacquisition() {
    let acquire = SOURCE
        .lines()
        .find(|line| line.contains("let outer:"))
        .unwrap();
    let first_only = exercise(&format!("{acquire}\n    {RELEASE}"));
    check(
        &first_only.replace(ENTER, &format!("{ENTER}\n    {ENTER}")),
        None,
    );
}

#[test]
fn every_guard_must_be_consumed() {
    check(
        &SOURCE.replace(RELEASE, ""),
        Some("linear value is still held"),
    );
}

#[test]
fn reacquisition_before_release_forms_a_self_loop() {
    let alias = SOURCE.replace("@first, @second", "@first, @first");
    check(&alias, Some("deadlock"));
    check(
        &alias
            .replace(RELEASE, "")
            .replace(INNER, &format!("{RELEASE}\n    {INNER}")),
        None,
    );
}

#[test]
fn releasing_a_sibling_does_not_end_the_first_guard() {
    let acquire = SOURCE.lines().find(|line| line.contains(INNER)).unwrap();
    let retry = acquire
        .replace("inner:", "again:")
        .replace("(second)", "(first)");
    let retake = format!("{retry}\n    |synchronization|::release::<u64>(move again);");
    check(
        &SOURCE.replace(RELEASE, &format!("{RELEASE}\n{retake}")),
        None,
    );
    check(
        &SOURCE.replace(RELEASE, &format!("{retake}\n    {RELEASE}")),
        Some("deadlock"),
    );
}

#[test]
fn a_moved_guard_retains_the_original_lock() {
    let moved = SOURCE.replace(INNER, "let kept: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = move outer;\n    let inner:").replace("move outer);","move kept);");
    check(&moved, None);
    check(
        &moved.replace("@first, @second", "@first, @first"),
        Some("deadlock"),
    );
}

#[test]
fn machine_lock_order_follows_actual_arguments() {
    let reverse = ENTER.replace("@first, @second", "@second, @first");
    check(SOURCE, None);
    check(
        &SOURCE.replace(ENTER, &format!("{ENTER}\n    {reverse}")),
        Some("cycle"),
    );
}

#[test]
fn completion_and_guard_waits_share_one_order() {
    let acquire = SOURCE
        .lines()
        .find(|line| line.contains("let outer:"))
        .unwrap();
    let completion = "let completion: |synchronization|::Completion<'storage, u64> = |synchronization|::oneshot::<u64>(slot);";
    let fulfill = "|synchronization|::fulfill::<u64>(move completion.obligation, 42u64);";
    let wait = "let answer: u64 = blocks? |synchronization|::wait::<u64>(move completion.awaiter);";
    // The responder holds the obligation while taking first, then fulfills it.
    // The caller holds second while waiting. Aliasing first and second closes
    // a cycle without waiting on an obligation held by the same participant.
    let inner = SOURCE.lines().find(|line| line.contains(INNER)).unwrap();
    let release_inner = "|synchronization|::release::<u64>(move inner);";
    let body = format!(
        "    {completion}\n{acquire}\n    {RELEASE}\n    {fulfill}\n{inner}\n    {wait}\n    {release_inner}"
    );
    let source = exercise(&body);
    check(&source, None);
    check(
        &source.replace("@first, @second", "@first, @first"),
        Some("cycle"),
    );
}

#[test]
fn prepared_workers_share_one_lock_order() {
    let workers = include_str!("../../fixtures/synchronization/positive/linear_waits/workers.omg");
    let source = SOURCE.replace("use {omega}/language/core/concurrency/synchronization.omg;", "")
        .replace("use {omega}/language/core/concurrency/wait_wake.omg;", "")
        .replace(
            "public machine main()\n    reaches |wait_wake|::WaitWake\n    blocks? {",
            "public machine main()\n    reaches |wait_wake|::WaitWake\n    blocks?\n    crashes? Trap\n    crashes? Abort {",
        )
        .replace(ENTER,r#"mutable first_stack: [u8; 65536];
    mutable second_stack: [u8; 65536];
    let _: u8 = blocks? run_pair(@first, @second, @mutable first_stack[..], @mutable second_stack[..]);"#);
    let inverted = source.replace("machine exercise", &format!("{workers}\nmachine exercise"));
    check(&inverted.replace("u8, worker_ba", "u8, worker_ab"), None);
    check(&inverted, Some("cycle"));
}

fn exercise(body: &str) -> String {
    let (signature, rest) = SOURCE.split_once("    let outer:").unwrap();
    let (_, entry) = rest.split_once(RELEASE).unwrap();
    format!("{signature}{body}{entry}")
}

#[test]
fn receiving_from_an_empty_channel_requires_the_sender_to_close_first() {
    let open = "mutable stream: |synchronization|::Channel<'storage, u64> = |synchronization|::channel::<u64>(slot);\n    let sender: |synchronization|::ChannelSender<'storage, u64> in |synchronization|::ChannelSender::Open<u64> = move stream.sender;\n    mutable receiver: |synchronization|::ChannelReceiver<'storage, u64> in |synchronization|::ChannelReceiver::Listening<u64> = move stream.receiver;";
    let close = "|synchronization|::close::<u64>(move sender);";
    let receive = "let last: |synchronization|::Delivery<u64> = blocks? |synchronization|::receive::<u64>(@mutable receiver);";
    let close_rx = "let _: |synchronization|::ReceiverCloseOutcome<u64> = |synchronization|::close_receiver::<u64>(move receiver);";
    check(
        &exercise(&format!("{open}\n{close}\n{receive}\n{close_rx}")),
        None,
    );
    check(
        &exercise(&format!("{open}\n{receive}\n{close}\n{close_rx}")),
        Some("deadlock"),
    );
}

#[test]
fn single_thread_channel_interleaving_passes_while_double_send_self_deadlocks() {
    let open = "mutable stream: |synchronization|::Channel<'storage, u64> = |synchronization|::channel::<u64>(slot);\n    mutable sender: |synchronization|::ChannelSender<'storage, u64> in |synchronization|::ChannelSender::Open<u64> = move stream.sender;\n    mutable receiver: |synchronization|::ChannelReceiver<'storage, u64> in |synchronization|::ChannelReceiver::Listening<u64> = move stream.receiver;";
    let send1 = "let _: |synchronization|::SendOutcome<u64> = blocks? |synchronization|::send::<u64>(@mutable sender, 1u64);";
    let send2 = "let _: |synchronization|::SendOutcome<u64> = blocks? |synchronization|::send::<u64>(@mutable sender, 2u64);";
    let recv1 = "let _: |synchronization|::Delivery<u64> = blocks? |synchronization|::receive::<u64>(@mutable receiver);";
    let recv2 = "let _: |synchronization|::Delivery<u64> = blocks? |synchronization|::receive::<u64>(@mutable receiver);";
    let close_tx = "|synchronization|::close::<u64>(move sender);";
    let close_rx = "let _: |synchronization|::ReceiverCloseOutcome<u64> = |synchronization|::close_receiver::<u64>(move receiver);";
    // Valid single-threaded interleaving: KnownEmpty -> send -> KnownFull -> receive -> KnownEmpty -> send -> KnownFull -> receive.
    check(
        &exercise(&format!(
            "{open}\n{send1}\n{recv1}\n{send2}\n{recv2}\n{close_tx}\n{close_rx}"
        )),
        None,
    );
    // Invalid single-threaded double-send: 2nd send into KnownFull while holding ChannelReceiver forms a self-loop.
    check(
        &exercise(&format!(
            "{open}\n{send1}\n{send2}\n{recv1}\n{close_tx}\n{close_rx}"
        )),
        Some("deadlock"),
    );
    // Closing the receiver first consumes ChannelReceiver, so a subsequent send returns Closed without deadlocking.
    check(
        &exercise(&format!("{open}\n{close_rx}\n{send1}\n{close_tx}")),
        None,
    );
}

#[test]
fn lock_and_channel_backpressure_cycle_is_rejected() {
    let acquire_first = SOURCE
        .lines()
        .find(|line| line.contains("let outer:"))
        .unwrap();
    let acquire_second = SOURCE.lines().find(|line| line.contains(INNER)).unwrap();
    let release_second = "|synchronization|::release::<u64>(move inner);";
    let open = "mutable stream: |synchronization|::Channel<'storage, u64> = |synchronization|::channel::<u64>(slot);\n    mutable sender: |synchronization|::ChannelSender<'storage, u64> in |synchronization|::ChannelSender::Open<u64> = move stream.sender;\n    mutable receiver: |synchronization|::ChannelReceiver<'storage, u64> in |synchronization|::ChannelReceiver::Listening<u64> = move stream.receiver;";
    let close_rx = "let _: |synchronization|::ReceiverCloseOutcome<u64> = |synchronization|::close_receiver::<u64>(move receiver);";
    let send = "let _: |synchronization|::SendOutcome<u64> = blocks? |synchronization|::send::<u64>(@mutable sender, 1u64);";
    let close_tx = "|synchronization|::close::<u64>(move sender);";
    // Holding ChannelReceiver while acquiring `second` records ChannelReceiver(slot) -> Guard(second).
    // After closing the receiver (degrading local occupancy to Unknown), holding Guard(first)
    // while calling `send` records Guard(first) -> ChannelReceiver(slot).
    // Distinct locks form an acyclic chain; aliasing first == second closes a 2-cycle.
    let body = format!(
        "    {open}\n{acquire_second}\n    {release_second}\n    {close_rx}\n{acquire_first}\n    {send}\n    {RELEASE}\n    {close_tx}"
    );
    let source = exercise(&body);
    check(&source, None);
    check(
        &source.replace("@first, @second", "@first, @first"),
        Some("cycle"),
    );
}

#[test]
fn a_single_permit_must_be_returned_before_reacquisition() {
    let pool = "let pool: |synchronization|::PermitPool<u64> in |synchronization|::PermitPool::Bounded<u64> = |synchronization|::permit_pool::<u64>(1u64);";
    let acquire = "let ticket: |synchronization|::Permit<u64> in |synchronization|::Permit::Reserved<u64> = blocks? |synchronization|::acquire_permit::<u64>(@pool);";
    let release = "|synchronization|::release_permit::<u64>(move ticket);";
    let again = acquire.replace("ticket:", "second_ticket:");
    let finish = release.replace("move ticket", "move second_ticket");
    check(
        &exercise(&format!("{pool}\n{acquire}\n{release}\n{again}\n{finish}")),
        None,
    );
    check(
        &exercise(&format!("{pool}\n{acquire}\n{again}\n{finish}\n{release}")),
        Some("deadlock"),
    );
}

#[test]
fn a_forwarded_acquisition_keeps_the_callers_lock_identity() {
    let helper_source = r#"
machine enter<'storage>(lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>)
    -> |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64>
    reaches |wait_wake|::WaitWake blocks? {
    blocks? |synchronization|::acquire::<u64>(lock)
}
"#;
    let forwarded = SOURCE.replace("|synchronization|::acquire::<u64>", "enter") + helper_source;
    check(&forwarded, None);
    check(
        &forwarded.replace("@first, @second", "@first, @first"),
        Some("deadlock"),
    );
}

#[test]
fn callback_reentry_requires_release_before_the_call() {
    let helper_source = r#"
data LockOperation = machine(lock: @|synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>)
    reaches |wait_wake|::WaitWake blocks?;

machine take_and_release<'storage>(lock: @'storage |synchronization|::Lock<u64> in |synchronization|::Lock::Initialized<u64>)
    reaches |wait_wake|::WaitWake blocks? {
    let guard: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(lock);
    |synchronization|::release::<u64>(move guard);
}
"#;
    let acquire = SOURCE
        .lines()
        .find(|line| line.contains("let outer:"))
        .unwrap();
    let call = "blocks? invoke callback(first);";
    let body = format!(
        "    let callback: LockOperation = take_and_release;\n{acquire}\n    {RELEASE}\n    {call}"
    );
    check(&(exercise(&body) + helper_source), None);
    let nested = body
        .replace(RELEASE, "")
        .replace(call, &format!("{call}\n    {RELEASE}"));
    check(&(exercise(&nested) + helper_source), Some("deadlock"));
}

#[test]
fn terminating_caller_keeps_loop_termination_checking_when_using_locks_and_channels() {
    // Positive: a terminating caller (no `terminates?`) exercises all five core
    // blocking waits (`acquire`, `acquire_permit`, `wait`, `send`, `receive`)
    // paying `blocks?` only, and agrees between Psi and native execution.
    let body = r#"
    let guard: |synchronization|::Guard<'storage, u64> in |synchronization|::Guard::Held<u64> = blocks? |synchronization|::acquire::<u64>(first);
    |synchronization|::release::<u64>(move guard);
    let pool: |synchronization|::PermitPool<u64> in |synchronization|::PermitPool::Bounded<u64> = |synchronization|::permit_pool::<u64>(1u64);
    let permit: |synchronization|::Permit<u64> in |synchronization|::Permit::Reserved<u64> = blocks? |synchronization|::acquire_permit::<u64>(@pool);
    |synchronization|::release_permit::<u64>(move permit);
    mutable oneshot_slot: |synchronization|::Slot<u64>;
    let completion: |synchronization|::Completion<u64> = |synchronization|::oneshot::<u64>(@mutable oneshot_slot);
    |synchronization|::fulfill::<u64>(move completion.obligation, 11u64);
    let _: u64 = blocks? |synchronization|::wait::<u64>(move completion.awaiter);
    mutable stream: |synchronization|::Channel<'storage, u64> = |synchronization|::channel::<u64>(slot);
    let _: |synchronization|::SendOutcome<u64> = blocks? |synchronization|::send::<u64>(@mutable stream.sender, 12u64);
    let _: |synchronization|::Delivery<u64> = blocks? |synchronization|::receive::<u64>(@mutable stream.receiver);
    |synchronization|::close::<u64>(move stream.sender);
    let _: |synchronization|::ReceiverCloseOutcome<u64> = |synchronization|::close_receiver::<u64>(move stream.receiver);
"#;
    let positive = exercise(body);
    check(&positive, None);

    // Negative twin: adding an unranked self-recursive loop in the same caller
    // (still omitting `terminates?`) must still reject, proving lock/channel
    // usage does not disable termination checking on callers' own loops.
    let spin_helper = r#"
machine unranked_spin(flag: u64) -> u64 reaches none {
    transition flag == 0u64 {
        true -> 0u64,
        false -> unranked_spin(flag)
    }
}
"#;
    let negative =
        exercise(&format!("{body}\n    let _: u64 = unranked_spin(0u64);")) + spin_helper;
    check(
        &negative,
        Some("recursive machine-call cycle has no ordinary termination proof"),
    );
}

#[test]
fn user_written_atomic_parking_retry_loop_still_requires_ranking() {
    // Raw atomic retry cycles outside sealed `omega::core` receive no
    // synchronization-proved termination discharge even when they call
    // `AtomicParking::wait` and `AtomicParking::acquisition_progress`.
    let user_retry = r#"
machine custom_park_retry(word: @AtomicU64)
    reaches |wait_wake|::WaitWake
    blocks? {
    let prev: u64 = word.swap(1u64, Receive);
    transition prev == 0u64 {
        true -> {},
        false -> blocks? custom_park_retry_advance(word, prev)
    }

    machine custom_park_retry_advance(word: @AtomicU64, prev: u64)
    reaches |wait_wake|::WaitWake
    blocks?
        requires prev > 0u64 {
            let _: |synchronization|::SynchronizationAcquisition = |synchronization|::AtomicParking::acquisition_progress();
            let _: |wait_wake|::WaitOutcome = blocks? |synchronization|::AtomicParking::wait(word, prev);
            blocks? custom_park_retry(word)
        }
}
"#;
    let body = "    mutable cell: AtomicU64;\n    blocks? custom_park_retry(@cell);";
    check(
        &(exercise(body) + user_retry),
        Some("recursive machine-call cycle has no ordinary termination proof"),
    );
}

#[test]
fn synchronization_progress_profile_requires_explicit_build_admission_distinct_from_weak_fair() {
    // Positive: BUILD explicitly calls `Build::accept_boundary::<|application|::UncontendedWaitWake>(builder)`.
    check(SOURCE, None);

    // Negative A: omitting `Build::accept_boundary` must reject.
    let without_grant = BUILD.replace(
        "    Build::accept_boundary::<|application|::UncontendedWaitWake>(builder);\n",
        "",
    );
    assert_ne!(without_grant, BUILD);
    check_with_build(
        SOURCE,
        &without_grant,
        Some("synchronization-proved termination requires explicit `Build::accept_boundary`"),
    );

    // Negative B: admitting only a separate `WeakFair` scheduler progress profile
    // (without admitting `UncontendedWaitWake`) must still reject.
    let weak_fair_definitions = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data Scheduler [copy] {}
public domain Scheduler::WeakFair satisfies ProgressProfile access |layout|::IssuedBy<|reflect|::callable(SchedulerBoundary::token)>;
public boundary trait SchedulerBoundary {
    machine token() -> Scheduler
        reaches none
        ensures result in Scheduler::WeakFair;
}
public WeakFairScheduler satisfies SchedulerBoundary {
    machine token() -> Scheduler
        reaches none {
        Scheduler {}
    }
}
"#;
    let source_with_weak_fair = format!("{SOURCE}\n{weak_fair_definitions}");
    let build_weak_fair_only = BUILD.replace(
        "Build::accept_boundary::<|application|::UncontendedWaitWake>(builder);",
        "Build::accept_boundary::<|application|::WeakFairScheduler>(builder);\n    Build::select_provider::<|application|::SchedulerBoundary, |application|::WeakFairScheduler>(builder, linux_x86_64);",
    );
    check_with_build(
        &source_with_weak_fair,
        &build_weak_fair_only,
        Some("synchronization-proved termination requires explicit `Build::accept_boundary`"),
    );
}
