//! Keep the timer's observation and pending bit atomic through checked storage,
//! publication and execution. This is a sequential wake oracle, not a claim
//! about concurrent interrupt delivery or native retry-loop timing.

use crate::tests::build_purpose::execute_unit as execute;
use crate::tests::*;

const WAKE: &str = r#"
// A timer interrupt records an observation and wakes ordinary kernel code.
// Repeated arrivals share one pending bit, so this state never grows a queue.
// The handler must receive this preallocated state through an installed
// internal claim; the hardware does not supply it as an entry parameter.
// Store the observation before publishing the bit. The consumer acquires and
// clears the bit before reading the observation.
public data TimerRootWakeState {
    observed_time: AtomicU64;
    wake_pending: AtomicU32;
}

// Result of one ordinary-task attempt to claim the coalesced wake marker.
// `Idle` carries no time because no publication was acquired. `Claimed`
// carries the latest observation visible after the matching Receive operation;
// it is a wake notification, not a count of interrupt arrivals.
public data TimerRootWakeClaim {
    case Idle;
    case Claimed(observed_time: u64);
}

// Record one already-captured monotonic observation, publish one coalesced wake
// marker, and return. Clock capture remains a distinct provider leaf. This
// machine allocates nothing, loops nowhere, and invokes no scheduler service.
public machine record_and_publish(
    wake: @TimerRootWakeState,
    observed_time: u64
) {
    wake.observed_time.store(observed_time, NoOrdering);
    let prior_pending: u32 = wake.wake_pending.fetch_or(1, Publish);
}

// Claim and clear at most one coalesced wake in the ordinary timer-service
// task. The Receive read-modify-write pairs with the hard root's Publish; only
// after a marker is acquired may the following relaxed load consume the
// recorded time. A concurrent later publication may make the same latest
// observation visible twice, but it cannot be lost by this clear-first shape.
// This leaf allocates nothing, loops nowhere, and invokes no scheduler service.
public machine claim_pending(wake: @TimerRootWakeState) -> TimerRootWakeClaim {
    let prior_pending: u32 = wake.wake_pending.fetch_and(0, Receive);
    transition (prior_pending & 1) == 1 {
        true -> claimed(wake),
        _ -> idle(wake)
    }

    machine claimed(wake: @TimerRootWakeState) -> TimerRootWakeClaim {
        let claimed_time: u64 = wake.observed_time.load(NoOrdering);
        TimerRootWakeClaim::Claimed { observed_time: claimed_time }
    }

    machine idle(wake: @TimerRootWakeState) -> TimerRootWakeClaim {
        TimerRootWakeClaim::Idle
    }
}

// Expected exit: 0
// A published timer wake is consumed once. Publications before consumption
// coalesce to the latest observation, and unrelated storage remains intact.

data WakeStorage {
    before: u64;
    wake: TimerRootWakeState;
    after: u64;
}

machine is_idle(wake: @TimerRootWakeState) -> bool {
    match claim_pending(wake) {
        TimerRootWakeClaim::Idle -> true,
        TimerRootWakeClaim::Claimed { observed_time } -> false,
    }
}

machine has_observation(wake: @TimerRootWakeState, expected: u64) -> bool {
    match claim_pending(wake) {
        TimerRootWakeClaim::Claimed { observed_time } -> observed_time == expected,
        TimerRootWakeClaim::Idle -> false,
    }
}

machine build_entry() crashes? Trap {
    mutable storage: WakeStorage;
    storage.before = 101;
    storage.after = 103;
    let initially_idle: bool = is_idle(@storage.wake);
    record_and_publish(@storage.wake, 41);
    let first: bool = has_observation(@storage.wake, 41);
    let first_cleared: bool = is_idle(@storage.wake);
    record_and_publish(@storage.wake, 73);
    record_and_publish(@storage.wake, 97);
    let latest: bool = has_observation(@storage.wake, 97);
    let latest_cleared: bool = is_idle(@storage.wake);
    record_and_publish(@storage.wake, 113);
    let next_round: bool = has_observation(@storage.wake, 113);
    let next_cleared: bool = is_idle(@storage.wake);
    transition initially_idle && first && first_cleared && latest && latest_cleared
        && next_round && next_cleared && storage.before == 101 && storage.after == 103 {
        true -> done(),
        _ -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;

#[test]
fn timer_wake_preserves_prior_bits_coalescing_and_neighbor_guards() {
    execute(WAKE);
}

#[test]
fn projected_atomic_events_return_prior_bits_and_keep_neighbor_storage() {
    execute(
        r#"
    data Cell { before: u64; value: AtomicU64; pending: AtomicU32; after: u64; }
    machine publish(cell: @Cell, value: u64) {
        cell.value.store(value, NoOrdering);
        let prior: u32 = cell.pending.fetch_or(1, Publish);
    }
    machine take(cell: @Cell) -> u32 {
        let prior: u32 = cell.pending.fetch_and(0, Receive);
        prior
    }
    machine build_entry() crashes? Trap {
        mutable cell: Cell;
        cell.before = 101;
        cell.after = 103;
        let idle: u32 = take(@cell);
        publish(@cell, 73);
        publish(@cell, 97);
        let pending: u32 = take(@cell);
        let observed: u64 = cell.value.load(NoOrdering);
        let cleared: u32 = take(@cell);
        publish(@cell, 113);
        let later: u32 = take(@cell);
        let next: u64 = cell.value.load(NoOrdering);
        transition idle == 0 && pending == 1 && observed == 97 && cleared == 0
            && later == 1 && next == 113 && cell.before == 101 && cell.after == 103 {
            true -> done(),
            _ -> wrong()
        }
        machine done() {}
        machine wrong() crashes Trap { crash Trap; }
    }
    "#,
    );
}

fn refused(source: &str, detail: &str) {
    let result = crate::tests::build_purpose::judge_build(source);
    assert!(
        !matches!(result, Ok(RouteVerdict::Accepted(_))),
        "invalid atomic source was accepted"
    );
    let diagnostic = format!("{result:?}");
    assert!(diagnostic.contains(detail), "{diagnostic}");
}

#[test]
fn atomic_events_reject_plain_cells_illegal_orderings_and_mismatched_widths() {
    // An ordinary integer has no selected atomic member. Supply ordinary value
    // arguments so an unbound contextual ordering cannot mask that refusal.
    let plain = "data Cell { value: u32; } machine build_entry() { let cell: Cell; cell.value.store(1, 0u32); }";
    let verdict = crate::tests::build_purpose::judge_build(plain).unwrap();
    let RouteVerdict::Rejected { violations, .. } = verdict else {
        panic!("plain storage has no atomic store member: {verdict:?}");
    };
    assert!(
        violations.iter().any(|violation| {
            violation
                .statement
                .contains("this call has no visible declaration in its source scope")
                && violation
                    .site
                    .is_some_and(|site| plain.get(site.span.start..site.span.end) == Some("store"))
        }),
        "{violations:?}"
    );
    malformed_ordering(
        "data Cell { value: AtomicU32; } machine build_entry() { let cell: Cell; cell.value.store(1, Receive); }",
        "atomic store cannot use",
    );
    malformed_ordering(
        "data Cell { value: AtomicU32; } machine build_entry() -> u32 { let cell: Cell; cell.value.load(Publish) }",
        "atomic load cannot use",
    );
    refused(
        "data Cell { value: AtomicU32; } machine build_entry() { let cell: Cell; let wide: u64 = 1; cell.value.store(wide, Publish); }",
        "this value has scalar carrier `u64` but the atomic cell requires `u32`",
    );
    refused(
        "data Cell { value: AtomicU32; } machine build_entry() { let cell: Cell; let prior: u64 = cell.value.fetch_or(1, Publish); }",
        "exact resident type",
    );
}

#[test]
fn atomic_load_is_not_a_plain_value_equation_or_permission_upgrade() {
    refused(
        "data Cell { value: AtomicU32; } machine read(cell: @Cell) -> u32 ensures result == 37 { cell.value.load(NoOrdering) } machine build_entry() { let cell: Cell; let value: u32 = read(@cell); }",
        "cannot prove ensures contract",
    );
    refused(
        "data Cell { value: AtomicU32; } machine write(cell: @write Cell) { cell.value.store(1, Publish); } machine build_entry() { mutable cell: Cell; write(@write cell); }",
        "grants write-only access only",
    );
    refused(
        "data Cell { value: u32; } machine write(cell: @Cell) { cell.value = 1; } machine build_entry() { let cell: Cell; write(@cell); }",
        "mutable",
    );
}

fn malformed_ordering(source: &str, detail: &str) {
    let error = crate::tests::boundary_calls::try_typed(source)
        .expect_err("an atomic receiver must reject an illegal ordering during typing");
    assert!(error.message.contains(detail), "{error:?}");
}

#[test]
fn a_shared_atomic_helper_can_write_while_another_shared_loan_is_live() {
    let source = r#"
        data Cell { value: AtomicU32; }
        data Loan<'s> { cell: @'s Cell; }
        machine set(cell: @Cell) { cell.value.store(11, Publish); }
        machine build_entry() crashes? Trap {
            mutable cell: Cell;
            let loan: Loan = Loan { cell: @cell };
            set(@cell);
            let observed: u32 = loan.cell.value.load(Receive);
            transition observed == 11 { true -> done(), _ -> wrong() }
            machine done() {}
            machine wrong() crashes Trap { crash Trap; }
        }
    "#;
    execute(source);
    let exclusive = source
        .replace("set(cell: @Cell)", "set(cell: @mutable Cell)")
        .replace("set(@cell)", "set(@mutable cell)");
    refused(&exclusive, "ChangeWhileBorrowed");
}

#[test]
fn atomic_access_still_conflicts_with_an_outstanding_exclusive_loan() {
    refused(
        r#"
        data Cell { value: AtomicU32; }
        machine read(cell: @mutable Cell) -> u32 { cell.value.load(NoOrdering) }
        machine build_entry() -> u32 {
            mutable cell: Cell;
            let loan: @mutable Cell = @mutable cell;
            cell.value.store(1, Publish);
            read(loan)
        }
    "#,
        "ObserveWhileExclusive",
    );
}

#[test]
fn computed_subject_is_evaluated_once_and_transfers_its_owned_payload() {
    execute(
        r#"
        data Counter { value: u32; }
        data Owner { value: u64; }
        data Reply { case Ready(owner: Owner); }
        machine make(counter: @mutable Counter) -> Reply requires counter.value < 2 {
            counter.value = counter.value + 1;
            Reply::Ready { owner: Owner { value: 97 } }
        }
        machine take(counter: @mutable Counter) -> Owner requires counter.value < 2 {
            match make(counter) { Reply::Ready { owner } -> owner }
        }
        machine build_entry() crashes? Trap {
            mutable counter: Counter;
            let result: Owner = take(@mutable counter);
            transition counter.value == 1 && result.value == 97 {
                true -> done(),
                _ -> wrong()
            }
            machine done() {}
            machine wrong() crashes Trap { crash Trap; }
        }
    "#,
    );
}

#[test]
fn computed_subject_cannot_supply_the_same_owned_payload_twice() {
    refused(
        r#"
        data Owner { value: u64; }
        data Reply { case Ready(owner: Owner); }
        data Pair { first: Owner; second: Owner; }
        machine make() -> Reply { Reply::Ready { owner: Owner { value: 97 } } }
        machine bad() -> Pair {
            match make() { Reply::Ready { owner } -> Pair { first: owner, second: owner } }
        }
        machine build_entry() { let pair: Pair = bad(); }
    "#,
        "used after its value was transferred or consumed",
    );
}

#[test]
fn computed_subject_is_retired_on_a_normal_value_continuation() {
    execute(
        r#"
        data Owner { value: u64; }
        data Reply { case Ready(owner: Owner); }
        machine make() -> Reply { Reply::Ready { owner: Owner { value: 97 } } }
        machine build_entry() crashes? Trap {
            let result: Owner = match make() { Reply::Ready { owner } -> owner };
            transition result.value == 97 { true -> done(), _ -> wrong() }
            machine done() {}
            machine wrong() crashes Trap { crash Trap; }
        }
    "#,
    );
}

#[test]
fn computed_subject_is_retired_on_a_real_backedge() {
    execute(
        r#"
        data Reply { case Ready(value: u32); }
        machine make(value: u32) -> Reply { Reply::Ready { value: value } }
        machine walk(input: u32) -> u32 terminates? {
            match make(input) { Reply::Ready { value } -> step(value) }
            machine step(value: u32) -> u32 terminates? {
                transition value < 2 { true -> walk(value + 1), _ -> done(value) }
                machine done(value: u32) -> u32 { value }
            }
        }
        machine build_entry() terminates? crashes? Trap {
            let result: u32 = walk(0);
            transition result == 2 { true -> done(), _ -> wrong() }
            machine done() {}
            machine wrong() crashes Trap { crash Trap; }
        }
    "#,
    );
}

#[test]
fn a_call_can_borrow_a_computed_payload_until_its_arm_finishes() {
    execute(
        r#"
        data Owner { value: u64; }
        data Reply { case Ready(owner: Owner); }
        machine make() -> Reply { Reply::Ready { owner: Owner { value: 97 } } }
        machine inspect(value: @Owner) -> u64 { value.value }
        machine build_entry() crashes? Trap {
            let result: u64 = match make() { Reply::Ready { owner } -> inspect(@owner) };
            transition result == 97 { true -> done(), _ -> wrong() }
            machine done() {}
            machine wrong() crashes Trap { crash Trap; }
        }
        "#,
    );
}

#[test]
fn a_computed_payload_borrow_cannot_outlive_its_subject() {
    let verdict = crate::tests::build_purpose::judge_build(
        r#"
        data Owner { value: u64; }
        data Reply { case Ready(owner: Owner); }
        machine make() -> Reply { Reply::Ready { owner: Owner { value: 97 } } }
        data Loan<'storage> { owner: @'storage Owner; }
        machine build_entry() -> u64 {
            let loan: Loan = match make() { Reply::Ready { owner } -> Loan { owner: @owner } };
            loan.owner.value
        }
    "#,
    )
    .unwrap();
    assert!(
        matches!(&verdict, RouteVerdict::Rejected { violations, .. }
            if violations.iter().any(|row| row.site.is_some()
                && row.statement.contains("a reference outlives the storage it borrows"))),
        "{verdict:?}"
    );
}
