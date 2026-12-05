//! Check the same authored call before provider selection and at a closed receipt.
use super::{
    AWAIT_CHANGE, expect_unproved_progress, expect_unproved_progress_at, reject_deadlock,
    requires_an_external_enabler,
};
use crate::RouteVerdict;
use crate::tests::build_purpose::judge_build_published;
use terminal_semantics::synchronization::{ProgressFailure, ProgressScope, private_wait_failure};

fn program(loan: &str, after: &str) -> String {
    format!(
        "{AWAIT_CHANGE}
        data Pair {{ first: Signal; second: Signal; }}
        boundary trait Gate {{ machine receive(signal: @Signal) reaches none; }}
        machine build_entry() reaches Gate terminates? {{
            mutable pair: Pair;
            pair.first.word.store(1, Publish);
            Gate::receive(@pair.{loan});
            {after}
            await_change(@pair.first);
        }}"
    )
}

fn selected(source: &str) -> Option<ProgressFailure> {
    let verdict =
        judge_build_published(source, &[], terminal_codec::TerminalPublication::Portable).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("{verdict:?}");
    };
    let artifact = accepted.publish().unwrap().artifact;
    let bytes =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap();
    let module = bytes.semantic_module();
    let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry else {
        panic!()
    };
    private_wait_failure(module, entry, ProgressScope::Executable, |_| None)
        .map(|failure| failure.cause)
}

#[test]
fn a_provider_borrow_preserves_disjoint_cells_and_subsequent_stores() {
    reject_deadlock(&program("second", ""));
    assert_eq!(
        selected(&program("first", "")),
        Some(ProgressFailure::Unproved)
    );
    assert_eq!(
        selected(&program("first", "pair.first.word.store(0, Publish);")),
        None
    );
    reject_deadlock(&program("first", "pair.first.word.store(1, Publish);"));
}

#[test]
fn lending_supplied_storage_does_not_create_an_external_enabler() {
    let source = format!(
        "{AWAIT_CHANGE}
        boundary trait Gate {{ machine receive(signal: @Signal) reaches none; }}
        machine build_entry(signal: @Signal) reaches Gate terminates? {{
            Gate::receive(signal);
            await_change(signal);
        }}"
    );
    requires_an_external_enabler(&source, "await_change");
}

#[test]
fn an_opaque_continuation_only_owes_progress_for_a_wait_that_can_block() {
    let source = format!(
        "boundary trait Peer {{ machine ping() reaches none; }} {}",
        program("first", "")
    )
    .replace("reaches none", "reaches Peer")
    .replace("reaches Gate", "reaches Gate + Peer");
    assert_eq!(
        selected(&source),
        Some(ProgressFailure::UnprovedContinuation)
    );
    let fresh = source.replace(
        "await_change(@pair.first);",
        "mutable fresh: Signal; fresh.word.store(0, Publish); await_change(@fresh);",
    );
    assert_eq!(selected(&fresh), None);
    reject_deadlock(&fresh.replace("fresh.word.store(0", "fresh.word.store(1"));
    let descriptor = source.replace(
        "await_change(@pair.first);",
        "let run: Wait = await_change; run(@pair.first);",
    );
    let descriptor =
        format!("data Wait = machine(signal: @Signal) reaches none terminates?; {descriptor}");
    assert_eq!(
        selected(&descriptor),
        Some(ProgressFailure::UnprovedContinuation)
    );
    let self_enabling = source.replace("word.load(Receive)", "word.swap(0, ReceivePublish)");
    assert_eq!(selected(&self_enabling), None);
}

#[test]
fn the_provider_alternative_cannot_erase_the_other_arms_wait() {
    let source = format!(
        "{AWAIT_CHANGE}
        boundary trait Gate {{ machine receive(signal: @Signal) reaches none; }}
        machine choose(signal: @Signal, first: bool) reaches Gate terminates? {{
            transition first {{ true -> lend(signal), _ -> release(signal) }}
            machine lend(signal: @Signal) reaches Gate terminates? {{ Gate::receive(signal); }}
            machine release(signal: @Signal) terminates? {{ signal.word.store(0, Publish); }}
        }}
        machine build_entry(first: bool) reaches Gate terminates? {{
            mutable local: Signal;
            choose(@local, first);
            await_change(@local);
        }}"
    );
    assert_eq!(selected(&source), Some(ProgressFailure::Unproved));
    expect_unproved_progress(&source.replace("store(0", "store(1"));
}

#[test]
fn an_owned_provider_result_leaves_a_fresh_private_signal_under_the_callers_control() {
    let source = format!(
        "{AWAIT_CHANGE}
        data Reply {{ case Empty; case Value(number: u32); }}
        boundary trait Gate {{ machine read_value() -> Reply reaches none; }}
        machine build_entry() reaches Gate terminates? {{
            let _: Reply = Gate::read_value();
            mutable signal: Signal;
            signal.word.store(0, Publish);
            await_change(@signal);
        }}"
    );
    assert_eq!(selected(&source), None);
    reject_deadlock(&source.replace("store(0", "store(1"));
}

#[test]
fn acyclic_atomic_helper_with_provider_read_does_not_fail_progress_check() {
    // Regression for `samples/spec/language/atomic_bounded_fetch/target_body`:
    // an acyclic CFG with non-topological block IDs (from short-circuit `&&` and
    // `transition`) after an atomic RMW helper and selected provider read must
    // not be misclassified as an unproved spin loop.
    let target_body = r#"
domain<const Bound: u32> u32::AtMost<Bound> requires self <= Bound;
data Cell { value: Atomic<u32 in AtMost<100>>; }
machine mutate(cell: @Cell, mask: u32) -> u32 requires mask <= 63 {
    let prior: u32 in AtMost<100> = cell.value.fetch_and(mask, NoOrdering);
    prior as -AtMost<100>
}
boundary trait SelectedBodyCheck {
    machine require_tag(tag: u64) reaches none crashes? Trap;
}

X86BodyCheck satisfies SelectedBodyCheck {
    machine require_tag(tag: u64) crashes? Trap {
        transition tag == 17u64 { true -> done(), false -> wrong() }
        machine done() {}
        machine wrong() crashes Trap { crash Trap; }
    }
}

ArmBodyCheck satisfies SelectedBodyCheck {
    machine require_tag(tag: u64) crashes? Trap {
        transition tag == 29u64 { true -> done(), false -> wrong() }
        machine done() {}
        machine wrong() crashes Trap { crash Trap; }
    }
}

boundary trait SelectedObserve {
    machine observe(cell: @Cell) -> u32
        reaches none invokes SelectedBodyCheck crashes? Trap ensures result <= 100;
}

X86Observe satisfies SelectedObserve {
    machine observe(cell: @Cell) -> u32
        reaches none invokes SelectedBodyCheck crashes? Trap ensures result <= 100
    {
        SelectedBodyCheck::require_tag(17u64);
        cell.value.load(NoOrdering) as -AtMost<100>
    }
}

ArmObserve satisfies SelectedObserve {
    machine observe(cell: @Cell) -> u32
        reaches none invokes SelectedBodyCheck crashes? Trap ensures result <= 100
    {
        SelectedBodyCheck::require_tag(29u64);
        cell.value.load(NoOrdering) as -AtMost<100>
    }
}

machine main() crashes? Trap {
    let cell: Cell;
    cell.value.store(99 as +AtMost<100>, NoOrdering);
    let prior: u32 = mutate(@cell, 63);
    let observed: u32 = SelectedObserve::observe(@cell);
    let remaining: u32 = 100 - observed;
    transition prior == 99 && observed == 35 && remaining == 65 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
machine build_entry() crashes? Trap {
    SelectedBodyCheck::require_tag(17u64);
    main();
}
machine arm_entry() crashes? Trap {
    SelectedBodyCheck::require_tag(29u64);
    main();
}
"#;
    assert_eq!(selected(target_body), None);

    // Plain AtomicU32 without a resident domain behaves identically.
    let plain = "data Cell { value: AtomicU32; }
machine mutate(cell: @Cell, mask: u32) -> u32 {
    let prior: u32 = cell.value.fetch_and(mask, NoOrdering);
    prior
}
boundary trait SelectedObserve {
    machine observe(cell: @Cell) -> u32 reaches none crashes? Trap ensures result <= 100;
}
machine build_entry() reaches SelectedObserve crashes? Trap {
    let cell: Cell;
    cell.value.store(99, NoOrdering);
    let prior: u32 = mutate(@cell, 63);
    let observed: u32 = SelectedObserve::observe(@cell);
    let remaining: u32 = 100 - observed;
    transition prior == 99 && observed == 35 && remaining == 65 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}";
    assert_eq!(selected(plain), None);
}

#[test]
fn ranked_structural_case_walks_distinguish_terminating_loops_from_atomic_spins() {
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
    let core = [core!("algebra.omg"), core!("nat.omg")];

    // Positive: a proved-terminating multi-block `StructuralCase` loop calling a
    // boundary helper must not be rejected as an unmodeled atomic spin.
    let ranked_walk = r#"
use {omega}/language/core/nat.omg;
data Inventory { count: u64; }
data Snapshot {
    case Ready(word: u64);
    case Missing;
}
boundary trait FirmwareProbe {
    machine read_word(inv: @Inventory, index: u64) -> Snapshot reaches none;
}
machine probe(inv: @Inventory, index: u64) -> Snapshot reaches FirmwareProbe {
    FirmwareProbe::read_word(inv, index)
}
machine walk(inv: @Inventory) -> bool reaches FirmwareProbe {
    transition { _ -> next_entry(inv, 0u64) }

    machine next_entry(inv: @Inventory, index: u64) -> bool
    requires index <= 8u64
    terminates by index -> |nat|::Nat::IncreasingTo(8u64) {
        transition index < inv.count && index < 8u64 {
            true -> open(inv, index),
            false -> true
        }
    }

    machine open(inv: @Inventory, index: u64) -> bool
    requires index < 8u64
    terminates by index -> |nat|::Nat::IncreasingTo(8u64) {
        let snap: Snapshot = probe(inv, index);
        transition snap {
            Snapshot::Ready { word } -> check(inv, index, word),
            Snapshot::Missing -> false
        }
    }

    machine check(inv: @Inventory, index: u64, word: u64) -> bool
    requires index < 8u64
    terminates by index -> |nat|::Nat::IncreasingTo(8u64) {
        transition word != 0u64 {
            true -> next_entry(inv, index + 1u64),
            false -> false
        }
    }
}
machine build_entry() reaches FirmwareProbe {
    let inv: Inventory = Inventory { count: 4u64 };
    let _ok: bool = walk(@inv);
}
"#;
    let verdict = judge_build_published(
        ranked_walk,
        &core,
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "proved-terminating StructuralCase walk must be accepted: {verdict:?}"
    );

    // Negative twin: a non-terminating multi-block atomic spin through
    // `StructuralCase` must still be refused.
    let multi_block_atomic_spin = r#"
data Flag { cell: AtomicU32; }
data Status {
    case Wait;
    case Done;
}
boundary trait ExternalGate {
    machine ping(flag: @Flag) -> u32 reaches none;
}
machine observe_status(flag: @Flag) -> Status {
    transition flag.cell.load(NoOrdering) == 0u32 {
        true -> Status::Wait,
        false -> Status::Done
    }
}
machine spin_wait(flag: @Flag) terminates? {
    transition { _ -> check(flag, 0u64) }

    machine check(flag: @Flag, ticks: u64) terminates? {
        let status: Status = observe_status(flag);
        transition status {
            Status::Wait -> retry(flag, ticks),
            Status::Done -> done()
        }
    }

    machine retry(flag: @Flag, ticks: u64) terminates? {
        transition { _ -> check(flag, ticks +% 1u64) }
    }

    machine done() {}
}
machine build_entry() reaches ExternalGate terminates? {
    let flag: Flag;
    flag.cell.store(0u32, NoOrdering);
    let _n: u32 = ExternalGate::ping(@flag);
    spin_wait(@flag);
}
"#;
    expect_unproved_progress_at(multi_block_atomic_spin, "spin_wait");
}
