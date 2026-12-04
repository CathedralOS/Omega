//! Check the same authored call before provider selection and at a closed receipt.
use super::{
    AWAIT_CHANGE, expect_unproved_progress, reject_deadlock, requires_an_external_enabler,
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
            let mutable pair: Pair;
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
        "let mutable fresh: Signal; fresh.word.store(0, Publish); await_change(@fresh);",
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
            let mutable local: Signal;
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
            let mutable signal: Signal;
            signal.word.store(0, Publish);
            await_change(@signal);
        }}"
    );
    assert_eq!(selected(&source), None);
    reject_deadlock(&source.replace("store(0", "store(1"));
}

#[test]
fn acyclic_atomic_helper_with_provider_read_does_not_fail_progress_check() {
    // Regression for `samples/cli/facts/extended/atomic_bounded_fetch/target_body`:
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
