//! Positive and negative twin tests for `wiki/spec/resources/suspension.md`
//! ("Borrows across suspension"):
//! - multi-hop local and incoming reborrow chains across suspension
//! - reborrowed local references passed as suspending call arguments
//! - aggregate-carried references (live values and owned call arguments)
//! - slices / element views and runtime-indexed element loans across suspension
//! - returned references and boundary/provider views from completed calls
//! - joined references across branches (`DescriptorTransfer` with multiple suppliers)
//! - static-machine callback calls and suspending loops (folded tail jumps)
//! - domain invariant windows and `dropped by` cleanup across suspension

use super::*;
use terminal_psi::{
    StructuralAccess, StructuralPathSegment, TerminalSuspensionCallPlan,
    TerminalSuspensionLoanBacking, TerminalSuspensionLoanCapture, TerminalSuspensionLoanResource,
    TerminalSuspensionStorage, TerminalSuspensionValueLoans,
};

fn prepared_invocation(source: &str) -> Checked<crate::lowering::Elaboration> {
    let prepared = crate::prepare_fixture(boundary_calls::typed(source));
    elaborate(
        prepared.into_inner(),
        terminal_codec::TerminalPublication::Invocation,
        &[],
    )
}

fn judge_and_publish(source: &str) -> crate::lowering::Elaboration {
    let lowered = invocation(source).unwrap_or_else(|err| panic!("elaborate failed: {err:?}"));
    let verdict = crate::judge(Ok(lowered.clone())).unwrap();
    let RouteVerdict::Accepted(closure) = verdict else {
        panic!("expected accepted verdict for:\n{source}\ngot:\n{verdict:?}");
    };
    closure
        .publish_invocation()
        .expect("suspension call plan must pass terminal-wire validation");
    lowered
}

fn judge_and_publish_prepared(source: &str) -> crate::lowering::Elaboration {
    let lowered =
        prepared_invocation(source).unwrap_or_else(|err| panic!("elaborate failed: {err:?}"));
    let RouteVerdict::Accepted(closure) = crate::judge(Ok(lowered.clone())).unwrap() else {
        panic!("expected accepted verdict for:\n{source}");
    };
    closure
        .publish_invocation()
        .expect("suspension call plan must pass terminal-wire validation");
    lowered
}

fn assert_conflicting_loan(source: &str) {
    let verdict = crate::judge(invocation(source)).unwrap();
    match verdict {
        RouteVerdict::Rejected { conflicts, .. } if !conflicts.is_empty() => {}
        other => panic!("expected conflicting-loan rejection, got: {other:?}\nsource:\n{source}"),
    }
}

fn assert_conflicting_loan_prepared(source: &str) {
    let verdict = crate::judge(prepared_invocation(source)).unwrap();
    match verdict {
        RouteVerdict::Rejected { conflicts, .. } if !conflicts.is_empty() => {}
        other => panic!("expected conflicting-loan rejection, got: {other:?}\nsource:\n{source}"),
    }
}

fn retamper_and_reject(
    mut lowered: crate::lowering::Elaboration,
    tamper: impl FnOnce(&mut TerminalSuspensionCallPlan),
) {
    let plan = &mut lowered.module.execution.suspension_call_plans[0];
    tamper(plan);
    let site = lowered
        .module
        .execution
        .suspension_call_sites
        .iter_mut()
        .find(|site| site.crossing == plan.crossing)
        .unwrap();
    site.frontier_commitment =
        terminal_psi::suspension_frontier_commitment(&lowered.module.identities, plan);
    let refused = crate::operational::judge(&lowered).unwrap_err();
    assert_eq!(
        refused.detail,
        "a suspension plan is not the live frontier of its call"
    );
}

#[test]
fn multi_hop_local_and_incoming_reborrows_retain_backing_and_parent_chain() {
    // 1. Local multi-hop reborrow: outer -> r1 -> r2, with neither outer nor r1
    //    used after the suspending call.
    let local_source = r#"
data Inner { mark: u32; }
data Outer { inner: Inner; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main() suspends? {
    let mutable outer: Outer = Outer { inner: Inner { mark: 1u32 } };
    let r1: @mutable Outer = @mutable outer;
    let r2: @mutable u32 = @mutable r1.inner.mark;
    let v: u32 = suspends? may_wait();
    $r2 = v;
}
"#;
    let lowered = judge_and_publish(local_source);
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension plan");
    };
    let (reborrow_handle, reborrow) = plan
        .loans
        .occurrences
        .iter()
        .find(|(_, loan)| loan.resource == TerminalSuspensionLoanResource::Reborrow)
        .expect("multi-hop local reborrow publishes a Reborrow loan");
    assert_eq!(reborrow.access, StructuralAccess::MutableBorrow);
    assert!(reborrow.active_at_call);
    assert!(reborrow.parent.is_valid());
    let parent = plan.loans.occurrences.get(reborrow.parent);
    assert_eq!(parent.resource, TerminalSuspensionLoanResource::DirectRoot);
    let TerminalSuspensionLoanBacking::RetainedOwner {
        live_value: owner_idx,
    } = reborrow.backing
    else {
        panic!("expected RetainedOwner backing, got {:?}", reborrow.backing);
    };
    assert_eq!(
        parent.backing,
        TerminalSuspensionLoanBacking::RetainedOwner {
            live_value: owner_idx
        }
    );
    assert_eq!(
        plan.live_values[owner_idx as usize].storage,
        TerminalSuspensionStorage::Local
    );

    // Negative twin (tampered): severing parent lineage or removing owner rejects.
    retamper_and_reject(lowered.clone(), |plan| {
        plan.loans.occurrences.get_mut(reborrow_handle).parent = arena::Handle::invalid();
    });

    // Negative twin (source conflict): reading outer.inner.mark while r2 is live across wait.
    let conflict = local_source.replace(
        "let v: u32 = suspends? may_wait();",
        "let peek: u32 = outer.inner.mark;\n    let v: u32 = suspends? may_wait();",
    );
    assert_conflicting_loan(&conflict);

    // 2. Incoming multi-hop reborrow: outer (@mutable Outer) -> r1 (@mutable Inner) -> r2 (@mutable u32),
    //    with neither outer nor r1 used after the suspending call.
    let incoming_source = r#"
data Inner { mark: u32; }
data Outer { inner: Inner; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main(outer: @mutable Outer) suspends? {
    let r1: @mutable Inner = @mutable outer.inner;
    let r2: @mutable u32 = @mutable r1.mark;
    let v: u32 = suspends? may_wait();
    $r2 = v;
}
"#;
    let lowered = judge_and_publish(incoming_source);
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension plan");
    };
    let reborrows: Vec<_> = plan
        .loans
        .occurrences
        .iter()
        .filter(|(_, loan)| loan.resource == TerminalSuspensionLoanResource::Reborrow)
        .collect();
    assert_eq!(
        reborrows.len(),
        2,
        "both r1 and r2 must record Reborrow lineage: {:?}",
        plan.loans.occurrences
    );
    // The deepest reborrow's parent is a Reborrow whose parent is IncomingReference.
    let leaf = reborrows
        .iter()
        .find(|(_, loan)| {
            plan.loans.occurrences.get(loan.parent).resource
                == TerminalSuspensionLoanResource::Reborrow
        })
        .expect("leaf reborrow descends from intermediate reborrow");
    let mid = plan.loans.occurrences.get(leaf.1.parent);
    let root = plan.loans.occurrences.get(mid.parent);
    assert_eq!(
        root.resource,
        TerminalSuspensionLoanResource::IncomingReference
    );
    assert!(matches!(
        leaf.1.backing,
        TerminalSuspensionLoanBacking::IncomingReferent { .. }
    ));
}

#[test]
fn reborrowed_local_call_argument_keeps_owner_backing_alive_across_suspension() {
    let source = r#"
data Inner { mark: u32; }
data Outer { inner: Inner; }
public machine wait_u32(target: @mutable u32) -> u32 suspends? { $target }
machine main() -> u32 suspends? {
    let mutable outer: Outer = Outer { inner: Inner { mark: 5u32 } };
    let r1: @mutable Outer = @mutable outer;
    let out: u32 = suspends? wait_u32(@mutable r1.inner.mark);
    out
}
"#;
    let lowered = judge_and_publish(source);
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension plan");
    };
    let arg_row = plan
        .live_values
        .iter()
        .find(|row| row.storage == TerminalSuspensionStorage::CallArgument)
        .expect("reborrowed call argument row");
    let TerminalSuspensionValueLoans::Retained { links } = arg_row.loans else {
        panic!("expected Retained loan on call argument, got {arg_row:?}");
    };
    let [link] = plan.loans.value_links.span_or_empty(links) else {
        panic!("one call-argument loan");
    };
    let arg_loan = plan.loans.occurrences.get(*link);
    assert_eq!(arg_loan.resource, TerminalSuspensionLoanResource::Reborrow);
    assert!(arg_loan.parent.is_valid());
    let parent = plan.loans.occurrences.get(arg_loan.parent);
    assert_eq!(parent.resource, TerminalSuspensionLoanResource::DirectRoot);
    assert!(matches!(
        arg_loan.backing,
        TerminalSuspensionLoanBacking::RetainedOwner { .. }
    ));

    // Negative twin: conflicting shared argument alongside mutable reborrow rejects.
    let conflict = r#"
data Inner { mark: u32; }
data Outer { inner: Inner; }
public machine wait_two(a: @mutable u32, b: @u32) -> u32 suspends? { $a +% $b }
machine main() -> u32 suspends? {
    let mutable outer: Outer = Outer { inner: Inner { mark: 5u32 } };
    let r1: @mutable Outer = @mutable outer;
    let out: u32 = suspends? wait_two(@mutable r1.inner.mark, @outer.inner.mark);
    out
}
"#;
    assert_conflicting_loan(conflict);
}

#[test]
fn aggregate_carried_loans_keep_backing_for_live_locals_and_owned_call_arguments() {
    // 1. Live aggregate carrying a mutable reference across suspension without later use of owner.
    let live_aggregate = r#"
data Holder<'a> { ptr: @'a mutable u32; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main() suspends? {
    let mutable value: u32 = 1u32;
    let holder: Holder = Holder { ptr: @mutable value };
    let v: u32 = suspends? may_wait();
    $holder.ptr = v;
}
"#;
    let lowered = judge_and_publish(live_aggregate);
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension plan");
    };
    let (holder_row, direct_loan) = plan
        .live_values
        .iter()
        .find_map(|row| {
            let TerminalSuspensionValueLoans::Retained { links } = row.loans else {
                return None;
            };
            let [link] = plan.loans.value_links.span_or_empty(links) else {
                return None;
            };
            let loan = plan.loans.occurrences.get(*link);
            (loan.resource == TerminalSuspensionLoanResource::DirectRoot).then_some((row, loan))
        })
        .expect("aggregate row retains its carried DirectRoot loan");
    assert_eq!(holder_row.storage, TerminalSuspensionStorage::Local);
    let TerminalSuspensionLoanBacking::RetainedOwner { live_value } = direct_loan.backing else {
        panic!(
            "expected RetainedOwner backing, got {:?}",
            direct_loan.backing
        );
    };
    assert_eq!(
        plan.live_values[live_value as usize].loans,
        TerminalSuspensionValueLoans::ViewFree
    );

    // Negative twin: reading `value` while `holder` is live across suspension rejects.
    let conflict = live_aggregate.replace(
        "let v: u32 = suspends? may_wait();",
        "let stale: u32 = value;\n    let v: u32 = suspends? may_wait();",
    );
    assert_conflicting_loan(&conflict);

    // 2. Owned borrow-carrying aggregate passed by value to a suspending call
    //    with no later use of the local backing in the caller.
    let owned_arg = r#"
public data Holder<'a> { ptr: @'a mutable u32; }
public machine use_holder<'a>(holder: Holder<'a>) -> u32 suspends? {
    $holder.ptr = 9u32;
    9u32
}
machine main() -> u32 suspends? {
    let mutable value: u32 = 1u32;
    let holder: Holder = Holder { ptr: @mutable value };
    let out: u32 = suspends? use_holder(move holder);
    out
}
"#;
    let lowered = judge_and_publish(owned_arg);
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension plan");
    };
    let arg_row = plan
        .live_values
        .iter()
        .find(|row| row.storage == TerminalSuspensionStorage::CallArgument)
        .expect("owned borrow-carrying call argument");
    let TerminalSuspensionValueLoans::Retained { links } = arg_row.loans else {
        panic!("expected Retained loan on owned borrow-carrying call argument, got {arg_row:?}");
    };
    let [link] = plan.loans.value_links.span_or_empty(links) else {
        panic!("one carried loan on owned call argument");
    };
    let transfer = plan.loans.occurrences.get(*link);
    assert_eq!(
        transfer.resource,
        TerminalSuspensionLoanResource::DescriptorTransfer
    );
    let TerminalSuspensionLoanCapture::RetainedValue { path, .. } = transfer.capture else {
        panic!("expected RetainedValue capture, got {:?}", transfer.capture);
    };
    assert_eq!(
        plan.loans.paths.span_or_empty(path).len(),
        1,
        "field path `ptr` must be recorded on the carried argument loan"
    );
    let TerminalSuspensionLoanBacking::RetainedOwner {
        live_value: owner_idx,
    } = transfer.backing
    else {
        panic!(
            "expected RetainedOwner backing for value, got {:?}",
            transfer.backing
        );
    };
    assert_eq!(
        plan.live_values[owner_idx as usize].storage,
        TerminalSuspensionStorage::Local
    );
}

#[test]
fn slices_subslices_and_runtime_indexed_loans_retain_backing_across_suspension() {
    // 1. Subslice of a mutable slice keeps the original array backing live.
    let subslice = r#"
public machine may_wait() -> u8 suspends? { 9u8 }
machine main() suspends? {
    let mutable buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let whole: @mutable [u8] = @mutable buf[..];
    let sub: @mutable [u8] = @mutable whole[0u64..2u64];
    let byte: u8 = suspends? may_wait();
    sub[0u64] = byte;
}
"#;
    let lowered = judge_and_publish(subslice);
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension plan");
    };
    let reborrow = plan
        .loans
        .occurrences
        .iter()
        .find_map(|(_, loan)| {
            (loan.resource == TerminalSuspensionLoanResource::Reborrow).then_some(loan)
        })
        .expect("subslice retains Reborrow lineage");
    assert_eq!(reborrow.access, StructuralAccess::MutableBorrow);
    assert!(matches!(
        reborrow.backing,
        TerminalSuspensionLoanBacking::RetainedOwner { .. }
    ));

    // Negative twin: writing buf[0u64] while sub is live across wait rejects.
    let conflict = subslice.replace(
        "let byte: u8 = suspends? may_wait();",
        "buf[0u64] = 5u8;\n    let byte: u8 = suspends? may_wait();",
    );
    assert_conflicting_loan(&conflict);

    // 2. Runtime-indexed element borrow keeps array backing and RuntimeIndex path.
    let runtime_index = r#"
public machine may_wait() -> u32 suspends? { 9u32 }
machine main(i: u64) suspends? requires i < 4u64 {
    let mutable items: [u32; 4] = [1u32, 2u32, 3u32, 4u32];
    let elem: @mutable u32 = @mutable items[i];
    let v: u32 = suspends? may_wait();
    $elem = v;
}
"#;
    let lowered = judge_and_publish(runtime_index);
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension plan");
    };
    let loan = plan
        .loans
        .occurrences
        .iter()
        .find_map(|(_, loan)| {
            (loan.resource == TerminalSuspensionLoanResource::DirectRoot).then_some(loan)
        })
        .expect("runtime-indexed borrow publishes DirectRoot loan");
    let TerminalSuspensionLoanCapture::Reference { source_path, .. } = loan.capture else {
        panic!("expected Reference capture, got {:?}", loan.capture);
    };
    assert!(
        plan.loans
            .paths
            .span_or_empty(source_path)
            .iter()
            .any(|seg| matches!(seg, StructuralPathSegment::RuntimeIndex { .. })),
        "source_path must preserve RuntimeIndex segment"
    );
    assert!(matches!(
        loan.backing,
        TerminalSuspensionLoanBacking::RetainedOwner { .. }
    ));
}

#[test]
fn completed_call_and_provider_returned_views_retain_backing_across_suspension() {
    // 1. Checked helper returning a mutable field borrow, with no later use of `cell`.
    let checked_return = r#"
data Cell { mark: u32; }
machine get_mark(cell: @mutable Cell) -> @mutable u32 { @mutable cell.mark }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main() suspends? {
    let mutable cell: Cell = Cell { mark: 1u32 };
    let mark: @mutable u32 = get_mark(@mutable cell);
    let v: u32 = suspends? may_wait();
    $mark = v;
}
"#;
    let lowered = judge_and_publish(checked_return);
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension plan");
    };
    let completed = plan
        .loans
        .occurrences
        .iter()
        .find_map(|(_, loan)| {
            (loan.resource == TerminalSuspensionLoanResource::CompletedOutput).then_some(loan)
        })
        .expect("returned reference publishes CompletedOutput loan");
    let inputs = plan.loans.input_links.span_or_empty(completed.inputs);
    assert_eq!(inputs.len(), 1);
    let output_input = plan.loans.occurrences.get(inputs[0]);
    assert_eq!(
        output_input.resource,
        TerminalSuspensionLoanResource::OutputInput
    );
    assert!(!output_input.active_at_call);
    assert!(matches!(
        output_input.backing,
        TerminalSuspensionLoanBacking::RetainedOwner { .. }
    ));

    // Negative twin: conflicting write to cell.mark while returned reference is live.
    let conflict = checked_return.replace(
        "let v: u32 = suspends? may_wait();",
        "cell.mark = 3u32;\n    let v: u32 = suspends? may_wait();",
    );
    assert_conflicting_loan(&conflict);

    // 2. Boundary/provider view returned before suspension, with NO later use of `source`.
    let provider_view = r#"
data Token { id: u64; }
boundary trait Fs { machine path(source: @Token) -> @[u8] reaches none; }
machine see(bytes: @[u8]) {}
public machine pause() suspends? {}
machine main() reaches Fs invokes Fs suspends? {
    let source: Token = Token { id: 1u64 };
    let bytes: @[u8] = Fs::path(@source);
    suspends? pause();
    see(bytes);
}
"#;
    let lowered = judge_and_publish(provider_view);
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension plan");
    };
    let completed = plan
        .loans
        .occurrences
        .iter()
        .find_map(|(_, loan)| {
            (loan.resource == TerminalSuspensionLoanResource::CompletedOutput).then_some(loan)
        })
        .expect("provider view publishes CompletedOutput loan");
    let inputs = plan.loans.input_links.span_or_empty(completed.inputs);
    assert_eq!(inputs.len(), 1);
    let output_input = plan.loans.occurrences.get(inputs[0]);
    let TerminalSuspensionLoanBacking::RetainedOwner {
        live_value: source_idx,
    } = output_input.backing
    else {
        panic!(
            "provider view must keep Token backing live in plan, got {:?}",
            output_input.backing
        );
    };
    assert_eq!(
        plan.live_values[source_idx as usize].loans,
        TerminalSuspensionValueLoans::ViewFree
    );
}

#[test]
fn joined_references_across_branches_retain_both_backings_across_suspension() {
    let source = r#"
public machine may_wait() -> u32 suspends? { 7u32 }
machine main(choose_left: bool) suspends? {
    let mutable left: u32 = 1u32;
    let mutable right: u32 = 2u32;
    let selected: @mutable u32 = match choose_left {
        true -> @mutable left,
        false -> @mutable right,
    };
    let v: u32 = suspends? may_wait();
    $selected = v;
}
"#;
    let lowered = judge_and_publish(source);
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension plan");
    };
    let transfer = plan
        .loans
        .occurrences
        .iter()
        .find_map(|(_, loan)| {
            (loan.resource == TerminalSuspensionLoanResource::DescriptorTransfer).then_some(loan)
        })
        .expect("joined reference publishes DescriptorTransfer with both suppliers");
    let suppliers = plan.loans.supplier_links.span_or_empty(transfer.suppliers);
    assert_eq!(suppliers.len(), 2);
    let mut owners = Vec::new();
    for supplier in suppliers {
        let loan = plan.loans.occurrences.get(*supplier);
        assert_eq!(loan.resource, TerminalSuspensionLoanResource::DirectRoot);
        let TerminalSuspensionLoanBacking::RetainedOwner { live_value } = loan.backing else {
            panic!("supplier must name its RetainedOwner");
        };
        owners.push(live_value);
    }
    assert_ne!(
        owners[0], owners[1],
        "both distinct backings must stay live"
    );

    // Negative twin: observing either branch backing while `selected` is live rejects.
    let conflict = source.replace(
        "let v: u32 = suspends? may_wait();",
        "let peek: u32 = left;\n    let v: u32 = suspends? may_wait();",
    );
    assert_conflicting_loan(&conflict);
}

#[test]
fn static_machine_callbacks_and_suspending_loops_preserve_loans_and_backing() {
    // 1. Static-machine callback parameter suspending with a live local field borrow.
    let callback_source = r#"
public data Cell { mark: u32; }
public data Step = machine(cell: @mutable Cell) -> u32 suspends?;
public machine apply<const F: Step>(cell: @mutable Cell) -> u32 suspends? {
    let out: u32 = suspends? F(cell);
    out
}
public machine async_step(cell: @mutable Cell) -> u32 suspends? { cell.mark }
machine main() -> u32 suspends? {
    let mutable cell: Cell = Cell { mark: 3u32 };
    let mutable other: Cell = Cell { mark: 4u32 };
    let held: @mutable u32 = @mutable other.mark;
    let out: u32 = suspends? apply::<async_step>(@mutable cell);
    $held = out;
    other.mark
}
"#;
    let lowered = judge_and_publish_prepared(callback_source);
    assert!(
        !lowered.module.execution.suspension_call_plans.is_empty(),
        "suspending static-machine call must publish a checked suspension plan"
    );

    // Negative twin: calling a suspending callback inside a `suspends false` caller rejects.
    let forbidden_callback =
        callback_source.replace("machine main() -> u32 suspends?", "machine main() -> u32");
    match crate::judge(prepared_invocation(&forbidden_callback)).unwrap() {
        RouteVerdict::Rejected { exceeded, .. } => assert!(
            exceeded.iter().any(|ceiling| {
                ceiling.axis == crate::ceilings::Axis::Suspension
                    && ceiling.message().contains("suspends ceiling is false")
            }),
            "{exceeded:?}"
        ),
        other => panic!("expected suspends ceiling rejection, got: {other:?}"),
    }

    // 2. Suspending loop (folded tail jump) forwarding an incoming `@mutable Cell`.
    let loop_source = r#"
data Cell { mark: u32; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main(n: u32, cell: @mutable Cell) -> u32 suspends? terminates? {
    transition n == 0u32 {
        true -> cell.mark,
        false -> suspends? step(n, cell),
    }
    machine step(n: u32, cell: @mutable Cell) -> u32 suspends? terminates? {
        let v: u32 = suspends? may_wait();
        cell.mark = cell.mark +% v;
        suspends? main(n -% 1u32, cell)
    }
}
"#;
    let lowered = judge_and_publish(loop_source);
    assert!(
        !lowered.module.execution.suspension_call_plans.is_empty(),
        "suspending loop must publish suspension plan(s)"
    );
    assert!(
        lowered
            .module
            .execution
            .suspension_call_plans
            .iter()
            .all(|plan| plan.loans.occurrences.iter().any(
                |(_, loan)| loan.resource == TerminalSuspensionLoanResource::IncomingReference
            )),
        "every suspension plan inside the suspending loop must retain the incoming Cell loan"
    );

    // Negative twin 1: looping back with `@mutable local` while the next iteration's
    // `cell` still reads `local` across `may_wait()` cannot overwrite live backing.
    let overwrite_loop_backing = r#"
data Cell { mark: u32; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main(n: u32, cell: @mutable Cell) -> u32 suspends? terminates? {
    transition n == 0u32 {
        true -> cell.mark,
        false -> suspends? step(n, cell),
    }
    machine step(n: u32, cell: @mutable Cell) -> u32 suspends? terminates? {
        let mutable local: Cell = Cell { mark: cell.mark };
        let v: u32 = suspends? may_wait();
        local.mark = local.mark +% v +% cell.mark;
        suspends? main(n -% 1u32, @mutable local)
    }
}
"#;
    match crate::judge(invocation(overwrite_loop_backing)) {
        Err(refusal)
            if refusal.reason == crate::RefusalReason::Conflict
                && refusal.detail.contains("backing of a captured borrow") => {}
        other => {
            panic!("expected backing conflict refusal for overwrite_loop_backing, got {other:?}")
        }
    }

    // Negative twin 2: conflicting write to `cell.mark` while a field reborrow `held`
    // is live across `may_wait()` inside the suspending loop rejects.
    let loop_conflict = r#"
data Cell { mark: u32; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main(n: u32, cell: @mutable Cell) -> u32 suspends? terminates? {
    transition n == 0u32 {
        true -> cell.mark,
        false -> suspends? step(n, cell),
    }
    machine step(n: u32, cell: @mutable Cell) -> u32 suspends? terminates? {
        let held: @mutable u32 = @mutable cell.mark;
        let v: u32 = suspends? may_wait();
        cell.mark = 0u32;
        $held = v;
        suspends? main(n -% 1u32, cell)
    }
}
"#;
    assert_conflicting_loan(loop_conflict);
}

#[test]
fn domain_invariant_window_and_cleanup_guard_are_enforced_across_suspension() {
    // 1. Positive: domain invariant repaired before suspension is accepted.
    let repaired = r#"
data Positive requires self.n > 0 {
    n: i32;
}
public machine pause() suspends? {}
machine main(p: @mutable Positive) suspends? {
    p.n = -1;
    p.n = 5;
    suspends? pause();
}
"#;
    let _ = judge_and_publish(repaired);

    // Negative twin: leaving the domain invariant window open across suspension rejects.
    let open_window = r#"
data Positive requires self.n > 0 {
    n: i32;
}
public machine pause() suspends? {}
machine main(p: @mutable Positive) suspends? {
    p.n = -1;
    suspends? pause();
    p.n = 5;
}
"#;
    match crate::judge(invocation(open_window)).unwrap() {
        RouteVerdict::Rejected { unproved, .. } if !unproved.is_empty() => {}
        other => panic!("open domain invariant window across suspension must reject: {other:?}"),
    }

    // 2. Positive: `dropped by` guard holding a mutable borrow stays live across suspension
    //    and keeps its backing in the suspension plan until automatic cleanup after resume.
    let guard_source = r#"
data Cell { mark: u32; }
data Guard<'a> dropped by release_guard { cell: @'a mutable Cell; }
machine release_guard<'a>(guard: Guard<'a>) {
    let Guard { cell } = move guard;
    cell.mark = 10u32;
}
public machine pause() suspends? {}
machine main() suspends? {
    let mutable cell: Cell = Cell { mark: 1u32 };
    let guard: Guard = Guard { cell: @mutable cell };
    suspends? pause();
    let _retained: Guard = move guard;
}
"#;
    let lowered = judge_and_publish_prepared(guard_source);
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension plan");
    };
    assert!(
        plan.loans.occurrences.iter().any(|(_, loan)| {
            loan.resource == TerminalSuspensionLoanResource::DirectRoot
                && matches!(
                    loan.backing,
                    TerminalSuspensionLoanBacking::RetainedOwner { .. }
                )
        }),
        "guard's borrowed Cell backing must remain live across suspension: {:?}",
        plan.loans.occurrences
    );

    // Negative twin: mutating `cell` while `guard` is live across suspension rejects.
    let guard_conflict = guard_source.replace(
        "suspends? pause();",
        "cell.mark = 2u32;\n    suspends? pause();",
    );
    assert_conflicting_loan_prepared(&guard_conflict);
}
