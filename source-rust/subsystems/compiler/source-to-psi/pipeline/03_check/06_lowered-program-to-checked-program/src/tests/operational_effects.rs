//! Blocking is an interface promise and an independently acknowledged call.

use super::*;

mod contained_guest;
mod guest_discard;
mod owned_activation;
mod suspension_loans;

const BLOCKING: &str = r#"
public machine may_wait() -> u32 blocks? { 7 }
public machine wrapped() -> u32 blocks? { blocks? may_wait() }
machine main() blocks? crashes? Trap {
    let answer: u32 = blocks? wrapped();
    transition answer == 7 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

fn invocation(text: &str) -> Checked<crate::lowering::Elaboration> {
    elaborate(
        boundary_calls::typed(text),
        terminal_codec::TerminalPublication::Invocation,
        &[],
    )
}

fn elaborate(
    typed: crate::source_state::TypedTrees,
    publication: terminal_codec::TerminalPublication,
    subjects: &[Option<semantic_vocabulary::PackageKeyIdentity>],
) -> Checked<crate::lowering::Elaboration> {
    let entry = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "main")
        .unwrap()
        .symbol;
    let frozen: crate::source_state::FrozenTypedTrees = typed.into();
    crate::lowering::elaborate_for(
        &frozen,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[entry],
            subjects,
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        publication,
    )
}

#[test]
fn an_acknowledged_blocking_call_preserves_its_returned_value() {
    let verdict = judge(invocation(BLOCKING)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

fn accepted(text: &str) -> Box<crate::AcceptedClosure> {
    match judge(invocation(text)).unwrap() {
        RouteVerdict::Accepted(accepted) => accepted,
        other => panic!("expected accepted: {other:?}"),
    }
}

fn violation(text: &str, expected: &str) {
    match judge(invocation(text)).unwrap() {
        RouteVerdict::Rejected {
            violations,
            exceeded,
            ..
        } => assert!(
            violations
                .iter()
                .any(|violation| violation.message().contains(expected))
                || exceeded
                    .iter()
                    .any(|excess| excess.message().contains(expected)),
            "{violations:?} {exceeded:?}"
        ),
        other => panic!("expected {expected}: {other:?}"),
    }
}

#[test]
fn permission_and_acknowledgement_are_independent() {
    violation(
        &BLOCKING.replace(
            "public machine wrapped() -> u32 blocks?",
            "public machine wrapped() -> u32",
        ),
        "blocks ceiling is false",
    );
    violation(
        &BLOCKING.replace("{ blocks? may_wait() }", "{ may_wait() }"),
        "requires a `blocks?` or `blocks` acknowledgement",
    );
    violation(
        &BLOCKING.replace("{ blocks? may_wait() }", "{ suspends? may_wait() }"),
        "requires a `blocks?` or `blocks` acknowledgement",
    );
    violation(
        &BLOCKING.replace(
            "machine main() blocks? crashes? Trap",
            "machine main() crashes? Trap",
        ),
        "blocks ceiling is false",
    );
}

#[test]
fn private_omission_infers_the_envelope() {
    violation(
        &BLOCKING.replace(
            "public machine wrapped() -> u32 blocks?",
            "machine wrapped() -> u32",
        ),
        "blocks ceiling is false",
    );
}

#[test]
fn redundant_markers_keep_the_result_and_create_no_crossing() {
    let text = BLOCKING.replace("blocks? may_wait()", "suspends? blocks? may_wait()");
    let accepted = accepted(&text);
    assert!(
        accepted
            .elaboration
            .module
            .machines
            .iter()
            .all(|machine| !machine.published_may_suspend)
    );
    assert!(
        accepted
            .elaboration
            .module
            .operations()
            .all(|operation| operation.suspension_crossing.is_none())
    );
}

/// Two calls that may suspend, each an operation of its caller: `wrapped`
/// waits and returns what it got, and `main` keeps `kept` across its own
/// wait to compare afterwards.
const SUSPENDING: &str = r#"
public machine may_wait() -> u32 suspends? { 7 }
public machine wrapped() -> u32 suspends? {
    let waited: u32 = suspends? may_wait();
    waited
}
machine main(kept: u32) suspends? crashes? Trap {
    let answer: u32 = suspends? wrapped();
    transition answer == kept {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

#[test]
fn a_call_through_a_machine_value_parks_under_its_public_contract() {
    let source = "data Callback = machine() -> u64 reaches none suspends?;
        machine main(selected: Callback) -> u64 invokes selected suspends? {
            let value: u64 = suspends? selected();
            value
        }";
    let mut elaboration = accepted(source).elaboration;
    let module = &mut elaboration.module;
    let [site] = module.execution.suspension_call_sites.as_slice() else {
        panic!("one suspension at the call through selected");
    };
    let selected = module
        .operations()
        .find_map(|operation| operation.kind.callable_invocation())
        .unwrap();
    let (callee, contract) = (selected.callee, selected.contract);
    assert_eq!(
        site.target,
        terminal_psi::TerminalSuspensionCallTarget::Callable { callee, contract }
    );
    let other = semantic_vocabulary::ValueId::new(callee.get() + 1).unwrap();
    module.execution.suspension_call_sites[0].target =
        terminal_psi::TerminalSuspensionCallTarget::Callable {
            callee: other,
            contract,
        };
    let rejected = crate::operational::judge(&elaboration).unwrap_err();
    assert_eq!(rejected.reason, RefusalReason::ForeignIdentity);
}

/// calls_and_outcomes.md, "Suspension": "A suspension site binds the exact
/// call, checked crossing, callee, and commitment to the complete ordered
/// live frontier." Each call that may suspend is an operation with a
/// crossing, and the module states one site and one plan for it. What is
/// live across `main`'s wait is `kept`, which it compares afterwards; the
/// call's own result is not, since "the operation is incomplete and its
/// result is not established" while it is parked.
#[test]
fn a_call_that_may_suspend_is_a_crossing_with_its_live_frontier() {
    let accepted = accepted(SUSPENDING);
    let module = &accepted.elaboration.module;
    let crossings: Vec<_> = module
        .operations()
        .filter_map(|operation| operation.suspension_crossing)
        .collect();
    assert_eq!(crossings.len(), 2);
    assert_eq!(module.execution.suspension_call_sites.len(), 2);
    assert_eq!(module.execution.suspension_call_plans.len(), 2);
    assert_eq!(module.execution.suspension_call_plan_count, 2);
    let frontiers: Vec<usize> = module
        .execution
        .suspension_call_plans
        .iter()
        .map(|plan| plan.live_values.len())
        .collect();
    assert!(frontiers.contains(&0), "{frontiers:?}");
    assert!(frontiers.contains(&1), "{frontiers:?}");
    let kept = module
        .execution
        .suspension_call_plans
        .iter()
        .flat_map(|plan| &plan.live_values)
        .next()
        .unwrap();
    assert!(matches!(
        kept.place,
        terminal_psi::TerminalSuspensionPlace::Scalar(_)
    ));
    assert_eq!(
        kept.storage,
        terminal_psi::TerminalSuspensionStorage::Parameter
    );
    // The marker is still owed where the envelope needs it.
    violation(
        &SUSPENDING.replace("= suspends? may_wait();", "= blocks? may_wait();"),
        "requires a `suspends?` or `suspends` acknowledgement",
    );
}

#[test]
fn a_pending_host_call_resumes_the_same_borrow_and_outstanding_return() {
    use std::cell::Cell;
    use terminal_interpreter::{
        TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalExecutionResult,
        TerminalExecutionStatus, TerminalImportAdapter, TerminalImportSignature,
        TerminalInstantiation, TerminalProgram, TerminalRuntimeSupplyRequest, TerminalScalarValue,
    };
    struct Gate<'a> {
        signature: TerminalImportSignature,
        calls: &'a Cell<usize>,
        ready: &'a Cell<bool>,
    }
    impl TerminalImportAdapter for Gate<'_> {
        fn implemented_signature(&self) -> TerminalImportSignature {
            self.signature.clone()
        }
    }
    impl TerminalEffectHandler for Gate<'_> {
        fn poll_host_computation(
            &mut self,
            _: &TerminalEffect,
        ) -> Result<bool, TerminalEffectRejection> {
            Ok(self.calls.get() == 0 || self.ready.get())
        }
        fn handle_effect(&mut self, _: &TerminalEffect) -> Result<(), TerminalEffectRejection> {
            self.calls.set(self.calls.get() + 1);
            Ok(())
        }
    }

    let source = r"
boundary trait Gate { machine visit() reaches none suspends?; }
machine initial() -> u8 reaches Gate invokes Gate suspends? {
    suspends? Gate::visit();
    3
}
machine later() -> u8 reaches Gate invokes Gate suspends? {
    suspends? Gate::visit();
    7
}
machine main() -> bool reaches Gate invokes Gate suspends? {
    mutable cell: u8 = suspends? initial();
    let held: @mutable u8 = @mutable cell;
    let value: u8 = suspends? later();
    let initial_value: u8 = $held;
    $held = value;
    initial_value == 3 && cell == 7
}";
    let checked = accepted(source).publish_invocation().unwrap();
    let program = TerminalProgram::borrow(checked.artifact.view()).unwrap();
    let imports: Vec<_> = program.imports().collect();
    let [gate] = imports.as_slice() else {
        panic!("one callable host slot expected")
    };
    let supplies = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            host_imports: &[gate.id],
            installation: None,
            target_machines: None,
            target_layouts: None,
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: None,
            external_completions: &[],
        })
        .unwrap();
    let calls = Cell::new(0);
    let ready = Cell::new(false);
    let mut instance = program
        .instantiate(TerminalInstantiation {
            installation: Some(&supplies),
            ..Default::default()
        })
        .unwrap();
    instance
        .bind_import(
            gate.id,
            Gate {
                signature: TerminalImportSignature::from(*gate),
                calls: &calls,
                ready: &ready,
            },
        )
        .unwrap();
    let mut meter = terminal_work::WorkMeter::with_budget(10_000);
    assert!(matches!(
        instance.invoke(&mut meter).unwrap(),
        TerminalExecutionStatus::HostComputationPending(_)
    ));
    assert_eq!(calls.get(), 1);
    assert!(instance.caller_sites().next().is_some());
    ready.set(true);
    assert!(matches!(
        instance.invoke(&mut meter).unwrap(),
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Boolean(true)
        ))
    ));
    assert_eq!(calls.get(), 2);
}

#[test]
fn ordinary_suspension_preserves_field_borrow_outstanding_return_and_single_initializer() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    use std::cell::Cell;
    use terminal_interpreter::{
        TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult,
        TerminalExecutionResult, TerminalExecutionStatus, TerminalImportAdapter,
        TerminalImportSignature, TerminalInstanceCloseError, TerminalInstantiation,
        TerminalProgram, TerminalRuntimeSupplyRequest, TerminalScalarValue,
    };

    struct ScalarGate<'a> {
        signature: TerminalImportSignature,
        calls: &'a Cell<usize>,
        ready: Option<&'a Cell<bool>>,
        result: u8,
    }
    impl TerminalImportAdapter for ScalarGate<'_> {
        fn implemented_signature(&self) -> TerminalImportSignature {
            self.signature.clone()
        }
    }
    impl TerminalEffectHandler for ScalarGate<'_> {
        fn poll_effect_readiness(
            &mut self,
            _: &TerminalEffect,
        ) -> Result<bool, TerminalEffectRejection> {
            Ok(self.ready.is_none_or(Cell::get))
        }
        fn handle_effect(&mut self, _: &TerminalEffect) -> Result<(), TerminalEffectRejection> {
            Ok(())
        }
        fn handle_effect_result(
            &mut self,
            _: &TerminalEffect,
        ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
            self.calls.set(self.calls.get() + 1);
            Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                value: IntegerValue::Unsigned(self.result as u128),
            }))
        }
    }

    let source = r"
boundary trait Gate {
    machine init() -> u8 reaches none;
    machine wait_value() -> u8 reaches none suspends?;
}
data Gauge { amount: u8; neighbor: u8; }
machine initial() -> Gauge reaches Gate invokes Gate {
    let amount: u8 = Gate::init();
    Gauge { amount: amount, neighbor: 19 }
}
machine later() -> u8 reaches Gate invokes Gate suspends? {
    let value: u8 = suspends? Gate::wait_value();
    value
}
machine main() -> bool reaches Gate invokes Gate suspends? {
    mutable gauge: Gauge = initial();
    let held: @mutable u8 = @mutable gauge.amount;
    let value: u8 = suspends? later();
    let initial_amount: u8 = $held;
    $held = value;
    initial_amount == 3 && gauge.amount == 7 && gauge.neighbor == 19
}";
    let checked = accepted(source).publish_invocation().unwrap();
    let program = TerminalProgram::borrow(checked.artifact.view()).unwrap();
    let mut init_slot = None;
    let mut wait_slot = None;
    let mut seen = Vec::new();
    for import in program.imports() {
        let name = program
            .module()
            .identities
            .text(import.identity)
            .unwrap_or_default();
        seen.push(name.to_string());
        if name.contains("::init") {
            init_slot = Some(import);
        } else if name.contains("::wait_value") {
            wait_slot = Some(import);
        }
    }
    let init_slot = init_slot.unwrap_or_else(|| panic!("Gate::init host slot in {seen:?}"));
    let wait_slot = wait_slot.unwrap_or_else(|| panic!("Gate::wait_value host slot in {seen:?}"));
    let supplies = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            host_imports: &[init_slot.id, wait_slot.id],
            installation: None,
            target_machines: None,
            target_layouts: None,
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: None,
            external_completions: &[],
        })
        .unwrap();
    let init_calls = Cell::new(0);
    let wait_calls = Cell::new(0);
    let ready = Cell::new(false);
    let mut instance = program
        .instantiate(TerminalInstantiation {
            installation: Some(&supplies),
            ..Default::default()
        })
        .unwrap();
    instance
        .bind_import(
            init_slot.id,
            ScalarGate {
                signature: TerminalImportSignature::from(init_slot),
                calls: &init_calls,
                ready: None,
                result: 3,
            },
        )
        .unwrap();
    instance
        .bind_import(
            wait_slot.id,
            ScalarGate {
                signature: TerminalImportSignature::from(wait_slot),
                calls: &wait_calls,
                ready: Some(&ready),
                result: 7,
            },
        )
        .unwrap();
    let mut meter = terminal_work::WorkMeter::with_budget(10_000);
    let TerminalExecutionStatus::AwaitingEffect(wait) = instance.invoke(&mut meter).unwrap() else {
        panic!("ordinary suspension should park at Gate::wait_value");
    };
    assert_eq!(wait.site.program, *program.execution_identity());
    assert_eq!(wait.site.boundary, wait_slot.id);
    assert_eq!(init_calls.get(), 1);
    assert_eq!(wait_calls.get(), 0);
    assert!(instance.caller_sites().next().is_some());
    assert_eq!(instance.close(), Err(TerminalInstanceCloseError::Busy));

    // Polling while still unready keeps the same parked occurrence and
    // does not re-run the initializer.
    assert_eq!(
        instance.recheck_suspension(&wait, &mut meter).unwrap(),
        Some(TerminalExecutionStatus::AwaitingEffect(wait.clone()))
    );
    assert_eq!(init_calls.get(), 1);
    assert_eq!(wait_calls.get(), 0);

    ready.set(true);
    assert!(matches!(
        instance.recheck_suspension(&wait, &mut meter).unwrap(),
        Some(TerminalExecutionStatus::Complete(
            TerminalExecutionResult::Scalar(TerminalScalarValue::Boolean(true))
        ))
    ));
    assert_eq!(init_calls.get(), 1);
    assert_eq!(wait_calls.get(), 1);
    assert_eq!(
        instance.recheck_suspension(&wait, &mut meter).unwrap(),
        None
    );
    assert_eq!(instance.close(), Ok(()));

    // Negative twin: conflicting direct field write while the borrow
    // carried across the wait is still live must be rejected.
    let conflict = source.replace(
        "let initial_amount: u8 = $held;\n    $held = value;",
        "gauge.amount = value;\n    let initial_amount: u8 = $held;",
    );
    assert_ne!(conflict, source);
    let verdict = judge(invocation(&conflict)).unwrap();
    assert!(
        matches!(
            verdict,
            RouteVerdict::Rejected { ref conflicts, .. } if !conflicts.is_empty()
        ),
        "conflicting write while field borrow crosses wait must reject: {verdict:?}"
    );
}

#[test]
fn readiness_pause_without_checked_suspension_crossing_is_refused() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    use terminal_interpreter::{
        TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult,
        TerminalImportAdapter, TerminalImportSignature, TerminalInstanceError,
        TerminalInstantiation, TerminalInterpretError, TerminalProgram,
        TerminalRuntimeSupplyRequest, TerminalScalarValue,
    };

    struct UnreadyNonSuspending {
        signature: TerminalImportSignature,
    }
    impl TerminalImportAdapter for UnreadyNonSuspending {
        fn implemented_signature(&self) -> TerminalImportSignature {
            self.signature.clone()
        }
    }
    impl TerminalEffectHandler for UnreadyNonSuspending {
        fn poll_effect_readiness(
            &mut self,
            _: &TerminalEffect,
        ) -> Result<bool, TerminalEffectRejection> {
            Ok(false)
        }
        fn handle_effect(&mut self, _: &TerminalEffect) -> Result<(), TerminalEffectRejection> {
            Ok(())
        }
        fn handle_effect_result(
            &mut self,
            _: &TerminalEffect,
        ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
            Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                value: IntegerValue::Unsigned(3),
            }))
        }
    }

    let source = r"
boundary trait Gate { machine init() -> u8 reaches none; }
machine main() -> u8 reaches Gate invokes Gate { Gate::init() }";
    let checked = accepted(source).publish_invocation().unwrap();
    let program = TerminalProgram::borrow(checked.artifact.view()).unwrap();
    let [gate] = program.imports().collect::<Vec<_>>()[..] else {
        panic!("one callable host slot expected");
    };
    let supplies = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            host_imports: &[gate.id],
            installation: None,
            target_machines: None,
            target_layouts: None,
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: None,
            external_completions: &[],
        })
        .unwrap();
    let mut instance = program
        .instantiate(TerminalInstantiation {
            installation: Some(&supplies),
            ..Default::default()
        })
        .unwrap();
    instance
        .bind_import(
            gate.id,
            UnreadyNonSuspending {
                signature: TerminalImportSignature::from(gate),
            },
        )
        .unwrap();
    let mut meter = terminal_work::WorkMeter::with_budget(10_000);
    let error = instance.invoke(&mut meter).unwrap_err();
    match error {
        TerminalInstanceError::Execution(TerminalInterpretError::ExecutionSite {
            cause, ..
        }) => match cause.as_ref() {
            TerminalInterpretError::EffectRejected { rejection, .. } => {
                assert_eq!(
                    rejection.reason,
                    "host readiness cannot suspend a call without a checked suspension crossing"
                );
            }
            other => panic!("expected EffectRejected, got {other:?}"),
        },
        other => panic!("expected ExecutionSite(EffectRejected), got {other:?}"),
    }
}

/// A crossing is the checker's to reconstruct, not the producer's to
/// assert: "Matching a producer's site and plan is not enough: deleting both
/// must not erase a required crossing", and "Missing, duplicate, redirected,
/// or understated rows reject."
#[test]
fn a_missing_or_altered_crossing_is_not_accepted() {
    let refusal = |alter: &dyn Fn(&mut crate::lowering::Elaboration)| {
        let mut elaboration = invocation(SUSPENDING).unwrap();
        alter(&mut elaboration);
        let refused = crate::operational::judge(&elaboration).unwrap_err();
        assert_eq!(
            refused.reason,
            RefusalReason::ForeignIdentity,
            "{refused:?}"
        );
        refused.detail
    };
    // The site, the plan and the operation's crossing are all deleted.
    assert_eq!(
        refusal(&|elaboration| {
            let module = &mut elaboration.module;
            module.execution.suspension_call_sites.clear();
            module.execution.suspension_call_plans.clear();
            module.execution.suspension_call_plan_count = 0;
            for machine in &mut module.machines {
                for block in &mut machine.blocks {
                    for operation in &mut block.operations {
                        operation.suspension_crossing = None;
                    }
                }
            }
        }),
        "a possibly suspending call carries no suspension crossing"
    );
    // A live value is left out of a plan.
    assert_eq!(
        refusal(&|elaboration| {
            for plan in &mut elaboration.module.execution.suspension_call_plans {
                plan.live_values.clear();
                plan.live_value_count = 0;
            }
        }),
        "a suspension plan is not the live frontier of its call"
    );
    // A site commits to another frontier.
    assert_eq!(
        refusal(&|elaboration| {
            elaboration.module.execution.suspension_call_sites[0].frontier_commitment = [0; 32];
        }),
        "a suspension site does not commit to the live frontier of its call"
    );
    // An operation that cannot suspend claims a crossing.
    assert_eq!(
        refusal(&|elaboration| {
            let crossing = elaboration.module.execution.suspension_call_plans[0].crossing;
            let operation = elaboration
                .module
                .machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .flat_map(|block| &mut block.operations)
                .find(|operation| operation.suspension_crossing.is_none())
                .unwrap();
            operation.suspension_crossing = Some(crossing);
        }),
        "a suspension crossing is on an operation that cannot suspend"
    );
}

/// A call a machine ends with is lowered to its terminator, and a crossing
/// is a property of an operation, so a possibly suspending terminal call is
/// still refused by name.
#[test]
fn a_terminal_call_that_may_suspend_is_refused_by_name() {
    let text = BLOCKING.replace("blocks?", "suspends?");
    match judge(invocation(&text)).unwrap() {
        RouteVerdict::FallBack(refused) => assert_eq!(
            refused.detail,
            "a possibly suspending terminal call needs a checked suspension crossing"
        ),
        RouteVerdict::Accepted(accepted) => {
            // The route lowered the final call as an operation: then it is
            // a crossing like any other.
            assert!(
                accepted
                    .elaboration
                    .module
                    .operations()
                    .any(|operation| operation.suspension_crossing.is_some())
            );
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_nested_suspend_marker_does_not_gain_a_position_from_argument_lifting() {
    violation(
        r#"
        machine identity(value: u32) -> u32 { value }
        machine main() -> u32 { identity(suspends? identity(7)) }
    "#,
        "suspend-marked call",
    );
    accepted(
        r#"
        machine identity(value: u32) -> u32 { value }
        machine main() -> u32 { identity(blocks? identity(7)) }
    "#,
    );
}

const LOOP: &str = r#"
public machine again(value: bool) blocks? terminates? {
    transition value {
        true -> blocks? again(false),
        _ -> done()
    }
    machine done() {}
}
machine main() blocks? terminates? { blocks? again(true); }
"#;

#[test]
fn frame_reuse_keeps_the_called_interface() {
    let accepted = accepted(LOOP);
    assert!(accepted.elaboration.module.machines.iter().any(|machine| {
        machine
            .call_formations
            .iter()
            .any(|row| row.tail_callee.is_some())
    }));
    violation(
        &LOOP.replace("true -> blocks? again(false)", "true -> again(false)"),
        "requires a `blocks?` or `blocks` acknowledgement",
    );
}

#[test]
fn malformed_or_forged_operational_metadata_is_not_a_program_rejection() {
    let mut elaboration = invocation(BLOCKING).unwrap();
    let machine = &mut elaboration.module.machines[0];
    machine.call_formations.push(machine.call_formations[0]);
    let refused = crate::operational::judge(&elaboration).unwrap_err();
    assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    assert!(refused.detail.contains("strictly ordered"));
    let mut elaboration = invocation(BLOCKING).unwrap();
    elaboration.module.machines[0].published_may_block = false;
    assert!(
        crate::operational::judge(&elaboration)
            .unwrap_err()
            .detail
            .contains("exported operational contract")
    );
    let mut elaboration = invocation(BLOCKING).unwrap();
    let row = &mut elaboration.module.machines[0].call_formations;
    row.truncate(1);
    row[0].site = terminal_psi::CallSite::Operation(id(999));
    assert!(
        crate::operational::judge(&elaboration)
            .unwrap_err()
            .detail
            .contains("no canonical call")
    );
}

#[test]
fn the_kept_runtime_witness_checks_before_native_realization() {
    accepted(include_str!(
        "../../tests/fixtures/calls/run/operational_contracts/main.omg"
    ));
}

#[test]
fn a_boundary_uses_its_published_envelope_even_without_a_waiting_body() {
    let source = r#"
        boundary trait Probe { machine wait() -> u32 reaches none blocks?; }
        machine main() -> u32 blocks? { blocks? Probe::wait() }
    "#;
    accepted(source);
    violation(
        &source.replace("blocks? Probe", "Probe"),
        "requires a `blocks?` or `blocks` acknowledgement",
    );
    violation(
        &source.replace(
            "machine main() -> u32 blocks?",
            "public machine main() -> u32",
        ),
        "blocks ceiling is false",
    );
}

#[test]
fn an_implementation_keeps_its_own_bound_and_owes_the_requirement_bound() {
    fn witness(
        requirement: &str,
        supplied: &str,
        body: &str,
    ) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
        let text = format!(
            r#"
            trait Probe {{ machine wait() -> u32 reaches none {requirement}; }}
            public machine helper() -> u32 blocks? {{ 7 }}
            machine implementation() -> u32 satisfies Probe::wait {supplied} {{ {body} }}
        "#
        );
        let typed = crate::prepare_fixture(boundary_calls::typed(&text));
        let implementation = typed
            .trees()
            .machines()
            .iter()
            .find(|row| row.name.as_str() == "implementation")
            .unwrap()
            .symbol;
        let package = typed
            .trees()
            .symbols
            .symbol_product_package_identity(implementation)
            .expect("the checked fixture has its actual package identity");
        // The implementation body and its refinement are separate obligations.
        // Check both in the same compilation instead of a bodyless logical form.
        crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &typed,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[],
                    subjects: &[Some(package)],
                    purpose: source_provenance::DependencyScope::Product,
                    selected: &[],
                    bindings: &[],
                    supplies: &[],
                },
                terminal_codec::TerminalPublication::Invocation,
            )
            .expect("fixture must lower to checker input")
            .program,
        )
    }
    let allowed = witness("blocks?", "", "7");
    assert!(
        !allowed.is_empty()
            && allowed
                .iter()
                .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "{allowed:?}"
    );
    let check_form = allowed
        .iter()
        .filter_map(|verdict| match verdict {
            Ok(RouteVerdict::Accepted(accepted)) => Some(accepted),
            _ => None,
        })
        .find(|accepted| !accepted.elaboration.check_form_envelopes.is_empty())
        .expect("the conformance proof retains its generated checking frame");
    assert!(matches!(
        check_form.publish(),
        Err(crate::PublicationError::GenericCheckForm(_))
    ));
    assert!(matches!(
        check_form.publish_invocation(),
        Err(crate::PublicationError::GenericCheckForm(_))
    ));
    assert!(crate::ceilings::judge(&check_form.elaboration).is_ok());
    let mut duplicate = check_form.elaboration.clone();
    let frame = duplicate.check_form_envelopes[0].clone();
    duplicate.check_form_envelopes.insert(0, frame);
    let refused = crate::ceilings::judge(&duplicate).unwrap_err();
    assert_eq!(
        refused.reason,
        RefusalReason::ForeignIdentity,
        "{refused:?}"
    );
    for refused in [
        witness("", "blocks?", "7"),
        witness("blocks?", "", "blocks? helper()"),
    ] {
        assert!(
            refused
                .iter()
                .any(|verdict| matches!(verdict, Ok(RouteVerdict::Rejected { .. }))),
            "{refused:?}"
        );
        assert!(
            refused.iter().all(|verdict| match verdict {
                Ok(RouteVerdict::Accepted(_)) => true,
                Ok(RouteVerdict::Rejected {
                    formations,
                    violations,
                    unproved,
                    unestablished,
                    conflicts,
                    exceeded,
                }) => {
                    !exceeded.is_empty()
                        && exceeded.iter().all(|ceiling| {
                            ceiling.axis == crate::ceilings::Axis::Blocking
                                && ceiling.message().contains("blocks ceiling is false")
                        })
                        && formations.is_empty()
                        && unproved.is_empty()
                        && unestablished.is_empty()
                        && conflicts.is_empty()
                        && violations.is_empty()
                }
                _ => false,
            }),
            "{refused:?}"
        );
    }
}

#[test]
fn a_call_with_no_normal_return_keeps_its_acknowledgement() {
    let text = LOOP
        .replace(
            "public machine again(value: bool) blocks? terminates?",
            "public machine again(value: bool) blocks? terminates? ensures false",
        )
        .replace("_ -> done()", "_ -> blocks? again(false)");
    let local = |text: &str| {
        judge(elaborate(
            boundary_calls::typed(text),
            terminal_codec::TerminalPublication::Invocation,
            &[None],
        ))
        .unwrap()
    };
    let RouteVerdict::Accepted(accepted) = local(&text) else {
        panic!("the acknowledged local call must be accepted")
    };
    assert!(
        accepted.elaboration.module.machines[0]
            .blocks
            .iter()
            .any(|block| matches!(
                block.terminator,
                terminal_psi::Terminator::InvokeNoNormal { .. }
            ))
    );
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(32))
        .unwrap();
    assert!(
        matches!(
            status,
            terminal_interpreter::TerminalExecutionStatus::SponsorExhausted(_)
        ),
        "{status:?}"
    );
    let RouteVerdict::Rejected { violations, .. } =
        local(&text.replace("blocks? again(true)", "again(true)"))
    else {
        panic!("non-return must not erase the call acknowledgement")
    };
    assert!(
        violations.iter().any(|violation| violation
            .message()
            .contains("requires a `blocks?` or `blocks` acknowledgement")),
        "{violations:?}"
    );
}

#[test]
fn a_tail_call_keeps_its_conservative_service_interface_too() {
    let text = r#"
        boundary trait Output {}
        machine first(value: bool) reaches none terminates? {
            transition value { true -> second(false), _ -> done() }
            machine done() {}
        }
        public machine second(value: bool) reaches Output terminates? {
            transition value { true -> first(false), _ -> done() }
            machine done() {}
        }
        machine main() terminates? { first(true); }
    "#;
    match judge(invocation(text)).unwrap() {
        RouteVerdict::Rejected { exceeded, .. } => assert!(!exceeded.is_empty()),
        _ => panic!("tail jump must preserve the callee's service contract"),
    }
}

#[test]
fn canonical_roundtrip_keeps_bounds_and_source_acknowledgements() {
    let typed = super::build_purpose::frontier_of(BLOCKING, "machine build_entry() {}");
    let RouteVerdict::Accepted(accepted) = judge(elaborate(
        typed,
        terminal_codec::TerminalPublication::Portable,
        &[],
    ))
    .unwrap() else {
        panic!("portable source must be accepted");
    };
    let module = &accepted.elaboration.module;
    let bytes = terminal_codec::encode_module(module).unwrap();
    let decoded = terminal_codec::decode_module(&bytes).unwrap();
    assert_eq!(&decoded, module);
    assert!(decoded.machines[0].published_may_block);
    assert!(
        decoded.machines[0]
            .call_formations
            .iter()
            .any(|row| row.acknowledgement.block_modality.is_possible())
    );
}

fn selected_verdicts(text: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let typed = crate::prepare_fixture(boundary_calls::typed(text));
    let entry = typed
        .trees()
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "main")
        .unwrap()
        .symbol;
    // A real selection owes its implementation witness. Use the same complete
    // preparation/judgment route as the public reach-ceiling source control.
    crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    )
}

#[test]
fn a_selected_call_keeps_its_public_blocking_envelope() {
    // The implementation does not wait, but callers still owe the public
    // possibility of blocking and the source acknowledgement of that call.
    const SOURCE: &str = r#"
        trait Probe { machine wait() -> u32 blocks?; }
        machine implementation() -> u32 { 7 }
        Named satisfies Probe { Probe::wait = implementation; }
        machine main() -> u32 blocks? { blocks? Named::wait() }
    "#;
    let verdicts = selected_verdicts(SOURCE);
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "{verdicts:?}"
    );
    let Ok(RouteVerdict::Accepted(accepted)) = &verdicts[0] else {
        unreachable!()
    };
    let module = &accepted.elaboration.module;
    let call = module.machines[0].module_invocations().next().unwrap();
    let public = module
        .invocation_machine_contract(call.inputs.callee, call.inputs.required_contract)
        .unwrap();
    assert!(call.inputs.required_contract.is_some());
    assert!(public.published_may_block);
    assert!(
        !module
            .machine(call.inputs.callee)
            .unwrap()
            .published_may_block
    );
    for (source, expected) in [
        (
            SOURCE.replace("blocks? { blocks? Named", "{ blocks? Named"),
            "caller's blocks ceiling is false",
        ),
        (
            SOURCE.replace("blocks? Named::wait()", "Named::wait()"),
            "requires a `blocks?` or `blocks` acknowledgement",
        ),
    ] {
        let verdicts = selected_verdicts(&source);
        assert!(
            matches!(&verdicts[0], Ok(RouteVerdict::Rejected { violations, exceeded, .. })
            if violations.iter().any(|violation| violation.message().contains(expected))
                || exceeded.iter().any(|excess| excess.message().contains(expected))),
            "{verdicts:?}"
        );
    }
}

#[test]
fn a_selected_recursive_call_keeps_an_explicit_unavailable_boundary() {
    // Direct cycles keep their constant-stack lowering. A selected cycle
    // must retain its public call association before that lowering is served.
    let verdicts = selected_verdicts(
        r#"
        trait Step { machine again() terminates?; }
        Named satisfies Step { machine again() terminates? { Named::again() } }
        machine main() terminates? { Named::again(); }
    "#,
    );
    assert!(
        matches!(&verdicts[0], Ok(RouteVerdict::FallBack(refusal))
        if refusal.reason == RefusalReason::Unsupported
            && refusal.detail.contains("selected public contract on a call cycle")),
        "{verdicts:?}"
    );
}

#[test]
fn a_tail_call_keeps_its_borrowed_formal_contract() {
    let original = invocation(
        r#"
        machine main(bytes: @[u8], pending: bool) blocks? terminates? {
            transition pending {
                true -> blocks? main(bytes, false),
                false -> done()
            }
            machine done() {}
        }
    "#,
    )
    .unwrap();
    crate::operational::judge(&original).unwrap();
    for change in 0..3 {
        let mut forged = original.clone();
        let machine = &mut forged.module.machines[0];
        let target = machine
            .blocks
            .iter()
            .find_map(|block| {
                let Terminator::Jump { edge, target, .. } = block.terminator else {
                    return None;
                };
                machine
                    .call_formations
                    .iter()
                    .any(|row| {
                        row.site == terminal_psi::CallSite::Edge(edge) && row.tail_callee.is_some()
                    })
                    .then_some(target)
            })
            .unwrap();
        let parameter = &mut machine
            .blocks
            .iter_mut()
            .find(|block| block.id == target)
            .unwrap()
            .structural_parameters[0];
        match change {
            0 => parameter.access = terminal_psi::StructuralAccess::MutableBorrow,
            1 => parameter.multiplicity = terminal_psi::StructuralMultiplicity::Affine,
            _ => parameter.position += 1,
        }
        let refusal = crate::operational::judge(&forged).unwrap_err();
        assert!(
            refusal
                .detail
                .contains("does not carry its callable's formals"),
            "{}",
            refusal.detail
        );
    }
}

#[test]
fn equally_typed_live_borrows_retain_their_own_referents() {
    use terminal_psi::{
        TerminalModule, TerminalSuspensionLoanBacking, TerminalSuspensionPlace,
        TerminalSuspensionStorage, TerminalSuspensionValueLoans,
    };

    // A consumer can trace both live permissions using only the published module.
    fn backing_links(
        module: &TerminalModule,
    ) -> (
        usize,
        [arena::Handle<terminal_psi::TerminalSuspensionLoan>; 2],
    ) {
        let (index, plan) = module
            .execution
            .suspension_call_plans
            .iter()
            .enumerate()
            .find(|(_, plan)| {
                plan.live_values
                    .iter()
                    .filter(|row| {
                        row.storage == TerminalSuspensionStorage::Parameter
                            && matches!(row.place, TerminalSuspensionPlace::Structural(_))
                    })
                    .count()
                    == 2
            })
            .expect("both entry borrows live across the wait");
        let machine = module
            .machines
            .iter()
            .find(|body| body.operation(plan.operation).is_some())
            .unwrap();
        let [first, second] = machine.structural_parameters.as_slice() else {
            panic!("two record parameters")
        };
        assert_eq!(first.structural_type, second.structural_type);
        assert_ne!(first.place, second.place);
        let links = [first, second].map(|parameter| {
            let row = plan.live_values.iter().find(|row| matches!(&row.place, TerminalSuspensionPlace::Structural(arg) if arg.place == parameter.place)).unwrap();
            let TerminalSuspensionValueLoans::Retained { links } = row.loans else { panic!("missing loan: {row:?}") };
            let [link] = plan.loans.value_links.span_or_empty(links) else { panic!("expected a single ingress loan") };
            let TerminalSuspensionLoanBacking::IncomingReferent { argument } = &plan.loans.occurrences.get(*link).backing else { panic!("lost incoming referent") };
            assert_eq!(argument.place, parameter.place);
            assert_eq!(argument.access, parameter.access);
            assert!(argument.path.is_empty());
            *link
        });
        (index, links)
    }

    let source = r#"
data Cell { mark: u32; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main(left: @Cell, right: @Cell) -> bool suspends? {
    let answer: u32 = suspends? may_wait();
    left.mark == right.mark && answer == 7u32
}
"#;
    let mut lowered = invocation(source).unwrap();
    let (index, [first, second]) = backing_links(&lowered.module);
    crate::operational::judge(&lowered).expect("exact incoming referents");
    let plan = &mut lowered.module.execution.suspension_call_plans[index];
    let first_backing = plan.loans.occurrences.get(first).backing.clone();
    plan.loans.occurrences.get_mut(first).backing =
        plan.loans.occurrences.get(second).backing.clone();
    plan.loans.occurrences.get_mut(second).backing = first_backing;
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
fn equally_typed_live_mutable_borrows_retain_their_own_referents() {
    use terminal_psi::{
        StructuralAccess, TerminalSuspensionLoanBacking, TerminalSuspensionPlace,
        TerminalSuspensionStorage, TerminalSuspensionValueLoans,
    };

    let source = r#"
data Cell { mark: u32; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main(left: @mutable Cell, right: @mutable Cell) -> bool suspends? {
    let answer: u32 = suspends? may_wait();
    left.mark = answer;
    right.mark = answer;
    left.mark == right.mark
}
"#;
    let mut lowered = invocation(source).unwrap();
    crate::operational::judge(&lowered).expect("exact incoming mutable referents");
    let (index, plan) = lowered
        .module
        .execution
        .suspension_call_plans
        .iter()
        .enumerate()
        .find(|(_, plan)| {
            plan.live_values
                .iter()
                .filter(|row| {
                    row.storage == TerminalSuspensionStorage::Parameter
                        && matches!(row.place, TerminalSuspensionPlace::Structural(_))
                })
                .count()
                == 2
        })
        .expect("both entry mutable borrows live across the wait");
    let machine = lowered
        .module
        .machines
        .iter()
        .find(|body| body.operation(plan.operation).is_some())
        .unwrap();
    let [first, second] = machine.structural_parameters.as_slice() else {
        panic!("two mutable record parameters")
    };
    let [first_link, second_link] = [first, second].map(|parameter| {
        let row = plan
            .live_values
            .iter()
            .find(|row| {
                matches!(&row.place, TerminalSuspensionPlace::Structural(arg) if arg.place == parameter.place)
            })
            .unwrap();
        let TerminalSuspensionValueLoans::Retained { links } = row.loans else {
            panic!("missing incoming mutable loan: {row:?}")
        };
        let [link] = plan.loans.value_links.span_or_empty(links) else {
            panic!("expected a single ingress loan")
        };
        let occurrence = plan.loans.occurrences.get(*link);
        assert_eq!(occurrence.access, StructuralAccess::MutableBorrow);
        let TerminalSuspensionLoanBacking::IncomingReferent { argument } = &occurrence.backing
        else {
            panic!("lost incoming mutable referent")
        };
        assert_eq!(argument.place, parameter.place);
        assert_eq!(argument.access, StructuralAccess::MutableBorrow);
        assert!(argument.path.is_empty());
        *link
    });
    let plan = &mut lowered.module.execution.suspension_call_plans[index];
    let first_backing = plan.loans.occurrences.get(first_link).backing.clone();
    plan.loans.occurrences.get_mut(first_link).backing =
        plan.loans.occurrences.get(second_link).backing.clone();
    plan.loans.occurrences.get_mut(second_link).backing = first_backing;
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
fn a_local_borrow_keeps_its_backing_storage_in_the_public_plan() {
    assert_local_borrow_retains_backing(
        r#"
data Cell { mark: u32; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main() -> bool suspends? {
    mutable cell: Cell = Cell { mark: 3u32 };
    let held: @mutable Cell = @mutable cell;
    let seven: u32 = suspends? may_wait();
    held.mark = seven;
    cell.mark == 7u32
}
"#,
        &[],
    );
}

#[test]
fn storing_a_scalar_through_a_loan_keeps_its_backing_in_the_public_plan() {
    assert_local_borrow_retains_backing(
        r#"
public machine may_wait() -> u32 suspends? { 7u32 }
machine main() -> bool suspends? {
    mutable amount: u32 = 3u32;
    let held: @mutable u32 = @mutable amount;
    let seven: u32 = suspends? may_wait();
    $held = seven;
    amount == 7u32
}
"#,
        &[],
    );
}

#[test]
fn a_fixed_array_element_loan_retains_its_exact_index_in_the_public_plan() {
    assert_local_borrow_retains_backing(
        r#"
public machine may_wait() -> u32 suspends? { 7u32 }
machine main() -> bool suspends? {
    mutable amounts: [u32; 2] = [3u32, 9u32];
    let held: @mutable u32 = @mutable amounts[0u64];
    let seven: u32 = suspends? may_wait();
    $held = seven;
    amounts[0u64] == 7u32
}
"#,
        &[terminal_psi::StructuralPathSegment::FixedIndex(0)],
    );
}

fn assert_local_borrow_retains_backing(source: &str, path: &[terminal_psi::StructuralPathSegment]) {
    let lowered = invocation(source).unwrap();
    crate::operational::judge(&lowered).unwrap();
    let module = &lowered.module;
    let [plan] = module.execution.suspension_call_plans.as_slice() else {
        panic!("one wait")
    };
    let captured = plan
        .loans
        .occurrences
        .iter()
        .find_map(|(_, loan)| {
            let terminal_psi::TerminalSuspensionLoanCapture::Reference {
                formation,
                carrier,
                source,
                source_path,
                ..
            } = loan.capture
            else {
                return None;
            };
            let terminal_psi::TerminalSuspensionLoanBacking::RetainedOwner { live_value } =
                loan.backing
            else {
                return None;
            };
            assert_eq!(plan.loans.paths.span_or_empty(source_path), path);
            Some((formation, carrier, source, live_value, loan.access))
        })
        .expect("the local reference formation names its retained backing");
    let (formation, carrier, source, index, access) = captured;
    assert_eq!(access, terminal_psi::StructuralAccess::MutableBorrow);
    assert_ne!(source, carrier);
    assert!(
        matches!(&plan.live_values[index as usize].place, terminal_psi::TerminalSuspensionPlace::Structural(arg) if arg.place == source)
    );
    let operation = module
        .machines
        .iter()
        .find_map(|machine| machine.operation(formation))
        .unwrap();
    assert_eq!(operation.result.as_structural().unwrap().place, carrier);
    assert!(
        matches!(&operation.kind, terminal_psi::OperationKind::EstablishReference { source: arg, .. } if arg.place == source)
    );
}

#[test]
fn a_later_delegation_does_not_change_a_loan_at_an_earlier_wait() {
    let source = r#"
data Cell { mark: u32; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine observe(cell: @Cell) -> u32 { cell.mark }
machine main() -> bool suspends? {
    let cell: Cell = Cell { mark: 3u32 };
    let held: @Cell = @cell;
    let first: u32 = suspends? may_wait();
    let mark: u32 = observe(held);
    let second: u32 = suspends? may_wait();
    held.mark == mark && first == second
}
"#;
    let lowered = invocation(source).unwrap();
    crate::operational::judge(&lowered).unwrap();
    let plans = &lowered.module.execution.suspension_call_plans;
    let [first, second] = plans.as_slice() else {
        panic!("two ordinary suspension calls")
    };
    let has_local_loan = |plan: &terminal_psi::TerminalSuspensionCallPlan| {
        plan.loans.occurrences.iter().any(|(_, loan)| {
            matches!(
                loan.capture,
                terminal_psi::TerminalSuspensionLoanCapture::Reference { .. }
            )
        })
    };
    assert!(
        has_local_loan(first),
        "the later call has not borrowed held at the first wait"
    );
    assert!(
        has_local_loan(second),
        "the completed view-free call observe(held) ended its duration loan before the second wait"
    );
}

#[test]
fn a_literal_established_after_the_wait_has_no_home_in_its_frontier() {
    let source = r#"
public machine may_wait() -> u32 suspends? { 7u32 }
machine read(first: @[u8], second: @[u8]) {}
machine main() suspends? {
    let before: @[u8] = "before";
    let result: u32 = suspends? may_wait();
    let after: @[u8] = "after";
    read(before, after);
}
"#;
    let lowered = invocation(source).unwrap();
    crate::operational::judge(&lowered).unwrap();
    let module = &lowered.module;
    let [plan] = module.execution.suspension_call_plans.as_slice() else {
        panic!("one ordinary wait")
    };
    let machine = module
        .machines
        .iter()
        .find(|machine| machine.operation(plan.operation).is_some())
        .unwrap();
    let has_literal = |literal: &[u8]| {
        let place = machine
            .operations()
            .find_map(|operation| match &operation.kind {
                terminal_psi::OperationKind::EstablishByteSequenceLiteral {
                    destination,
                    bytes,
                    ..
                } if bytes == literal => Some(*destination),
                _ => None,
            })
            .expect("the checked machine contains both literal establishments");
        plan.live_values.iter().any(|value| {
            matches!(&value.place,
            terminal_psi::TerminalSuspensionPlace::Structural(argument) if argument.place == place)
        })
    };
    assert!(has_literal(b"before"));
    assert!(!has_literal(b"after"));
}

#[test]
fn mutable_and_write_only_incoming_borrows_retain_their_referents_across_suspension() {
    use terminal_psi::{
        StructuralAccess, TerminalSuspensionLoanBacking, TerminalSuspensionLoanResource,
        TerminalSuspensionPlace, TerminalSuspensionStorage, TerminalSuspensionValueLoans,
    };

    let source = r#"
data Cell { mark: u32; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main(mut_cell: @mutable Cell, out_cell: @write Cell) suspends? {
    let seven: u32 = suspends? may_wait();
    mut_cell.mark = seven;
    $out_cell = Cell { mark: seven };
}
"#;
    let mut lowered = invocation(source).unwrap();
    let crate::RouteVerdict::Accepted(closure) = crate::judge(Ok(lowered.clone())).unwrap() else {
        panic!("mutable and write-only incoming borrows must check and publish");
    };
    closure
        .publish_invocation()
        .expect("mutable and write-only incoming borrow plan must pass wire validation");
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension call plan");
    };
    let machine = lowered
        .module
        .machines
        .iter()
        .find(|body| body.operation(plan.operation).is_some())
        .unwrap();
    let [mut_param, out_param] = machine.structural_parameters.as_slice() else {
        panic!("two borrowed parameters");
    };
    let mut observed = Vec::new();
    for (param, expected_access) in [
        (mut_param, StructuralAccess::MutableBorrow),
        (out_param, StructuralAccess::WriteOnlyBorrow),
    ] {
        let row = plan
            .live_values
            .iter()
            .find(|row| {
                row.storage == TerminalSuspensionStorage::Parameter
                    && matches!(&row.place, TerminalSuspensionPlace::Structural(arg) if arg.place == param.place)
            })
            .expect("incoming parameter row");
        let TerminalSuspensionValueLoans::Retained { links } = row.loans else {
            panic!("expected retained incoming loan, got {row:?}");
        };
        let [link] = plan.loans.value_links.span_or_empty(links) else {
            panic!("expected one incoming loan link");
        };
        let loan = plan.loans.occurrences.get(*link);
        assert_eq!(
            loan.resource,
            TerminalSuspensionLoanResource::IncomingReference
        );
        assert_eq!(loan.access, expected_access);
        assert!(loan.active_at_call);
        let TerminalSuspensionLoanBacking::IncomingReferent { argument } = &loan.backing else {
            panic!("expected incoming referent backing, got {:?}", loan.backing);
        };
        assert_eq!(argument.place, param.place);
        assert_eq!(argument.access, expected_access);
        observed.push(*link);
    }

    // Negative twin: downgrading the mutable incoming loan's access must reject.
    let plan = &mut lowered.module.execution.suspension_call_plans[0];
    plan.loans.occurrences.get_mut(observed[0]).access = StructuralAccess::SharedBorrow;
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
fn reborrowing_an_incoming_parameter_across_suspension_retains_parent_lineage_without_later_use() {
    use terminal_psi::{
        StructuralAccess, TerminalSuspensionLoanBacking, TerminalSuspensionLoanCapture,
        TerminalSuspensionLoanResource, TerminalSuspensionPlace, TerminalSuspensionStorage,
        TerminalSuspensionValueLoans,
    };

    let source = r#"
data Cell { mark: u32; }
public machine may_wait() -> u32 suspends? { 7u32 }
machine main(cell: @mutable Cell) suspends? {
    let held: @mutable u32 = @mutable cell.mark;
    let seven: u32 = suspends? may_wait();
    $held = seven;
}
"#;
    let mut lowered = invocation(source).unwrap();
    let crate::RouteVerdict::Accepted(closure) = crate::judge(Ok(lowered.clone())).unwrap() else {
        panic!("reborrow of incoming parameter must check and publish");
    };
    closure
        .publish_invocation()
        .expect("reborrow suspension plan must pass wire validation");
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension call plan");
    };
    let machine = lowered
        .module
        .machines
        .iter()
        .find(|body| body.operation(plan.operation).is_some())
        .unwrap();
    let [cell_param] = machine.structural_parameters.as_slice() else {
        panic!("one incoming mutable parameter");
    };
    let param_row = plan
        .live_values
        .iter()
        .find(|row| {
            row.storage == TerminalSuspensionStorage::Parameter
                && matches!(&row.place, TerminalSuspensionPlace::Structural(arg) if arg.place == cell_param.place)
        })
        .expect("incoming parameter stays live to back the reborrow");
    let TerminalSuspensionValueLoans::Retained { links: param_links } = param_row.loans else {
        panic!("expected incoming loan on parameter, got {param_row:?}");
    };
    let [parent_loan] = plan.loans.value_links.span_or_empty(param_links) else {
        panic!("one incoming parent loan");
    };
    let (reborrow_handle, reborrow) = plan
        .loans
        .occurrences
        .iter()
        .find(|(_, loan)| {
            loan.resource == TerminalSuspensionLoanResource::Reborrow
                && matches!(
                    loan.capture,
                    TerminalSuspensionLoanCapture::Reference { .. }
                )
        })
        .expect("local field reborrow publishes a Reborrow loan");
    assert_eq!(reborrow.parent, *parent_loan);
    assert_eq!(reborrow.access, StructuralAccess::MutableBorrow);
    assert!(reborrow.active_at_call);
    let TerminalSuspensionLoanCapture::Reference {
        source,
        source_access,
        source_path,
        ..
    } = reborrow.capture
    else {
        unreachable!();
    };
    assert_eq!(source, cell_param.place);
    assert_eq!(source_access, StructuralAccess::MutableBorrow);
    assert_eq!(plan.loans.paths.span_or_empty(source_path).len(), 1);
    let TerminalSuspensionLoanBacking::IncomingReferent { argument } = &reborrow.backing else {
        panic!(
            "expected incoming referent backing, got {:?}",
            reborrow.backing
        );
    };
    assert_eq!(argument.place, cell_param.place);

    // Negative twin: severing parent lineage must reject.
    let plan = &mut lowered.module.execution.suspension_call_plans[0];
    plan.loans.occurrences.get_mut(reborrow_handle).parent = arena::Handle::invalid();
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
fn borrowed_call_arguments_keep_their_owner_and_incoming_backing_alive_across_suspension() {
    use terminal_psi::{
        StructuralAccess, TerminalSuspensionLoanBacking, TerminalSuspensionLoanCapture,
        TerminalSuspensionLoanResource, TerminalSuspensionPlace, TerminalSuspensionStorage,
        TerminalSuspensionValueLoans,
    };

    // 1. Direct local owner lent to a suspending call with no later use in the caller.
    let local_source = r#"
public data Cell { mark: u32; }
public machine wait_mut(cell: @mutable Cell) -> u32 suspends? { cell.mark }
machine main() -> u32 suspends? {
    mutable cell: Cell = Cell { mark: 3u32 };
    let out: u32 = suspends? wait_mut(@mutable cell);
    out
}
"#;
    let mut lowered = invocation(local_source).unwrap();
    let crate::RouteVerdict::Accepted(closure) = crate::judge(Ok(lowered.clone())).unwrap() else {
        panic!("borrowed local call argument must check and publish");
    };
    closure
        .publish_invocation()
        .expect("borrowed local call argument plan must pass wire validation");
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension call plan");
    };
    let (arg_idx, arg_row) = plan
        .live_values
        .iter()
        .enumerate()
        .find(|(_, row)| row.storage == TerminalSuspensionStorage::CallArgument)
        .expect("borrowed call argument row");
    let TerminalSuspensionValueLoans::Retained { links } = arg_row.loans else {
        panic!("expected retained loan on call argument, got {arg_row:?}");
    };
    let [link] = plan.loans.value_links.span_or_empty(links) else {
        panic!("one call-argument loan");
    };
    let loan = plan.loans.occurrences.get(*link);
    assert_eq!(loan.resource, TerminalSuspensionLoanResource::DirectRoot);
    assert_eq!(loan.access, StructuralAccess::MutableBorrow);
    assert!(loan.active_at_call);
    assert_eq!(
        loan.capture,
        TerminalSuspensionLoanCapture::RetainedValue {
            live_value: arg_idx as u32,
            path: arena::HandleSpan::empty(),
        }
    );
    let TerminalSuspensionLoanBacking::RetainedOwner {
        live_value: owner_idx,
    } = loan.backing
    else {
        panic!("expected RetainedOwner backing, got {:?}", loan.backing);
    };
    let owner_row = &plan.live_values[owner_idx as usize];
    assert_eq!(owner_row.storage, TerminalSuspensionStorage::Local);
    assert_eq!(owner_row.loans, TerminalSuspensionValueLoans::ViewFree);
    let (
        TerminalSuspensionPlace::Structural(arg_place),
        TerminalSuspensionPlace::Structural(owner_place),
    ) = (&arg_row.place, &owner_row.place)
    else {
        panic!("structural places");
    };
    assert_eq!(arg_place.place, owner_place.place);

    // Negative twin: dropping the unreferenced local owner row must reject.
    let plan = &mut lowered.module.execution.suspension_call_plans[0];
    plan.live_values.remove(owner_idx as usize);
    plan.live_value_count = plan.live_values.len() as u32;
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

    // 2. Reborrowing an incoming borrowed parameter directly into a suspending call with no later use.
    let relay_source = r#"
public data Cell { mark: u32; }
public machine wait_field(mark: @mutable u32) -> u32 suspends? { $mark }
machine main(cell: @mutable Cell) -> u32 suspends? {
    let out: u32 = suspends? wait_field(@mutable cell.mark);
    out
}
"#;
    let lowered = invocation(relay_source).unwrap();
    let crate::RouteVerdict::Accepted(closure) = crate::judge(Ok(lowered.clone())).unwrap() else {
        panic!("reborrowed incoming call argument must check and publish");
    };
    closure
        .publish_invocation()
        .expect("reborrowed incoming call argument plan must pass wire validation");
    let [plan] = lowered.module.execution.suspension_call_plans.as_slice() else {
        panic!("one suspension call plan");
    };
    let param_row = plan
        .live_values
        .iter()
        .find(|row| row.storage == TerminalSuspensionStorage::Parameter)
        .expect("incoming parameter row kept alive");
    let TerminalSuspensionValueLoans::Retained { links: param_links } = param_row.loans else {
        panic!("expected incoming loan, got {param_row:?}");
    };
    let [parent_loan] = plan.loans.value_links.span_or_empty(param_links) else {
        panic!("one parent loan");
    };
    let (arg_idx, arg_row) = plan
        .live_values
        .iter()
        .enumerate()
        .find(|(_, row)| row.storage == TerminalSuspensionStorage::CallArgument)
        .expect("call argument row");
    let TerminalSuspensionValueLoans::Retained { links: arg_links } = arg_row.loans else {
        panic!("expected reborrow loan on call argument, got {arg_row:?}");
    };
    let [arg_loan_handle] = plan.loans.value_links.span_or_empty(arg_links) else {
        panic!("one call-argument reborrow loan");
    };
    let arg_loan = plan.loans.occurrences.get(*arg_loan_handle);
    assert_eq!(arg_loan.resource, TerminalSuspensionLoanResource::Reborrow);
    assert_eq!(arg_loan.parent, *parent_loan);
    assert_eq!(arg_loan.access, StructuralAccess::MutableBorrow);
    assert!(arg_loan.active_at_call);
    assert_eq!(
        arg_loan.capture,
        TerminalSuspensionLoanCapture::RetainedValue {
            live_value: arg_idx as u32,
            path: arena::HandleSpan::empty(),
        }
    );
    assert!(matches!(
        arg_loan.backing,
        TerminalSuspensionLoanBacking::IncomingReferent { .. }
    ));
}

#[test]
fn generic_body_with_question_mark_shares_sync_and_async_callbacks() {
    let shared = r#"
        public data Transform = machine(value: u32) -> u32 suspends? terminates?;
        public machine apply<const F: Transform>(value: u32) -> u32 suspends? terminates? {
            let out: u32 = suspends? F(value);
            out
        }
        public machine sync_cb(value: u32) -> u32 { value }
        public machine async_cb(value: u32) -> u32 suspends? { value }
    "#;
    let check = |text: &str| {
        let prepared = crate::prepare_fixture(boundary_calls::typed(text));
        judge(elaborate(
            prepared.into_inner(),
            terminal_codec::TerminalPublication::Invocation,
            &[],
        ))
        .unwrap()
    };
    let sync_caller = format!("{shared}\nmachine main() -> u32 {{ apply::<sync_cb>(7) }}");
    let sync_verdict = check(&sync_caller);
    assert!(
        matches!(sync_verdict, RouteVerdict::Accepted(_)),
        "expected sync+terminating caller accepted, got: {sync_verdict:?}"
    );

    let async_caller = format!(
        "{shared}\nmachine main() -> u32 suspends? {{ let out: u32 = suspends? apply::<async_cb>(7); out }}"
    );
    let async_verdict = check(&async_caller);
    assert!(
        matches!(async_verdict, RouteVerdict::Accepted(_)),
        "expected async+terminating caller accepted, got: {async_verdict:?}"
    );

    let missing_ack =
        async_caller.replace("suspends? apply::<async_cb>(7)", "apply::<async_cb>(7)");
    match check(&missing_ack) {
        RouteVerdict::Rejected { violations, .. } => assert!(
            violations.iter().any(|v| v
                .message()
                .contains("requires a `suspends?` or `suspends` acknowledgement")),
            "{violations:?}"
        ),
        other => panic!("expected rejection: {other:?}"),
    }
}

#[test]
fn must_suspend_and_must_block_reject_partial_or_non_guaranteed_paths() {
    // A body declaring bare `blocks` without blocking on every normal path rejects.
    let fake_must = r#"
        public machine main() -> u32 blocks { 7 }
    "#;
    violation(
        fake_must,
        "machine declares guaranteed `blocks` without blocking on every normal path",
    );

    // Calling a `blocks?` (May) callee with bare `blocks` (Must) at the call site rejects.
    let may_called_as_must = r#"
        public machine maybe_wait() -> u32 blocks? { 7 }
        public machine main() -> u32 blocks? { blocks maybe_wait() }
    "#;
    violation(
        may_called_as_must,
        "bare `blocks` acknowledgement requires a guaranteed-blocking callee",
    );
}

#[test]
fn must_crash_rejects_reachable_normal_return_and_accepts_guaranteed_trap() {
    // Bare `crashes Trap` promises no normal return; a body that can return normally rejects.
    let fake_must_crash = r#"
        public machine main() -> u32 crashes Trap { 7 }
    "#;
    violation(
        fake_must_crash,
        "machine declares guaranteed `crashes` without eliminating every normal return path",
    );

    // `crashes? Trap` permits returning normally.
    let may_crash = r#"
        public machine main() -> u32 crashes? Trap { 7 }
    "#;
    let prepared = crate::prepare_fixture(boundary_calls::typed(may_crash));
    let verdict = judge(elaborate(
        prepared.into_inner(),
        terminal_codec::TerminalPublication::Invocation,
        &[],
    ))
    .unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "expected `crashes? Trap` with normal return accepted, got: {verdict:?}"
    );
}
