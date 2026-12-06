//! An impossible declared result changes continuation, not the value returned
//! by its sibling arm. An impossible postcondition keeps its declared type.

use crate::tests::*;
use terminal_semantics::inhabitation::{Inhabitation, Status, TerminalContracts};

fn program(text: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let typed = crate::tests::build_purpose::frontier_of(text, "machine build_entry() {}");
    program_from_typed(typed)
}

fn assert_discard_required(source: &str) {
    let verdicts = program(source);
    assert!(
        verdicts.iter().any(|v| matches!(
            v, Ok(RouteVerdict::Rejected { violations, .. })
                if violations.iter().any(|violation| violation.site.is_some()
                    && violation.statement.contains("explicitly discard"))
        )),
        "{verdicts:?}"
    );
}

fn program_from_typed(
    typed: crate::source_state::TypedTrees,
) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let typed = crate::prepare_fixture(typed);
    let entry = crate::tests::build_purpose::symbol(typed.trees(), "main");
    crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[Some(crate::tests::build_purpose::package())],
                source_provenance::DependencyScope::Product,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    )
}

fn accepted(text: &str) -> Box<crate::verdict::AcceptedClosure> {
    accepted_verdicts(program(text))
}

fn accepted_verdicts(
    mut verdicts: Vec<Result<RouteVerdict, crate::CompilationRefusal>>,
) -> Box<crate::verdict::AcceptedClosure> {
    let accepted = match verdicts.remove(0) {
        Ok(RouteVerdict::Accepted(accepted)) => accepted,
        other => panic!("the source program must be judged: {other:?}"),
    };
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "{verdicts:?}",
    );
    accepted
}

fn check_no_normal(accepted: &crate::verdict::AcceptedClosure) -> MachineId {
    let module = &accepted.elaboration.module;
    let query = Inhabitation::prepare(&TerminalContracts::new(
        module.types.structural_types.iter(),
    ))
    .unwrap();
    let calls = module
        .machines
        .iter()
        .flat_map(|machine| &machine.blocks)
        .filter_map(|block| match block.terminator {
            terminal_psi::Terminator::InvokeNoNormal { callee, .. }
                if module.machine(callee).is_some_and(|machine| {
                    machine.result.structural().is_some_and(|result| {
                        query.status(result.structural_type) == Status::ProvedEmpty
                    })
                }) =>
            {
                Some(callee)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let [callee] = calls.as_slice() else {
        panic!("the actual empty-result call must remain a terminal invocation: {calls:?}");
    };
    let result = module
        .machine(*callee)
        .unwrap()
        .result
        .structural()
        .unwrap();
    assert_eq!(query.status(result.structural_type), Status::ProvedEmpty);
    // The call keeps its genuine Empty result declaration. No operation
    // materializes a receiving scalar or converts Empty into the sibling value.
    assert!(module.operations().all(|operation| {
        operation
            .declared_invocation()
            .is_none_or(|call| call.callee != (*callee).into())
    }));
    accepted
        .publish_invocation()
        .expect("actual accepted publication");
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone())
        .expect("the exact invocation module encodes in its own scope");
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
            .expect("receiving admission retains the empty-result proof");
    assert_eq!(received.semantic_bytes(), closed.semantic_bytes());
    assert_eq!(received.identity(), closed.identity());
    assert_eq!(
        received
            .module()
            .machine(*callee)
            .unwrap()
            .result
            .structural(),
        Some(result),
    );
    *callee
}

fn river(declarations: &str, result: &str) -> String {
    format!(
        r#"
{declarations}
public machine halt() -> {result} crashes Trap {{ crash Trap; }}
public machine checked_value(value: u32, fatal: bool) -> u32
ensures result == value
crashes? Trap {{
    transition fatal {{ true -> halt(), false -> value }}
}}
machine main() crashes? Trap {{
    let value: u32 = checked_value(7u32, false);
    transition value == 7u32 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}
"#
    )
}

#[test]
fn a_false_default_domain_preserves_the_actual_call_and_sibling_value() {
    let accepted = accepted(&river("public data Empty requires false {}", "Empty"));
    check_no_normal(&accepted);
}

#[test]
fn an_uninhabited_transition_result_can_end_a_unit_machine() {
    let source = r#"
public data Empty requires false {}
public machine halt() -> Empty crashes? Trap { crash Trap; }
machine main(fatal: bool) crashes? Trap {
    transition fatal { true -> halt(), false -> done() }
    machine done() {}
}
"#;
    check_no_normal(&accepted(source));

    // Change only the declared type's empty-domain fact. The same private
    // crash body cannot make an inhabited result compatible with Unit.
    let verdicts = program(&source.replacen("requires false", "requires true", 1));
    let [Ok(RouteVerdict::Rejected { violations, .. })] = verdicts.as_slice() else {
        panic!("an inhabited transition result cannot become Unit: {verdicts:?}");
    };
    let [violation] = violations.as_slice() else {
        panic!("the arm must identify its language rule: {violations:?}");
    };
    assert!(
        violation.statement.starts_with(
            "machine `main` declares no result type, so it completes with Unit, but this value \
             has type `Empty`"
        ),
        "{}",
        violation.statement
    );
}

#[test]
fn reachable_value_body_falloff_is_a_language_violation() {
    for (declarations, result) in [
        ("", "u32"),
        ("public data Empty requires false {}", "Empty"),
    ] {
        let source = format!(
            "{declarations} public machine produce() -> {result} {{}} \
             machine main() {{ let received: u32 = produce(); }}"
        );
        let verdicts = program(&source);
        let [Ok(RouteVerdict::Rejected { violations, .. })] = verdicts.as_slice() else {
            panic!("the reachable body end must be rejected: {verdicts:?}");
        };
        let [violation] = violations.as_slice() else {
            panic!("the body end must identify its language rule: {violations:?}");
        };
        assert_eq!(violation.statement, "value machine can fall off its end");
    }

    accepted(
        "public machine produce() -> u32 { 7u32 } \
         machine main() { let received: u32 = produce(); }",
    );
    let stopped = accepted(
        "public data Empty requires false {} \
         public machine produce() -> Empty crashes Trap { crash Trap; } \
         machine main() crashes Trap { let received: u32 = produce(); }",
    );
    check_no_normal(&stopped);
}

#[test]
fn canonical_process_exit_publishes_never_without_a_receiving_value() {
    let typed = crate::tests::build_purpose::frontier_with_core(
        "use {omega}/language/core/never.omg;
use {omega}/language/core/process_exit.omg;
\
\
         public machine finish(status: i32) -> |never|::Never \
         reaches |process_exit|::ProcessExit { \
             |process_exit|::ProcessExit::exit_process(status); \
         } \
         machine main() reaches |process_exit|::ProcessExit { \
             let unreachable_value: u32 = finish(0); \
         }",
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[
            (
                "never.omg",
                "Never",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/never.omg"
                )),
            ),
            (
                "process_exit.omg",
                "ProcessExit",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/process_exit.omg"
                )),
            ),
        ],
    );
    let accepted = accepted_verdicts(program_from_typed(typed));
    check_no_normal(&accepted);
    let module = &accepted.elaboration.module;
    let query = Inhabitation::prepare(&TerminalContracts::new(
        module.types.structural_types.iter(),
    ))
    .unwrap();
    let [boundary] = module.interfaces.boundary_machines.as_slice() else {
        panic!("the exact canonical boundary is retained");
    };
    let terminal_psi::BoundaryMachineResult::Structural(result) = &boundary.result else {
        panic!("the declared result is ordinary core Never, not Unit");
    };
    assert_eq!(query.status(result.structural_type), Status::ProvedEmpty);
    assert!(boundary.unconditional_termination);
    assert_eq!(
        boundary.completion,
        semantic_vocabulary::BoundaryCompletion::External(
            semantic_vocabulary::ExternalCompletionKind::ProcessExit,
        ),
    );
    assert!(module.operations().all(|operation| !matches!(
        operation.kind,
        terminal_psi::OperationKind::BoundaryCall { .. },
    )));

    // Keeping terminal identity cannot authenticate a substituted inhabited
    // result. Receiving reconstructs the type proof rather than trusting it.
    let mut inhabited = module.clone();
    inhabited
        .types
        .structural_types
        .iter_mut()
        .find(|ty| ty.id == result.structural_type)
        .unwrap()
        .requires
        .clear();
    let encoded = terminal_codec::ClosedTerminalModule::new(inhabited)
        .expect("trusted encoding does not repeat receiving verification");
    let error =
        match terminal_codec::ClosedTerminalModule::from_semantic_bytes(encoded.semantic_bytes()) {
            Err(error) => error,
            Ok(_) => panic!("an inhabited result cannot justify external completion"),
        };
    assert!(
        format!("{error:?}").contains("canonical process-exit signature"),
        "{error:?}",
    );
}

#[test]
fn an_effect_statement_discards_only_an_actual_normal_result() {
    // The inhabited declared type stays u32. Its published false postcondition
    // excludes a result just as an empty declared carrier does, without a
    // separate statement-only prediction of the call's outcome.
    let stopped = accepted(
        "public machine stop() -> u32 ensures false crashes Trap { crash Trap; } \
         public machine relay() -> u32 ensures false crashes Trap { stop(); } \
         machine main() crashes Trap { relay(); }",
    );
    assert!(
        stopped
            .elaboration
            .module
            .machines
            .iter()
            .flat_map(|machine| &machine.blocks)
            .any(|block| matches!(
                block.terminator,
                terminal_psi::Terminator::InvokeNoNormal { .. }
            )),
    );
    stopped.publish_invocation().unwrap();

    let normal = "public machine value() -> u32 { 1u32 } \
                  machine main() { value(); }";
    assert_discard_required(normal);
    accepted(&normal.replace("{ value(); }", "{ _ = value(); }"));
}

#[test]
fn a_first_empty_match_arm_does_not_choose_the_common_or_inferred_type() {
    for matched in [
        "match fatal { true -> halt(), false -> value }",
        // Comparisons read their left operand without an expected carrier.
        // This exercises arm inference without a local type annotation.
        "let compared: bool = (match fatal { true -> halt(), false -> value }) == value; value",
    ] {
        let original = river("public data Empty requires false {}", "Empty");
        let dispatch = "transition fatal { true -> halt(), false -> value }";
        assert_eq!(original.matches(dispatch).count(), 1);
        let text = original.replace(dispatch, matched);
        check_no_normal(&accepted(&text));
    }
}

#[test]
fn a_required_empty_field_and_every_empty_sum_case_exclude_their_result() {
    for (declarations, result) in [
        (
            "public data Empty requires false {} public data Wrapped { value: Empty; }",
            "Wrapped",
        ),
        (
            "public data Empty requires false {} public data Choice { case First(value: Empty); case Second(value: Empty); }",
            "Choice",
        ),
    ] {
        check_no_normal(&accepted(&river(declarations, result)));
    }
}

#[test]
fn an_empty_input_can_be_syntactically_returned_without_creating_a_normal_value() {
    let accepted = accepted(
        "public data Empty requires false {} \
         public machine identity(value: Empty) -> Empty { value } \
         machine main(value: Empty) -> u32 { identity(value) }",
    );
    let module = &accepted.elaboration.module;
    assert_eq!(
        module.machines.len(),
        2,
        "the original source needs no helper"
    );
    let query = Inhabitation::prepare(&TerminalContracts::new(
        module.types.structural_types.iter(),
    ))
    .unwrap();
    let callee = module
        .machines
        .iter()
        .find(|machine| machine.result.structural().is_some())
        .expect("the actual identity body remains present");
    assert_eq!(
        query.status(callee.result.structural().unwrap().structural_type),
        Status::ProvedEmpty
    );
    assert!(callee.blocks.iter().any(|block| matches!(
        block.terminator,
        terminal_psi::Terminator::ReturnStructural { .. }
    )));
    assert!(
        terminal_semantics::control_graph::normal_completion_possible(module, callee.id).unwrap(),
        "the declared-type proof must work independently of syntactic non-return",
    );
    let main = module
        .machines
        .iter()
        .find(|machine| machine.result.scalar_ref().is_some())
        .expect("the actual scalar-result caller remains present");
    let sources = terminal_semantics::normal_completion::ReturnSources::new(main).unwrap();
    assert!(
        main.blocks.iter().any(|block| sources
            .is_uninhabited_return(&block.terminator, &query)
            .unwrap()),
        "evaluating the actual Empty argument ends before entering identity"
    );
    assert!(
        module
            .machines
            .iter()
            .all(|machine| machine.module_invocations().count() == 0)
    );
    assert!(
        module
            .operations()
            .all(|operation| operation.result.scalar_ref().is_none()
                && !matches!(
                    operation.kind,
                    terminal_psi::OperationKind::IntegerConstant { .. }
                )),
        "the impossible operand cannot fabricate a scalar or a helper call"
    );
    accepted
        .publish_invocation()
        .expect("actual accepted publication");
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
            .expect("receiving admission retains the real Empty return and operand elimination");
    assert_eq!(received.semantic_bytes(), closed.semantic_bytes());
    assert_eq!(received.identity(), closed.identity());
}

fn bare_empty_value(guarantee: &str) -> Box<crate::verdict::AcceptedClosure> {
    let accepted = accepted(&format!(
        "public data Empty requires false {{}} \
         machine main(value: Empty) -> u32 {guarantee} {{ value }}",
    ));
    let module = &accepted.elaboration.module;
    let [machine] = module.machines.as_slice() else {
        panic!("the actual body has no synthetic helper");
    };
    assert_eq!(machine.result.scalar().unwrap().scalar_type, u32_type());
    let [input] = machine.structural_parameters.as_slice() else {
        panic!("the actual Empty input must remain declared");
    };
    let query = Inhabitation::prepare(&TerminalContracts::new(
        module.types.structural_types.iter(),
    ))
    .unwrap();
    assert_eq!(query.status(input.structural_type), Status::ProvedEmpty);
    assert_eq!(machine.module_invocations().count(), 0);
    assert!(module.operations().all(|operation| !matches!(
        operation.kind,
        terminal_psi::OperationKind::IntegerConstant { .. }
    )));
    accepted
        .publish_invocation()
        .expect("actual accepted publication");
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
            .expect("the bare empty expression must survive receiving admission");
    assert_eq!(received.semantic_bytes(), closed.semantic_bytes());
    assert_eq!(received.identity(), closed.identity());
    accepted
}

#[test]
fn a_bare_empty_input_needs_no_call_to_occupy_a_scalar_result_position() {
    bare_empty_value("");
}

#[test]
fn a_bare_empty_input_still_establishes_its_scalar_result_guarantee() {
    bare_empty_value("ensures result == 7u32");
}

#[test]
fn receiving_rejects_the_same_structural_return_when_its_type_is_inhabited() {
    let accepted = bare_empty_value("");
    let mut forged = accepted.elaboration.module.clone();
    let [machine] = forged.machines.as_slice() else {
        panic!("the actual bare-value program has one machine");
    };
    let parameter = machine.structural_parameters[0].structural_type;
    let declaration = forged
        .types
        .structural_types
        .iter_mut()
        .find(|declaration| declaration.id == parameter)
        .unwrap();
    let [predicate] = declaration.requires.as_mut_slice() else {
        panic!("the actual input type has one false default-domain clause");
    };
    assert_eq!(*predicate, Proposition::Falsehood);
    // Change only the actual type contract. The same owned structural return
    // can no longer use empty-value compatibility under the u32 header.
    *predicate = Proposition::Truth;
    let closed = terminal_codec::ClosedTerminalModule::new(forged)
        .expect("the single semantic mutation remains encodable");
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes());
    assert!(
        matches!(
            received,
            Err(terminal_codec::CodecError::MalformedStructuralFoundation(_))
        ),
        "the inhabited structural result must fail receiving type validation",
    );
}

fn type_refusal(text: &str) {
    let verdicts = program(text);
    match &verdicts[0] {
        Ok(RouteVerdict::FallBack(refusal)) => {
            assert!(refusal.detail.contains("type"), "{refusal:?}");
        }
        Ok(RouteVerdict::Rejected { violations, .. }) => {
            assert!(
                violations.iter().any(|violation| {
                    violation.statement.contains("scalar carrier `u32`")
                        && violation.statement.contains("requires `bool`")
                }),
                "the scalar result must keep its declared carrier: {verdicts:?}",
            );
        }
        _ => panic!("the declared types must remain incompatible: {verdicts:?}"),
    }
}

#[test]
fn a_crashing_body_keeps_its_callers_obligations_until_it_publishes_no_return() {
    let source = |postcondition: &str| {
        format!(
            "machine stop_now() -> u8 {postcondition} crashes? Trap {{ crash Trap; }}
         machine require_one(x: u8) requires x == 1u8 {{}}
         machine main() crashes? Trap {{
             let value: u8 = stop_now();
             require_one(0u8);
         }}"
        )
    };
    let verdicts = program(&source(""));
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict, Ok(RouteVerdict::Rejected { unproved, .. })
                if unproved.iter().any(|obligation|
                    matches!(obligation.kind, ObligationKind::CallRequirement { clause: 0, .. })
                        && obligation.statement.contains("requires contract for call require_one from main"))
        )),
        "{verdicts:?}"
    );
    accepted(&source("ensures false"));
}

#[test]
fn an_ordinary_empty_record_is_inhabited_despite_a_private_crash_body() {
    type_refusal(&river("public data Ordinary {}", "Ordinary"));
}

#[test]
fn an_empty_element_in_a_zero_array_does_not_exclude_its_record() {
    type_refusal(&river(
        "public data Empty requires false {} public data Zero { values: [Empty; 0]; }",
        "Zero",
    ));
}

#[test]
fn an_impossible_postcondition_does_not_change_the_declared_result_type() {
    type_refusal(
        "public machine stop() -> u32 ensures false crashes Trap { crash Trap; } \
         machine main() crashes Trap { let value: bool = stop(); }",
    );
}

#[test]
fn a_nonreturning_initializer_does_not_replace_an_unreachable_locals_annotation() {
    check_no_normal(&accepted(
        "public data Empty requires false {} \
         public machine halt() -> Empty crashes Trap { crash Trap; } \
         machine main() crashes Trap { let n: u32 = halt(); }",
    ));
    type_refusal(
        "public data Empty requires false {} \
         public machine halt() -> Empty crashes Trap { crash Trap; } \
         machine main() crashes Trap { let n: u32 = halt(); let b: bool = n; }",
    );
}

#[test]
fn empty_results_keep_call_requirements_crash_coverage_and_progress() {
    let requires = program(
        "public data Empty requires false {} \
         public machine halt(value: u32) -> Empty requires value > 0u32 \
         crashes Trap { crash Trap; } \
         machine main() crashes Trap { let value: u32 = halt(0u32); }",
    );
    assert!(
        matches!(&requires[0], Ok(RouteVerdict::Rejected { unproved, .. })
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "an empty result does not discharge the call's entry condition: {requires:?}",
    );

    let crashes = program(
        "public data Empty requires false {} \
         public machine halt() -> Empty crashes Trap { crash Trap; } \
         machine main() { let value: u32 = halt(); }",
    );
    assert!(
        matches!(&crashes[0], Ok(RouteVerdict::Rejected { unproved, .. })
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CrashCoverage { .. }))),
        "an empty result does not grant permission to crash: {crashes:?}",
    );

    let termination = program(
        "public data Empty requires false {} \
         public machine recur() -> Empty { recur() } \
         machine main() {}",
    );
    assert!(
        matches!(&termination[0], Ok(RouteVerdict::Rejected { violations, .. })
            if violations.iter().any(|v| v.statement.contains("recursive machine-call cycle has no ordinary termination proof"))),
        "an empty result does not prove an unranked call cycle terminates: {termination:?}",
    );
}

#[test]
fn an_empty_result_does_not_waive_the_bodys_construction_predicate() {
    let verdicts = program(
        "public data Empty requires false {} \
         public machine fabricate() -> Empty { Empty {} } \
         machine main() {}",
    );
    assert!(
        matches!(&verdicts[0], Ok(RouteVerdict::Rejected { unproved, .. })
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))),
        "a reachable construction still owes the actual false default domain: {verdicts:?}",
    );
}

#[test]
fn a_closed_sum_needs_no_arm_for_a_proved_empty_payload() {
    let text = r#"
public data Empty requires false {}
public data Outcome<T, E> {
    case Ok(value: T);
    case Err(error: E);
}
public machine take_value(outcome: Outcome<u32, Empty>) -> u32 {
    match outcome {
        Outcome::Ok { value } -> value
    }
}
machine main() crashes? Trap {
    let outcome: Outcome<u32, Empty> = Outcome::Ok { value: 42u32 };
    let value: u32 = take_value(outcome);
    transition value == 42u32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    let borrowed = text
        .replace(
            "take_value(outcome: Outcome",
            "take_value(outcome: @Outcome",
        )
        .replace("take_value(outcome)", "take_value(@outcome)");
    for text in [text, &borrowed] {
        accepted(text)
            .publish_invocation()
            .expect("the actual closed sum keeps its excluded payload evidence");

        // Changing only the payload argument removes the exclusion evidence.
        let inhabited = text.replace("Outcome<u32, Empty>", "Outcome<u32, u32>");
        let verdicts = program(&inhabited);
        assert!(
            verdicts.iter().any(|verdict| matches!(
                verdict,
                Ok(RouteVerdict::Rejected { violations, .. })
                    if violations.iter().any(|violation| violation.site.is_some()
                        && violation.statement == "this dispatch does not cover case `Err`")
            )),
            "an unknown payload still needs its own coverage: {verdicts:?}",
        );
    }
}

fn scalar_postcondition_call(
    accepted: &crate::verdict::AcceptedClosure,
    actual: Option<(
        semantic_vocabulary::ScalarType,
        semantic_vocabulary::IntegerValue,
    )>,
    no_normal: bool,
) {
    use semantic_vocabulary::InvocationSite;
    let module = &accepted.elaboration.module;
    assert_eq!(
        module.machines.len(),
        if actual.is_some() { 3 } else { 2 },
        "only main, stop, and the conditional body's authored crash arm are lowered",
    );
    let stop = accepted
        .elaboration
        .names
        .iter()
        .find_map(|(id, names)| (names.machine == "stop").then_some(id))
        .unwrap();
    let callee = module.machine(stop).unwrap();
    assert_eq!(callee.result.scalar().unwrap().scalar_type, u32_type());
    assert!(callee.requires.is_empty(), "no new input precondition");
    assert_eq!(callee.ensures.len(), 1);
    assert!(!callee.crash_routes.is_empty(), "the Trap promise remains");
    let semantic_vocabulary::TargetMachineCallable::Machine(entry) = module.entry.unwrap() else {
        panic!("the actual main is a declared machine");
    };
    let caller = module.machine(entry).unwrap();
    let calls = caller.module_invocations().collect::<Vec<_>>();
    let [call] = calls.as_slice() else {
        panic!("main directly invokes the actual stop exactly once");
    };
    assert_eq!(call.inputs.callee, stop);
    assert_eq!(call.inputs.required_contract, None);
    assert!(call.inputs.structural_arguments.is_empty());
    assert!(call.inputs.requirement_obligations.is_empty());
    assert_eq!(
        matches!(call.site, InvocationSite::InvokeNoNormal(_)),
        no_normal,
    );
    match (actual, call.inputs.arguments) {
        (None, []) => {}
        (Some(actual), [argument]) => {
            assert!(caller.operations().any(|operation| {
                terminal_semantics::scalar_operation_literal(operation, *argument) == Some(actual)
            }));
        }
        _ => panic!("the actual arguments must remain unchanged"),
    }
    if no_normal {
        assert!(
            caller.operations().all(|operation| {
                operation
                    .module_invocation()
                    .is_none_or(|call| call.callee != stop)
                    && operation.result.as_scalar().is_none_or(|value| {
                        value.scalar_type != u32_type()
                            || (actual.is_some_and(|(ty, _)| ty == u32_type())
                                && call.inputs.arguments == [value.id])
                    })
            }),
            "a no-normal scalar call creates no normal call or receiving value"
        );
    } else {
        let InvocationSite::Operation(id) = call.site else {
            panic!("the returning argument keeps its ordinary invocation");
        };
        let operation = caller
            .operations()
            .find(|operation| operation.id == id)
            .unwrap();
        assert_eq!(
            operation.result.as_scalar().unwrap().scalar_type,
            u32_type()
        );
    }
    accepted.publish_invocation().unwrap();
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
            .expect("the actual published postcondition must justify receiving admission");
    assert_eq!(received.semantic_bytes(), closed.semantic_bytes());
    assert_eq!(received.identity(), closed.identity());
    assert_eq!(
        received.module().machine(stop).unwrap().result,
        callee.result
    );
}

#[test]
fn a_public_false_postcondition_keeps_u32_without_a_normal_receiver() {
    scalar_postcondition_call(
        &accepted(
            "public machine stop() -> u32 ensures false crashes Trap { crash Trap; } \
             machine main() crashes Trap { let value: u32 = stop(); }",
        ),
        None,
        true,
    );
}

#[test]
fn a_conditional_public_postcondition_uses_the_actual_boolean_argument() {
    for actual in [true, false] {
        let source = format!(
            "public machine stop(fatal: bool) -> u32 ensures !fatal crashes? Trap {{ \
             transition fatal {{ true -> fail(), false -> 7u32 }} \
             machine fail() -> u32 ensures false crashes Trap {{ crash Trap; }} }} \
             machine main() -> u32 crashes? Trap {{ stop({actual}) }}"
        );
        scalar_postcondition_call(
            &accepted(&source),
            Some((
                semantic_vocabulary::ScalarType::Boolean,
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(u8::from(actual))),
            )),
            actual,
        );
    }
}

#[test]
fn a_conditional_public_postcondition_uses_the_actual_integer_argument() {
    for actual in [0, 1] {
        let source = format!(
            "public machine stop(fatal: u32) -> u32 ensures fatal == 0 crashes? Trap {{ \
             transition fatal == 0 {{ true -> 7u32, false -> fail() }} \
             machine fail() -> u32 ensures false crashes Trap {{ crash Trap; }} }} \
             machine main() -> u32 crashes? Trap {{ stop({actual}) }}"
        );
        let judged = accepted(&source);
        scalar_postcondition_call(
            &judged,
            Some((
                u32_type(),
                semantic_vocabulary::IntegerValue::Unsigned(actual),
            )),
            actual != 0,
        );
        if actual == 1 {
            // Keep the declaration and call unchanged, but change the exact
            // caller literal to a returning input. Receiving must reconstruct
            // the public exclusion rather than trust the terminal's shape.
            let mut forged = judged.elaboration.module.clone();
            let entry = match forged.entry.unwrap() {
                semantic_vocabulary::TargetMachineCallable::Machine(entry) => entry,
                _ => panic!("the caller is an ordinary machine"),
            };
            let caller = forged.machines.iter_mut().find(|m| m.id == entry).unwrap();
            let literal = caller
                .blocks
                .iter_mut()
                .flat_map(|b| &mut b.operations)
                .find(|op| {
                    matches!(
                        op.kind,
                        terminal_psi::OperationKind::IntegerConstant {
                            value: semantic_vocabulary::IntegerValue::Unsigned(1)
                        }
                    )
                })
                .unwrap();
            literal.kind = terminal_psi::OperationKind::IntegerConstant {
                value: semantic_vocabulary::IntegerValue::Unsigned(0),
            };
            let encoded = terminal_codec::ClosedTerminalModule::new(forged)
                .expect("trusted encoding does not repeat receiving verification");
            let refusal =
                terminal_codec::ClosedTerminalModule::from_semantic_bytes(encoded.semantic_bytes())
                    .expect_err("a returning actual cannot justify a no-normal invocation");
            match refusal {
                terminal_codec::CodecError::MalformedStructuralFoundation(detail) => {
                    assert_eq!(detail, "no-normal invocation callee has a normal return");
                }
                other => panic!("the changed actual must remove its return exclusion: {other:?}"),
            }
        }
    }
}

#[test]
fn an_integer_postcondition_uses_the_requirement_instead_of_the_private_member() {
    let source = "trait Answer { machine answer(fatal: u32) -> u32 crashes? Trap ensures fatal == 0; } \
                  Stops satisfies Answer { \
                    machine answer(fatal: u32) -> u32 crashes? Trap ensures fatal == 0 { \
                      transition fatal == 0 { true -> 7u32, false -> fail() } \
                      machine fail() -> u32 ensures false crashes Trap { crash Trap; } \
                    } \
                  } \
                  machine main() crashes? Trap { Stops::answer(1); }";
    let judged = accepted(source);
    let module = &judged.elaboration.module;
    let semantic_vocabulary::TargetMachineCallable::Machine(entry) = module.entry.unwrap() else {
        panic!("the caller is an ordinary machine");
    };
    let caller = module.machine(entry).unwrap();
    let calls = caller.module_invocations().collect::<Vec<_>>();
    let [call] = calls.as_slice() else {
        panic!("one genuine selected call")
    };
    assert!(matches!(
        call.site,
        semantic_vocabulary::InvocationSite::InvokeNoNormal(_)
    ));
    assert!(call.inputs.required_contract.is_some());
    assert_eq!(
        module
            .machine(call.inputs.callee)
            .unwrap()
            .result
            .scalar()
            .unwrap()
            .scalar_type,
        u32_type()
    );
    judged.publish_invocation().unwrap();
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes()).unwrap();

    let weakened = source.replace("ensures fatal == 0;", "ensures fatal <= 1;");
    assert_discard_required(&weakened);
}

#[test]
fn a_computed_integer_actual_uses_the_public_postcondition_and_receiving_source() {
    let source = "trait Answer { machine answer(fatal: u32) -> u32 crashes? Trap ensures fatal == 0; } \
                  Stops satisfies Answer { \
                    machine answer(fatal: u32) -> u32 crashes? Trap ensures fatal == 0 { \
                      transition fatal == 0 { true -> 7u32, false -> fail() } \
                      machine fail() -> u32 ensures false crashes Trap { crash Trap; } \
                    } \
                  } \
                  machine main() crashes? Trap { Stops::answer(0u32 + 1); }";
    let judged = accepted(source);
    let module = &judged.elaboration.module;
    let semantic_vocabulary::TargetMachineCallable::Machine(entry) = module.entry.unwrap() else {
        panic!("ordinary caller")
    };
    let caller = module.machine(entry).unwrap();
    let calls = caller.module_invocations().collect::<Vec<_>>();
    assert_eq!(calls.len(), 1);
    assert!(matches!(
        calls[0].site,
        semantic_vocabulary::InvocationSite::InvokeNoNormal(_)
    ));
    assert!(calls[0].inputs.required_contract.is_some());
    assert_eq!(
        caller
            .operations()
            .filter(|op| matches!(op.kind, terminal_psi::OperationKind::ExactIntegerAdd { .. }))
            .count(),
        1,
        "evaluate the authored addition exactly once"
    );
    judged.publish_invocation().unwrap();
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes()).unwrap();

    let mut forged = module.clone();
    let caller = forged.machines.iter_mut().find(|m| m.id == entry).unwrap();
    let right = caller
        .operations()
        .find_map(|op| match op.kind {
            terminal_psi::OperationKind::ExactIntegerAdd { right, .. } => Some(right),
            _ => None,
        })
        .unwrap();
    let literal = caller
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.operations)
        .find(|op| {
            op.result
                .scalar_ref()
                .is_some_and(|value| value.id == right)
        })
        .unwrap();
    assert!(matches!(
        literal.kind,
        terminal_psi::OperationKind::IntegerConstant {
            value: semantic_vocabulary::IntegerValue::Unsigned(1)
        }
    ));
    literal.kind = terminal_psi::OperationKind::IntegerConstant {
        value: semantic_vocabulary::IntegerValue::Unsigned(0),
    };
    let encoded = terminal_codec::ClosedTerminalModule::new(forged).unwrap();
    assert!(matches!(
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(encoded.semantic_bytes()),
        Err(terminal_codec::CodecError::MalformedStructuralFoundation(
            "no-normal invocation has no published return exclusion"
        ))
    ));
    for returning in [
        source.replace("0u32 + 1", "0u32 + 0"),
        source.replace("ensures fatal == 0;", "ensures fatal <= 1;"),
    ] {
        assert_discard_required(&returning);
    }
}

#[test]
fn a_no_normal_call_still_checks_its_computed_arguments_arithmetic_safety() {
    let verdicts = program(
        "public machine stop(fatal: u8) -> u32 ensures false crashes? Trap { crash Trap; } machine main() crashes? Trap { stop(255u8 + 1); }",
    );
    assert!(verdicts.iter().any(|verdict| matches!(verdict,
        Ok(RouteVerdict::Rejected { unproved, .. }) if unproved.iter().any(|obligation| matches!(obligation.kind, terminal_check_tables::obligations::ObligationKind::OperationSafety { .. }))
    )), "a false postcondition does not discharge operand safety: {verdicts:?}");
}

#[test]
fn a_published_no_return_promise_still_owes_its_own_bodys_guarantee() {
    for text in [
        "public machine stop() -> u32 ensures false { 7u32 } machine main() {}",
        "public machine stop(fatal: bool) -> u32 ensures !fatal { 7u32 } machine main() {}",
    ] {
        let verdicts = program(text);
        assert!(
            matches!(&verdicts[0], Ok(RouteVerdict::Rejected { unproved, .. })
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
            "a public postcondition cannot waive its own returning body's proof: {verdicts:?}",
        );
    }
}

#[test]
fn an_empty_input_crosses_an_annotated_local_without_fabricating_its_carrier() {
    let accepted = accepted(
        "public data Empty requires false {} \
         machine main(value: Empty) -> u32 ensures result == 7u32 { \
             let n: u32 = value; n \
         }",
    );
    let module = &accepted.elaboration.module;
    let [machine] = module.machines.as_slice() else {
        panic!("the bare Empty expression needs no helper machine");
    };
    assert_eq!(
        machine.result.scalar_ref().unwrap().scalar_type,
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()),
    );
    assert_eq!(machine.module_invocations().count(), 0);
    assert!(
        module.operations().all(|operation| {
            !matches!(
                operation.kind,
                terminal_psi::OperationKind::IntegerConstant { .. }
            ) && operation.result.scalar_ref().is_none()
        }),
        "an impossible initializer must not materialize a scalar local value"
    );
    let query = Inhabitation::prepare(&TerminalContracts::new(
        module.types.structural_types.iter(),
    ))
    .unwrap();
    let sources = terminal_semantics::normal_completion::ReturnSources::new(machine).unwrap();
    assert!(
        machine.blocks.iter().any(|block| {
            sources
                .is_uninhabited_return(&block.terminator, &query)
                .unwrap()
        }),
        "the actual owned Empty expression must justify completion"
    );
    accepted
        .publish_invocation()
        .expect("actual accepted publication");
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
            .expect("receiving admission retains the actual empty initializer");
    assert_eq!(received.semantic_bytes(), closed.semantic_bytes());
    assert_eq!(received.identity(), closed.identity());

    type_refusal(
        "public data Empty requires false {} \
         machine main(value: Empty) { let n: u32 = value; let b: bool = n; }",
    );
}

#[test]
fn an_empty_result_statement_keeps_its_real_call_and_has_no_normal_successor() {
    let accepted = accepted(
        "public data Empty requires false {} \
         public machine halt(value: u32) -> Empty requires value > 0u32 crashes Trap { crash Trap; } \
         machine main() crashes Trap { halt(7u32); }",
    );
    let callee = check_no_normal(&accepted);
    assert!(accepted.elaboration.module.machine(callee).is_some());
    let requires = program(
        "public data Empty requires false {} \
         public machine halt(value: u32) -> Empty requires value > 0u32 crashes Trap { crash Trap; } \
         machine main() crashes Trap { halt(0u32); }",
    );
    assert!(
        matches!(&requires[0], Ok(RouteVerdict::Rejected { unproved, .. })
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "the empty result still owes its original argument requirement"
    );
}

#[test]
fn inhabited_result_statements_still_require_explicit_discard() {
    for text in [
        "public data Ordinary {} public machine value() -> Ordinary { Ordinary {} } machine main() { value(); }",
        "public machine value() -> u32 { 7u32 } machine main() { value(); }",
    ] {
        assert_discard_required(text);
    }
}

#[test]
fn a_nonreturning_boundary_requirement_ends_control_without_inventing_a_value() {
    let source = r#"
public data Empty requires false {}
public boundary trait Halt {
    machine stop(code: u32) -> Empty
    requires code > 0u32
    reaches Halt
;
}
public machine quit(code: u32) -> u32
requires code > 0u32
reaches Halt
{
    let value: u32 = Halt::stop(code);
    let first_dead: u32 = value + 1u32;
    let second_dead: u32 = first_dead + 2u32;
    second_dead
}
machine main() reaches Halt {
    Halt::stop(1u32);
}
"#;
    let judged = accepted(source);
    let module = &judged.elaboration.module;
    let query = Inhabitation::prepare(&TerminalContracts::new(
        module.types.structural_types.iter(),
    ))
    .unwrap();
    assert!(
        module.interfaces.boundary_machines.iter().any(|boundary| {
            matches!(
                &boundary.result,
                terminal_psi::BoundaryMachineResult::Structural(result)
                    if query.status(result.structural_type) == Status::ProvedEmpty
            )
        }),
        "the boundary requirement keeps its genuine empty result declaration"
    );
    assert!(
        module.machines.iter().any(|machine| {
            machine.blocks.iter().any(|block| {
                block.operations.iter().any(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::BoundaryCall { .. }
                    )
                }) && matches!(
                    block.terminator,
                    terminal_psi::Terminator::EliminateEmpty { .. }
                )
            })
        }),
        "non-external empty boundary calls keep BoundaryCall and end in EliminateEmpty"
    );
    assert_eq!(
        judged.elaboration.unreachable_statements().count(),
        1,
        "multiple statements after a non-returning boundary call emit one warning"
    );
    judged.publish_invocation().unwrap();
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
            .expect("receiving admission retains BoundaryCall + EliminateEmpty");
    assert_eq!(received.semantic_bytes(), closed.semantic_bytes());
    assert_eq!(received.identity(), closed.identity());

    // Negative twin 1: the reachable prefix still checks call requirements.
    let bad_req = program(&source.replace("Halt::stop(1u32);", "Halt::stop(0u32);"));
    assert!(
        matches!(&bad_req[0], Ok(RouteVerdict::Rejected { unproved, .. })
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "non-returning boundary call must still prove its entry requirements: {bad_req:?}"
    );

    // Negative twin 2: removing `requires false` makes the result inhabited and rejects `let value: u32 = ...`.
    type_refusal(&source.replacen("requires false", "", 1));
}

#[test]
fn a_nonreturning_runtime_callable_ends_control_with_empty_elimination() {
    let source = r#"
public data Empty requires false {}
data Stop = machine() -> Empty reaches none crashes? Trap;
public machine run(stop: Stop) -> u32 crashes? Trap {
    let value: u32 = stop();
    let dead_a: u32 = value + 1u32;
    let dead_b: u32 = dead_a + 1u32;
    dead_b
}
machine crash_now() -> Empty reaches none crashes? Trap { crash Trap; }
machine main() -> u32 crashes? Trap {
    run(crash_now)
}
"#;
    let judged = accepted(source);
    let module = &judged.elaboration.module;
    assert!(
        module.machines.iter().any(|machine| {
            machine.blocks.iter().any(|block| {
                block.operations.iter().any(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::CallMachine { .. }
                    )
                }) && matches!(
                    block.terminator,
                    terminal_psi::Terminator::EliminateEmpty { .. }
                )
            })
        }),
        "empty-returning runtime callable keeps CallMachine and ends in EliminateEmpty"
    );
    assert_eq!(
        judged.elaboration.unreachable_statements().count(),
        1,
        "one warning at the first unreachable statement after a nonreturning callable"
    );
    judged.publish_invocation().unwrap();
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
            .expect("receiving admission retains CallMachine + EliminateEmpty");
    assert_eq!(received.semantic_bytes(), closed.semantic_bytes());
    assert_eq!(received.identity(), closed.identity());
}

#[test]
fn uefi_os_handoff_termination_publishes_never_and_checks_without_unreachable_loops() {
    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let main_source = r#"
use {omega}/language/core/never.omg;
use {omega}/language/core/uefi_handoff_termination.omg as handoff_termination;
machine main(terminal: @mutable |handoff|::UefiOsHandoffTerminal, ready: bool) -> u32
    reaches |handoff_termination|::UefiOsHandoffTermination
    invokes |handoff_termination|::UefiOsHandoffTermination
{
    transition ready {
        true -> |handoff|::uefi_os_handoff_terminal_transfer(terminal),
        false -> |handoff|::uefi_os_handoff_terminal_firmware_return(terminal, 1u64)
    }
}
"#;
    let client_package = crate::tests::build_purpose::package();
    let system_package = semantic_vocabulary::PackageKeyIdentity::from_digest([9; 32]).unwrap();
    let mut sources = crate::source_inputs::SourceMap::default();
    let mut syntax = None;
    let mut parse_file = |path: std::path::PathBuf,
                          root: std::path::PathBuf,
                          text: &str,
                          owner: Option<semantic_vocabulary::PackageKeyIdentity>,
                          origin: source_admission::SourceOrigin,
                          scope: source_provenance::DependencyScope| {
        let id = sources
            .add_checked_instance(
                path,
                text,
                root,
                owner,
                origin,
                source_admission::SourceResolutionStratum::Base,
                scope,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        match &mut syntax {
            None => {
                syntax =
                    Some(crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap());
            }
            Some(syntax) => {
                crate::frontend_fixture::parse(syntax, id, &tokens).unwrap();
            }
        }
        id
    };
    let main_id = parse_file(
        std::path::Path::new("package/main.omg").into(),
        "package".into(),
        main_source,
        Some(client_package),
        source_admission::SourceOrigin::User,
        source_provenance::DependencyScope::Product,
    );
    // Load the core layout declarations before checking the system table domains.
    let core_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../../source/library/core");
    for (file, text) in [
        core!("access/access.omg"),
        core!("algebra.omg"),
        core!("byte_observation/byte_observation.omg"),
        core!("c_layout.omg"),
        core!("content.omg"),
        core!("conversion.omg"),
        core!("device.omg"),
        core!("extent.omg"),
        core!("foundation.omg"),
        core!("integer/integer.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("never.omg"),
        core!("numeric_policy/numeric_policy.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("representation.omg"),
        core!("run.omg"),
        core!("uefi_handoff_termination.omg"),
    ] {
        parse_file(
            core_root.join(file),
            core_root.clone(),
            text,
            None,
            source_admission::SourceOrigin::Toolchain,
            source_provenance::DependencyScope::Product,
        );
    }
    let system_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../../source/library/system");
    let handoff_id = parse_file(
        system_root.join("uefi_x86_64_handoff.omg"),
        system_root.clone(),
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/system/uefi_x86_64_handoff.omg"
        )),
        Some(system_package),
        source_admission::SourceOrigin::Toolchain,
        source_provenance::DependencyScope::Product,
    );
    for (file, text) in [
        (
            "calling.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/system/calling.omg"
            )),
        ),
        (
            "targets/uefi_x86_64/calling.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/system/targets/uefi_x86_64/calling.omg"
            )),
        ),
        (
            "targets/windows_x86_64/calling.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/system/targets/windows_x86_64/calling.omg"
            )),
        ),
        (
            "targets/uefi_x86_64/handoff.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/system/targets/uefi_x86_64/handoff.omg"
            )),
        ),
        (
            "targets/uefi_x86_64/tables.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/system/targets/uefi_x86_64/tables.omg"
            )),
        ),
        (
            "targets/uefi_x86_64/session.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/system/targets/uefi_x86_64/session.omg"
            )),
        ),
        (
            "targets/uefi_x86_64/table_views.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/system/targets/uefi_x86_64/table_views.omg"
            )),
        ),
    ] {
        parse_file(
            system_root.join(file),
            system_root.clone(),
            text,
            Some(system_package),
            source_admission::SourceOrigin::Toolchain,
            source_provenance::DependencyScope::Product,
        );
    }
    let syntax = syntax.unwrap();
    let bindings = crate::resolution::test_support::fixture_local_and_core_imports(
        &syntax, &sources, &core_root,
    );
    let mut request = crate::resolution::ResolutionRequest::new(syntax);
    request.sources = Some(std::sync::Arc::new(sources));
    request.top_level_bindings = bindings;
    request.top_level_bindings.push(
        crate::source_symbols::SourceScopedTopLevelBinding::file_import(
            main_id, handoff_id, "handoff",
        ),
    );
    let resolved = crate::resolution::test_support::resolve_complete(request).unwrap();
    let typed = crate::typing::lower_symbol_resolved_trees(&resolved).unwrap();
    let judged = accepted_verdicts(program_from_typed(typed));
    assert_eq!(
        judged.elaboration.unreachable_statements().count(),
        0,
        "migrated UEFI OS handoff cycle should have no unreachable tail loops"
    );
    let module = &judged.elaboration.module;
    let query = Inhabitation::prepare(&TerminalContracts::new(
        module.types.structural_types.iter(),
    ))
    .unwrap();
    let empty_boundaries = module
        .interfaces
        .boundary_machines
        .iter()
        .filter(|boundary| {
            matches!(
                &boundary.result,
                terminal_psi::BoundaryMachineResult::Structural(result)
                    if query.status(result.structural_type) == Status::ProvedEmpty
            )
        })
        .count();
    assert_eq!(
        empty_boundaries, 2,
        "both UefiOsHandoffTermination::transfer and firmware_return must publish Never"
    );
    judged.publish_invocation().unwrap();
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
            .expect("receiving admission retains migrated UEFI handoff module");
    assert_eq!(received.semantic_bytes(), closed.semantic_bytes());
    assert_eq!(received.identity(), closed.identity());
}

#[test]
fn static_interrupt_work_requires_never_and_rejects_returning_implementations() {
    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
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
        core!("interrupt.omg"),
        core!("layout.omg"),
        core!("nat.omg"),
        core!("never.omg"),
        core!("option.omg"),
        core!("reflect/reflect.omg"),
        core!("representation.omg"),
        core!("run.omg"),
        core!("static_interrupt.omg"),
    ];
    let valid = r#"
use {omega}/language/core/assembly.omg;
use {omega}/language/core/never.omg;
use {omega}/language/core/static_interrupt.omg;
data Ctx { word: u64; }
MyWork satisfies |static_interrupt|::StaticInterruptWork<Ctx> {
    machine run(context: @Ctx) -> |never|::Never
    reaches |assembly|::MachineControl + |assembly|::PortIo
    crashes? Trap {
        crash Trap;
    }
}
machine main(ctx: @Ctx) -> u32
reaches |assembly|::MachineControl + |assembly|::PortIo + |assembly|::InterruptControl
invokes |static_interrupt|::StaticInterruptWork<Ctx>
crashes? Trap
terminates? {
    |static_interrupt|::StaticInterruptWork::<Ctx>::run(ctx)
}
"#;
    let typed = crate::tests::build_purpose::frontier_with_core(
        valid,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &core,
    );
    let judged = accepted_verdicts(program_from_typed(typed));
    let module = &judged.elaboration.module;
    let query = Inhabitation::prepare(&TerminalContracts::new(
        module.types.structural_types.iter(),
    ))
    .unwrap();
    assert!(
        module.interfaces.boundary_machines.iter().any(|boundary| {
            matches!(
                &boundary.result,
                terminal_psi::BoundaryMachineResult::Structural(result)
                    if query.status(result.structural_type) == Status::ProvedEmpty
            )
        }),
        "StaticInterruptWork::run must publish a proved-empty result"
    );
    judged.publish_invocation().unwrap();
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
            .expect("receiving admission retains StaticInterruptWork::run -> Never");
    assert_eq!(received.semantic_bytes(), closed.semantic_bytes());
    assert_eq!(received.identity(), closed.identity());

    // Negative twin: returning Unit instead of Never cannot satisfy StaticInterruptWork::run.
    let dropped_never = valid.replace("-> |never|::Never", "");
    let typed_bad = crate::tests::build_purpose::frontier_with_core(
        &dropped_never,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &core,
    );
    let verdicts = program_from_typed(typed_bad);
    assert!(
        verdicts
            .iter()
            .any(|v| !matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "dropping -> Never from StaticInterruptWork::run must reject: {verdicts:?}"
    );
}

#[test]
fn an_implementation_inherits_its_requirements_no_return_guarantee() {
    // Requirement with `ensures false`: an implementation cannot drop it and return normally.
    let returning_impl = r#"
trait Halt {
    machine stop() -> u32 ensures false crashes? Trap;
}
Bad satisfies Halt {
    machine stop() -> u32 crashes? Trap { 7u32 }
}
machine main() crashes? Trap {
    let value: u32 = Bad::stop();
}
"#;
    let verdicts = program(returning_impl);
    assert!(
        verdicts
            .iter()
            .any(|v| !matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "implementation that returns normally must fail requirement's ensures false: {verdicts:?}"
    );

    // Requirement with `-> Empty`: an implementation cannot change its result type to u32.
    let wrong_result = r#"
public data Empty requires false {}
trait Halt {
    machine stop() -> Empty crashes? Trap;
}
Bad satisfies Halt {
    machine stop() -> u32 crashes? Trap { 7u32 }
}
machine main() crashes? Trap {
    let value: u32 = Bad::stop();
}
"#;
    let verdicts = program(wrong_result);
    assert!(
        verdicts
            .iter()
            .any(|v| !matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "implementation that drops -> Empty must be rejected: {verdicts:?}"
    );
}

#[test]
fn coverage_skips_nested_and_multi_field_empty_payloads_but_not_open_generics() {
    let nested_and_multi = r#"
public data Empty requires false {}
public data Wrap { inner: Empty; }
public data Detailed {
    case Ok(value: u32);
    case Multi(code: u32, impossible: Empty);
    case Nested(wrapper: Wrap);
}
public machine take_match(d: Detailed) -> u32 {
    match d {
        Detailed::Ok { value } -> value
    }
}
public machine take_transition(d: Detailed) -> u32 {
    transition d {
        Detailed::Ok { value } -> value
    }
}
machine main() crashes? Trap {
    let a: u32 = take_match(Detailed::Ok { value: 5u32 });
    let b: u32 = take_transition(Detailed::Ok { value: 6u32 });
    transition a == 5u32 && b == 6u32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    accepted(nested_and_multi).publish_invocation().unwrap();

    // Negative twin: a generic body over `E` still must cover `Err` even when
    // its caller instantiates `E = Empty`.
    let open_generic = r#"
public data Empty requires false {}
public data Outcome<T, E> {
    case Ok(value: T);
    case Err(error: E);
}
public machine take_generic<T, E>(outcome: Outcome<T, E>) -> T {
    match outcome {
        Outcome::Ok { value } -> value
    }
}
machine main() -> u32 {
    take_generic::<u32, Empty>(Outcome::Ok { value: 42u32 })
}
"#;
    let verdicts = program(open_generic);
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict,
            Ok(RouteVerdict::Rejected { violations, .. })
                if violations.iter().any(|violation| violation.site.is_some()
                    && violation.statement == "this dispatch does not cover case `Err`")
        )),
        "the generic match still owes Err when its only caller supplies Empty: {verdicts:?}",
    );
}
