//! The actual by-value consumer owes its authored contract at disposal.
use crate::tests::*;
use semantic_vocabulary::InvocationSite;
use terminal_psi::TerminalAffineCleanupAction;

fn program(valid: u64, receiver: &str, body: &str, effects: &str) -> String {
    format!(
        r#"
data Counter {{ value: u64; }}
data Resource<'view> dropped by dispose {{ dropped: @'view mutable Counter; valid: u64; value: u64; }}
machine dispose(resource: {receiver})
requires resource.valid == 1u64
requires resource.value <= 30u64
{effects}
{{ {body} }}
machine caller(counter: @mutable Counter) -> u64
ensures result <= 50u64
{{
    let resource: Resource = Resource {{ dropped: counter, valid: {valid}u64, value: 30u64 }};
    resource.value
}}
"#
    )
}

const DECOMPOSE: &str =
    "let { dropped, valid, value as _ } = move resource; dropped.value = valid;";

fn prepared(text: &str) -> prepared_source::PreparedTypedTrees {
    crate::preparation::prepare_typed_trees(crate::tests::boundary_calls::typed(text), &[], &[])
        .expect("ordinary typed preparation must preserve this source program")
}

fn judged(text: &str) -> Result<RouteVerdict, crate::CompilationRefusal> {
    crate::tests::entryless::judged_typed_result(prepared(text).trees(), false)
}

fn accepted() -> terminal_check_tables::program::Elaboration {
    let text = program(1, "Resource", DECOMPOSE, "");
    match judged(&text).expect("owned cleanup source must finish preparation") {
        RouteVerdict::Accepted(accepted) => accepted.elaboration,
        other => panic!("actual owned consumer must be admitted: {other:?}"),
    }
}

#[test]
fn owned_cleanup_requires_are_proved_at_the_exact_action() {
    let elaboration = accepted();
    for machine in &elaboration.module.machines {
        for (_, actions) in machine
            .blocks
            .iter()
            .flat_map(|block| block.terminator.cleanup_rosters())
        {
            for action in actions {
                if let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                    assert!(
                        cleanup.subject.path.is_empty(),
                        "the whole Resource must reach its consumer"
                    );
                    assert!(
                        !machine.operations().any(|operation| matches!(
                            &operation.kind,
                            terminal_psi::OperationKind::ReleaseReference { source, path }
                                if *source == cleanup.subject.place && !path.is_empty()
                        )),
                        "an intact nominal wrapper must keep its reference components"
                    );
                }
            }
        }
    }
    let mut found = 0;
    for (id, tables) in elaboration.tables.machines.iter() {
        for (invocation, call) in tables.invocations.iter() {
            if let InvocationSite::Cleanup {
                edge,
                action_ordinal,
            } = call.site
            {
                found += 1;
                assert_eq!(call.requirements.len(), 2);
                for (clause, obligation) in call.requirements.iter().enumerate() {
                    let row = tables.obligations.get(*obligation).unwrap();
                    assert_eq!(
                        row.created_at,
                        ProgramPoint::BeforeCleanup {
                            edge,
                            action_ordinal
                        }
                    );
                    assert_eq!(
                        row.kind,
                        ObligationKind::CallRequirement {
                            invocation,
                            clause: clause as u32
                        }
                    );
                }
                assert!(
                    elaboration
                        .module
                        .machine(id)
                        .unwrap()
                        .blocks
                        .iter()
                        .flat_map(|block| block.terminator.cleanup_rosters())
                        .any(|(selected, actions)| selected == edge
                            && matches!(
                                actions.get(action_ordinal as usize),
                                Some(TerminalAffineCleanupAction::InvokeOwned(_))
                            ))
                );
            }
        }
    }
    assert_eq!(found, 1);
    let negative = judged(&program(0, "Resource", DECOMPOSE, ""))
        .expect("the invalid value must reach its actual call requirement");
    assert!(
        matches!(negative, RouteVerdict::Rejected { ref unproved, .. } if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { clause: 0, .. }))),
        "{negative:?}"
    );
}

/// The compiler runs `drop_keeper` when the temporary `Keeper` dies, at the
/// statement that also calls `observe`. The refusal must state the cleanup
/// machine's clause over its own formal, not over `observe`'s argument.
#[test]
fn an_unproved_cleanup_requirement_names_the_cleanup_clause_not_a_neighbouring_call() {
    let program = |code: u64| {
        format!(
            r#"
data Counter {{ value: u64; }}
data Keeper<'view> dropped by drop_keeper {{ output: @'view mutable Counter; code: u64; }}
machine drop_keeper(keeper: Keeper) requires keeper.code == 7u64 {{
    let Keeper {{ output, code }} = move keeper;
    output.value = code;
}}
machine observe(keeper: @Keeper) {{}}
machine caller(counter: @mutable Counter) {{
    observe(@Keeper {{ output: counter, code: {code}u64 }});
}}
"#
        )
    };
    let positive = judged(&program(7)).expect("the valid keeper must finish preparation");
    assert!(
        matches!(positive, RouteVerdict::Accepted(_)),
        "{positive:?}"
    );
    let negative = judged(&program(6)).expect("the invalid keeper must reach cleanup");
    let RouteVerdict::Rejected { unproved, .. } = &negative else {
        panic!("code 6 must be refused: {negative:?}");
    };
    let statements: Vec<&str> = unproved.iter().map(|row| row.statement.as_str()).collect();
    assert!(
        statements.iter().any(|statement| statement.starts_with(
            "cannot prove requires contract for call drop_keeper from caller: keeper.code == 7 \
             (automatic cleanup calls drop_keeper where the value's lifetime ends;"
        )),
        "{statements:?}"
    );
}

#[test]
fn ordinary_inferred_bindings_keep_the_parent_values_reference_region() {
    let text = r#"
data Counter { value: u64; }
data Held<'view> { target: @'view mutable Counter; value: u64; }
machine consume(held: Held) {
    let { target, value } = move held;
    target.value = value;
}
machine caller(counter: @mutable Counter) {
    let held: Held = Held { target: counter, value: 1u64 };
    consume(held);
}
"#;
    let result = judged(text).expect("ordinary inferred values must reach the receiving checker");
    assert!(matches!(result, RouteVerdict::Accepted(_)), "{result:?}");
}

#[test]
fn receiving_rejects_missing_reordered_or_relocated_cleanup_requirements() {
    // Use fresh producer input, not a prior discharge's derived knowledge.
    // Generated call rows are formed once before any untrusted mutation.
    let typed = prepared(&program(1, "Resource", DECOMPOSE, ""));
    let mut unjudged = crate::lowering::elaborate_for(
        typed.trees(),
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[],
            subjects: &[None],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("the actual source produces fresh receiving input");
    crate::owned_cleanup::materialize(&mut unjudged).unwrap();
    let mut baseline = unjudged.clone();
    let mut activity = crate::ProofSearchActivity::default();
    let verified = crate::discharge(&mut baseline, &mut activity)
        .expect("fresh untampered input must discharge");
    for machine in verified.machines.values() {
        assert!(machine.verdicts.values().all(Result::is_ok), "{verified:?}");
        assert!(
            machine.uses.iter().all(|used| used.verdict.is_ok()),
            "{verified:?}"
        );
        assert!(
            machine.windows.iter().all(|window| window.verdict.is_ok()),
            "{verified:?}"
        );
        assert!(machine.conflicts.is_empty(), "{verified:?}");
    }
    let (machine, invocation, call) = unjudged
        .tables
        .machines
        .iter()
        .find_map(|(machine, tables)| {
            tables
                .invocations
                .iter()
                .find(|(_, call)| matches!(call.site, InvocationSite::Cleanup { .. }))
                .map(|(invocation, call)| (machine, invocation, call.clone()))
        })
        .unwrap();
    for mutation in 0..3 {
        let mut changed = unjudged.clone();
        let tables = changed.tables.machines.get_mut(machine).unwrap();
        match mutation {
            0 => {
                tables
                    .invocations
                    .get_mut(invocation)
                    .unwrap()
                    .requirements
                    .pop();
            }
            1 => {
                tables
                    .invocations
                    .get_mut(invocation)
                    .unwrap()
                    .requirements
                    .swap(0, 1);
            }
            _ => {
                tables
                    .obligations
                    .get_mut(call.requirements[0])
                    .unwrap()
                    .created_at = match call.site {
                    InvocationSite::Cleanup { edge, .. } => ProgramPoint::Edge(edge),
                    _ => unreachable!(),
                };
            }
        }
        let mut activity = crate::ProofSearchActivity::default();
        let refused = crate::discharge(&mut changed, &mut activity)
            .expect_err("receiving must not repair generated call proofs");
        assert_eq!(
            refused.reason,
            RefusalReason::ForeignIdentity,
            "{refused:?}"
        );
    }
}

#[test]
fn malformed_owned_cleanup_targets_are_source_errors() {
    for consumer in [
        "",
        "machine dispose() {}",
        "machine dispose(n: u64) {}",
        "machine dispose(g: @G) {}",
        "machine dispose(g: @mutable G) {}",
        "machine dispose(g: Other) { let Other {id} = g; }",
        "machine dispose(g: G, n: u64) { let G {id} = g; }",
        "machine dispose(g: G) -> u64 { let G {id} = g; id }",
    ] {
        let text = format!(
            "data G [linear] dropped by dispose {{id:u64;}}
             data Other {{id:u64;}}
             {consumer}
             machine caller() {{ let g:G = G {{id:2}}; }}"
        );
        match judged(&text) {
            Err(crate::CompilationRefusal::Elaboration(refusal))
            | Ok(RouteVerdict::FallBack(refusal)) => {
                assert_eq!(
                    refusal.reason,
                    RefusalReason::Violation,
                    "{consumer}: {refusal:?}"
                );
                assert!(refusal.source_span.is_some(), "{consumer}: {refusal:?}");
                assert!(
                    refusal.detail.contains("cleanup"),
                    "{consumer}: {refusal:?}"
                );
            }
            Ok(RouteVerdict::Rejected { violations, .. }) => assert!(
                violations
                    .iter()
                    .any(|row| row.statement.contains("cleanup")),
                "{consumer}: {violations:?}"
            ),
            other => panic!("{consumer}: expected a cleanup violation, got {other:?}"),
        }
    }
}

#[test]
fn undecomposed_recursive_or_abnormal_consumers_never_gain_a_disposition() {
    for (receiver, body, effects, expected) in [
        ("Resource", "", "", "recursive generated cleanup"),
        (
            "Resource",
            "let { dropped, valid, value as _ } = move resource; dropped.value = valid; crash Trap;",
            "crashes Trap",
            "abnormal completion",
        ),
    ] {
        let result = judged(&program(1, receiver, body, effects));
        match result {
            Ok(RouteVerdict::Rejected { violations, .. }) => {
                assert!(
                    violations
                        .iter()
                        .any(|violation| violation.statement.contains(expected)),
                    "{receiver}: expected violation containing {expected}, got {violations:?}"
                );
            }
            Err(crate::CompilationRefusal::Elaboration(refusal))
            | Ok(RouteVerdict::FallBack(refusal)) => {
                assert!(
                    refusal.detail.contains(expected),
                    "{receiver}: expected {expected}, got {refusal:?}"
                );
                assert!(
                    matches!(
                        refusal.reason,
                        RefusalReason::Unsupported | RefusalReason::ForeignIdentity
                    ),
                    "{receiver}: {refusal:?}"
                );
            }
            other => panic!("{receiver}: expected {expected}, got {other:?}"),
        }
    }
}

#[test]
fn complete_patterns_end_linear_wrappers_without_forgetting_components() {
    let accepted = [
        include_str!(
            "../../../../tests/fixtures/ownership/run/consuming_record_pattern_cleanup/main.omg"
        ),
        "data Zero [linear] {} machine consume(value: Zero) { let {} = move value; }",
        "data Ticket [linear] { number: u64; } machine consume(value: Ticket) -> u64 { let { number } = move value; number }",
        "data Zero [linear] {} data Pair [linear] { left: Zero; right: Zero; } machine consume(value: Pair) { let { left, right } = move value; let {} = move left; let {} = move right; }",
    ];
    for source in accepted {
        let result = judged(source).expect("complete consuming patterns must reach the checker");
        assert!(
            matches!(result, RouteVerdict::Accepted(_)),
            "{source}: {result:?}"
        );
    }
    let refused = [
        (
            include_str!(
                "../../../../tests/fixtures/ownership/fail/consuming_record_pattern_reuse/main.omg"
            ),
            "decomposition source is not a complete live value",
        ),
        (
            "data Zero [linear] {} machine consume(value: Zero) { let {} = move value; let {} = move value; }",
            "decomposition source is not a complete live value",
        ),
        (
            "data Ticket [linear] { number: u64; } machine consume(value: Ticket) { let {} = move value; }",
            "record pattern that omits a field",
        ),
        (
            "data Zero [linear] {} data Pair [linear] { left: Zero; right: Zero; } machine consume(value: Pair) { let { left, right } = move value; let { left as again, right as also } = move value; let {} = move left; let {} = move right; let {} = move again; let {} = move also; }",
            "decomposition source is not a complete live value",
        ),
        (
            "data Zero [linear] {} data Pair [linear] { left: Zero; right: Zero; } machine consume(value: Pair) { let { left, right } = move value; let {} = move left; }",
            "a linear value is still held when this path leaves its storage",
        ),
    ];
    for (source, expected) in refused {
        // A linear value left unconsumed is the program's error: the
        // compiler rejects it rather than refusing it as unsupported.
        let detail = match judged(source) {
            Err(crate::CompilationRefusal::Elaboration(refusal))
            | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
            Ok(RouteVerdict::Rejected { violations, .. }) if violations.len() == 1 => {
                violations[0].statement.clone()
            }
            other => panic!("expected ownership refusal {expected}, got {other:?}: {source}"),
        };
        assert!(
            detail.contains(expected),
            "expected {expected}, got {detail}: {source}"
        );
    }
}

#[test]
fn linear_cleanup_transfers_the_receipt_claim_exactly_once() {
    let source = "data Ticket [linear] dropped by finish { number: u64; }
        machine finish(ticket: Ticket) { let { number } = move ticket; }
        machine build_entry() { let ticket: Ticket = Ticket { number: 7u64 }; }";
    let result = crate::tests::build_purpose::judge_build(source)
        .expect("a linear cleanup should reach the checker");
    let RouteVerdict::Accepted(accepted) = result else {
        panic!("{result:?}")
    };
    let module = &accepted.elaboration.module;
    let (machine, edge, ordinal, transfers) = module
        .machines
        .iter()
        .find_map(|machine| {
            machine
                .module_invocations()
                .find_map(|call| match call.site {
                    InvocationSite::Cleanup {
                        edge,
                        action_ordinal,
                    } => Some((
                        machine.id,
                        edge,
                        action_ordinal as usize,
                        call.inputs.claim_transfers,
                    )),
                    _ => None,
                })
        })
        .expect("the receipt must reach its selected consumer");
    assert_eq!(transfers.len(), 1);
    assert_eq!(transfers[0].argument_index, 0);
    assert!(transfers[0].path.is_empty());
    for duplicate in [false, true] {
        let mut forged = module.clone();
        let actions = forged
            .machines
            .iter_mut()
            .find(|row| row.id == machine)
            .unwrap()
            .blocks
            .iter_mut()
            .flat_map(|block| block.terminator.cleanup_rosters_mut())
            .find(|(id, _)| *id == edge)
            .unwrap()
            .1;
        let TerminalAffineCleanupAction::InvokeOwned(action) = &mut actions[ordinal] else {
            unreachable!()
        };
        if duplicate {
            action
                .claim_transfers
                .push(action.claim_transfers[0].clone());
        } else {
            action.claim_transfers.clear();
        }
        let error = terminal_semantics::plain_affine::verify_claims_in(&forged, machine)
            .expect_err("each incoming claim must reach the cleanup exactly once");
        assert!(
            format!("{error:?}").contains("cleanup transfers differ"),
            "{error:?}"
        );
    }
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    assert!(matches!(
        instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .unwrap(),
        terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        )
    ));
    let no_consumer = source.replace(" dropped by finish", "");
    assert!(matches!(judged(&no_consumer),
        Ok(RouteVerdict::Rejected { ref violations, .. })
            if violations.len() == 1
                && violations[0].statement.contains("a linear value is still held")));
}

#[test]
fn unmatched_sum_disposes_only_active_case_and_rejects_unproved_or_linear_cases() {
    let source = |lease_header: &str, release_requires: &str, choose_a: bool| {
        let construct = if choose_a {
            "Choice::A { left: Token { id: 1u64 }, right: Lease { counter: @mutable counter, valid: 1u64, value: 7u64 } }"
        } else {
            "Choice::B { left: Token { id: 1u64 }, right: Token { id: 2u64 } }"
        };
        format!(
            r#"
data Counter {{ value: u64; }}
data Token {{ id: u64; }}
data Lease<'view> {lease_header} {{ counter: @'view mutable Counter; valid: u64; value: u64; }}
data Choice<'view> {{
    case A(left: Token, right: Lease<'view>);
    case B(left: Token, right: Token);
}}
machine release(lease: Lease)
{release_requires}
{{
    let {{ counter, valid as _, value }} = move lease;
    counter.value = value;
}}
machine discard(x: Choice) {{}}
machine build_entry() -> u64 {{
    mutable counter: Counter = Counter {{ value: 10u64 }};
    let choice: Choice = {construct};
    discard(choice);
    counter.value
}}
"#
        )
    };

    for (choose_a, expected) in [(true, 7u64), (false, 10u64)] {
        let text = source("dropped by release", "", choose_a);
        let result = crate::tests::build_purpose::judge_build(&text)
            .expect("unmatched sum disposal must reach the checker");
        let RouteVerdict::Accepted(accepted) = result else {
            panic!("unmatched sum disposal must be admitted: {result:?}");
        };
        let discard_machine = accepted
            .elaboration
            .module
            .machines
            .iter()
            .find(|machine| {
                accepted
                    .elaboration
                    .names
                    .get(machine.id)
                    .is_some_and(|name| name.machine == "discard")
            })
            .expect("discard machine must exist");
        let mut invoked_cases = 0usize;
        let mut plain_cases = 0usize;
        for block in &discard_machine.blocks {
            if let terminal_psi::Terminator::StructuralCase { cases, .. } = &block.terminator {
                for arm in cases {
                    let invokes = arm
                        .cleanup_actions
                        .iter()
                        .filter(|action| {
                            matches!(action, TerminalAffineCleanupAction::InvokeOwned(_))
                        })
                        .count();
                    let discards = arm
                        .cleanup_actions
                        .iter()
                        .filter(|action| {
                            matches!(action, TerminalAffineCleanupAction::DiscardResidual(_))
                        })
                        .count();
                    let retires = arm
                        .cleanup_actions
                        .iter()
                        .filter(|action| {
                            matches!(action, TerminalAffineCleanupAction::RetireHome(_))
                        })
                        .count();
                    assert_eq!(retires, 1, "each case arm must retire the sum home once");
                    if invokes == 1 && discards == 1 {
                        invoked_cases += 1;
                    } else if invokes == 0 && discards == 2 {
                        plain_cases += 1;
                    } else {
                        panic!(
                            "unexpected cleanup roster on arm: {:?}",
                            arm.cleanup_actions
                        );
                    }
                }
            }
        }
        assert_eq!(
            (invoked_cases, plain_cases),
            (1, 1),
            "case A must invoke release on right and discard left; case B must discard both"
        );

        let publication = accepted.publish_invocation().unwrap();
        let program =
            terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        let status = instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .unwrap();
        assert!(
            matches!(
                status,
                terminal_interpreter::TerminalExecutionStatus::Complete(
                    terminal_interpreter::TerminalExecutionResult::Scalar(
                        terminal_interpreter::TerminalScalarValue::Integer {
                            value: semantic_vocabulary::IntegerValue::Unsigned(value),
                            ..
                        }
                    )
                ) if value == u128::from(expected)
            ),
            "Psi execution must agree for choose_a={choose_a}: {status:?}"
        );
    }

    // Negative twin 1: case A's cleanup machine has a precondition that `discard`
    // cannot prove on an arbitrary `Choice`.
    let unproved_requires = judged(&source(
        "dropped by release",
        "requires lease.valid == 1u64",
        true,
    ))
    .expect("unproved cleanup precondition must reach the checker");
    assert!(
        matches!(
            unproved_requires,
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved
                    .iter()
                    .any(|row| matches!(row.kind, ObligationKind::CallRequirement { clause: 0, .. }))
        ),
        "{unproved_requires:?}"
    );

    // Negative twin 2: case A holds a linear payload with no declared cleanup.
    let linear_without_drop = judged(&source("[linear]", "", true));
    let detail = match linear_without_drop {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        Ok(RouteVerdict::Rejected { violations, .. }) if violations.len() == 1 => {
            violations[0].statement.clone()
        }
        other => panic!("expected linear refusal, got {other:?}"),
    };
    assert!(
        detail.contains("a linear value is still held"),
        "expected unconsumed linear refusal, got {detail}"
    );
}

#[test]
fn decomposed_mutable_reference_field_retains_established_referent_for_read_modify_write() {
    let source = r#"
use {omega}/language/core/numeric/numeric_policy.omg;
data Counter { value: u64 in |numeric_policy|::Wrapping; }
data Lease<'view> dropped by finish { counter: @'view mutable Counter; step: u64 in |numeric_policy|::Wrapping; }
machine finish<'view>(lease: Lease<'view>) {
    let Lease { counter, step } = move lease;
    let prior: u64 in |numeric_policy|::Wrapping = counter.value;
    counter.value = prior + step;
}
machine build_entry() -> u64 {
    mutable counter: Counter = Counter { value: 4u64 as + |numeric_policy|::Wrapping };
    let lease: Lease = Lease { counter: @mutable counter, step: 3u64 as + |numeric_policy|::Wrapping };
    finish(move lease);
    counter.value as - |numeric_policy|::Wrapping
}
"#;
    let result = crate::tests::build_purpose::judge_build(source)
        .expect("read-modify-write through a decomposed mutable reference must reach the checker");
    let RouteVerdict::Accepted(accepted) = result else {
        panic!("decomposed mutable reference read-modify-write must be admitted: {result:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .unwrap();
    assert!(
        matches!(
            status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(7),
                        ..
                    }
                )
            )
        ),
        "expected counter value 7, got {status:?}"
    );

    // Negative twin: reading the vacated carrier `lease.counter` itself after
    // `move lease` must still reject as unestablished.
    let use_vacated_carrier = source.replace(
        "let prior: u64 in |numeric_policy|::Wrapping = counter.value;",
        "let prior: u64 in |numeric_policy|::Wrapping = lease.counter.value;",
    );
    let rejected = judged(&use_vacated_carrier);
    assert!(
        !matches!(rejected, Ok(RouteVerdict::Accepted(_))),
        "reading the vacated carrier after decomposition must reject: {rejected:?}"
    );
}

#[test]
fn owning_some_package_cleanup_checks_stored_callable_eligibility() {
    let package_source = |cleanup_clause: &str, terminates: &str| {
        format!(
            r#"
data Owner<T> [linear] {{
    storage: u64;
    provider: u64;
}}
data Finish<T> = machine(owner: Owner<T>) reaches none {terminates};
data Job<some S> [linear] {cleanup_clause} {{
    owner: Owner<S>;
    finish: Finish<S>;
}}
machine finish_byte(owner: Owner<u8>) reaches none {terminates} {{
    let {{ storage as _, provider as _ }} = move owner;
}}
machine close_job(job: Job) {{
    let {{ owner, finish }} = move job;
    (finish)(move owner);
}}
machine build_entry() {{
    let owner: Owner<u8> = Owner {{ storage: 17u64, provider: 173u64 }};
    let job: Job = Job {{ owner: move owner, finish: finish_byte }};
}}
"#
        )
    };

    // Positive: owner-selected cleanup calling a terminating pure stored operation.
    let positive =
        crate::tests::build_purpose::judge_build(&package_source("dropped by close_job", ""))
            .expect("owning some package with eligible cleanup must reach the checker");
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("owning some package with eligible cleanup must be admitted: {positive:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    assert!(matches!(
        instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
            .unwrap(),
        terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        )
    ));

    // Negative twin 1: stored callable opts out with `terminates?`, so automatic cleanup rejects.
    let nonterminating = judged(&package_source("dropped by close_job", "terminates?"));
    let Ok(RouteVerdict::Rejected { exceeded, .. }) = nonterminating else {
        panic!("expected the cleanup's termination contract to reject: {nonterminating:?}");
    };
    let [failure] = exceeded.as_slice() else {
        panic!("expected one unguaranteed call: {exceeded:?}");
    };
    assert_eq!(failure.axis, crate::ceilings::Axis::Termination);
    assert!(
        failure.statement.contains("close_job"),
        "{}",
        failure.statement
    );

    // Negative twin 2: without `dropped by`, an owning package with only a stored
    // consuming operation stays linear and cannot be discarded at scope exit.
    let linear = judged(&package_source("", ""));
    assert!(
        matches!(
            linear,
            Ok(RouteVerdict::Rejected { ref violations, .. })
                if violations.len() == 1
                    && violations[0].statement.contains("a linear value is still held")
        ),
        "expected unconsumed linear refusal, got {linear:?}"
    );
}

#[test]
fn anonymous_borrowed_projection_and_array_cleanup_agrees_with_negative_twin() {
    let source = |seed_code: u64| {
        format!(
            r#"
use {{omega}}/language/core/numeric/numeric_policy.omg;
data CapturedReceipt<'view> dropped by drop_captured_receipt {{ code: u64; counter: @'view mutable [u64; 1]; }}
machine drop_captured_receipt(receipt: CapturedReceipt) requires receipt.code == 7 {{
    let CapturedReceipt {{ code as _, counter }} = move receipt;
    counter[0] = ((counter[0] as u64 + |numeric_policy|::Wrapping) + 1) as - |numeric_policy|::Wrapping;
}}
data CapturedView<'borrow, 'view> {{ receipt: @'borrow CapturedReceipt<'view>; }}
machine capture<'borrow, 'view>(receipt: @'borrow CapturedReceipt<'view>) -> CapturedView<'borrow, 'view> {{
    CapturedView {{ receipt: receipt }}
}}
machine read_captured(receipt: @CapturedReceipt) -> u64 {{
    transition receipt.counter[0] == 0 {{ true -> (receipt.code), false -> (0) }}
}}
data Receipt [linear] dropped by drop_receipt {{ code: u64; }}
machine drop_receipt(receipt: Receipt) requires receipt.code == 7 {{ let Receipt {{ code as _ }} = move receipt; }}
data Pair dropped by drop_pair {{ first: Receipt; second: Receipt; }}
machine drop_pair(pair: Pair) requires pair.first.code == 7 && pair.second.code == 7 {{
    let Pair {{ first as _, second as _ }} = move pair;
}}
machine inspect(receipt: @Receipt) -> u64 {{ receipt.code }}
machine build_entry() -> u64 {{
    let code: u64 = {seed_code};
    let projected: u64 = inspect(@Pair {{ first: Receipt {{ code: 7 }}, second: Receipt {{ code: code }} }}.second);
    mutable direct_drops: [u64; 1] = [0];
    let direct_code: u64 = capture(@CapturedReceipt {{ code: code, counter: @mutable direct_drops }}).receipt.code;
    mutable call_drops: [u64; 1] = [0];
    let call_code: u64 = read_captured([capture(@CapturedReceipt {{ code: code, counter: @mutable call_drops }}).receipt][0]);
    let indexed_code: u64 = inspect([Receipt {{ code: 7 }}, Receipt {{ code: code }}][1]);
    transition projected == 7 && direct_code == 7 && call_code == 7 && indexed_code == 7
        && direct_drops[0] == 1 && call_drops[0] == 1 {{
        true -> (30u64),
        _ -> (0u64)
    }}
}}
"#
        )
    };

    // Positive: code 7 proves every automatic cleanup precondition and runs
    // statement-end cleanup before the drop counters are read.
    let positive = crate::tests::build_purpose::judge_build(&source(7))
        .expect("anonymous borrowed projection cleanup must reach the checker");
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("code 7 positive must be admitted: {positive:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .unwrap();
    assert!(
        matches!(
            status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(30),
                        ..
                    }
                )
            )
        ),
        "expected 7+7+7+7+1+1 = 30 from Psi execution, got {status:?}"
    );

    // Negative twin 1: changing only `code` to 6 rejects at the pinned
    // automatic cleanup `requires` obligations.
    let negative = judged(&source(6)).expect("code 6 negative twin must reach the checker");
    assert!(
        matches!(
            negative,
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved
                    .iter()
                    .filter(|row| matches!(row.kind, ObligationKind::CallRequirement { clause: 0, .. }))
                    .count()
                    >= 2
        ),
        "expected code 6 cleanup requires refusals, got {negative:?}"
    );

    // Negative twin 2: a fixed array of linear elements without `dropped by`
    // is still refused as unconsumed linear storage.
    let undroppable_array = judged(
        r#"
data RawLinear [linear] { code: u64; }
machine inspect(raw: @RawLinear) -> u64 { raw.code }
machine build_entry() -> u64 {
    inspect([RawLinear { code: 7 }][0])
}
"#,
    );
    let detail = match undroppable_array {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        Ok(RouteVerdict::Rejected { violations, .. }) if !violations.is_empty() => {
            violations[0].statement.clone()
        }
        other => panic!("expected unconsumed linear refusal, got {other:?}"),
    };
    assert!(
        detail.contains("a linear value is still held"),
        "expected unconsumed linear refusal, got {detail}"
    );
}
