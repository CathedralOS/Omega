//! A `terminates by` measure can stay equal on a transfer. Every complete
//! cycle must include a proved strict decrease. The programs below check
//! the published comparisons, stalled cycles and unsupported ranking views.
//!
//! The source programs are subjects without entries, so every machine of
//! one is judged.

use crate::tests::*;
use terminal_psi::{TerminalNaturalRankComparison, TerminalRankedScc};

#[test]
fn a_ranked_helper_must_keep_its_measure_even_on_inputs_its_caller_never_supplies() {
    let source = r#"
data Parcel { value: u64; }
machine launch(parcel: Parcel) -> Parcel { travel(parcel, 4u64) }
machine travel(parcel: Parcel, n: u64) -> Parcel
terminates by n
requires n <= 5u64
{
    transition n > 0u64 && n < 5u64 {
        true -> step(parcel, n - 1u64),
        _ -> parcel
    }
    machine step(parcel: Parcel, n: u64) -> Parcel
    terminates by n
    requires n <= 4u64
    { relay(parcel, n) }
    machine relay(parcel: Parcel, n: u64) -> Parcel
    terminates by n
    requires n <= 5u64
    { travel(parcel, n) }
}
"#;
    let good = crate::tests::entryless::judged(source, false);
    let RouteVerdict::Accepted(accepted) = good else {
        panic!("{good:?}")
    };
    let elaboration = accepted.elaboration();
    for (name, has_loop) in [("travel", true), ("step", false), ("relay", false)] {
        let (id, _) = elaboration
            .names
            .iter()
            .find(|(_, row)| row.machine == name)
            .unwrap();
        assert_eq!(
            elaboration.module.machine(id).unwrap().ranked_scc.is_some(),
            has_loop,
            "{name}"
        );
    }
    // travel passes at most 3, but step's own input contract admits 4.
    // At that entry a call with 5 satisfies relay's input and raises the rank.
    let raises_rank = source.replace(
        "{ relay(parcel, n) }",
        "{ transition n == 4u64 { true -> relay(parcel, n + 1u64), _ -> relay(parcel, n) } }",
    );
    let verdict = crate::tests::entryless::judged(&raises_rank, false);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if
        unproved.iter().any(|row| matches!(row.kind, ObligationKind::RankComparison { .. })
            && row.statement.contains("machine `step`"))),
        "{verdict:?}"
    );
}

fn ranked(kind: &ObligationKind) -> bool {
    matches!(
        kind,
        ObligationKind::WellFoundedness { .. } | ObligationKind::RankComparison { .. }
    )
}

/// `machine count_down(remaining: u64) -> u64 terminates by <measure>`,
/// which calls itself with `<next>` while `remaining > 0`.
fn count_down(measure: &str, next: &str) -> String {
    format!(
        "machine count_down(remaining: u64, spare: u64) -> u64\n\
         terminates by {measure} {{\n    \
             transition remaining > 0 {{\n        \
                 true -> count_down({next}, spare),\n        \
                 false -> spare\n    \
             }}\n\
         }}\n"
    )
}

fn accepted(text: &str) -> Box<crate::AcceptedClosure> {
    match judged(text) {
        RouteVerdict::Accepted(accepted) => accepted,
        verdict => panic!("the program must be accepted: {verdict:?}\n{text}"),
    }
}

fn unproved(text: &str) -> Vec<UnprovedObligation> {
    match judged(text) {
        RouteVerdict::Rejected { unproved, .. } => unproved,
        verdict => panic!("the program must be rejected: {verdict:?}\n{text}"),
    }
}

fn refused(text: &str) -> String {
    match judged(text) {
        RouteVerdict::Rejected { violations, .. } if violations.len() == 1 => {
            violations[0].statement.clone()
        }
        verdict => {
            panic!("the program must be rejected with one rule violation: {verdict:?}\n{text}")
        }
    }
}

fn judged(text: &str) -> RouteVerdict {
    crate::tests::entryless::judged_typed(
        &crate::tests::rankings::typed_with_ranking_catalog(text),
        false,
    )
}

#[test]
fn a_measure_that_decreases_on_the_recursive_call_is_accepted() {
    // The fixture's loop (`tests/fixtures/pass/build/
    // activation_yields_without_replay`, `count_down`): under the arm's
    // guard `remaining > 0` the subtraction is safe and its result is
    // strictly below `remaining`.
    let accepted = accepted(&count_down("remaining", "remaining - 1"));
    let lowered = accepted
        .elaboration
        .module
        .machines
        .iter()
        .find(|machine| machine.ranked_scc.is_some())
        .expect("the subject retains its ranked machine");
    // Uniform termination-by-default: a ranked machine without `terminates?`
    // publishes `Terminates`.
    assert_eq!(
        lowered.contract.termination,
        semantic_vocabulary::Termination::Terminates
    );
    let Some(TerminalRankedScc::Natural(cycles)) = &lowered.ranked_scc else {
        panic!("the loop keeps its ranking");
    };
    let strict = cycles[0]
        .edges
        .iter()
        .filter(|edge| edge.comparison == TerminalNaturalRankComparison::Strict)
        .count();
    assert_eq!(strict, 1, "the jump back claims the descent");
}

#[test]
fn every_rank_obligation_of_an_accepted_loop_has_checked_evidence() {
    // machine countdown(remaining: u32) -> u32 terminates by remaining
    //   { remaining > 0 -> countdown(remaining - 1); 0 }
    let mut elaboration = lower_ranked(less_one(), witnessed(0));
    let result = discharge(&mut elaboration, &mut crate::ProofSearchActivity::default()).unwrap();
    let rows = verdicts(&elaboration, &result, 1, ranked);
    // One shared well-foundedness question and one comparison on each of
    // the cycle's two edges: the edge beneath the head and the jump back.
    assert_eq!(rows.len(), 3);
    for (obligation, verdict) in rows {
        match verdict {
            Ok(Discharged::FiniteIntegerRanking(relation)) => {
                assert_eq!(
                    relation.carriers,
                    vec![
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            32,
                        )
                        .unwrap()
                    ]
                );
                assert!(matches!(elaboration.tables.machines.get(id(1)).unwrap()
                    .obligations.get(obligation).unwrap().kind,
                    ObligationKind::WellFoundedness { component } if component == relation.component));
            }
            _ => {
                assert_kernel_accepted(&elaboration, 1, obligation, certificate(verdict));
            }
        }
    }
    let promised = count_down("remaining", "remaining - 1");
    assert!(matches!(judged(&promised), RouteVerdict::Accepted(_)));
}

fn witnessed(subject: u32) -> Option<Vec<Expression>> {
    Some(vec![slot(subject as usize, u32_type())])
}

fn less_one() -> Expression {
    strict(Strict::Subtract, slot(0, u32_type()), unsigned(1))
}

/// `machine countdown(remaining: u32, spare: u32) -> u32 <termination>
///  { remaining > 0 -> countdown(<next>, spare); 0 }`
fn lower_ranked(
    next: Expression,
    ranking: Option<Vec<Expression>>,
) -> crate::lowering::Elaboration {
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    let parameters: Vec<ValueType> = vec![u32_type().into(), u32_type().into()];
    let positive = expression(
        ExpressionKind::Strict {
            operation: Strict::Greater,
            policy: None,
            left: Box::new(slot(0, u32_type())),
            right: Box::new(unsigned(0)),
        },
        Some(ScalarType::Boolean),
    );
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: parameters.clone(),
        statements: vec![
            Statement::Arm {
                guard: ArmGuard::When(positive),
                target: Target::Value(call(1, vec![next, slot(1, u32_type())])),
                source: nowhere(),
            },
            returns(unsigned(0)),
        ],
    });
    signatures.push(Signature {
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        operational: Default::default(),
        parameters,
        erased: Vec::new(),
        borrowed: Vec::new(),
        result: Some(u32_type().into()),
        requires: Vec::new(),
        ensures: Vec::new(),
        reaches: crate::lowering::Ceiling::Inferred,
        invokes: crate::lowering::Ceiling::Inferred,
        crashes: CrashCeiling::Authored(Vec::new()),
        termination: if ranking.is_some() {
            Termination::Promised
        } else {
            Termination::Silent
        },
        ranking: ranking.map(crate::lowering::Ranking::without_range),
    });
    crate::lowering::lower_bodies(id(1), &bodies, &signatures, &IdTable::default()).unwrap()
}

/// The one unproved obligation of a loop whose measure is not shown to go
/// down: the comparison on the jump back, stated as what the call owes.
fn assert_no_descent(unproved: &[UnprovedObligation]) {
    let [row] = unproved else {
        panic!("one unproved obligation: {unproved:?}");
    };
    assert!(
        matches!(row.kind, ObligationKind::RankComparison { .. }),
        "{row:?}"
    );
    assert_eq!(row.cause, UnprovedCause::NoDerivation);
    assert!(
        row.statement
            .contains("cannot prove the `terminates by` measure decreases at this call"),
        "{}",
        row.statement
    );
}

fn assert_unchanged_measure_refuses(text: &str) {
    let typed = crate::tests::rankings::typed_with_ranking_catalog(text);
    match crate::tests::entryless::judged_typed_result(&typed, false) {
        Ok(RouteVerdict::Rejected { unproved, .. }) => assert_no_descent(&unproved),
        Err(crate::CompilationRefusal::Elaboration(refusal)) => {
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
            // The refusal names the recursive machine after its reason.
            let reason = "removing strict rank edges leaves a control cycle in machine `";
            assert!(
                refusal.detail.starts_with(reason) && refusal.detail.ends_with('`'),
                "{}",
                refusal.detail
            );
        }
        result => panic!("the unchanged measure must fail its progress check: {result:?}"),
    }
}

#[test]
fn a_recursive_call_that_keeps_the_measure_is_rejected() {
    // The twin differs in the recursive argument alone: `remaining` is
    // passed on unchanged, so `remaining < remaining` is owed and has no
    // derivation.
    assert_unchanged_measure_refuses(&count_down("remaining", "remaining"));
}

#[test]
fn a_measure_the_recursive_call_does_not_decrease_is_rejected() {
    // The twin differs in the measure alone: `spare` is passed on
    // unchanged by the same call that decreases `remaining`.
    accepted(&count_down("remaining", "remaining - 1"));
    assert_unchanged_measure_refuses(&count_down("spare", "remaining - 1"));
}

#[test]
fn a_measure_that_grows_is_rejected() {
    // `climb` calls itself with `level + 1` while `level < 9`: the addition
    // is safe and the arrival keeps `level <= 9`, so the descent is the one
    // thing the call does not establish.
    assert_no_descent(&unproved(
        "machine climb(level: u64) -> u64\n\
         requires level <= 9\n\
         terminates by level {\n    \
             transition level < 9 {\n        \
                 true -> climb(level + 1),\n        \
                 false -> 0\n    \
             }\n\
         }\n",
    ));
}

#[test]
fn a_promise_holds_over_a_ranked_loop_and_not_over_an_unranked_one() {
    // `caller` promises to end and calls the loop. With the loop's witness
    // the promise is judged with it; without, nothing ranks the cycle the
    // promise depends on.
    let program = |clause: &str| {
        format!(
            "machine count_down(remaining: u64) -> u64{clause} {{\n    \
                 transition remaining > 0 {{\n        \
                     true -> count_down(remaining - 1),\n        \
                     false -> 0\n    \
                 }}\n\
             }}\n\
             machine caller() -> u64 {{ count_down(3) }}\n"
        )
    };
    accepted(&program("\nterminates by remaining"));
    assert!(
        matches!(
            judged(&program("")),
            RouteVerdict::Rejected { violations, .. }
                if violations.iter().any(|v| v.statement == "recursive machine-call cycle has no \
                    ordinary termination proof: machine `count_down` lies on the cycle and \
                    guarantees termination; give each machine on the cycle a `terminates by` \
                    witness, or declare `terminates?` on the cycle and on every machine that \
                    reaches it")
        ),
        "an unranked cycle under a termination promise is rejected at the cycle it names"
    );
    let ranked = program("\nterminates by remaining");
    assert_unchanged_measure_refuses(
        &ranked.replace("count_down(remaining - 1)", "count_down(remaining)"),
    );
    let verdict = judged(
        "public machine non_terminating() -> u64 terminates? { 0 }\n\
         machine caller() -> u64 { non_terminating() }\n",
    );
    let RouteVerdict::Rejected { exceeded, .. } = verdict else {
        panic!("expected a termination ceiling rejection: {verdict:?}");
    };
    let [excess] = exceeded.as_slice() else {
        panic!("expected the caller's sole exceeded ceiling: {exceeded:?}");
    };
    assert_eq!(excess.axis, crate::ceilings::Axis::Termination);
    assert!(
        excess
            .statement
            .contains("machine `caller` guarantees termination but calls `non_terminating`")
    );
    assert_eq!(
        excess.reject_diagnostic().refusal_kind,
        Some(diagnostics::CheckingRefusalKind::ExceededTerminationCeiling.into())
    );
}

#[test]
fn a_private_rank_range_must_hold_on_arrival() {
    let bounded = "machine spend(remaining: u64, cap: u64) -> u64
        requires remaining <= cap
        terminates by remaining in 0..=cap {
            transition remaining > 0 { true -> spend(remaining - 1, cap), false -> 0 }
        }";
    accepted(bounded);
    // Both endpoint claims are private. An admitted caller may start at
    // zero or at the cap; it owes only the stated `requires` clause.
    for range in ["1..=cap", "0..cap"] {
        let invalid = bounded.replace("0..=cap", range);
        assert!(
            unproved(&invalid).iter().any(|row| matches!(
                row.kind,
                ObligationKind::ArrivalInvariant { .. }
            ) && row.statement.contains("declared rank range")),
            "{range}"
        );
    }
}

#[test]
fn a_witness_form_the_route_does_not_rank_is_refused_by_name() {
    let looping = |header: &str, measure: &str| {
        format!(
            "machine spend({header}) -> u64\n\
             terminates by {measure} {{\n    \
                 transition remaining > 0 {{\n        \
                     true -> spend(remaining - 1, limit),\n        \
                     false -> 0\n    \
                 }}\n\
             }}\n"
        )
    };
    let scalars = "remaining: u64, limit: u64";
    // A pair without a view is refused: a tuple is not a carrier, so it
    // declares no canonical default (termination.md, "Ranking"), and
    // bounded distance and a lexicographic product would both fit it.
    assert_eq!(
        refused(&looping(scalars, "(remaining, limit)")),
        "ranking view has no admitted resolved selection while reading the body of `spend`",
    );
    // The same pair naming `Nat::BoundedDistance` is ranked: the view reads
    // `(cursor, limit)` as the distance from cursor to limit. Counting
    // `remaining` down widens that distance, so the comparison at the
    // recursive call is rejected as unproved (`NoDerivation`) once saturating
    // subtraction is within the prover's decided rules.
    let pair = looping(scalars, "(remaining, limit) -> |nat|::Nat::BoundedDistance");
    match judged(&pair) {
        RouteVerdict::Rejected { unproved, .. } => assert!(
            matches!(
                unproved.as_slice(),
                [UnprovedObligation {
                    kind: ObligationKind::RankComparison { .. },
                    cause: terminal_check_tables::UnprovedCause::NoDerivation,
                    ..
                }]
            ),
            "{unproved:#?}"
        ),
        verdict => panic!("the pair must be ranked and rejected as unproved: {verdict:?}\n{pair}"),
    }
    // A signed subject: `Nat::Descending` is declared for unsigned values.
    assert_eq!(
        refused(
            "machine sink(depth: i32) -> i32\n\
             requires depth >= 0\n\
             terminates by depth -> |nat|::Nat::Descending {\n    \
                 transition depth > 0 {\n        \
                     true -> sink(depth - 1),\n        \
                     false -> 0\n    \
                 }\n\
             }\n"
        ),
        "natural ranking needs an unsigned integer subject while reading the body of `sink`"
    );
}

#[test]
fn a_joint_measure_checks_both_members_of_a_mutual_call_cycle() {
    let accepted = accepted(
        "machine even(n: u64) -> u64 terminates by n {\n    \
                 transition n > 0 { true -> odd(n - 1), false -> 0 }\n\
             }\n\
             machine odd(n: u64) -> u64 terminates by n {\n    \
                 transition n > 0 { true -> even(n - 1), false -> 1 }\n\
             }\n",
    );
    let mut relations = 0;
    let mut comparisons = 0;
    for (machine, tables) in accepted.elaboration.tables.machines.iter() {
        let discharged = accepted.discharge.machines.get(machine).unwrap();
        for (obligation, row) in tables.obligations.iter() {
            match row.kind {
                ObligationKind::WellFoundedness { component } => {
                    assert!(matches!(discharged.verdicts.get(obligation),
                        Some(Ok(Discharged::FiniteIntegerRanking(relation)))
                        if relation.component == component && relation.carriers.len() == 1));
                    relations += 1;
                }
                ObligationKind::RankComparison { .. } => {
                    assert_kernel_checked(
                        &accepted.elaboration,
                        machine.get(),
                        obligation,
                        certificate(discharged.verdicts.get(obligation).unwrap()),
                    );
                    comparisons += 1;
                }
                _ => {}
            }
        }
    }
    assert!(
        relations > 0 && comparisons >= 2,
        "the joint cycle must carry its finite relation and both members' comparisons"
    );
}

#[test]
fn differently_shaped_members_compare_their_own_measures_at_each_call() {
    let program = r#"
        machine header(cursor: u64, limit: u64) -> u64
        requires cursor <= limit
        terminates by (limit - cursor) -> |nat|::Nat::Descending {
            payload(limit - cursor)
        }

        machine payload(remaining: u64) -> u64
        terminates by remaining {
            transition remaining > 0 {
                true -> header(0, remaining - 1),
                false -> 0
            }
        }
    "#;
    accepted(program);
    let unchanged = program.replace("remaining - 1", "remaining");
    let failures = unproved(&unchanged);
    assert!(!failures.is_empty());
    for failure in &failures {
        assert_no_descent(std::slice::from_ref(failure));
    }
}

#[test]
fn a_bounded_distance_from_zero_retains_an_already_computed_extent() {
    accepted(
        r#"
        machine same(before: u64, after: u64) -> u8 requires before == after { 0 }
        machine reader(cursor: u64, end: u64) -> u8 requires cursor <= end {
            let unread: u64 = end - cursor;
            same(unread, unread -| 0u64)
        }
    "#,
    );
}

#[test]
fn suffix_parser_proves_each_members_own_distance_and_cuts_the_cycle() {
    let parser = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/termination/pass/ranked_packet_parser/parser.omg"
    ));
    let checked = accepted(parser);
    assert!(
        checked
            .elaboration
            .module
            .machines
            .iter()
            .filter(|machine| machine.ranked_scc.is_some())
            .all(|machine| machine.contract.termination
                == semantic_vocabulary::Termination::Terminates)
    );
    let mut replay_input = checked.elaboration.clone();
    let mut activity = crate::ProofSearchActivity::default();
    let mut replay = crate::prepare_replay(&mut replay_input, &mut activity).unwrap();
    let searches_before_replay = activity.started();
    let mut strict = 0;
    let mut preserving = 0;
    for (machine, tables) in checked.elaboration.tables.machines.iter() {
        let discharged = checked.discharge.machines.get(machine).unwrap();
        for (obligation, row) in tables.obligations.iter() {
            let ObligationKind::RankComparison { component, edge } = row.kind else {
                continue;
            };
            let evidence = certificate(discharged.verdicts.get(obligation).unwrap());
            assert_kernel_checked(&checked.elaboration, machine.get(), obligation, evidence);
            crate::reverify(
                &mut replay,
                machine,
                obligation,
                &evidence.certificate,
                &mut activity,
            )
            .unwrap();
            let relation = discharged
                .verdicts
                .values()
                .find_map(|verdict| match verdict {
                    Ok(Discharged::FiniteIntegerRanking(relation))
                        if relation.component == component =>
                    {
                        Some(relation)
                    }
                    _ => None,
                })
                .expect("edge belongs to the checked joint ranking");
            let binding = relation
                .bindings
                .edges
                .iter()
                .find(|binding| binding.edge == edge)
                .unwrap();
            match (&evidence.goal, binding.comparison) {
                (Proposition::LessThan(_, _), TerminalNaturalRankComparison::Strict) => strict += 1,
                (Proposition::LessOrEqual(_, _), TerminalNaturalRankComparison::Preserving) => {
                    preserving += 1
                }
                mismatch => panic!("published edge disagrees with its proof: {mismatch:?}"),
            }
        }
    }
    assert_eq!(
        activity.started(),
        searches_before_replay,
        "replay searched for new evidence"
    );
    assert!(
        strict > 0 && preserving > 0,
        "the parser must both hand off and consume"
    );
    let stalled = parser.replace("bytes[cursor + 1..]", "bytes[cursor..]");
    let failures = unproved(&stalled);
    assert!(!failures.is_empty());
    for failure in &failures {
        assert_no_descent(std::slice::from_ref(failure));
        assert!(
            failure.detail.contains("complete cycle of such transfers"),
            "{failure:?}"
        );
    }
}

#[test]
fn one_authored_measure_can_decrease_inside_the_helper() {
    let program = r#"
        machine count(remaining: u64) -> u64
        requires remaining > 0u64
        terminates by remaining
        {
            transition remaining > 1u64 {
                true -> step(remaining),
                false -> 0u64
            }
            machine step(remaining: u64) -> u64
            requires remaining > 1u64
            {
                count(remaining - 1u64)
            }
        }
    "#;
    accepted(program);
    assert_unchanged_measure_refuses(&program.replace("remaining - 1u64", "remaining"));
}

#[test]
fn a_declared_measure_reaches_helpers_before_a_returned_budget() {
    let program = r#"
        data Budget { remaining: u64; }
        machine reduced(remaining: u64) -> Budget {
            Budget { remaining: remaining }
        }
        machine count(remaining: u64) -> u64
        requires remaining > 0u64
        terminates by remaining
        {
            transition remaining > 1u64 {
                true -> prepare(remaining),
                false -> 0u64
            }
            machine prepare(remaining: u64) -> u64
            requires remaining > 1u64
            {
                let returned: Budget = reduced(remaining - 1u64);
                resume(remaining, returned.remaining)
            }
            machine resume(original: u64, left: u64) -> u64
            requires original > 1u64
            {
                transition left > 0u64 && left < original {
                    true -> count(left),
                    false -> 0u64
                }
            }
        }
    "#;
    accepted(program);
    let failures = unproved(&program.replace("left < original", "left <= original"));
    assert!(!failures.is_empty());
    for failure in &failures {
        assert_no_descent(std::slice::from_ref(failure));
    }
}

#[test]
fn one_authored_measure_follows_actual_bindings_through_owned_record_helpers() {
    // The helpers permute the scalar positions while carrying the same owned
    // record. Only the cycle root chooses a measure; its exact call bindings
    // determine the helper observations, and every edge still owes proof.
    let program = r#"
        data Packet { value: u64; }
        machine count(remaining: u64, spare: u64, payload: Packet) -> Packet
        terminates by remaining
        {
            transition remaining > 0 {
                true -> keep(payload, spare, remaining - 1),
                false -> payload
            }
            machine keep(payload: Packet, spare: u64, next: u64) -> Packet {
                again(spare, next, payload)
            }
            machine again(spare: u64, next: u64, payload: Packet) -> Packet {
                count(next, spare, payload)
            }
        }
    "#;
    let typed = crate::tests::rankings::typed_with_ranking_catalog(program);
    let result = crate::tests::entryless::judged_typed_result(&typed, false);
    let Ok(RouteVerdict::Accepted(checked)) = result else {
        panic!("the owned-record helper positive must be accepted: {result:?}");
    };
    assert!(
        checked
            .elaboration
            .module
            .machines
            .iter()
            .any(|machine| machine.ranked_scc.is_some())
    );
    assert!(
        checked
            .elaboration
            .module
            .machines
            .iter()
            .all(|machine| machine.contract.termination
                == semantic_vocabulary::Termination::Terminates),
        "ranked machines without `terminates?` publish termination by default"
    );
    let unchanged = program.replace("remaining - 1", "remaining");
    assert_unchanged_measure_refuses(&unchanged);
    let wrong_input = program.replace("count(next, spare, payload)", "count(spare, next, payload)");
    let failures = unproved(&wrong_input);
    assert!(!failures.is_empty());
    for failure in &failures {
        assert_no_descent(std::slice::from_ref(failure));
    }

    // Two different call occurrences share a helper. Choosing one candidate
    // measure never excuses proving the other arrival's actual binding.
    let joined = program.replace(
        "count(next, spare, payload)",
        "transition payload.value == 0 { true -> count(next, spare, payload), false -> count(next, spare, payload) }",
    );
    accepted(&joined);
    let wrong_arrival = joined.replace(
        "false -> count(next, spare, payload)",
        "false -> count(spare, next, payload)",
    );
    let failures = unproved(&wrong_arrival);
    assert!(!failures.is_empty());
    for failure in &failures {
        assert_no_descent(std::slice::from_ref(failure));
    }

    // CAbi's represented-field helper completes through a value-position
    // match. Both scalar and case selectors must forward their chosen arm
    // without leaving a value continuation after the recursive transfer.
    let scalar_match = program.replace(
        "count(next, spare, payload)",
        "match payload.value == 0 { true -> count(next, spare, payload), false -> count(next, spare, payload) }",
    );
    accepted(&scalar_match);
    let case_match = program.replace(
        "data Packet { value: u64; }",
        "data Choice { case Left; case Right; } data Packet { value: u64; choice: Choice; }",
    ).replace(
        "count(next, spare, payload)",
        "match payload.choice { Choice::Left -> count(next, spare, payload), Choice::Right -> count(next, spare, payload) }",
    );
    accepted(&case_match);
    let wrong_case = case_match.replace(
        "Choice::Right -> count(next, spare, payload)",
        "Choice::Right -> count(spare, next, payload)",
    );
    let failures = unproved(&wrong_case);
    assert!(!failures.is_empty());
    for failure in &failures {
        assert_no_descent(std::slice::from_ref(failure));
    }
}

/// The lowered loop with one field of its ranking changed.
fn tampered(change: impl FnOnce(&mut terminal_psi::TerminalNaturalCycle)) -> Refusal {
    let mut elaboration = lower_ranked(less_one(), witnessed(0));
    let Some(TerminalRankedScc::Natural(cycles)) = &mut elaboration.module.machines[0].ranked_scc
    else {
        panic!("the loop is ranked");
    };
    change(&mut cycles[0]);
    discharge(&mut elaboration, &mut crate::ProofSearchActivity::default()).unwrap_err()
}

#[test]
fn a_ranking_that_is_not_the_graphs_own_refuses_the_machine() {
    // A jump back that only claims to keep the rank leaves the loop with no
    // strict descent on its one cycle, whatever the comparisons prove.
    let preserved = tampered(|cycle| {
        for edge in &mut cycle.edges {
            edge.comparison = TerminalNaturalRankComparison::Preserving;
        }
    });
    assert_eq!(preserved.reason, RefusalReason::ForeignIdentity);
    assert!(
        preserved.detail == "removing strict rank edges leaves a control cycle",
        "{preserved:?}"
    );
    // An edge claim that is missing.
    let missing = tampered(|cycle| {
        cycle.edges.pop();
    });
    assert_eq!(missing.reason, RefusalReason::ForeignIdentity);
    // A successor rank that is not what the jump back passes: the head's
    // own parameter in place of the call's argument.
    let substituted = tampered(|cycle| {
        let strict = |edge: &terminal_psi::TerminalNaturalRankEdge| {
            edge.comparison == TerminalNaturalRankComparison::Strict
        };
        let kept = cycle.edges.iter().find(|edge| !strict(edge)).unwrap();
        let kept = kept.successor_ranks;
        let back = cycle.edges.iter_mut().find(|edge| strict(edge)).unwrap();
        back.successor_ranks = kept;
    });
    assert_eq!(substituted.reason, RefusalReason::ForeignIdentity);
    assert!(
        substituted.detail.contains("successor rank"),
        "{substituted:?}"
    );
}

#[test]
fn a_terminating_machine_with_an_unranked_cycle_is_refused() {
    // The loop lowered with no clause is a productive cycle that owes no
    // rank. The same graph under a contract that publishes `Terminates`
    // has nothing that shows it ends.
    assert!(
        discharge(
            &mut lower_ranked(less_one(), None),
            &mut crate::ProofSearchActivity::default()
        )
        .is_ok()
    );
    let mut elaboration = lower_ranked(less_one(), None);
    elaboration.module.machines[0].contract.termination =
        semantic_vocabulary::Termination::Terminates;
    let refusal =
        discharge(&mut elaboration, &mut crate::ProofSearchActivity::default()).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::Unsupported);
    assert_eq!(
        refusal.detail,
        "contract termination promise over an unranked cycle"
    );
}

#[test]
fn a_ranked_formal_keeps_its_selected_field_type_bounds() {
    // Each iteration reads a different field occurrence. The declaration
    // bounds its alignment, without equating the contents of either element.
    const SOURCE: &str = r#"
data Field requires align >= 1, align <= 16 {
    align: u64;
    other: u64;
}
data Schema { fields: [Field; 2]; }
data Plan { align: u64; }

machine bounded(align: u64) -> u64
requires align >= 1 && align <= 16 { align }

machine first(schema: Schema, plan: Plan, index: u64, remaining: u64) -> Plan
requires index < 2 && remaining >= 1 && remaining <= 3
terminates by remaining {
    transition remaining > 1 {
        true -> later(schema, plan, index, remaining - 1),
        false -> plan
    }
    machine later(schema: Schema, plan: Plan, index: u64, remaining: u64) -> Plan
    requires index < 2 && remaining >= 1 && remaining <= 2
    terminates by remaining {
        mutable updated_plan: Plan = plan;
        updated_plan.align = bounded(schema.fields[index].align);
        transition index < 1 {
            true -> first(schema, updated_plan, index + 1, remaining),
            false -> updated_plan
        }
    }
}
"#;

    accepted(SOURCE);
    accepted(&SOURCE.replace("schema.fields[index]", "schema.fields[0]"));

    // The same read of an unconstrained sibling must not gain the bound.
    let sibling = SOURCE.replace(
        "bounded(schema.fields[index].align)",
        "bounded(schema.fields[index].other)",
    );
    let obligations = unproved(&sibling);
    assert!(
        obligations.iter().any(
            |row| matches!(row.kind, ObligationKind::CallRequirement { .. })
                && row
                    .statement
                    .contains("cannot prove requires contract for call bounded")
        ),
        "{obligations:?}"
    );
}

const CONJOINED_GUARD: &str = r#"
machine first(index: u64, remaining: u64, alignment: u64) -> u64
requires index <= 32 && remaining >= 1 && remaining <= 33 && alignment >= 1 && alignment <= 16
terminates by remaining {
    transition index < 32 && remaining > 1 {
        true -> later(index, remaining - 1, alignment),
        false -> alignment
    }
}
machine later(index: u64, remaining: u64, alignment: u64) -> u64
requires index < 32 && remaining >= 1 && remaining <= 32 && alignment >= 1 && alignment <= 16
terminates by remaining {
    first(index + 1, remaining, alignment)
}
"#;

#[test]
fn a_ranked_arrival_keeps_its_conjoined_guard() {
    accepted(CONJOINED_GUARD);
    let acyclic = CONJOINED_GUARD
        .replace("terminates by remaining", "")
        .replace("first(index + 1, remaining, alignment)", "alignment");
    accepted(&acyclic);

    // Each comparison is needed at the arrival. With index 32 or remaining
    // 1, the corresponding weaker guard would transfer an out-of-range value.
    for (strict, weak) in [
        ("transition index < 32", "transition index <= 32"),
        ("remaining > 1", "remaining > 0"),
    ] {
        let obligations = unproved(&CONJOINED_GUARD.replacen(strict, weak, 1));
        assert!(
            obligations.iter().any(|row| matches!(
                row.kind,
                ObligationKind::ArrivalInvariant { .. }
            ) && row.statement.contains("call later from first")),
            "{obligations:?}"
        );
    }
}

#[test]
fn a_ranked_arrival_uses_only_the_current_iterations_guard() {
    // With index 31 and remaining 3, the first visit takes the checked arm.
    // `later` advances to index 32 with remaining 2. The next visit can
    // reach `retry`, whose guard permits that index without checking it.
    let source = CONJOINED_GUARD.replace(
        "false -> alignment",
        "false -> retry(index, remaining, alignment)",
    );
    let source = format!(
        "{source}{}",
        r#"
machine retry(index: u64, remaining: u64, alignment: u64) -> u64
requires index <= 32 && remaining >= 1 && remaining <= 33 && alignment >= 1 && alignment <= 16
terminates by remaining {
    transition remaining > 1 {
        true -> later(index, remaining - 1, alignment),
        false -> alignment
    }
}
"#
    );
    let obligations = unproved(&source);
    assert!(
        obligations.iter().any(
            |row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. })
                && row.statement.contains("call later from retry")
        ),
        "{obligations:?}"
    );
}

fn judged_with_publication(
    text: &str,
    publication: terminal_codec::TerminalPublication,
) -> Result<RouteVerdict, crate::CompilationRefusal> {
    let typed = crate::tests::rankings::typed_with_ranking_catalog(text);
    let prepared = crate::prepare_fixture(typed);
    let compilation = crate::lowering::prepare_compilation(
        &prepared,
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
        publication,
    )
    .expect("fixture must prepare for checking");
    crate::tests::entryless::whole_subject_result(crate::judge_compilation(compilation.program))
}

#[test]
fn ranked_loop_result_contracts_check_scalar_and_record_ensures() {
    let scalar_ensures = r#"
machine clamp_down(remaining: u64, acc: u64, limit: u64) -> u64
requires remaining <= 1000u64 && acc <= limit && limit <= 1000u64
ensures result <= limit
terminates by remaining
{
    transition remaining > 0u64 {
        true -> clamp_down(remaining - 1u64, acc, limit),
        false -> acc
    }
}
"#;
    accepted(scalar_ensures);
    let bad_scalar = scalar_ensures.replace("ensures result <= limit", "ensures result < limit");
    let obligations = unproved(&bad_scalar);
    assert!(
        obligations
            .iter()
            .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. })),
        "{obligations:?}"
    );

    let record_ensures = r#"
data Tally { total: u64; }
machine count_record(remaining: u64, total: u64, limit: u64) -> Tally
requires remaining <= 100u64 && total <= limit && limit <= 1000u64
ensures result.total <= limit
terminates by remaining
{
    transition remaining > 0u64 {
        true -> count_record(remaining - 1u64, total, limit),
        false -> Tally { total: total }
    }
}
"#;
    accepted(record_ensures);
    let bad_record = record_ensures.replace(
        "ensures result.total <= limit",
        "ensures result.total < limit",
    );
    let obligations = unproved(&bad_record);
    assert!(
        obligations
            .iter()
            .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. })),
        "{obligations:?}"
    );
}

#[test]
fn erased_formals_and_locals_are_checked_across_call_cycles() {
    let erased_formal = r#"
machine bounded_loop(remaining: u64, cap [erased]: u64) -> u64
requires remaining <= cap
terminates by remaining
{
    transition remaining > 0u64 {
        true -> bounded_loop(remaining - 1u64, cap),
        false -> 0u64
    }
}
"#;
    accepted(erased_formal);

    // Passing a smaller erased cap breaks `requires remaining <= cap` on the backedge.
    let bad_erased_formal = erased_formal.replace(
        "bounded_loop(remaining - 1u64, cap)",
        "bounded_loop(remaining - 1u64, 0u64)",
    );
    let obligations = unproved(&bad_erased_formal);
    assert!(
        obligations
            .iter()
            .any(|row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. })),
        "{obligations:?}"
    );

    let erased_local = r#"
machine witnessed_loop(remaining: u64) -> u64
terminates by remaining
{
    let snapshot [erased]: u64 = remaining;
    transition remaining > 0u64 {
        true -> witnessed_loop(remaining - 1u64),
        false -> 0u64
    }
}
"#;
    accepted(erased_local);
}

#[test]
fn ranked_loops_check_borrowed_scalar_and_mutable_record_storage() {
    let borrowed_scalar = r#"
machine step_borrowed(remaining: @u64) -> u64
terminates by $remaining -> |nat|::Nat::Descending
{
    transition $remaining > 0u64 {
        true -> {
            let next: u64 = $remaining - 1u64;
            step_borrowed(@next)
        },
        false -> 0u64
    }
}
"#;
    accepted(borrowed_scalar);
    let stalled_borrowed = borrowed_scalar.replace(
        "let next: u64 = $remaining - 1u64;",
        "let next: u64 = $remaining;",
    );
    assert_unchanged_measure_refuses(&stalled_borrowed);

    let mutable_record = r#"
data Counter { hits: u64; }
machine bump_loop(remaining: u64, counter: @mutable Counter) -> u64
requires remaining <= 100u64 && counter.hits <= 1000u64
terminates by remaining
{
    transition remaining > 0u64 {
        true -> {
            counter.hits = counter.hits;
            bump_loop(remaining - 1u64, counter)
        },
        false -> counter.hits
    }
}
"#;
    accepted(mutable_record);
    let stalled_record = mutable_record.replace(
        "bump_loop(remaining - 1u64, counter)",
        "bump_loop(remaining, counter)",
    );
    assert_unchanged_measure_refuses(&stalled_record);
}

#[test]
fn ranked_non_tail_recursion_is_checked_for_compile_time_and_refused_for_runtime() {
    let factorial = r#"
machine fact(n: u64) -> u64
requires n <= 12u64
terminates by n
{
    transition n == 0u64 {
        true -> 1u64,
        false -> {
            let sub: u64 = fact(n - 1u64);
            n *% sub
        }
    }
}
"#;
    // Compile-time evaluation admits ranked non-tail recursion.
    let comptime =
        judged_with_publication(factorial, terminal_codec::TerminalPublication::Invocation);
    assert!(
        matches!(comptime, Ok(RouteVerdict::Accepted(_))),
        "ranked non-tail recursion must be accepted for compile-time evaluation: {comptime:?}"
    );

    // Non-decreasing non-tail recursion is rejected even during compile-time evaluation.
    let non_decreasing = factorial.replace("fact(n - 1u64)", "fact(n)");
    let rejected = judged_with_publication(
        &non_decreasing,
        terminal_codec::TerminalPublication::Invocation,
    );
    assert!(
        matches!(rejected, Ok(RouteVerdict::Rejected { ref unproved, .. })
            if unproved.iter().any(|row| row.statement.contains("cannot prove the `terminates by` measure decreases at this call"))),
        "non-decreasing non-tail recursion must reject: {rejected:?}"
    );

    // Unranked non-tail recursion is refused even during compile-time evaluation.
    let unranked = factorial.replace("terminates by n", "terminates?");
    let refused_unranked =
        judged_with_publication(&unranked, terminal_codec::TerminalPublication::Invocation);
    assert!(
        matches!(refused_unranked, Ok(RouteVerdict::FallBack(ref refusal))
            if refusal.detail.contains("unranked recursion outside a terminal position")),
        "unranked non-tail recursion must refuse: {refused_unranked:?}"
    );

    // Runtime lowering remains strictly tail-only.
    let runtime = judged_with_publication(factorial, terminal_codec::TerminalPublication::Portable);
    assert!(
        matches!(runtime, Ok(RouteVerdict::FallBack(ref refusal))
            if refusal.detail.contains("recursion outside a terminal position")),
        "runtime lowering must refuse non-tail recursion: {runtime:?}"
    );
}

#[test]
fn a_final_unit_call_statement_is_a_runtime_tail_call() {
    // `step` ends with the Unit call `countdown(value - 1);`: nothing runs
    // after it, so the cycle is tail recursion and lowers to a loop at
    // runtime (`wiki/spec/language/termination.md`, "Calls and productive
    // loops").
    let unit_cycle = r#"
machine countdown(value: u64) terminates by value -> |nat|::Nat::Descending {
    transition value > 0u64 { true -> step(value), false -> done() }
}
machine step(value: u64) requires value > 0u64 terminates by value -> |nat|::Nat::Descending {
    countdown(value - 1u64);
}
machine done() {}
"#;
    let runtime =
        judged_with_publication(unit_cycle, terminal_codec::TerminalPublication::Portable);
    assert!(
        matches!(runtime, Ok(RouteVerdict::Accepted(_))),
        "a final Unit call must lower as a tail call: {runtime:?}"
    );

    // A statement after the call makes it non-tail recursion, which runtime
    // lowering still refuses.
    let followed = unit_cycle.replace(
        "countdown(value - 1u64);",
        "countdown(value - 1u64);\n    done();",
    );
    let refused = judged_with_publication(&followed, terminal_codec::TerminalPublication::Portable);
    assert!(
        matches!(refused, Ok(RouteVerdict::FallBack(ref refusal))
            if refusal.detail.contains("recursion outside a terminal position")),
        "a call followed by another statement is not a tail call: {refused:?}"
    );
}
