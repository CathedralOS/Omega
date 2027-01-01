// Verifies join predicate inference, budget fitting, weakening retries, and end-to-end arrival checking.

use super::scope::{joined_predicate, rename};
use super::*;
use semantic_vocabulary::{ScalarTerm, ScalarType};
use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};

#[test]
fn inferred_join_append_distinguishes_an_explicit_truth_from_no_row() {
    let mut tables = MachineTables::default();
    let target = BlockId::new(1).unwrap();
    let mut predicates = BlockPredicates::new(1, &mut tables);
    assert_eq!(predicates.row(target), None);
    assert!(!predicates.can_weaken(&tables, target));

    let inferred = tables.propositions.intern(Proposition::Equal(
        ScalarTerm::Boolean(true),
        ScalarTerm::Boolean(true),
    ));
    let row = predicates.append(&mut tables, target, inferred);
    assert_eq!(predicates.row(target), Some(row));
    assert!(predicates.can_weaken(&tables, target));

    tables.knowledge.get_mut(row).unwrap().proposition = predicates.truth;
    assert_eq!(predicates.row(target), Some(row));
    assert!(!predicates.can_weaken(&tables, target));
}

#[test]
fn declared_join_uses_first_matching_rows_and_keeps_its_required_predicate() {
    let target = BlockId::new(1).unwrap();
    let machine = MachineId::new(2).unwrap();
    let authored = |machine, predicate| terminal_psi::ScalarBlockInvariant {
        machine,
        header: target,
        predicate,
        arrivals: Vec::new(),
    };
    let invariants = [
        authored(MachineId::new(1).unwrap(), Proposition::Falsehood),
        authored(machine, Proposition::Truth),
        authored(machine, Proposition::Falsehood),
    ];
    let mut tables = MachineTables::default();
    let required = tables.propositions.intern(Proposition::Truth);
    let alternative = tables.propositions.intern(Proposition::Falsehood);
    let push = |tables: &mut MachineTables, proposition| {
        tables
            .knowledge
            .push(terminal_check_tables::values::KnowledgeRow {
                proposition,
                available_from: ProgramPoint::BlockEntry(target),
                justification: terminal_check_tables::values::Justification::BlockInvariant {
                    block: target,
                },
                premises: Vec::new(),
            })
    };
    let first = push(&mut tables, required);
    let duplicate = push(&mut tables, alternative);
    let mut predicates = BlockPredicates::new(1, &mut tables);
    for invariant in invariants.iter().filter(|row| row.machine == machine) {
        predicates.record_authored(invariant);
    }
    predicates.record_required(target, required);
    predicates.record_required(target, alternative);
    assert_eq!(predicates.row(target), Some(first));
    assert_eq!(predicates.authored(target), Some(&invariants[1]));
    assert!(!predicates.can_weaken(&tables, target));

    tables.knowledge.get_mut(first).unwrap().proposition = alternative;
    assert!(predicates.can_weaken(&tables, target));
    tables.knowledge.get_mut(first).unwrap().proposition = predicates.required(target);
    assert!(!predicates.can_weaken(&tables, target));
    assert_eq!(
        tables.knowledge.get(duplicate).unwrap().proposition,
        alternative
    );
}

#[test]
fn restored_join_registers_rows_and_reinterns_required_predicates() {
    let target = BlockId::new(1).unwrap();
    let declared = Proposition::Equal(ScalarTerm::Boolean(true), ScalarTerm::Boolean(true));
    let mut prior = MachineTables::default();
    let mut predicates = BlockPredicates::new(1, &mut prior);
    let required = prior.propositions.intern_ref(&declared);
    predicates.record_required(target, required);
    let strengthened = Proposition::Conjunction(vec![declared.clone(), Proposition::Truth]);
    let current = prior.propositions.intern_ref(&strengthened);
    let row = predicates.append(&mut prior, target, current);
    let restored = CheckedJoinFacts {
        unreached: Vec::new(),
        premises: Vec::new(),
        additions: vec![(
            prior.knowledge.get(row).unwrap().clone(),
            strengthened.clone(),
        )],
        declared: predicates.declarations(&prior),
        weakened: Vec::new(),
        verdicts: None,
    };

    let mut tables = MachineTables::default();
    tables.knowledge.share_body();
    tables.propositions.intern(Proposition::Falsehood);
    let mut predicates = BlockPredicates::new(1, &mut tables);
    assert!(!restored.restore(&mut tables, &[ValueId::new(1).unwrap()], &mut predicates));
    assert_eq!(predicates.row(target), None);

    assert!(restored.restore(&mut tables, &[], &mut predicates));
    let restored_row = tables
        .knowledge
        .get(predicates.row(target).unwrap())
        .unwrap();
    assert_ne!(restored_row.proposition, current);
    assert_eq!(
        tables.propositions.get(restored_row.proposition),
        Some(strengthened)
    );
    assert_ne!(predicates.required(target), required);
    assert_eq!(
        tables.propositions.get(predicates.required(target)),
        Some(declared)
    );
    assert!(predicates.can_weaken(&tables, target));
}

#[test]
fn join_factors_nested_conjuncts_and_keeps_alternatives_intact() {
    use Proposition::{Conjunction as And, Disjunction as Or, Implication};
    let atom = |n| Proposition::Atom(semantic_vocabulary::PropositionId::new(n).unwrap());
    let either = Or(vec![atom(1), atom(2)]);
    let implies = Implication {
        premise: Box::new(atom(3)),
        conclusion: Box::new(atom(4)),
    };
    let common = vec![either.clone(), implies.clone()];
    let prefix = connective(common.clone(), true);
    let left = And(vec![either.clone(), And(vec![implies.clone(), atom(5)])]);
    let right = And(vec![implies, either, atom(6)]);
    let mut expected = common;
    expected.push(Or(vec![atom(5), atom(6)]));
    assert_eq!(
        joined_predicate(vec![left.clone(), right.clone()]),
        connective(expected, true)
    );
    assert_eq!(joined_predicate(vec![left, right, prefix.clone()]), prefix);
    let disjoint = vec![Or(vec![atom(1), atom(2)]), And(vec![atom(1), atom(3)])];
    assert_eq!(
        joined_predicate(disjoint.clone()),
        connective(disjoint, false)
    );
}

#[test]
fn retained_connectives_store_their_distinct_operands() {
    let first = Proposition::Equal(ScalarTerm::Boolean(false), ScalarTerm::Boolean(true));
    let second = Proposition::Equal(ScalarTerm::Boolean(true), ScalarTerm::Boolean(false));
    for conjunction in [true, false] {
        let unit = if conjunction {
            Proposition::Truth
        } else {
            Proposition::Falsehood
        };
        let candidates = [second.clone(), unit, first.clone(), second.clone()];
        let parts = candidates.iter().cycle().take(4096).cloned().collect();
        let mut result = connective(parts, conjunction);
        let retained = match (conjunction, &mut result) {
            (true, Proposition::Conjunction(parts)) | (false, Proposition::Disjunction(parts)) => {
                std::mem::take(parts)
            }
            _ => panic!("two distinct operands must retain their connective"),
        };
        assert_eq!(retained, [first.clone(), second.clone()]);
        assert!(retained.capacity() <= 2 * retained.len());
    }
}

#[test]
fn structural_only_join_snapshots_keep_every_distinct_arrival() {
    fn judged(text: &str) -> Vec<crate::RouteVerdict> {
        let mut sources = crate::source_inputs::SourceMap::default();
        let source = sources
            .add_checked_instance(
                "package/main.omg".into(),
                text.to_owned(),
                "package".into(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
        let mut request = crate::resolution::ResolutionRequest::new(syntax);
        request.sources = Some(std::sync::Arc::new(sources));
        let elaboration = crate::lower_request_via_side_tables(request)
            .expect("fixture must lower to checker input");
        let verdicts = crate::judge_compilation(TerminalCompilation::Prepared(
            PreparedCompilation::new(RootPurpose::Execution, elaboration),
        ));
        assert!(!verdicts.is_empty(), "the real source must be checked");
        verdicts.into_iter().map(Result::unwrap).collect()
    }
    let source = r#"
            data Cell [copy] requires value <= 2u8 { value: u8; }
            public machine main(flag: bool8) -> u8
            ensures result == 1u8 || result == 2u8 {
                let cell: Cell = match flag {
                    true -> Cell { value: 1u8 },
                    false -> Cell { value: 2u8 }
                };
                cell.value
            }
        "#;
    let positive = judged(source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "{positive:?}"
    );
    let changed = source.replace("result == 1u8 || result == 2u8", "result == 1u8");
    assert_ne!(source, changed);
    let negative = judged(&changed);
    let mut guarantee_refused = false;
    for verdict in negative {
        match verdict {
            crate::RouteVerdict::Accepted(_) => {}
            crate::RouteVerdict::Rejected {
                violations,
                unproved,
                unestablished,
                conflicts,
                exceeded,
            } => {
                assert!(
                    violations.is_empty()
                        && unestablished.is_empty()
                        && conflicts.is_empty()
                        && exceeded.is_empty(),
                    "the twin must fail only its actual result guarantee"
                );
                assert!(!unproved.is_empty());
                assert!(
                    unproved.iter().all(|failure| matches!(
                        failure.kind,
                        ObligationKind::NormalGuarantee { .. }
                            | ObligationKind::PublishedGuarantee { .. }
                    )),
                    "an unrelated proof refusal is not the intended twin: {unproved:?}"
                );
                guarantee_refused = true;
            }
            other @ crate::RouteVerdict::Incomplete(_)
            | other @ crate::RouteVerdict::Unsupported(_)
            | other @ crate::RouteVerdict::Laws(_)
            | other @ crate::RouteVerdict::UnprovedLaws(_) => {
                panic!("an unserved or malformed program is not the twin: {other:?}")
            }
        }
    }
    assert!(guarantee_refused, "both real arrivals must remain possible");
}

#[test]
fn structural_join_snapshots_preserve_branch_local_call_postconditions() {
    fn judged(text: &str) -> Vec<crate::RouteVerdict> {
        let mut sources = crate::source_inputs::SourceMap::default();
        let source = sources
            .add_checked_instance(
                "package/main.omg".into(),
                text.to_owned(),
                "package".into(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
        let mut request = crate::resolution::ResolutionRequest::new(syntax);
        request.sources = Some(std::sync::Arc::new(sources));
        let elaboration = crate::lower_request_via_side_tables(request)
            .expect("fixture must lower to checker input");
        crate::judge_compilation(TerminalCompilation::Prepared(PreparedCompilation::new(
            RootPurpose::Execution,
            elaboration,
        )))
        .into_iter()
        .map(Result::unwrap)
        .collect()
    }
    let source = r#"
            data Carrier [copy] { total: u64; tag: u64; }
            public machine reading(x: u64) -> u64 ensures result >= 1000u64 {
                transition x >= 1000u64 { true -> x, false -> 1000u64 }
            }
            public machine main(flag: bool8, x: u64) -> u64 {
                let carrier: Carrier = match flag {
                    true -> Carrier { total: reading(x), tag: 17u64 },
                    false -> Carrier { total: reading(x), tag: 29u64 }
                };
                carrier.total - 1000u64
            }
        "#;
    let positive = judged(source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "{positive:?}"
    );
    let weak = source.replace(
            "ensures result >= 1000u64 {\n                transition x >= 1000u64 { true -> x, false -> 1000u64 }",
            "ensures result >= 999u64 {\n                transition x >= 999u64 { true -> x, false -> 999u64 }",
        );
    assert_ne!(weak, source);
    let negative = judged(&weak);
    assert!(
            negative
                .iter()
                .any(|verdict| matches!(verdict, crate::RouteVerdict::Rejected { unproved, .. } if !unproved.is_empty())),
            "weak postcondition must not prove subtraction without underflow: {negative:?}"
        );
}

#[test]
fn renaming_preserves_local_storage_subjects_and_swaps_values_simultaneously() {
    let from = ValueId::new(1).unwrap();
    let to = ValueId::new(2).unwrap();
    let root = semantic_vocabulary::PlaceId::new(7).unwrap();
    let integer =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap();
    let extent = ScalarTerm::ViewExtent {
        root,
        path: Vec::new(),
        scalar_type: integer,
    };
    let membership = Proposition::StructuralCaseMembership {
        subject: semantic_vocabulary::StructuralCaseSubject::new(root, Vec::new()),
        case: semantic_vocabulary::StructuralCaseId::new(3).unwrap(),
    };
    let predicate = Proposition::Conjunction(vec![
        Proposition::LessThan(
            ScalarTerm::value(from, ScalarType::Integer(integer)),
            extent.clone(),
        ),
        Proposition::Equal(
            ScalarTerm::value(to, ScalarType::Integer(integer)),
            ScalarTerm::value(from, ScalarType::Integer(integer)),
        ),
        membership.clone(),
    ]);
    let mut renaming = super::scope::Renaming::default();
    renaming.reset(2, [(from, to), (to, from)]).unwrap();
    let renamed = rename(predicate.clone(), |value| renaming.target(value)).unwrap();
    assert_eq!(
        renamed,
        Proposition::Conjunction(vec![
            Proposition::LessThan(ScalarTerm::value(to, ScalarType::Integer(integer)), extent),
            Proposition::Equal(
                ScalarTerm::value(from, ScalarType::Integer(integer)),
                ScalarTerm::value(to, ScalarType::Integer(integer))
            ),
            membership,
        ])
    );
}

#[test]
fn parallel_fit_preserves_the_ordered_budget_across_competing_choices() {
    let choice = |start: u64, width: u64| {
        Proposition::Disjunction(
            (start..start + width)
                .map(|raw| Proposition::Atom(semantic_vocabulary::PropositionId::new(raw).unwrap()))
                .collect(),
        )
    };
    let mut choices = vec![choice(1, 2000), choice(3000, 1200), choice(5000, 1200)];
    for offset in 0..10 {
        choices.push(choice(7000 + offset * 500, 450));
    }
    let input = Proposition::Conjunction(choices);
    let fit = |workers| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| super::inference::fit_inferred_predicate(None, input.clone()))
    };
    let expected = connective(
        vec![choice(1, 2000), choice(3000, 1200), choice(7000, 450)],
        true,
    );
    assert_eq!(fit(1), expected);
    assert_eq!(fit(4), expected);
}

#[test]
fn fit_inferred_predicate_drops_oversized_disjunction_and_keeps_common_facts() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_ty = ScalarType::Integer(integer);
    let value = ScalarTerm::value(ValueId::new(1).unwrap(), u64_ty);
    let lit = |n: u128| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();

    let common_low = Proposition::LessOrEqual(lit(0), value.clone());
    let common_high = Proposition::LessThan(value.clone(), lit(64));
    // Build a disjunction that exceeds `PredicateBudget` (`NODE_LIMIT = 4096`).
    let arms: Vec<Proposition> = (0..1500u128)
        .map(|n| Proposition::Equal(value.clone(), lit(n)))
        .collect();
    let oversized_disjunction = Proposition::Disjunction(arms);
    assert!(
        proof_admission::check_predicate_evaluation_size(std::iter::once(&oversized_disjunction))
            .is_err()
    );

    let inferred = Proposition::Conjunction(vec![
        common_low.clone(),
        oversized_disjunction.clone(),
        common_high.clone(),
    ]);
    let fitted = super::inference::fit_inferred_predicate(None, inferred);
    assert!(
        proof_admission::check_predicate_evaluation_size(std::iter::once(&fitted)).is_ok(),
        "fitted inferred join predicate must stay within kernel budget"
    );
    assert_eq!(
        fitted,
        connective(vec![common_low.clone(), common_high.clone()], true)
    );

    // When strengthening a declared invariant, the declared invariant stays
    // intact and only the fitting inferred conjuncts are added.
    let declared = Proposition::LessOrEqual(value, lit(100));
    let inferred_with_base = Proposition::Conjunction(vec![
        common_low.clone(),
        oversized_disjunction,
        common_high.clone(),
    ]);
    let fitted_for_declared =
        super::inference::fit_inferred_predicate(Some(&declared), inferred_with_base);
    assert_eq!(
        fitted_for_declared,
        connective(vec![common_low, common_high], true)
    );
    let strengthened = connective(vec![declared, fitted_for_declared], true);
    assert!(
        proof_admission::check_predicate_evaluation_size(std::iter::once(&strengthened)).is_ok()
    );
}

#[test]
fn arrival_retry_only_weakens_inferred_choices() {
    use super::{checking::direct_arrival_fallback, scope::connective};

    let fact = |n| {
        Proposition::Equal(
            ScalarTerm::value(
                ValueId::new(n).unwrap(),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(true),
        )
    };
    let indexed = connective(vec![fact(3), fact(4)], false);
    let branch = connective(vec![fact(2), indexed], true);
    let required = connective(vec![fact(1), branch], false);
    let current = connective(vec![required.clone(), fact(5)], true);

    // Inference can forget the indexed split while retaining both paths.
    let expected = connective(
        vec![connective(vec![fact(1), fact(2)], false), fact(5)],
        true,
    );
    assert_eq!(
        direct_arrival_fallback(&current, &Proposition::Truth),
        Some(expected.clone())
    );
    assert_eq!(
        direct_arrival_fallback(&expected, &Proposition::Truth),
        None
    );

    // When the choice is declared it survives even the last retry. Adding
    // a weaker copy beside it would undo the identity-only fallback.
    assert_eq!(direct_arrival_fallback(&current, &required), None);
}

#[test]
fn connective_flattens_nested_connectives_and_bounds_chained_joins() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_ty = ScalarType::Integer(integer);
    let value = |n| ScalarTerm::value(ValueId::new(n).unwrap(), u64_ty);
    let lit = |n: u128| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();

    // Deeply nested same-kind connectives flatten into one level and deduplicate
    // identical operands across levels.
    let mut chained = Proposition::Equal(value(1), lit(0));
    for step in 1..=60u64 {
        let prev = chained.clone();
        let next_fact = Proposition::LessOrEqual(lit(0), value(step));
        chained = connective(vec![prev.clone(), chained, next_fact], true);
    }
    match &chained {
        Proposition::Conjunction(parts) => {
            assert_eq!(
                parts.len(),
                61,
                "chained joins must grow linearly, not exponentially"
            );
            assert!(
                parts
                    .iter()
                    .all(|part| !matches!(part, Proposition::Conjunction(_))),
                "flattened conjunction must not retain nested conjunctions"
            );
        }
        other @ Proposition::Truth
        | other @ Proposition::Falsehood
        | other @ Proposition::Atom(_)
        | other @ Proposition::CpuSupports(_)
        | other @ Proposition::Equal(..)
        | other @ Proposition::LessThan(..)
        | other @ Proposition::LessOrEqual(..)
        | other @ Proposition::IntegerMathEqual(..)
        | other @ Proposition::IntegerMathLessThan(..)
        | other @ Proposition::IntegerMathLessOrEqual(..)
        | other @ Proposition::IeeeFloatComparison { .. }
        | other @ Proposition::ScalarIeeeFloatComparison { .. }
        | other @ Proposition::StructuralCaseMembership { .. }
        | other @ Proposition::Disjunction(_)
        | other @ Proposition::Implication { .. }
        | other @ Proposition::ContentConservation(_)
        | other @ Proposition::FloatIntegerConversion(_)
        | other @ Proposition::IeeeFloatIntegerExact { .. }
        | other @ Proposition::IntegerIeeeFloatExact { .. }
        | other @ Proposition::DeclarationIdentity(_)
        | other @ Proposition::IsMere(_)
        | other @ Proposition::Squash(_)
        | other @ Proposition::Boxed(_)
        | other @ Proposition::Universal { .. }
        | other @ Proposition::PortWritten { .. }
        | other @ Proposition::ModelSpecificWritten { .. } => {
            panic!("expected flat conjunction, got {other:?}")
        }
    }
    assert!(
        proof_admission::check_predicate_evaluation_size(std::iter::once(&chained)).is_ok(),
        "linear flattened chain must stay within kernel budget"
    );

    // Absorbing elements short-circuit even when nested inside same-kind connectives.
    let nested_false = Proposition::Conjunction(vec![
        Proposition::Equal(value(1), lit(1)),
        Proposition::Conjunction(vec![Proposition::Falsehood]),
    ]);
    assert_eq!(
        connective(
            vec![Proposition::Equal(value(2), lit(2)), nested_false],
            true
        ),
        Proposition::Falsehood
    );
    let nested_true = Proposition::Disjunction(vec![
        Proposition::Equal(value(1), lit(1)),
        Proposition::Disjunction(vec![Proposition::Truth]),
    ]);
    assert_eq!(
        connective(
            vec![Proposition::Equal(value(2), lit(2)), nested_true],
            false
        ),
        Proposition::Truth
    );

    // Nested disjunctions flatten and deduplicate across levels.
    let nested_or = Proposition::Disjunction(vec![
        Proposition::Equal(value(1), lit(1)),
        Proposition::Disjunction(vec![
            Proposition::Equal(value(1), lit(1)),
            Proposition::Equal(value(1), lit(2)),
        ]),
    ]);
    assert_eq!(
        connective(vec![nested_or, Proposition::Equal(value(1), lit(2))], false),
        Proposition::Disjunction(vec![
            Proposition::Equal(value(1), lit(1)),
            Proposition::Equal(value(1), lit(2)),
        ])
    );

    // Over-budget flattened disjunction falls back soundly to Truth when no
    // common conjuncts exist.
    let oversized_only = Proposition::Disjunction(
        (0..1500u128)
            .map(|n| Proposition::Equal(value(1), lit(n)))
            .collect(),
    );
    assert_eq!(
        super::inference::fit_inferred_predicate(None, oversized_only),
        Proposition::Truth
    );
}

#[test]
fn conjunction_guard_keeps_each_decided_callee_guarantee_across_its_result_join() {
    fn judged(text: &str) -> Vec<crate::RouteVerdict> {
        crate::test_pipeline::judge_compilation_source(text, None)
    }
    // Each test is a call whose Boolean result cannot cross the join that
    // collects the chain's result; only what the result implies can.
    let source = r#"
            public machine positive(x: u64) -> bool8
            ensures !result || x >= 1u64 { transition x >= 1u64 { true -> true, false -> false } }
            public machine low(x: u64) -> bool8
            ensures !result || x >= 10u64 { transition x >= 10u64 { true -> true, false -> false } }
            public machine high(x: u64) -> bool8
            ensures !result || x < 100u64 { transition x < 100u64 { true -> true, false -> false } }
            public machine within(x: u64) -> u64
            requires x >= 10u64 && x < 100u64 { x }
            public machine main(x: u64) -> u64 {
                let outcome: u64 = match positive(x) && low(x) && high(x) {
                    true -> within(x),
                    false -> zero()
                };
                outcome
                machine zero() -> u64 { 0u64 }
            }
        "#;
    let positive = judged(source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "{positive:?}"
    );
    let weak = source.replace("positive(x) && low(x) && high(x)", "positive(x) && high(x)");
    assert_ne!(source, weak);
    let negative = judged(&weak);
    assert!(
        negative.iter().any(|verdict| matches!(
            verdict,
            crate::RouteVerdict::Rejected { unproved, .. }
                if unproved
                    .iter()
                    .any(|failure| matches!(failure.kind, ObligationKind::CallRequirement { .. }))
        )),
        "a guard without the lower bound must not prove the callee's requirement: {negative:?}"
    );
}

fn judged_with_core(text: &str) -> Vec<crate::RouteVerdict> {
    crate::test_pipeline::judge_compilation_source(text, None)
}

#[test]
fn nested_transitions_preserve_byte_view_length_in_ensures() {
    let source = r#"
        public machine scan_len(path: @[u8]) -> u64
        ensures result <= path.length
        terminates? {
            transition { _ -> step(path, 0u64) }
            machine step(path: @[u8], i: u64) -> u64
            requires i <= path.length
            ensures result <= path.length
            terminates? {
                transition i < path.length {
                    true -> adv(path, i),
                    _ -> i
                }
            }
            machine adv(path: @[u8], i: u64) -> u64
            requires i < path.length
            ensures result <= path.length
            terminates? {
                transition { _ -> step(path, i + 1u64) }
            }
        }
        public machine shrink_len(path: @[u8]) -> u64
        ensures result <= path.length
        terminates? {
            transition { _ -> drop_one(path) }
            machine drop_one(p: @[u8]) -> u64
            ensures result <= p.length
            terminates? {
                transition p.length > 0u64 {
                    true -> drop_one(@p[1u64..]),
                    _ -> p.length
                }
            }
        }
    "#;
    let positive = judged_with_core(source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "{positive:?}"
    );
    let strict = source.replace(
        "ensures result <= path.length",
        "ensures result < path.length",
    );
    assert_ne!(source, strict);
    let negative = judged_with_core(&strict);
    assert!(
        negative.iter().any(|verdict| matches!(
            verdict,
            crate::RouteVerdict::Rejected { unproved, .. }
                if unproved
                    .iter()
                    .any(|failure| matches!(failure.kind, ObligationKind::NormalGuarantee { .. }))
        )),
        "strictly tighter postcondition must reject at NormalGuarantee: {negative:?}"
    );
}

#[test]
fn nested_transitions_preserve_monotone_parameter_bounds_in_ensures() {
    let source = r#"
        public machine scan_forward(path: @[u8], s: u64, e: u64) -> u64
        requires s <= e && e <= path.length
        ensures result >= s && result <= e
        terminates? {
            transition { _ -> step(path, s, e) }
            machine step(path: @[u8], s: u64, e: u64) -> u64
            requires s <= e && e <= path.length
            ensures result >= s && result <= e
            terminates? {
                transition s < e {
                    true -> check_byte(path, s, e),
                    _ -> s
                }
            }
            machine check_byte(path: @[u8], s: u64, e: u64) -> u64
            requires s < e && e <= path.length
            ensures result >= s && result <= e
            terminates? {
                transition path[s] == 47u8 {
                    true -> s,
                    _ -> step(path, s + 1u64, e)
                }
            }
        }
        public machine scan_backward(path: @[u8], s: u64, e: u64) -> u64
        requires s <= e && e <= path.length
        ensures result >= s && result <= e
        terminates? {
            transition { _ -> step(path, s, e) }
            machine step(path: @[u8], s: u64, e: u64) -> u64
            requires s <= e && e <= path.length
            ensures result >= s && result <= e
            terminates? {
                transition s < e {
                    true -> check_byte(path, s, e - 1u64),
                    _ -> e
                }
            }
            machine check_byte(path: @[u8], s: u64, e: u64) -> u64
            requires s <= e && e < path.length
            ensures result >= s && result <= e
            terminates? {
                transition path[e] == 47u8 {
                    true -> e,
                    _ -> step(path, s, e)
                }
            }
        }
    "#;
    let positive = judged_with_core(source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "{positive:?}"
    );
    let broken = r#"
        public machine step(path: @[u8], s: u64, e: u64) -> u64
        requires s <= e && e <= path.length
        ensures result >= s && result <= e
        terminates? {
            transition s > 0u64 && s < e {
                true -> check_byte(path, s, e),
                _ -> s
            }
            machine check_byte(path: @[u8], s: u64, e: u64) -> u64
            requires s > 0u64 && s < e && e <= path.length
            ensures result >= s && result <= e
            terminates? {
                transition path[s] == 47u8 {
                    true -> s,
                    _ -> step(path, s - 1u64, e)
                }
            }
        }
    "#;
    let negative = judged_with_core(broken);
    assert!(
        negative.iter().any(|verdict| matches!(
            verdict,
            crate::RouteVerdict::Rejected { unproved, .. }
                if unproved
                    .iter()
                    .any(|failure| matches!(failure.kind, ObligationKind::NormalGuarantee { .. }))
        )),
        "decrementing s must not prove result >= s: {negative:?}"
    );
}

#[test]
fn single_arrival_domain_drop_keeps_parameter_identity_after_predecessor_join_weakens() {
    let source = r#"
        use {omega}/language/core/numeric/numeric_policy.omg;

        public machine number(value: i64 in |numeric_policy|::Wrapping)
        terminates?
        {
            transition { _ -> digits(value, 1000000000000000000i64 as + |numeric_policy|::Wrapping, false) }
            machine digits(value: i64 in |numeric_policy|::Wrapping, divisor: i64 in |numeric_policy|::Wrapping, started: bool8)
            terminates?
            requires (divisor as - |numeric_policy|::Wrapping) >= 1
            {
                let digit: i64 in |numeric_policy|::Wrapping = value / divisor;
                transition (digit as - |numeric_policy|::Wrapping) != 0 || started || (divisor as - |numeric_policy|::Wrapping) == 1 {
                    true -> emit(value, divisor, digit),
                    false -> advance(value, divisor, false)
                }
            }
            machine emit(value: i64 in |numeric_policy|::Wrapping, divisor: i64 in |numeric_policy|::Wrapping, digit: i64 in |numeric_policy|::Wrapping)
            terminates?
            requires (divisor as - |numeric_policy|::Wrapping) >= 1
            {
                transition { _ -> advance(value % divisor, divisor, true) }
            }
            machine advance(value: i64 in |numeric_policy|::Wrapping, divisor: i64 in |numeric_policy|::Wrapping, started: bool8) terminates? {
                transition (divisor as - |numeric_policy|::Wrapping) >= 10 {
                    true -> digits(value, divisor / 10, started),
                    false -> done()
                }
            }
            machine done() {}
        }
    "#;
    let positive = judged_with_core(source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "guard divisor >= 10 must prove wrapping divisor / 10 >= 1 across domain-drop block: {positive:?}"
    );

    let broken = source.replace(
        "(divisor as - |numeric_policy|::Wrapping) >= 10",
        "(divisor as - |numeric_policy|::Wrapping) >= 9",
    );
    let negative = judged_with_core(&broken);
    assert!(
        negative
            .iter()
            .any(|verdict| !matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "guard divisor >= 9 must not prove divisor / 10 >= 1: {negative:?}"
    );
}

#[test]
fn inline_match_preserves_interval_bounds_and_boolean_equality_guards() {
    let source = r#"
        public machine prefix_and_bool_eq(
            edge: @[u8],
            has_top: bool8,
            suffix_len: u32,
            row_odd: bool8,
            col_odd: bool8,
            comps: u64
        ) -> u64
        requires edge.length >= 4u64 && (comps == 1u64 || comps == 3u64 || comps == 4u64)
        ensures result >= 1u64 && result <= 12u64
        terminates? {
            let top: u64 = match has_top {
                true -> 4u64,
                false -> 0u64
            };
            let prefix: @[u8] = @edge[0u64..top];
            let started: u32 = match suffix_len == 0u32 {
                true -> 1u32,
                false -> suffix_len
            };
            let dec: u32 = started - 1u32;
            let same_parity: u64 = match row_odd == col_odd {
                true -> 2u64,
                false -> 1u64
            };
            transition prefix.length <= 4u64 && dec <= suffix_len {
                true -> comps + same_parity,
                false -> comps
            }
        }
    "#;
    let positive = judged_with_core(source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "{positive:?}"
    );

    // Negative twin: `comps == 1 || 3 || 5` does not prove `comps <= 4`.
    let negative_source = r#"
        public machine bad_disjunction(comps: u64) -> u64
        requires comps == 1u64 || comps == 3u64 || comps == 5u64
        ensures result <= 4u64
        terminates? {
            comps
        }
    "#;
    let negative = judged_with_core(negative_source);
    assert!(
        negative.iter().any(|verdict| matches!(
            verdict,
            crate::RouteVerdict::Rejected { unproved, .. }
                if unproved
                    .iter()
                    .any(|failure| matches!(failure.kind, ObligationKind::NormalGuarantee { .. }))
        )),
        "comps == 5 must fail result <= 4: {negative:?}"
    );
}

#[test]
fn sequential_match_refutes_contradictory_disjunction_arms_without_assumption_shift() {
    let source = r#"
        machine resolve_cues_off(a: u64, b: u64, c: u64) -> u64
        requires b <= c terminates? { b }

        machine resolve_cues_end(a: u64, b: u64, c: u64) -> u64
        requires b <= c terminates? { c }

        public machine read_dur(
            src_len: u64,
            seg_start: u64,
            seg_end: u64,
            cues_off: u64,
            cues_end: u64,
            seek_cues_rel: u64,
            has_seek_cues: bool8
        ) -> u64
        requires seg_start <= seg_end && seg_end <= src_len && src_len <= 1073741824u64
        terminates? {
            let resolved_coff: u64 = match cues_off == 0u64 && has_seek_cues && seek_cues_rel <= seg_end - seg_start {
                true -> resolve_cues_off(src_len, seg_start + seek_cues_rel, seg_end),
                false -> cues_off
            };
            let resolved_cend: u64 = match cues_off == 0u64 && resolved_coff != 0u64 {
                true -> resolve_cues_end(src_len, seg_start + seek_cues_rel, seg_end),
                false -> cues_end
            };
            resolved_coff ^ resolved_cend
        }
    "#;
    let positive = judged_with_core(source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "{positive:?}"
    );

    // Negative twin: omitting `seek_cues_rel <= seg_end - seg_start` leaves `seg_start + seek_cues_rel <= seg_end` unproved.
    let negative_source = r#"
        machine resolve_cues_off(a: u64, b: u64, c: u64) -> u64
        requires b <= c terminates? { b }

        machine resolve_cues_end(a: u64, b: u64, c: u64) -> u64
        requires b <= c terminates? { c }

        public machine read_dur(
            src_len: u64,
            seg_start: u64,
            seg_end: u64,
            cues_off: u64,
            cues_end: u64,
            seek_cues_rel: u64,
            has_seek_cues: bool8
        ) -> u64
        requires seg_start <= seg_end && seg_end <= src_len && src_len <= 1073741824u64
        terminates? {
            let resolved_coff: u64 = match cues_off == 0u64 && has_seek_cues && seek_cues_rel <= seg_end {
                true -> resolve_cues_off(src_len, seg_start, seg_end),
                false -> cues_off
            };
            let resolved_cend: u64 = match cues_off == 0u64 && resolved_coff != 0u64 {
                true -> resolve_cues_end(src_len, seg_start + seek_cues_rel, seg_end),
                false -> cues_end
            };
            resolved_coff ^ resolved_cend
        }
    "#;
    let negative = judged_with_core(negative_source);
    assert!(
        negative.iter().any(|verdict| matches!(
            verdict,
            crate::RouteVerdict::Rejected { unproved, .. }
                if !unproved.is_empty()
        )),
        "missing seg_end - seg_start guard must reject: {negative:?}"
    );
}

#[test]
fn disjoint_contradiction_discharges_join_arrival_with_negative_twin() {
    for workers in [1, 4] {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(check_disjoint_arrivals);
    }
}

fn check_disjoint_arrivals() {
    // Positive: on the `flag` arm, `k > 5` contradicts `requires k <= 5` on a
    // variable disjoint from `x`, so the arrival to `done` with `x = 10` is
    // unreachable and still proves `result <= 3` after the join.
    let positive_source = r#"
        public machine disjoint_join(x: u64, k: u64, flag: bool8) -> u64
        requires x <= 3u64 && k <= 5u64
        ensures result <= 3u64
        terminates? {
            let y: u64 = match flag {
                true -> match k > 5u64 {
                    true -> 10u64,
                    false -> x
                },
                false -> x
            };
            y
        }
    "#;
    let positive = judged_with_core(positive_source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "disjoint contradiction must discharge unreachable join arrival: {positive:?}"
    );

    // Negative twin: relaxing `requires k <= 5` to `k <= 6` makes `k > 5`
    // reachable, so `y = 10` can reach the join and `result <= 3` must reject.
    let negative_source = r#"
        public machine disjoint_join(x: u64, k: u64, flag: bool8) -> u64
        requires x <= 3u64 && k <= 6u64
        ensures result <= 3u64
        terminates? {
            let y: u64 = match flag {
                true -> match k > 5u64 {
                    true -> 10u64,
                    false -> x
                },
                false -> x
            };
            y
        }
    "#;
    let negative = judged_with_core(negative_source);
    assert!(
        negative.iter().any(|verdict| matches!(
            verdict,
            crate::RouteVerdict::Rejected { unproved, .. }
                if unproved
                    .iter()
                    .any(|failure| matches!(failure.kind, ObligationKind::NormalGuarantee { .. }))
        )),
        "reachable k > 5 arm with y = 10 must reject result <= 3: {negative:?}"
    );
}

#[test]
fn sequential_match_chain_stays_bounded() {
    let source = r#"
        machine helper(src: @[u8], s: u64, e: u64) -> u64
        requires s <= e && e <= src.length
        terminates? {
            s
        }
        machine helper_bool(src: @[u8], s: u64, e: u64) -> bool8
        requires s <= e && e <= src.length
        terminates? {
            true
        }
        public machine step_ti_shape(src: @[u8], s: u64, e: u64, steps: u64) -> u64
        requires s < e && e <= src.length && steps < 32u64
        terminates? {
            let op_i: u64 = helper(src, s, e);
            let has_op: bool8 = op_i > s && op_i < e - 1u64;
            let seg_e: u64 = match has_op { true -> op_i, _ -> e };
            let sr_in: u64 = helper(src, s, seg_e);
            let s_in: u64 = match sr_in >= s && sr_in <= seg_e { true -> sr_in, _ -> seg_e };
            let er_in: u64 = helper(src, s_in, seg_e);
            let e_in: u64 = match er_in >= s_in && er_in <= seg_e { true -> er_in, _ -> s_in };
            let wrap2: bool8 = e_in > s_in && e_in <= src.length && e_in - s_in >= 2u64 && src[s_in] == 40u8 && src[e_in - 1u64] == 41u8 && helper_bool(src, s_in, e_in);
            let ls_r: u64 = match wrap2 && s_in + 1u64 < e_in { true -> helper(src, s_in + 1u64, e_in - 1u64), _ -> s_in };
            let ls: u64 = match wrap2 && s_in + 1u64 < e_in && ls_r >= s_in + 1u64 && ls_r <= e_in - 1u64 { true -> ls_r, _ -> s_in };
            let le_r: u64 = match wrap2 && s_in + 1u64 < e_in && ls <= e_in - 1u64 { true -> helper(src, ls, e_in - 1u64), _ -> e_in };
            let le: u64 = match wrap2 && s_in + 1u64 < e_in && le_r >= ls && le_r <= e_in - 1u64 { true -> le_r, _ -> match wrap2 { true -> ls, _ -> e_in } };
            let av: u64 = match le > ls && le <= src.length { true -> helper(src, ls, le), _ -> 0u64 };
            av
        }
    "#;
    let verdicts = judged_with_core(source);
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "step_ti_shape must accept: {verdicts:?}"
    );
}

#[test]
fn sequential_wrapping_match_chain_stays_bounded() {
    use std::fmt::Write as _;
    let mut source = String::from(
        "public machine chained_wrapping_diamonds(seed: u64) -> u64 {\n    mutable state: u64 = seed;\n",
    );
    for step in 0..60usize {
        let bit = step % 7;
        let add_true = step * 3 + 1;
        let xor_false = step * 5 + 2;
        writeln!(
            source,
            "    state = match ((state >>% {bit}u64) & 1u64) == 0u64 {{ true -> state +% {add_true}u64, false -> state ^ {xor_false}u64 }};"
        )
        .unwrap();
    }
    source.push_str("    state\n}\n");
    let verdicts = judged_with_core(&source);
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "chained_wrapping_diamonds must accept without nested case-split blowup: {verdicts:?}"
    );
}

#[test]
fn arrival_retry_preserves_a_finite_choice_and_never_drops_an_unbounded_path() {
    use super::{checking::direct_arrival_fallback, scope::connective};
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let zone = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(integer));
    let lit = |n| ScalarTerm::integer(integer, IntegerValue::Unsigned(n)).unwrap();
    let is = |n| Proposition::Equal(zone.clone(), lit(n));
    let less = Proposition::LessThan(zone.clone(), lit(105));
    let greater = Proposition::LessThan(lit(105), zone.clone());
    let arrive = |other| {
        let choice = connective(vec![is(43), other], false);
        let different = connective(vec![less.clone(), greater.clone()], false);
        connective(
            vec![is(105), connective(vec![choice, different], true)],
            false,
        )
    };

    for last in [110, 256] {
        let guard = arrive(is(last));
        let choices = connective(vec![is(105), is(43), is(last)], false);
        assert_eq!(
            direct_arrival_fallback(&guard, &Proposition::Truth),
            Some(choices.clone())
        );
        assert_eq!(direct_arrival_fallback(&choices, &Proposition::Truth), None);
        assert_eq!(direct_arrival_fallback(&guard, &guard), None);
    }
    assert_eq!(
        direct_arrival_fallback(&arrive(greater.clone()), &Proposition::Truth),
        None
    );
}

#[test]
fn short_circuit_choice_proves_exact_cast_across_a_field_read() {
    let source = r#"
        public data Ship { return_map: u8; }
        public machine on_load(ship: @mutable Ship, zone: u64) {
            match zone == 105 || ((zone == 43 || zone == 110) && ship.return_map != 0) {
                true -> { ship.return_map = zone as u8; },
                false -> {}
            };
        }
    "#;
    let positive = judged_with_core(source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "{positive:?}"
    );
    for value in ["105", "43", "110"] {
        let negative = judged_with_core(&source.replace(value, "256"));
        assert!(
            negative
                .iter()
                .any(|verdict| !matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "{negative:?}"
        );
    }
}

#[test]
fn fit_inferred_predicate_trims_oversized_conjunction_arms_instead_of_dropping_disjunction() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let unsigned_type = ScalarType::Integer(integer);
    let flag = ScalarTerm::value(
        ValueId::new(1).unwrap(),
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let output = ScalarTerm::value(ValueId::new(2).unwrap(), unsigned_type);
    let lit = |number: u128| ScalarTerm::integer(integer, IntegerValue::Unsigned(number)).unwrap();

    // Build an oversized nested disjunction inside the false arm (mimicking
    // repeated dominating-invariant denotation across sequential `match flag`
    // joins). Without arm trimming, the outer disjunction exceeds
    // `PredicateBudget` and would be dropped to `Truth`.
    let nested_bloat = Proposition::Disjunction(
        (0..1500u128)
            .map(|number| Proposition::Equal(output.clone(), lit(number + 100)))
            .collect(),
    );
    let true_arm = Proposition::Conjunction(vec![
        Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
        Proposition::Equal(output.clone(), lit(7)),
    ]);
    let false_arm = Proposition::Conjunction(vec![
        Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
        Proposition::Equal(output.clone(), lit(0)),
        nested_bloat,
    ]);
    let oversized_join = Proposition::Disjunction(vec![true_arm.clone(), false_arm]);
    assert!(
        proof_admission::check_predicate_evaluation_size(std::iter::once(&oversized_join)).is_err()
    );

    let fitted = super::inference::fit_inferred_predicate(None, oversized_join);
    assert!(
        proof_admission::check_predicate_evaluation_size(std::iter::once(&fitted)).is_ok(),
        "trimmed disjunction must fit kernel predicate budget"
    );
    let expected_false_arm = connective(
        vec![
            Proposition::Equal(flag, ScalarTerm::Boolean(false)),
            Proposition::Equal(output, lit(0)),
        ],
        true,
    );
    assert_eq!(
        fitted,
        connective(vec![true_arm, expected_false_arm], false)
    );
}

#[test]
fn chained_guarded_matches_preserve_upper_bound_across_final_join() {
    let build_source = |final_cond: &str, bound_expr: &str| {
        format!(
            r#"
machine entry(f1: bool8, f2: bool8, f3: bool8, f4: bool8, limit: u64, cur: u64) -> u32
    requires {bound_expr}
    requires cur < limit
{{
    let c1: u64 = cur + 1u64;
    let colon: u64 = match c1 < limit && f1 {{
        true -> c1,
        false -> match c1 + 1u64 < limit && f2 {{ true -> c1 + 1u64, false -> limit }}
    }};
    let t1: u64 = match colon < limit {{ true -> colon + 1u64, false -> limit }};
    let typ: u64 = match t1 < limit && f3 {{
        true -> t1,
        false -> match t1 + 1u64 < limit && f4 {{ true -> t1 + 1u64, false -> limit }}
    }};
    let a1: u64 = match typ < limit {{ true -> typ + 1u64, false -> limit }};
    let after: u64 = match {final_cond} {{
        true -> a1,
        false -> limit
    }};
    let first: u32 = a1 as u32;
    let second: u32 = after as u32;
    first +% second
}}
"#
        )
    };
    for cond in ["a1 < limit", "typ < limit"] {
        let positive = judged_with_core(&build_source(cond, "limit <= 1073741823u64"));
        assert!(
            positive
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "positive chained guarded join ({cond}) must prove `after as u32`: {positive:?}"
        );
        let negative = judged_with_core(&build_source(cond, "limit <= 5000000000u64"));
        assert!(
            negative
                .iter()
                .any(|verdict| !matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "negative twin ({cond}) exceeding u32::MAX must reject: {negative:?}"
        );
    }
}

#[test]
fn linear_slack_proves_unfolded_span_sum_and_index_bounds() {
    let build_source = |block_bound: &str| {
        format!(
            r#"
data Span [copy] {{
    start: u64;
    count: u64;
}}

machine find_slot(blocks: @[u64], span: Span, block_id: u64) -> u64
{{
    let result_value: u64 = match span.start <= blocks.length {{
        true -> match span.count <= blocks.length - span.start {{
            true -> match block_id >= 1u64 && {block_bound} {{
                true -> {{
                    let offset: u64 = block_id - 1u64;
                    let slot: u64 = span.start + offset;
                    blocks[slot]
                }},
                false -> 0u64
            }},
            false -> 0u64
        }},
        false -> 0u64
    }};
    result_value
}}
"#
        )
    };
    let positive = judged_with_core(&build_source("block_id <= span.count"));
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "positive unfolded span index must prove both addition safety and bounds: {positive:?}"
    );
    let negative = judged_with_core(&build_source("block_id <= span.count +% 1u64"));
    assert!(
        negative
            .iter()
            .any(|verdict| !matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "negative twin allowing off-by-one block_id must reject: {negative:?}"
    );
}

#[test]
fn macho_plan_style_nonlinear_size_preserves_align_up_bounds() {
    let source = r#"
machine align_up(value: u64, alignment: u64) -> u64
    requires alignment >= 1u64 && alignment <= 65536u64 && value <= 18446744073709551615u64 - alignment
    ensures result >= value && result <= value + alignment
{
    let mask: u64 = alignment - 1u64;
    let remaining: u64 = match (alignment & mask) == 0u64 {
        true -> value & mask,
        false -> value % alignment
    };
    transition remaining == 0u64 {
        true -> value,
        false -> value + (alignment - remaining)
    }
}

public data Inp [copy] {
    text_len: u64;
    data_len: u64;
    bss_size: u64;
    rebase_size: u64;
    dylib_commands_size: u64;
    is_dylib: bool8;
    identity_command_size: u64;
}

public machine entry(inp: Inp) -> u64
    requires inp.text_len <= 4294967295u64
        && inp.data_len <= 4294967295u64
        && inp.bss_size <= 4294967295u64
        && inp.rebase_size <= 4294967295u64
        && inp.dylib_commands_size <= 16777216u64
        && inp.identity_command_size <= 1048608u64
{
    let has_data_bytes: u64 = match inp.data_len > 0u64 { true -> 1u64, false -> 0u64 };
    let has_bss_bytes: u64 = match inp.bss_size > 0u64 { true -> 1u64, false -> 0u64 };
    let data_section_count: u64 = has_data_bytes + has_bss_bytes;
    let has_data_segment: bool8 = data_section_count > 0u64;
    let root_size: u64 = match inp.is_dylib {
        true -> inp.identity_command_size + 16u64,
        false -> 128u64
    };
    let data_cmd_count: u64 = match has_data_segment { true -> 1u64, false -> 0u64 };
    let sizeofcmds: u64 = root_size + 152u64 + data_cmd_count * (72u64 + data_section_count * 80u64) + 56u64 + inp.dylib_commands_size + 192u64;
    let text_offset: u64 = align_up(32u64 + sizeofcmds, 64u64);
    let data_offset: u64 = align_up(text_offset + inp.text_len, 4096u64);
    let unsigned_file_end: u64 = match has_data_segment {
        true -> data_offset + inp.data_len,
        false -> text_offset + inp.text_len
    };
    let rebase_offset: u64 = align_up(unsigned_file_end, 4096u64);
    let bind_offset: u64 = align_up(rebase_offset + inp.rebase_size, 8u64);
    bind_offset
}
"#;
    let positive = judged_with_core(source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "positive macho-plan nonlinear size must prove align_up chain: {positive:?}"
    );
    let negative = judged_with_core(&source.replace("&& inp.rebase_size <= 4294967295u64", ""));
    assert!(
        negative
            .iter()
            .any(|verdict| !matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "negative twin without rebase_size upper bound must reject: {negative:?}"
    );
}

#[test]
fn chained_nested_match_after_position_cast() {
    let mut input = crate::test_pipeline::lower_entry_with_core(
        r#"
machine parse_fast(
    limit: u64,
    current_position: u64
) -> u32
    requires limit <= 1000000000u64 && current_position < limit
{
    let c1: u64 = current_position + 1u64;
    let colon_position: u64 = match c1 < limit {
        true -> c1,
        false -> match c1 + 1u64 < limit {
            true -> c1 + 1u64,
            false -> limit
        }
    };
    let t1: u64 = match colon_position < limit {
        true -> colon_position + 1u64,
        false -> limit
    };
    let type_position: u64 = match t1 < limit {
        true -> t1,
        false -> match t1 + 1u64 < limit {
            true -> t1 + 1u64,
            false -> limit
        }
    };
    let s1: u64 = match type_position < limit {
        true -> type_position + 1u64,
        false -> limit
    };
    let semi_position: u64 = match s1 < limit {
        true -> s1,
        false -> match s1 + 1u64 < limit {
            true -> s1 + 1u64,
            false -> limit
        }
    };
    let out: u32 = match semi_position < limit {
        false -> 0u32,
        true -> {
            let a1: u64 = semi_position + 1u64;
            let after_position: u64 = match a1 < limit {
                true -> a1,
                false -> match a1 + 1u64 < limit {
                    true -> a1 + 1u64,
                    false -> limit
                }
            };
            after_position as u32
        }
    };
    out
}
"#,
    );
    let results = crate::discharge(&mut input, &mut crate::ProofSearchActivity::default()).unwrap();
    let failed: Vec<_> = results
        .machines
        .iter()
        .flat_map(|(mid, d)| d.verdicts.iter().map(move |(oid, v)| (mid, oid, v)))
        .filter(|(_, _, v)| v.is_err())
        .collect();
    assert!(failed.is_empty(), "failed verdicts: {failed:?}");

    // Negative twin: when `limit` may exceed `u32::MAX`, the cast must fail.
    let mut negative = crate::test_pipeline::lower_entry_with_core(
        r#"
machine parse_fast_unbounded(
    limit: u64,
    current_position: u64
) -> u32
    requires limit <= 4294967296u64 && current_position < limit
{
    let c1: u64 = current_position + 1u64;
    let colon_position: u64 = match c1 < limit {
        true -> c1,
        false -> match c1 + 1u64 < limit {
            true -> c1 + 1u64,
            false -> limit
        }
    };
    let t1: u64 = match colon_position < limit {
        true -> colon_position + 1u64,
        false -> limit
    };
    let type_position: u64 = match t1 < limit {
        true -> t1,
        false -> match t1 + 1u64 < limit {
            true -> t1 + 1u64,
            false -> limit
        }
    };
    let s1: u64 = match type_position < limit {
        true -> type_position + 1u64,
        false -> limit
    };
    let semi_position: u64 = match s1 < limit {
        true -> s1,
        false -> match s1 + 1u64 < limit {
            true -> s1 + 1u64,
            false -> limit
        }
    };
    let out: u32 = match semi_position < limit {
        false -> 0u32,
        true -> {
            let a1: u64 = semi_position + 1u64;
            let after_position: u64 = match a1 < limit {
                true -> a1,
                false -> match a1 + 1u64 < limit {
                    true -> a1 + 1u64,
                    false -> limit
                }
            };
            after_position as u32
        }
    };
    out
}
"#,
    );
    let negative_results =
        crate::discharge(&mut negative, &mut crate::ProofSearchActivity::default()).unwrap();
    let negative_failed = negative_results
        .machines
        .iter()
        .flat_map(|(_, d)| d.verdicts.iter().map(|(_, v)| v))
        .any(|v| v.is_err());
    assert!(
        negative_failed,
        "unbounded limit must still refuse narrowing cast to u32"
    );
}

#[test]
fn non_disjunction_fallback_keeps_top_level_bounds_when_disjunction_drops() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let unsigned_type = ScalarType::Integer(integer);
    let param = ScalarTerm::value(ValueId::new(1).unwrap(), unsigned_type);
    let lit = |number: u128| ScalarTerm::integer(integer, IntegerValue::Unsigned(number)).unwrap();

    let upper_bound = Proposition::LessOrEqual(param.clone(), lit(1_000_000_000));
    let arm_disjunction = Proposition::Disjunction(vec![
        Proposition::Equal(param.clone(), lit(7)),
        Proposition::Equal(param.clone(), lit(42)),
    ]);
    let current = Proposition::Conjunction(vec![arm_disjunction, upper_bound.clone()]);

    assert_eq!(
        super::checking::non_disjunction_fallback(&current, &Proposition::Truth),
        Some(upper_bound.clone())
    );
    assert_eq!(
        super::checking::non_disjunction_fallback(&upper_bound, &Proposition::Truth),
        None
    );
}

#[test]
fn entry_bound_element_view_read_proves_exact_arithmetic_twins() {
    let positive_source = r#"
public data Pair {
    first: u64;
    second: u64;
}

public machine sum_within_bound(items: @[Pair], index: u64) -> u64
    requires index < items.length
    requires items[index].first <= 1000u64 && items[index].second <= 1000u64
{
    items[index].first + items[index].second
}
"#;
    let positive = judged_with_core(positive_source);
    assert!(
        positive
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "{positive:?}"
    );
    let negative = judged_with_core(&positive_source.replace("1000u64", "18446744073709551615u64"));
    assert!(
        negative
            .iter()
            .any(|verdict| !matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "{negative:?}"
    );
}

#[test]
fn nested_case_split_preserves_arrival_transport_after_normal_definition() {
    let positive_source = r#"
machine copy_bytes(rel_len: u64, destination_offset: u64) -> u64
    requires destination_offset <= 4096u64
    requires rel_len <= 4096u64 - destination_offset
{ destination_offset + rel_len }
machine join_relative(path_length: u64, needs_separator: bool8, rel_len: u64) -> u64
    requires path_length <= 4096u64
{
    let separator_bytes: u64 = match needs_separator {
        true -> 1u64,
        false -> 0u64
    };
    let available_for_relative: u64 = 4096u64 - path_length;
    let out: u64 = match separator_bytes > available_for_relative {
        true -> 0u64,
        false -> match rel_len > available_for_relative - separator_bytes {
            true -> 0u64,
            false -> {
                let relative_offset: u64 = match needs_separator {
                    true -> path_length + 1u64,
                    false -> path_length
                };
                copy_bytes(rel_len, relative_offset)
            }
        }
    };
    out
}
"#;
    let mut positive = crate::test_pipeline::lower_entry_with_core(positive_source);
    let results =
        crate::discharge(&mut positive, &mut crate::ProofSearchActivity::default()).unwrap();
    let failed: Vec<_> = results
        .machines
        .iter()
        .flat_map(|(mid, d)| d.verdicts.iter().map(move |(oid, v)| (mid, oid, v)))
        .filter(|(_, _, v)| v.is_err())
        .collect();
    assert!(failed.is_empty(), "failed verdicts: {failed:?}");

    // Negative twin: adding 2 instead of 1 when separator_bytes is 1 can exceed remaining space.
    let mut negative = crate::test_pipeline::lower_entry_with_core(
        &positive_source.replace("true -> path_length + 1u64", "true -> path_length + 2u64"),
    );
    let negative_results =
        crate::discharge(&mut negative, &mut crate::ProofSearchActivity::default()).unwrap();
    let negative_failed = negative_results
        .machines
        .iter()
        .flat_map(|(_, d)| d.verdicts.iter())
        .any(|(_, v)| v.is_err());
    assert!(
        negative_failed,
        "offset exceeding separator_bytes must fail call requirement"
    );
}

#[test]
fn chained_short_circuit_booleans_inside_loop_and_multi_arm_or_stay_flat_and_sound() {
    // Positive twin: chained short-circuit boolean locals inside a tail-recursive loop
    // (non-loop-head joins inside a CFG cycle) and an 8-arm `||` of 4-arm `&&` clauses
    // both verify cleanly without exponential nested disjunction growth, and still prove
    // downstream array bounds guarded by chained boolean joins.
    let positive = r#"
        data Branch { op: u32; left_value: u32; right_value: u32; }
        machine helper_val(value: u32) -> u32 { value }
        machine has_slot(slot: u64) -> bool8 { slot < 100u64 }
        machine loop_ltl_chain(
            branch: @Branch, slot: u64, limit: u64, truth: bool8,
            loc_a: u32, loc_b: u32, need_strict: bool8
        ) -> bool8
            requires slot <= limit
            terminates by limit - slot
        {
            let outcome: bool8 = match slot == limit || slot >= 1000u64 {
                true -> false,
                false -> {
                    let is_lt: bool8 = (truth && branch.op == 1u32) || (!truth && branch.op == 4u32);
                    let is_le: bool8 = (truth && branch.op == 2u32) || (!truth && branch.op == 3u32);
                    let is_gt: bool8 = (truth && branch.op == 3u32) || (!truth && branch.op == 2u32);
                    let is_ge: bool8 = (truth && branch.op == 4u32) || (!truth && branch.op == 1u32);
                    let left: u32 = helper_val(branch.left_value);
                    let right: u32 = helper_val(branch.right_value);
                    let forward: bool8 = left == loc_a && right == loc_b && (is_lt || (!need_strict && is_le));
                    let reverse: bool8 = left == loc_b && right == loc_a && (is_gt || (!need_strict && is_ge));
                    match has_slot(slot) && (forward || reverse) {
                        true -> true,
                        false -> loop_ltl_chain(branch, slot + 1u64, limit, truth, loc_a, loc_b, need_strict)
                    }
                }
            };
            outcome
        }
        machine multi_arm_flag_chain(
            branch: @Branch, is_bool: bool8, want_val: bool8,
            pos: bool8, neg: bool8, same_l: bool8, same_r: bool8,
            r0: bool8, l0: bool8
        ) -> bool8 {
            !is_bool && !want_val && pos != neg && (
                (same_l && branch.op == 1u32 && r0 && pos)
                || (same_r && branch.op == 1u32 && l0 && pos)
                || (same_l && branch.op == 2u32 && r0 && neg)
                || (same_r && branch.op == 2u32 && l0 && neg)
                || (same_l && branch.op == 3u32 && r0 && neg)
                || (same_l && branch.op == 4u32 && r0 && pos)
                || (same_r && branch.op == 5u32 && l0 && neg)
                || (same_r && branch.op == 6u32 && l0 && pos)
            )
        }
        machine guarded_leaf_index(kinds: @[u8], position: u64, limit: u64) -> u8
            requires limit <= 1000000u64 && limit <= kinds.length
        {
            let type_lead: u8 = match position < limit {
                true -> kinds[position],
                false -> 0u8
            };
            let is_plain: bool8 = type_lead == 2u8 && position < limit;
            let is_qual: bool8 = type_lead == 3u8
                && position + 4u64 < limit
                && kinds[position + 1u64] == 2u8
                && kinds[position + 2u64] == 3u8
                && kinds[position + 3u64] == 4u8
                && kinds[position + 4u64] == 2u8;
            let ident_position: u64 = match is_qual {
                true -> position + 4u64,
                false -> position
            };
            let result: u8 = match is_plain || is_qual {
                true -> kinds[ident_position],
                false -> 0u8
            };
            result
        }
    "#;
    let verdicts = judged_with_core(positive);
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "positive chained short-circuit boolean suite must accept: {verdicts:?}"
    );

    // Negative twin: replacing `position + 4u64` with `position + 5u64` is not proved `< limit`
    // by `is_plain || is_qual` and must fail closed.
    let negative = positive.replace("true -> position + 4u64", "true -> position + 5u64");
    let negative_verdicts = judged_with_core(&negative);
    assert!(
        negative_verdicts
            .iter()
            .any(|verdict| !matches!(verdict, crate::RouteVerdict::Accepted(_))),
        "negative twin must refuse unproved index after chained short-circuit boolean join"
    );
}
