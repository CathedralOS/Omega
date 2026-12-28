// Exhaustive miniature-model and proof-evidence tests for IEEE floating-point comparison and order chains.

use std::sync::Arc;

use super::*;
use crate::test_dsl::{assume_arc, float_var, implication, proof_of, value_id};
use crate::{
    AcceptedProofRule, MathematicalCoreDecision, PrimitiveJudgment, ProofNode, ProofRule,
    accept_proof_evidence, decide_primitive,
};
use semantic_vocabulary::{
    ContentPlaceVersion, IeeeFloatValue, PlaceId, PropositionContext, ScalarType,
    StructuralPlaceKind,
};

#[path = "model.rs"]
mod model;

fn relation(
    kind: IeeeFloatComparisonKind,
    format: IeeeFloatFormat,
    mut left: ScalarTerm,
    mut right: ScalarTerm,
) -> Proposition {
    if kind.is_symmetric() && left > right {
        std::mem::swap(&mut left, &mut right);
    }
    Proposition::ScalarIeeeFloatComparison {
        kind,
        format,
        left,
        right,
    }
}

fn literal(value: model::Value, format: model::Format) -> ScalarTerm {
    ScalarTerm::IeeeFloatLiteral(match format {
        model::Format::F32 => IeeeFloatValue::Binary32(u32::try_from(value.bits(format)).unwrap()),
        model::Format::F64 => IeeeFloatValue::Binary64(value.bits(format)),
    })
}

fn format(value: model::Format) -> IeeeFloatFormat {
    match value {
        model::Format::F32 => IeeeFloatFormat::Binary32,
        model::Format::F64 => IeeeFloatFormat::Binary64,
    }
}

fn order_kind(value: model::Ordered) -> IeeeFloatComparisonKind {
    match value {
        model::Ordered::Less => IeeeFloatComparisonKind::LessThan,
        model::Ordered::LessOrEqual => IeeeFloatComparisonKind::LessOrEqual,
    }
}

fn proof_evidence(goal: Proposition, premises: &[Proposition]) -> ProofNode {
    proof_of(
        goal,
        ProofRule::IeeeFloatOrderChain(
            premises
                .iter()
                .cloned()
                .enumerate()
                .map(|(index, premise)| assume_arc(premise, index))
                .collect(),
        ),
    )
}

#[test]
fn closed_ieee_judgments_match_every_pair_of_the_small_model() {
    use IeeeFloatComparisonKind as Kind;

    let model = model::Model::new();
    let context = PropositionContext::default();
    for embedding in [model::Format::F32, model::Format::F64] {
        let declared = format(embedding);
        for (left_index, left) in model.values.iter().enumerate() {
            assert_eq!(usize::from(left.encoding), left_index);
            let left_term = literal(*left, embedding);
            for (right_index, right) in model.values.iter().enumerate() {
                let right_term = literal(*right, embedding);
                let expected = model.pairs[left_index][right_index];
                for (kind, truth) in [
                    (Kind::Equal, expected.equal),
                    (Kind::NotEqual, expected.not_equal),
                    (Kind::LessThan, expected.less),
                    (Kind::LessOrEqual, expected.less_or_equal),
                    (Kind::NotLessThan, !expected.less),
                    (Kind::NotLessOrEqual, !expected.less_or_equal),
                ] {
                    let goal = relation(kind, declared, left_term.clone(), right_term.clone());
                    assert_eq!(
                        decide_primitive(
                            &context,
                            &goal,
                            PrimitiveJudgment::ClosedIeeeFloatRelation
                        )
                        .is_ok(),
                        truth,
                        "{embedding:?} {left_index} {right_index} {kind:?}"
                    );
                    let negative = implication(goal.clone(), Proposition::Falsehood);
                    assert_eq!(
                        decide_primitive(
                            &context,
                            &negative,
                            PrimitiveJudgment::ClosedIeeeFloatRelation
                        )
                        .is_ok(),
                        !truth
                    );
                    assert!(
                        decide_primitive(&context, &goal, PrimitiveJudgment::ClosedIntegerRelation)
                            .is_err()
                    );
                    assert!(
                        decide_primitive(&context, &goal, PrimitiveJudgment::ReflexiveEquality)
                            .is_err()
                    );
                }
                for (kind, truth) in [
                    (Kind::LessThan, expected.greater),
                    (Kind::LessOrEqual, expected.greater_or_equal),
                ] {
                    let goal = relation(kind, declared, right_term.clone(), left_term.clone());
                    assert_eq!(
                        decide_primitive(
                            &context,
                            &goal,
                            PrimitiveJudgment::ClosedIeeeFloatRelation
                        )
                        .is_ok(),
                        truth
                    );
                }
            }
        }
    }
}

#[test]
fn ordered_chains_match_all_small_model_triples_in_both_formats() {
    let model = model::Model::new();
    for embedding in [model::Format::F32, model::Format::F64] {
        let mut triples = 0;
        for triple in model.triples(embedding) {
            triples += 1;
            let declared = format(triple.format);
            let [first, middle, last] = triple.values.map(|value| literal(value, embedding));
            for chain in triple.chains() {
                if !chain.premises_hold.into_iter().all(|truth| truth) {
                    continue;
                }
                let premises = [
                    relation(
                        order_kind(chain.left),
                        declared,
                        first.clone(),
                        middle.clone(),
                    ),
                    relation(
                        order_kind(chain.right),
                        declared,
                        middle.clone(),
                        last.clone(),
                    ),
                ];
                let goal = relation(
                    order_kind(chain.conclusion),
                    declared,
                    first.clone(),
                    last.clone(),
                );
                assert!(
                    chain.conclusion_holds,
                    "independent model disproves ordered transitivity"
                );
                check_chain(&goal, &premises).unwrap();
            }
        }
        assert_eq!(triples, model::TRIPLES_PER_FORMAT);
    }
}

#[test]
fn ordered_proof_evidence_keep_actual_premises_and_reject_changed_subjects() {
    use IeeeFloatComparisonKind::{Equal, LessOrEqual, LessThan};

    let f64_format = IeeeFloatFormat::Binary64;
    let [first, middle, last, other] = [1, 2, 3, 4].map(|raw| float_var(raw, f64_format));
    let context = PropositionContext::from_value_types(
        (1..=4).map(|raw| (value_id(raw), ScalarType::IeeeFloat(f64_format))),
    )
    .unwrap();
    let eq = |left, right| relation(Equal, f64_format, left, right);
    let le = |left, right| relation(LessOrEqual, f64_format, left, right);

    let eq_goal = eq(first.clone(), last.clone());
    let reverse = [
        eq(last.clone(), middle.clone()),
        eq(middle.clone(), first.clone()),
    ];
    let accepted = accept_proof_evidence(
        &context,
        &eq_goal,
        &reverse,
        &[],
        &proof_evidence(eq_goal.clone(), &reverse),
    )
    .unwrap();
    assert_eq!(accepted.assumptions.len(), 2);
    let disconnected = [reverse[0].clone(), eq(other.clone(), first.clone())];
    assert!(
        accept_proof_evidence(
            &context,
            &eq_goal,
            &disconnected,
            &[],
            &proof_evidence(eq_goal.clone(), &disconnected)
        )
        .is_err()
    );

    let premises = [le(first.clone(), middle.clone()), le(middle, last.clone())];
    let goal = le(first.clone(), last.clone());
    let proof = proof_evidence(goal.clone(), &premises);
    let accepted = accept_proof_evidence(&context, &goal, &premises, &[], &proof).unwrap();
    assert_eq!(
        accepted
            .assumptions
            .iter()
            .map(|row| row.index)
            .collect::<Vec<_>>(),
        vec![0, 1]
    );
    assert!(
        accepted
            .rules
            .contains(&AcceptedProofRule::IeeeFloatOrderChain)
    );
    assert!(matches!(
        accepted.mathematical_core,
        MathematicalCoreDecision::Judged(_)
    ));

    let mut with_axiom = proof.clone();
    let ProofRule::IeeeFloatOrderChain(children) = &mut with_axiom.rule else {
        unreachable!()
    };
    Arc::make_mut(&mut children[1]).rule = ProofRule::SemanticAxiom { index: 0 };
    let accepted = accept_proof_evidence(
        &context,
        &goal,
        &premises[..1],
        &[premises[1].clone(), Proposition::Truth],
        &with_axiom,
    )
    .unwrap();
    assert_eq!(
        accepted
            .assumptions
            .iter()
            .map(|row| row.index)
            .collect::<Vec<_>>(),
        vec![0]
    );
    assert_eq!(
        accepted
            .semantic_axioms
            .iter()
            .map(|row| row.index)
            .collect::<Vec<_>>(),
        vec![0]
    );

    for changed in 0..2 {
        let mut forged = proof.clone();
        let ProofRule::IeeeFloatOrderChain(children) = &mut forged.rule else {
            unreachable!()
        };
        Arc::make_mut(&mut children[changed]).rule = ProofRule::Assumption { index: 99 };
        assert!(
            accept_proof_evidence(&context, &goal, &premises, &[], &forged).is_err(),
            "every child must be independently checked"
        );
    }
    let disconnected = [premises[0].clone(), le(other, last.clone())];
    assert!(
        accept_proof_evidence(
            &context,
            &goal,
            &disconnected,
            &[],
            &proof_evidence(goal.clone(), &disconnected)
        )
        .is_err()
    );
    for missing in [Vec::new(), vec![premises[0].clone()]] {
        assert!(
            accept_proof_evidence(
                &context,
                &goal,
                &premises,
                &[],
                &proof_evidence(goal.clone(), &missing)
            )
            .is_err()
        );
    }
    let self_order = le(first.clone(), first.clone());
    assert!(
        accept_proof_evidence(
            &context,
            &self_order,
            &[],
            &[],
            &proof_evidence(self_order.clone(), &[])
        )
        .is_err()
    );
    assert!(
        decide_primitive(
            &context,
            &self_order,
            PrimitiveJudgment::ClosedIeeeFloatRelation
        )
        .is_err()
    );
    let strict = relation(LessThan, f64_format, first, last);
    assert!(
        accept_proof_evidence(
            &context,
            &strict,
            &premises,
            &[],
            &proof_evidence(strict.clone(), &premises)
        )
        .is_err()
    );
}

#[test]
fn unordered_formats_and_storage_versions_cannot_supply_order_edges() {
    use IeeeFloatComparisonKind::{LessOrEqual, NotLessThan};

    let f64_format = IeeeFloatFormat::Binary64;
    let zero = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0));
    let nan = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x7ff8_0000_0000_0042));
    let empty = PropositionContext::default();
    let complement = relation(NotLessThan, f64_format, nan.clone(), zero.clone());
    decide_primitive(
        &empty,
        &complement,
        PrimitiveJudgment::ClosedIeeeFloatRelation,
    )
    .unwrap();
    assert!(
        check_chain(
            &relation(LessOrEqual, f64_format, nan, zero.clone()),
            [&complement]
        )
        .is_err()
    );
    let mixed = relation(
        LessOrEqual,
        f64_format,
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0)),
        zero.clone(),
    );
    assert!(decide_primitive(&empty, &mixed, PrimitiveJudgment::ClosedIeeeFloatRelation).is_err());

    let root = PlaceId::new(1).unwrap();
    let current = ScalarTerm::ieee_float_field_path(root, Vec::new(), f64_format);
    let entry = ScalarTerm::IeeeFloatField {
        version: ContentPlaceVersion::Entry,
        root,
        path: Vec::new(),
        format: f64_format,
    };
    let context = PropositionContext::from_value_types_and_places(
        [],
        [(root, StructuralPlaceKind::Parameter { position: 0 })],
    )
    .unwrap();
    let goal = relation(LessOrEqual, f64_format, zero.clone(), zero.clone());
    let premises = [
        relation(LessOrEqual, f64_format, zero.clone(), current),
        relation(LessOrEqual, f64_format, entry, zero),
    ];
    assert!(
        accept_proof_evidence(
            &context,
            &goal,
            &premises,
            &[],
            &proof_evidence(goal.clone(), &premises)
        )
        .is_err()
    );
}

#[test]
fn ieee_equality_supplies_bidirectional_nonstrict_edges_on_all_small_model_triples() {
    use IeeeFloatComparisonKind::{Equal, LessOrEqual, LessThan};

    let model = model::Model::new();
    for embedding in [model::Format::F32, model::Format::F64] {
        let declared = format(embedding);
        for (first_index, first_val) in model.values.iter().enumerate() {
            let first = literal(*first_val, embedding);
            for (second_index, second_val) in model.values.iter().enumerate() {
                let second = literal(*second_val, embedding);
                let first_second = model.pairs[first_index][second_index];
                for (third_index, third_val) in model.values.iter().enumerate() {
                    let third = literal(*third_val, embedding);
                    let second_third = model.pairs[second_index][third_index];
                    let first_third = model.pairs[first_index][third_index];
                    let rel = |kind, left: &ScalarTerm, right: &ScalarTerm| {
                        relation(kind, declared, left.clone(), right.clone())
                    };
                    if first_second.equal {
                        if second_third.less {
                            assert!(first_third.less);
                            check_chain(
                                &rel(LessThan, &first, &third),
                                &[rel(Equal, &first, &second), rel(LessThan, &second, &third)],
                            )
                            .unwrap();
                        }
                        if second_third.less_or_equal {
                            assert!(first_third.less_or_equal);
                            check_chain(
                                &rel(LessOrEqual, &first, &third),
                                &[
                                    rel(Equal, &second, &first),
                                    rel(LessOrEqual, &second, &third),
                                ],
                            )
                            .unwrap();
                        }
                    }
                    if first_second.equal && second_third.equal {
                        assert!(first_third.equal);
                        check_chain(
                            &rel(Equal, &first, &third),
                            &[rel(Equal, &first, &second), rel(Equal, &third, &second)],
                        )
                        .unwrap();
                    }
                    if first_second.less && second_third.equal {
                        assert!(first_third.less);
                        check_chain(
                            &rel(LessThan, &first, &third),
                            &[rel(LessThan, &first, &second), rel(Equal, &third, &second)],
                        )
                        .unwrap();
                    }
                }
            }
        }
    }
    // Negative controls: `Equal` alone never justifies strict `<`, and an
    // `Equal` conclusion needs equalities alone, never order premises.
    let f64_format = IeeeFloatFormat::Binary64;
    let first = float_var(1, f64_format);
    let second = float_var(2, f64_format);
    let eq = relation(Equal, f64_format, first.clone(), second.clone());
    let lt = relation(LessThan, f64_format, first.clone(), second.clone());
    let le = relation(LessOrEqual, f64_format, first.clone(), second.clone());
    let ge = relation(LessOrEqual, f64_format, second, first);
    assert!(check_chain(&lt, [&eq]).is_err());
    check_chain(&eq, [&eq]).unwrap();
    assert!(check_chain(&eq, [&le, &ge]).is_err());
    assert!(check_chain(&eq, [&le]).is_err());
    assert!(check_chain(&eq, []).is_err());
}
