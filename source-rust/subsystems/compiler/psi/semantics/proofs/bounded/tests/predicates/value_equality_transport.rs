// Integration tests for `ValueEqualityTransport` over boolean, byte-sequence, IEEE float
// field/meaning, and declaration-identity equalities, including cycle and resource bounds.

use crate::common::*;
use proof_admission::{PrimitiveJudgment, ProofNode, ProofRule, accept_proof_evidence};
use semantic_vocabulary::{Proposition, PropositionContext, ScalarTerm, ScalarType, ValueId};
use std::iter::repeat;

fn context() -> PropositionContext {
    PropositionContext::from_value_types(
        (1..=32).map(|identity| (ValueId::new(identity).unwrap(), ScalarType::Boolean)),
    )
    .unwrap()
}

fn equal(left: ScalarTerm, right: ScalarTerm) -> ScalarTerm {
    ScalarTerm::boolean_equal(left, right).unwrap()
}

fn truth() -> ProofNode {
    ProofNode {
        conclusion: Proposition::Truth,
        rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
    }
}

#[test]
fn byte_content_equations_require_the_exact_observation_and_evidence() {
    use semantic_vocabulary::{ByteSequencePredicate, PlaceId, StructuralPlaceKind};
    let roots = [PlaceId::new(1).unwrap(), PlaceId::new(2).unwrap()];
    let context = PropositionContext::from_value_types_and_places(
        [],
        roots.into_iter().enumerate().map(|(position, root)| {
            (
                root,
                StructuralPlaceKind::Parameter {
                    position: position as u32,
                },
            )
        }),
    )
    .unwrap();
    let observation = |root| ScalarTerm::ByteSequencePredicate {
        predicate: ByteSequencePredicate::AsciiOnly,
        root,
        path: Vec::new(),
    };
    let goal = Proposition::Equal(observation(roots[0]), ScalarTerm::Boolean(true));
    let equations = vec![goal.clone()];
    let proof = transport(goal.clone(), axiom_proofs(&equations));
    assert!(accept_proof_evidence(&context, &goal, &[], &equations, &proof).is_ok());
    assert!(accept_proof_evidence(&context, &goal, &[], &[], &proof).is_err());
    for equation in [
        Proposition::Equal(observation(roots[1]), ScalarTerm::Boolean(true)),
        Proposition::Equal(observation(roots[0]), ScalarTerm::Boolean(false)),
    ] {
        let equations = vec![equation];
        let proof = transport(goal.clone(), axiom_proofs(&equations));
        assert!(accept_proof_evidence(&context, &goal, &[], &equations, &proof).is_err());
    }
}

fn axiom_proofs(equations: &[Proposition]) -> Vec<ProofNode> {
    equations
        .iter()
        .enumerate()
        .map(|(index, conclusion)| ProofNode {
            conclusion: conclusion.clone(),
            rule: ProofRule::SemanticAxiom { index },
        })
        .collect()
}

fn transport(goal: Proposition, equalities: Vec<ProofNode>) -> ProofNode {
    ProofNode {
        conclusion: goal,
        rule: ProofRule::ValueEqualityTransport {
            premise: std::sync::Arc::new(truth()),
            equalities: equalities.into_iter().map(std::sync::Arc::new).collect(),
        },
    }
}

fn fixture() -> (Proposition, Vec<Proposition>, ProofNode) {
    let equations = vec![
        Proposition::Truth,
        Proposition::Equal(value(3), equal(value(1), value(2))),
        Proposition::Equal(value(6), equal(value(4), value(5))),
        Proposition::Equal(value(7), equal(value(3), value(6))),
    ];
    let goal = Proposition::Equal(
        value(7),
        equal(equal(value(1), value(2)), equal(value(4), value(5))),
    );
    let proof = transport(
        goal.clone(),
        axiom_proofs(&equations).into_iter().skip(1).collect(),
    );
    (goal, equations, proof)
}

#[test]
fn ambient_equations_cannot_replace_missing_or_unproved_children() {
    let (goal, equations, original) = fixture();
    for mutation in 0..5 {
        let mut proof = original.clone();
        let ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } = &mut proof.rule
        else {
            unreachable!()
        };
        match mutation {
            0 => {
                equalities.remove(0);
            }
            1 => equalities.clear(),
            2 => {
                std::sync::Arc::make_mut(&mut equalities[0]).rule =
                    ProofRule::SemanticAxiom { index: 2 }
            }
            3 => {
                std::sync::Arc::make_mut(&mut equalities[0]).rule =
                    ProofRule::Primitive(PrimitiveJudgment::Truth)
            }
            4 => std::sync::Arc::make_mut(premise).conclusion = Proposition::Falsehood,
            _ => unreachable!(),
        }
        assert!(
            accept_proof_evidence(&context(), &goal, &[], &equations, &proof).is_err(),
            "mutation {mutation}"
        );
    }
    let mut changed = equations.clone();
    changed[1] = Proposition::Equal(value(3), equal(value(1), value(4)));
    assert!(accept_proof_evidence(&context(), &goal, &[], &changed, &original).is_err());
}

#[test]
fn guarded_or_unoriented_equations_are_not_definitions() {
    let equality = Proposition::Equal(value(2), ScalarTerm::boolean_not(value(1)).unwrap());
    let goal = Proposition::Equal(
        ScalarTerm::boolean_not(value(2)).unwrap(),
        ScalarTerm::boolean_not(ScalarTerm::boolean_not(value(1)).unwrap()).unwrap(),
    );
    let Proposition::Equal(left, right) = &equality else {
        unreachable!()
    };
    for original in [
        Proposition::Implication {
            premise: Box::new(Proposition::Falsehood),
            conclusion: Box::new(equality.clone()),
        },
        Proposition::Equal(right.clone(), left.clone()),
    ] {
        let proof = transport(
            goal.clone(),
            vec![ProofNode {
                conclusion: original.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }],
        );
        assert!(accept_proof_evidence(&context(), &goal, &[original], &[], &proof).is_err());
    }
    let reversed = Proposition::Equal(right.clone(), left.clone());
    let proof = transport(
        goal.clone(),
        vec![ProofNode {
            conclusion: equality,
            rule: ProofRule::EqualitySymmetry {
                equality: std::sync::Arc::new(ProofNode {
                    conclusion: reversed.clone(),
                    rule: ProofRule::Assumption { index: 0 },
                }),
            },
        }],
    );
    assert!(accept_proof_evidence(&context(), &goal, &[reversed], &[], &proof).is_ok());
}

#[test]
fn cyclic_and_expanding_equations_fail_with_bounded_work() {
    for equations in [
        vec![
            Proposition::Equal(value(1), value(2)),
            Proposition::Equal(value(2), value(1)),
        ],
        (1..=20)
            .map(|identity| {
                Proposition::Equal(
                    value(identity),
                    equal(value(identity + 1), value(identity + 1)),
                )
            })
            .collect(),
    ] {
        let goal = Proposition::Equal(value(1), value(1));
        let proof = transport(goal.clone(), axiom_proofs(&equations));
        assert!(accept_proof_evidence(&context(), &goal, &[], &equations, &proof).is_err());
    }
}

#[test]
fn borrowed_equations_are_bounded_before_cloning_or_traversing_the_whole_roster() {
    use proof_admission::{PredicateDenotationError, check_value_equality_denotation};
    let equation = Proposition::Equal(value(1), value(2));
    // An unbounded borrowed iterator must terminate at the shared input limit,
    // without first materializing a roster or cloning all of its terms.
    assert_eq!(
        check_value_equality_denotation(&context(), &Proposition::Truth, repeat(&equation)),
        Err(PredicateDenotationError::ResourceLimitExceeded),
    );
    let mut deep = value(2);
    for _ in 0..65 {
        deep = ScalarTerm::BooleanNot {
            operand: Box::new(deep),
        };
    }
    let equation = Proposition::Equal(value(1), deep);
    assert_eq!(
        check_value_equality_denotation(&context(), &Proposition::Truth, [&equation]),
        Err(PredicateDenotationError::ResourceLimitExceeded),
    );
}

mod float_fields {
    use super::{ProofNode, ProofRule, accept_proof_evidence, axiom_proofs, transport};
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue,
        PlaceId, Proposition, PropositionContext, ScalarTerm, ScalarType, StructuralFieldId,
        StructuralPlaceKind, ValueId,
    };

    fn context(format: IeeeFloatFormat) -> PropositionContext {
        PropositionContext::from_value_types_and_places(
            (1..=2).map(|identity| {
                (
                    ValueId::new(identity).unwrap(),
                    ScalarType::IeeeFloat(format),
                )
            }),
            (1..=2).map(|identity| {
                (
                    PlaceId::new(identity).unwrap(),
                    StructuralPlaceKind::Parameter {
                        position: identity as u32 - 1,
                    },
                )
            }),
        )
        .unwrap()
    }

    fn field(root: u64, member: u64, format: IeeeFloatFormat) -> ScalarTerm {
        ScalarTerm::ieee_float_field_path(
            PlaceId::new(root).unwrap(),
            vec![CanonicalStructuralPathSegment::Field(
                StructuralFieldId::new(member).unwrap(),
            )],
            format,
        )
    }

    fn value(identity: u64, format: IeeeFloatFormat) -> ScalarTerm {
        ScalarTerm::value(
            ValueId::new(identity).unwrap(),
            ScalarType::IeeeFloat(format),
        )
    }

    fn proof(goal: Proposition, equations: &[Proposition]) -> ProofNode {
        let premise = match &goal {
            // Exact float identity remains an identity after denotation.
            // A closed IEEE comparison stays that comparison, so Truth does not discharge it.
            Proposition::Equal(_, right) => ProofNode {
                conclusion: Proposition::Equal(right.clone(), right.clone()),
                rule: ProofRule::Primitive(super::PrimitiveJudgment::ReflexiveEquality),
            },
            _ => super::truth(),
        };
        let mut proof = transport(goal, axiom_proofs(equations));
        let ProofRule::ValueEqualityTransport {
            premise: supplied, ..
        } = &mut proof.rule
        else {
            unreachable!()
        };
        *std::sync::Arc::make_mut(supplied) = premise;
        proof
    }

    #[test]
    fn store_and_read_equations_transport_through_the_same_exact_field() {
        for literal in [
            IeeeFloatValue::Binary32(0x3f00_0000),
            IeeeFloatValue::Binary64(0x3fe0_0000_0000_0000),
        ] {
            let format = literal.format();
            let literal = ScalarTerm::IeeeFloatLiteral(literal);
            let equations = [
                Proposition::Equal(value(1, format), literal.clone()),
                Proposition::Equal(field(1, 1, format), value(1, format)),
                Proposition::Equal(value(2, format), field(1, 1, format)),
            ];
            for subject in [field(1, 1, format), value(2, format)] {
                let goal = Proposition::Equal(subject, literal.clone());
                let accepted = accept_proof_evidence(
                    &context(format),
                    &goal,
                    &[],
                    &equations,
                    &proof(goal.clone(), &equations),
                )
                .unwrap();
                assert!(matches!(
                    accepted.mathematical_core,
                    proof_admission::MathematicalCoreDecision::Judged(_)
                ));
            }
            let goal = Proposition::Equal(value(2, format), literal);
            let mut missing = proof(goal.clone(), &equations);
            let ProofRule::ValueEqualityTransport { equalities, .. } = &mut missing.rule else {
                unreachable!()
            };
            equalities.remove(1);
            assert!(
                accept_proof_evidence(&context(format), &goal, &[], &equations, &missing).is_err()
            );
        }
    }

    #[test]
    fn conditional_wrong_identity_and_wrong_format_equations_cannot_rewrite_a_field() {
        let format = IeeeFloatFormat::Binary32;
        let literal = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0x3f00_0000));
        let goal = Proposition::Equal(field(1, 1, format), literal.clone());
        for equation in [
            Proposition::Implication {
                premise: Box::new(Proposition::Falsehood),
                conclusion: Box::new(goal.clone()),
            },
            Proposition::Equal(field(2, 1, format), literal.clone()),
            Proposition::Equal(field(1, 2, format), literal),
            Proposition::Equal(
                field(1, 1, IeeeFloatFormat::Binary64),
                ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x3fe0_0000_0000_0000)),
            ),
        ] {
            let equations = [equation];
            assert!(
                accept_proof_evidence(
                    &context(format),
                    &goal,
                    &[],
                    &equations,
                    &proof(goal.clone(), &equations)
                )
                .is_err()
            );
        }
    }

    #[test]
    fn field_value_cycles_fail_with_bounded_work() {
        use proof_admission::{PredicateDenotationError, check_value_equality_denotation};
        let format = IeeeFloatFormat::Binary32;
        let equations = [
            Proposition::Equal(field(1, 1, format), value(1, format)),
            Proposition::Equal(value(1, format), field(1, 1, format)),
        ];
        let goal = Proposition::Equal(field(1, 1, format), field(1, 1, format));
        assert_eq!(
            check_value_equality_denotation(&context(format), &goal, &equations),
            Err(PredicateDenotationError::CyclicValueEquality)
        );
        assert!(
            accept_proof_evidence(
                &context(format),
                &goal,
                &[],
                &equations,
                &proof(goal.clone(), &equations)
            )
            .is_err()
        );
    }

    #[test]
    fn field_bit_identity_does_not_become_ieee_equality() {
        for (bits, other_bits) in [
            (
                IeeeFloatValue::Binary32(0x7fc0_1234),
                IeeeFloatValue::Binary32(0x7fc0_1235),
            ),
            (
                IeeeFloatValue::Binary64(0x7ff8_0000_0000_1234),
                IeeeFloatValue::Binary64(0x7ff8_0000_0000_1235),
            ),
            (
                IeeeFloatValue::Binary32(0x8000_0000),
                IeeeFloatValue::Binary32(0),
            ),
            (
                IeeeFloatValue::Binary64(0x8000_0000_0000_0000),
                IeeeFloatValue::Binary64(0),
            ),
        ] {
            let format = bits.format();
            let subject = field(1, 1, format);
            let literal = ScalarTerm::IeeeFloatLiteral(bits);
            let equations = [Proposition::Equal(subject.clone(), literal.clone())];
            for (right, accepted) in [
                (literal, true),
                (ScalarTerm::IeeeFloatLiteral(other_bits), false),
            ] {
                let goal = Proposition::Equal(subject.clone(), right);
                assert_eq!(
                    accept_proof_evidence(
                        &context(format),
                        &goal,
                        &[],
                        &equations,
                        &proof(goal.clone(), &equations)
                    )
                    .is_ok(),
                    accepted
                );
            }
            for kind in [
                IeeeFloatComparisonKind::Equal,
                IeeeFloatComparisonKind::NotEqual,
            ] {
                let goal = Proposition::ScalarIeeeFloatComparison {
                    kind,
                    format,
                    left: subject.clone(),
                    right: subject.clone(),
                };
                assert!(
                    accept_proof_evidence(
                        &context(format),
                        &goal,
                        &[],
                        &equations,
                        &proof(goal.clone(), &equations)
                    )
                    .is_err(),
                    "{format:?} {kind:?} stays a relation, so Truth does not discharge it"
                );
            }
        }
    }
}

#[test]
fn application_reads_use_only_the_exact_proved_application_equality() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarApplicationId};
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let carrier = ScalarType::Integer(integer);
    let id = ValueId::new(1).unwrap();
    let context = PropositionContext::from_value_types([(id, carrier)]).unwrap();
    let application = |identity| ScalarTerm::Application {
        application: ScalarApplicationId::new(identity).unwrap(),
        scalar_type: carrier,
    };
    let value = ScalarTerm::value(id, carrier);
    let four = ScalarTerm::integer(integer, IntegerValue::Unsigned(4)).unwrap();
    let read = Proposition::Equal(value.clone(), application(1));
    let goal = Proposition::Equal(value, four.clone());
    let observed = [
        (
            "exact application",
            Proposition::Equal(application(1), four.clone()),
            true,
            true,
        ),
        (
            "another application",
            Proposition::Equal(application(2), four.clone()),
            true,
            false,
        ),
        (
            "missing read",
            Proposition::Equal(application(1), four),
            false,
            false,
        ),
    ]
    .map(|(name, requirement, include_read, accepted)| {
        let assumptions = [requirement.clone()];
        let axioms = [read.clone()];
        let mut equalities = vec![ProofNode {
            conclusion: requirement,
            rule: ProofRule::Assumption { index: 0 },
        }];
        if include_read {
            equalities.push(ProofNode {
                conclusion: read.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            });
        }
        let proof = transport(goal.clone(), equalities);
        let result = accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof);
        let missing = accept_proof_evidence(&context, &goal, &[], &axioms, &proof);
        eprintln!("{name}: {result:?}; missing requirement: {missing:?}");
        (name, result.is_ok(), missing.is_err(), accepted)
    });
    for (name, result, missing_refused, accepted) in observed {
        assert_eq!(result, accepted, "{name}");
        assert!(missing_refused, "{name} must retain its proved requirement");
    }
}

#[test]
fn float_meaning_applications_transport_across_float_and_integer_equalities() {
    use numerics::float_semantics::{FloatSemanticOperation, FloatSemanticValueKind};
    use numerics::integer_carrier::FixedInteger;
    use semantic_vocabulary::{
        ClauseIdentity, IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue, IntegerType,
    };
    use std::sync::Arc;

    let format = IeeeFloatFormat::Binary64;
    let f64_ty = ScalarType::IeeeFloat(format);
    let i32_carrier = FixedInteger::signed(32);
    let i32_ty = ScalarType::Integer(IntegerType::from_fixed(i32_carrier).unwrap());

    let value_id = ValueId::new(1).unwrap();
    let result_id = ValueId::new(2).unwrap();
    let other_float_id = ValueId::new(3).unwrap();
    let int_a_id = ValueId::new(4).unwrap();
    let int_b_id = ValueId::new(5).unwrap();
    let int_other_id = ValueId::new(6).unwrap();

    let context = PropositionContext::from_value_types([
        (value_id, f64_ty),
        (result_id, f64_ty),
        (other_float_id, f64_ty),
        (int_a_id, i32_ty),
        (int_b_id, i32_ty),
        (int_other_id, i32_ty),
    ])
    .unwrap();

    let value = ScalarTerm::value(value_id, f64_ty);
    let result = ScalarTerm::value(result_id, f64_ty);
    let other_float = ScalarTerm::value(other_float_id, f64_ty);
    let zero = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0));
    let int_a = ScalarTerm::value(int_a_id, i32_ty);
    let int_b = ScalarTerm::value(int_b_id, i32_ty);
    let int_other = ScalarTerm::value(int_other_id, i32_ty);

    let negate = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "negate",
        &[
            FloatSemanticValueKind::Format,
            FloatSemanticValueKind::Meaning,
        ],
        FloatSemanticValueKind::Meaning,
    )
    .unwrap()
    .contract_identity();
    let sqrt = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "square_root",
        &[
            FloatSemanticValueKind::Format,
            FloatSemanticValueKind::Meaning,
        ],
        FloatSemanticValueKind::Meaning,
    )
    .unwrap()
    .contract_identity();
    let from_i32 = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "from_integer",
        &[
            FloatSemanticValueKind::Format,
            FloatSemanticValueKind::Integer(i32_carrier),
        ],
        FloatSemanticValueKind::Meaning,
    )
    .unwrap()
    .contract_identity();

    // Disjunction matching `core::math::abs_f64`: transporting `result = 0.0`
    // or `result = value` rewrites `result` inside the inactive `negate` arm too.
    let eq_zero_cmp = Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::Equal,
        format,
        left: zero.clone(),
        right: value.clone(),
    };
    let lt_zero_cmp = Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::LessThan,
        format,
        left: value.clone(),
        right: zero.clone(),
    };
    let abs_arm_zero = |subject: ScalarTerm| {
        Proposition::Conjunction(vec![
            eq_zero_cmp.clone(),
            Proposition::DeclarationIdentity(
                ClauseIdentity::float_projection_equality(subject, zero.clone()).unwrap(),
            ),
        ])
    };
    let abs_arm_neg = |subject: ScalarTerm| {
        Proposition::Conjunction(vec![
            lt_zero_cmp.clone(),
            Proposition::DeclarationIdentity(
                ClauseIdentity::float_result_equation(subject, negate, format, [value.clone()])
                    .unwrap(),
            ),
        ])
    };
    let abs_arm_pos = |subject: ScalarTerm| {
        Proposition::DeclarationIdentity(
            ClauseIdentity::float_projection_equality(subject, value.clone()).unwrap(),
        )
    };
    let abs_goal = Proposition::Disjunction(vec![
        abs_arm_zero(result.clone()),
        abs_arm_neg(result.clone()),
        abs_arm_pos(result.clone()),
    ]);

    // Case 1: `result == 0.0` with `value == 0.0` discharges arm 0 while
    // rewriting `result -> 0.0` in the inactive `negate` and positive arms.
    let eq_result_zero = Proposition::Equal(result.clone(), zero.clone());
    let prem_zero = Proposition::Disjunction(vec![
        eq_zero_cmp.clone(),
        abs_arm_neg(zero.clone()),
        abs_arm_pos(zero.clone()),
    ]);
    let proof_zero = ProofNode {
        conclusion: abs_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: prem_zero,
                rule: ProofRule::DisjunctionIntroduction {
                    index: 0,
                    disjunct: std::sync::Arc::new(ProofNode {
                        conclusion: eq_zero_cmp.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: eq_result_zero.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    accept_proof_evidence(
        &context,
        &abs_goal,
        std::slice::from_ref(&eq_zero_cmp),
        std::slice::from_ref(&eq_result_zero),
        &proof_zero,
    )
    .unwrap();

    // Case 2: `result == value` aliases `result` and `value` inside the
    // inactive `negate` arm (re-interning the shared projection slot).
    let eq_result_value = Proposition::Equal(result.clone(), value.clone());
    let prem_value = Proposition::Disjunction(vec![
        abs_arm_zero(value.clone()),
        abs_arm_neg(value.clone()),
        Proposition::Truth,
    ]);
    let proof_value = ProofNode {
        conclusion: abs_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: prem_value,
                rule: ProofRule::DisjunctionIntroduction {
                    index: 2,
                    disjunct: std::sync::Arc::new(truth()),
                },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: eq_result_value.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    accept_proof_evidence(
        &context,
        &abs_goal,
        &[],
        std::slice::from_ref(&eq_result_value),
        &proof_value,
    )
    .unwrap();

    // Case 3: Direct transport of a `FloatMeaning` application with both float
    // and integer operands (`from_integer`), plus negative twins.
    let from_int_premise = Proposition::DeclarationIdentity(
        ClauseIdentity::float_result_equation(value.clone(), from_i32, format, [int_b.clone()])
            .unwrap(),
    );
    let from_int_goal = Proposition::DeclarationIdentity(
        ClauseIdentity::float_result_equation(result.clone(), from_i32, format, [int_a.clone()])
            .unwrap(),
    );
    let eq_int = Proposition::Equal(int_a.clone(), int_b.clone());
    let direct_axioms = [eq_result_value.clone(), eq_int.clone()];
    let direct_proof = ProofNode {
        conclusion: from_int_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: from_int_premise.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: axiom_proofs(&direct_axioms)
                .into_iter()
                .map(Arc::new)
                .collect(),
        },
    };
    accept_proof_evidence(
        &context,
        &from_int_goal,
        std::slice::from_ref(&from_int_premise),
        &direct_axioms,
        &direct_proof,
    )
    .unwrap();

    // Negative twin 1: wrong float equality (`other_float == value`).
    let wrong_float_axioms = [
        Proposition::Equal(other_float.clone(), value.clone()),
        eq_int,
    ];
    let wrong_float_proof = ProofNode {
        conclusion: from_int_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: from_int_premise.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: axiom_proofs(&wrong_float_axioms)
                .into_iter()
                .map(Arc::new)
                .collect(),
        },
    };
    assert!(
        accept_proof_evidence(
            &context,
            &from_int_goal,
            std::slice::from_ref(&from_int_premise),
            &wrong_float_axioms,
            &wrong_float_proof,
        )
        .is_err()
    );

    // Negative twin 2: wrong integer equality (`int_other == int_b`).
    let wrong_int_axioms = [
        eq_result_value.clone(),
        Proposition::Equal(int_other, int_b),
    ];
    let wrong_int_proof = ProofNode {
        conclusion: from_int_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: from_int_premise.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: axiom_proofs(&wrong_int_axioms)
                .into_iter()
                .map(Arc::new)
                .collect(),
        },
    };
    assert!(
        accept_proof_evidence(
            &context,
            &from_int_goal,
            std::slice::from_ref(&from_int_premise),
            &wrong_int_axioms,
            &wrong_int_proof,
        )
        .is_err()
    );

    // Negative twin 3: mismatched semantic operation (`negate` premise cannot
    // transport into a `square_root` conclusion).
    let neg_premise = Proposition::DeclarationIdentity(
        ClauseIdentity::float_result_equation(value.clone(), negate, format, [other_float.clone()])
            .unwrap(),
    );
    let sqrt_goal = Proposition::DeclarationIdentity(
        ClauseIdentity::float_result_equation(result, sqrt, format, [other_float]).unwrap(),
    );
    let wrong_op_proof = ProofNode {
        conclusion: sqrt_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: neg_premise.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![Arc::new(ProofNode {
                conclusion: eq_result_value.clone(),
                rule: ProofRule::SemanticAxiom { index: 0 },
            })],
        },
    };
    assert!(
        accept_proof_evidence(
            &context,
            &sqrt_goal,
            std::slice::from_ref(&neg_premise),
            std::slice::from_ref(&eq_result_value),
            &wrong_op_proof,
        )
        .is_err()
    );
}

#[test]
fn symmetric_ieee_float_equality_transports_across_reordered_operands() {
    use semantic_vocabulary::{IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue};
    use std::sync::Arc;

    for (format, zero_val) in [
        (IeeeFloatFormat::Binary32, IeeeFloatValue::Binary32(0)),
        (IeeeFloatFormat::Binary64, IeeeFloatValue::Binary64(0)),
    ] {
        let fty = ScalarType::IeeeFloat(format);
        let value_id = ValueId::new(1).unwrap();
        let temp_zero_id = ValueId::new(2).unwrap();
        let other_id = ValueId::new(3).unwrap();
        let context = PropositionContext::from_value_types([
            (value_id, fty),
            (temp_zero_id, fty),
            (other_id, fty),
        ])
        .unwrap();

        let value = ScalarTerm::value(value_id, fty);
        let temp_zero = ScalarTerm::value(temp_zero_id, fty);
        let other = ScalarTerm::value(other_id, fty);
        let zero = ScalarTerm::IeeeFloatLiteral(zero_val);
        let eq_temp_zero = Proposition::Equal(temp_zero.clone(), zero.clone());
        let eq_other_zero = Proposition::Equal(other, zero.clone());

        // Positive 1 & 2: `Equal` and `NotEqual` swap `(value, temp_zero)` -> `(0.0, value)`
        // when `temp_zero = 0.0` moves the literal before the value in canonical order.
        for kind in [
            IeeeFloatComparisonKind::Equal,
            IeeeFloatComparisonKind::NotEqual,
        ] {
            let premise = Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left: value.clone(),
                right: temp_zero.clone(),
            };
            let goal = Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left: zero.clone(),
                right: value.clone(),
            };
            let proof = ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::ValueEqualityTransport {
                    premise: Arc::new(ProofNode {
                        conclusion: premise.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    equalities: vec![Arc::new(ProofNode {
                        conclusion: eq_temp_zero.clone(),
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    })],
                },
            };
            accept_proof_evidence(
                &context,
                &goal,
                std::slice::from_ref(&premise),
                std::slice::from_ref(&eq_temp_zero),
                &proof,
            )
            .unwrap();

            // Negative twin: unrelated equality `other == 0.0` cannot swap `temp_zero`.
            let bad_proof = ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::ValueEqualityTransport {
                    premise: Arc::new(ProofNode {
                        conclusion: premise.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    equalities: vec![Arc::new(ProofNode {
                        conclusion: eq_other_zero.clone(),
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    })],
                },
            };
            assert!(
                accept_proof_evidence(
                    &context,
                    &goal,
                    std::slice::from_ref(&premise),
                    std::slice::from_ref(&eq_other_zero),
                    &bad_proof,
                )
                .is_err()
            );
        }

        // Positive 3: `!(value == temp_zero)` transports across `temp_zero == 0.0`
        // to `0.0 != value` and `!(0.0 == value)`.
        let neg_premise = Proposition::Implication {
            premise: Box::new(Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::Equal,
                format,
                left: value.clone(),
                right: temp_zero.clone(),
            }),
            conclusion: Box::new(Proposition::Falsehood),
        };
        for goal in [
            Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::NotEqual,
                format,
                left: zero.clone(),
                right: value.clone(),
            },
            Proposition::Implication {
                premise: Box::new(Proposition::ScalarIeeeFloatComparison {
                    kind: IeeeFloatComparisonKind::Equal,
                    format,
                    left: zero.clone(),
                    right: value.clone(),
                }),
                conclusion: Box::new(Proposition::Falsehood),
            },
        ] {
            let proof = ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::ValueEqualityTransport {
                    premise: Arc::new(ProofNode {
                        conclusion: neg_premise.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    equalities: vec![Arc::new(ProofNode {
                        conclusion: eq_temp_zero.clone(),
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    })],
                },
            };
            accept_proof_evidence(
                &context,
                &goal,
                std::slice::from_ref(&neg_premise),
                std::slice::from_ref(&eq_temp_zero),
                &proof,
            )
            .unwrap();
        }

        // Negative twins: asymmetric comparisons (`<`, `<=`) must never swap operands.
        for kind in [
            IeeeFloatComparisonKind::LessThan,
            IeeeFloatComparisonKind::LessOrEqual,
        ] {
            let premise = Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left: value.clone(),
                right: temp_zero.clone(),
            };
            let swapped_goal = Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left: zero.clone(),
                right: value.clone(),
            };
            let bad_proof = ProofNode {
                conclusion: swapped_goal.clone(),
                rule: ProofRule::ValueEqualityTransport {
                    premise: Arc::new(ProofNode {
                        conclusion: premise.clone(),
                        rule: ProofRule::Assumption { index: 0 },
                    }),
                    equalities: vec![Arc::new(ProofNode {
                        conclusion: eq_temp_zero.clone(),
                        rule: ProofRule::SemanticAxiom { index: 0 },
                    })],
                },
            };
            assert!(
                accept_proof_evidence(
                    &context,
                    &swapped_goal,
                    std::slice::from_ref(&premise),
                    std::slice::from_ref(&eq_temp_zero),
                    &bad_proof,
                )
                .is_err()
            );
        }
    }
}

#[test]
fn declaration_identity_scalar_operands_transport_with_negative_twins() {
    use semantic_vocabulary::{
        ClauseCarrier, ClauseDeclaration, ClauseIdentity, ClauseOperand, ClauseValue, IntegerSign,
        IntegerType, IntegerValue,
    };
    use std::sync::Arc;

    let kept_id = ValueId::new(1).unwrap();
    let result_id = ValueId::new(2).unwrap();
    let count_id = ValueId::new(3).unwrap();
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_scalar = ScalarType::Integer(u64_ty);
    let context = PropositionContext::from_value_types([
        (kept_id, ScalarType::Boolean),
        (result_id, ScalarType::Boolean),
        (count_id, u64_scalar),
    ])
    .unwrap();

    let kept = ScalarTerm::value(kept_id, ScalarType::Boolean);
    let result = ScalarTerm::value(result_id, ScalarType::Boolean);
    let count = ScalarTerm::value(count_id, u64_scalar);
    let seven = ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(7)).unwrap();

    let ensures_clause = |declaration: &str, arg_bool: ScalarTerm, arg_int: ScalarTerm| {
        Proposition::DeclarationIdentity(ClauseIdentity {
            values: vec![
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                    operand: ClauseOperand::Scalar(kept.clone()),
                },
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                    operand: ClauseOperand::Scalar(arg_bool),
                },
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(u64_scalar),
                    operand: ClauseOperand::Scalar(arg_int),
                },
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                    operand: ClauseOperand::Application {
                        declaration: ClauseDeclaration::selected(
                            "BoolStep",
                            declaration,
                            declaration,
                        ),
                        arguments: vec![0, 1, 2],
                    },
                },
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                    operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
                },
            ],
            left: 3,
            right: 4,
        })
    };

    let premise = ensures_clause("A::ensures", result.clone(), count.clone());
    let goal = ensures_clause("A::ensures", ScalarTerm::Boolean(true), seven.clone());
    let eq_bool = Proposition::Equal(result.clone(), ScalarTerm::Boolean(true));
    let eq_int = Proposition::Equal(count.clone(), seven.clone());

    // Positive: rewriting both boolean and integer scalar operands via proved
    // equalities checks cleanly through the mathematical kernel.
    let proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: premise.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![
                Arc::new(ProofNode {
                    conclusion: eq_bool.clone(),
                    rule: ProofRule::Assumption { index: 1 },
                }),
                Arc::new(ProofNode {
                    conclusion: eq_int.clone(),
                    rule: ProofRule::Assumption { index: 2 },
                }),
            ],
        },
    };
    accept_proof_evidence(
        &context,
        &goal,
        &[premise.clone(), eq_bool.clone(), eq_int.clone()],
        &[],
        &proof,
    )
    .unwrap();

    // Negative twin 1: wrong equality (`result == false`) must be refused.
    let wrong_eq = Proposition::Equal(result, ScalarTerm::Boolean(false));
    let bad_eq_proof = ProofNode {
        conclusion: goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: premise.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![
                Arc::new(ProofNode {
                    conclusion: wrong_eq.clone(),
                    rule: ProofRule::Assumption { index: 1 },
                }),
                Arc::new(ProofNode {
                    conclusion: eq_int.clone(),
                    rule: ProofRule::Assumption { index: 2 },
                }),
            ],
        },
    };
    assert!(
        accept_proof_evidence(
            &context,
            &goal,
            &[premise.clone(), wrong_eq, eq_int.clone()],
            &[],
            &bad_eq_proof,
        )
        .is_err()
    );

    // Negative twin 2: distinct declaration (`B::ensures` vs `A::ensures`) must
    // never share a skeleton predicate even with valid equalities.
    let other_decl_goal = ensures_clause("B::ensures", ScalarTerm::Boolean(true), seven);
    let bad_decl_proof = ProofNode {
        conclusion: other_decl_goal.clone(),
        rule: ProofRule::ValueEqualityTransport {
            premise: Arc::new(ProofNode {
                conclusion: premise.clone(),
                rule: ProofRule::Assumption { index: 0 },
            }),
            equalities: vec![
                Arc::new(ProofNode {
                    conclusion: eq_bool.clone(),
                    rule: ProofRule::Assumption { index: 1 },
                }),
                Arc::new(ProofNode {
                    conclusion: eq_int.clone(),
                    rule: ProofRule::Assumption { index: 2 },
                }),
            ],
        },
    };
    assert!(
        accept_proof_evidence(
            &context,
            &other_decl_goal,
            &[premise, eq_bool, eq_int],
            &[],
            &bad_decl_proof,
        )
        .is_err()
    );
}
