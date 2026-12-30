// Integration tests for `ValueEqualityTransport` over boolean, byte-sequence, IEEE float
// field/meaning, and declaration-identity equalities, including cycle and resource bounds.

use std::iter::repeat;
use std::slice::from_ref;
use std::sync::Arc;

use crate::common::*;
use numerics::float_semantics::{FloatSemanticOperation, FloatSemanticValueKind};
use numerics::integer_carrier::FixedInteger;
use proof_admission::{
    MathematicalCoreDecision, PredicateDenotationError, PrimitiveJudgment, ProofNode, ProofRule,
    accept_proof_evidence, check_value_equality_denotation,
};
use semantic_vocabulary::{
    ByteSequencePredicate, CanonicalStructuralPathSegment, ClauseCarrier, ClauseDeclaration,
    ClauseIdentity, ClauseOperand, ClauseValue, IeeeFloatComparisonKind, IeeeFloatFormat,
    IeeeFloatValue, Proposition, PropositionContext, ScalarApplicationId, ScalarTerm, ScalarType,
    StructuralFieldId, StructuralPlaceKind,
};

fn bool_context() -> PropositionContext {
    PropositionContext::from_value_types((1..=32).map(|identity| {
        (
            value_id(identity),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    }))
    .unwrap()
}

fn transport_from_truth(goal: Proposition, equalities: Vec<Arc<ProofNode>>) -> ProofNode {
    transport_proof(goal, truth_proof(), equalities)
}

#[test]
fn byte_content_equations_require_the_exact_observation_and_evidence() {
    let roots = [place_id(1), place_id(2)];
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
    let goal = prop_eq(observation(roots[0]), ScalarTerm::Boolean(true));
    let equations = [goal.clone()];
    let proof = transport_from_truth(goal.clone(), axiom_arcs(&equations));
    assert!(accept_proof_evidence(&context, &goal, &[], &equations, &proof).is_ok());
    assert!(accept_proof_evidence(&context, &goal, &[], &[], &proof).is_err());
    for equation in [
        prop_eq(observation(roots[1]), ScalarTerm::Boolean(true)),
        prop_eq(observation(roots[0]), ScalarTerm::Boolean(false)),
    ] {
        let equations = [equation];
        let proof = transport_from_truth(goal.clone(), axiom_arcs(&equations));
        assert!(accept_proof_evidence(&context, &goal, &[], &equations, &proof).is_err());
    }
}

fn fixture() -> (Proposition, Vec<Proposition>, ProofNode) {
    let equations = vec![
        Proposition::Truth,
        prop_eq(value(3), bool_eq(value(1), value(2))),
        prop_eq(value(6), bool_eq(value(4), value(5))),
        prop_eq(value(7), bool_eq(value(3), value(6))),
    ];
    let goal = prop_eq(
        value(7),
        bool_eq(bool_eq(value(1), value(2)), bool_eq(value(4), value(5))),
    );
    let proof = transport_from_truth(
        goal.clone(),
        axiom_arcs(&equations).into_iter().skip(1).collect(),
    );
    (goal, equations, proof)
}

#[test]
fn ambient_equations_cannot_replace_missing_or_unproved_children() {
    let context = bool_context();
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
            2 => Arc::make_mut(&mut equalities[0]).rule = ProofRule::SemanticAxiom { index: 2 },
            3 => {
                Arc::make_mut(&mut equalities[0]).rule =
                    ProofRule::Primitive(PrimitiveJudgment::Truth)
            }
            4 => Arc::make_mut(premise).conclusion = Proposition::Falsehood,
            _ => unreachable!(),
        }
        assert!(
            accept_proof_evidence(&context, &goal, &[], &equations, &proof).is_err(),
            "mutation {mutation}"
        );
    }
    let mut changed = equations;
    changed[1] = prop_eq(value(3), bool_eq(value(1), value(4)));
    assert!(accept_proof_evidence(&context, &goal, &[], &changed, &original).is_err());
}

#[test]
fn guarded_or_unoriented_equations_are_not_definitions() {
    let context = bool_context();
    let left = value(2);
    let right = bool_not(value(1));
    let equality = prop_eq(left.clone(), right.clone());
    let goal = prop_eq(bool_not(value(2)), bool_not(bool_not(value(1))));
    let reversed = prop_eq(right, left);
    for original in [
        implication(Proposition::Falsehood, equality.clone()),
        reversed.clone(),
    ] {
        let proof = transport_from_truth(goal.clone(), vec![assume_arc(original.clone(), 0)]);
        assert!(accept_proof_evidence(&context, &goal, &[original], &[], &proof).is_err());
    }
    let symmetric = proof_of(
        equality,
        ProofRule::EqualitySymmetry {
            equality: assume_arc(reversed.clone(), 0),
        },
    );
    let proof = transport_from_truth(goal.clone(), vec![Arc::new(symmetric)]);
    assert!(accept_proof_evidence(&context, &goal, &[reversed], &[], &proof).is_ok());
}

#[test]
fn cyclic_and_expanding_equations_fail_with_bounded_work() {
    let context = bool_context();
    for equations in [
        vec![prop_eq(value(1), value(2)), prop_eq(value(2), value(1))],
        (1..=20)
            .map(|identity| {
                prop_eq(
                    value(identity),
                    bool_eq(value(identity + 1), value(identity + 1)),
                )
            })
            .collect(),
    ] {
        let goal = prop_eq(value(1), value(1));
        let proof = transport_from_truth(goal.clone(), axiom_arcs(&equations));
        assert!(accept_proof_evidence(&context, &goal, &[], &equations, &proof).is_err());
    }
}

#[test]
fn borrowed_equations_are_bounded_before_cloning_or_traversing_the_whole_roster() {
    let context = bool_context();
    let equation = prop_eq(value(1), value(2));
    // An unbounded borrowed iterator must terminate at the shared input limit,
    // without first materializing a roster or cloning all of its terms.
    assert_eq!(
        check_value_equality_denotation(&context, &Proposition::Truth, repeat(&equation)),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    );
    let mut deep = value(2);
    for _ in 0..65 {
        deep = bool_not(deep);
    }
    let equation = prop_eq(value(1), deep);
    assert_eq!(
        check_value_equality_denotation(&context, &Proposition::Truth, [&equation]),
        Err(PredicateDenotationError::ResourceLimitExceeded)
    );
}

mod float_fields {
    use super::*;

    fn context(format: IeeeFloatFormat) -> PropositionContext {
        PropositionContext::from_value_types_and_places(
            (1..=2).map(|identity| (value_id(identity), ScalarType::IeeeFloat(format))),
            (1..=2).map(|identity| {
                (
                    place_id(identity),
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
            place_id(root),
            vec![CanonicalStructuralPathSegment::Field(
                StructuralFieldId::new(member).unwrap(),
            )],
            format,
        )
    }

    fn field_transport_proof(goal: Proposition, equations: &[Proposition]) -> ProofNode {
        // Exact float identity remains an identity after denotation.
        // A closed IEEE comparison stays that comparison, so Truth does not discharge it.
        let premise = match &goal {
            Proposition::Equal(_, right) => proof_of(
                prop_eq(right.clone(), right.clone()),
                ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
            ),
            _ => truth_proof(),
        };
        transport_proof(goal, premise, axiom_arcs(equations))
    }

    #[test]
    fn store_and_read_equations_transport_through_the_same_exact_field() {
        for float_lit in [
            IeeeFloatValue::Binary32(0x3f00_0000),
            IeeeFloatValue::Binary64(0x3fe0_0000_0000_0000),
        ] {
            let format = float_lit.format();
            let literal = ScalarTerm::IeeeFloatLiteral(float_lit);
            let equations = [
                prop_eq(float_var(1, format), literal.clone()),
                prop_eq(field(1, 1, format), float_var(1, format)),
                prop_eq(float_var(2, format), field(1, 1, format)),
            ];
            let ctx = context(format);
            for subject in [field(1, 1, format), float_var(2, format)] {
                let goal = prop_eq(subject, literal.clone());
                let accepted = accept_proof_evidence(
                    &ctx,
                    &goal,
                    &[],
                    &equations,
                    &field_transport_proof(goal.clone(), &equations),
                )
                .unwrap();
                assert!(matches!(
                    accepted.mathematical_core,
                    MathematicalCoreDecision::Judged(_)
                ));
            }
            let goal = prop_eq(float_var(2, format), literal);
            let mut missing = field_transport_proof(goal.clone(), &equations);
            let ProofRule::ValueEqualityTransport { equalities, .. } = &mut missing.rule else {
                unreachable!()
            };
            equalities.remove(1);
            assert!(accept_proof_evidence(&ctx, &goal, &[], &equations, &missing).is_err());
        }
    }

    #[test]
    fn conditional_wrong_identity_and_wrong_format_equations_cannot_rewrite_a_field() {
        let format = IeeeFloatFormat::Binary32;
        let ctx = context(format);
        let literal = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0x3f00_0000));
        let goal = prop_eq(field(1, 1, format), literal.clone());
        for equation in [
            implication(Proposition::Falsehood, goal.clone()),
            prop_eq(field(2, 1, format), literal.clone()),
            prop_eq(field(1, 2, format), literal),
            prop_eq(
                field(1, 1, IeeeFloatFormat::Binary64),
                ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x3fe0_0000_0000_0000)),
            ),
        ] {
            let equations = [equation];
            assert!(
                accept_proof_evidence(
                    &ctx,
                    &goal,
                    &[],
                    &equations,
                    &field_transport_proof(goal.clone(), &equations)
                )
                .is_err()
            );
        }
    }

    #[test]
    fn field_value_cycles_fail_with_bounded_work() {
        let format = IeeeFloatFormat::Binary32;
        let ctx = context(format);
        let equations = [
            prop_eq(field(1, 1, format), float_var(1, format)),
            prop_eq(float_var(1, format), field(1, 1, format)),
        ];
        let goal = prop_eq(field(1, 1, format), field(1, 1, format));
        assert_eq!(
            check_value_equality_denotation(&ctx, &goal, &equations),
            Err(PredicateDenotationError::CyclicValueEquality)
        );
        assert!(
            accept_proof_evidence(
                &ctx,
                &goal,
                &[],
                &equations,
                &field_transport_proof(goal.clone(), &equations)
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
            let ctx = context(format);
            let subject = field(1, 1, format);
            let literal = ScalarTerm::IeeeFloatLiteral(bits);
            let equations = [prop_eq(subject.clone(), literal.clone())];
            for (right, accepted) in [
                (literal, true),
                (ScalarTerm::IeeeFloatLiteral(other_bits), false),
            ] {
                let goal = prop_eq(subject.clone(), right);
                assert_eq!(
                    accept_proof_evidence(
                        &ctx,
                        &goal,
                        &[],
                        &equations,
                        &field_transport_proof(goal.clone(), &equations)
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
                        &ctx,
                        &goal,
                        &[],
                        &equations,
                        &field_transport_proof(goal.clone(), &equations)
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
    let integer_type = unsigned_type(64);
    let carrier = ScalarType::Integer(integer_type);
    let context = int_context(&[1], integer_type);
    let application = |identity| ScalarTerm::Application {
        application: ScalarApplicationId::new(identity).unwrap(),
        scalar_type: carrier,
    };
    let variable = int_var(1, integer_type);
    let four = typed_lit(integer_type, 4);
    let read = prop_eq(variable.clone(), application(1));
    let goal = prop_eq(variable, four.clone());
    for (name, requirement, include_read, accepted) in [
        (
            "exact application",
            prop_eq(application(1), four.clone()),
            true,
            true,
        ),
        (
            "another application",
            prop_eq(application(2), four.clone()),
            true,
            false,
        ),
        ("missing read", prop_eq(application(1), four), false, false),
    ] {
        let mut equalities = vec![assume_arc(requirement.clone(), 0)];
        if include_read {
            equalities.push(axiom_arc(read.clone(), 0));
        }
        let proof = transport_from_truth(goal.clone(), equalities);
        let result = accept_proof_evidence(
            &context,
            &goal,
            from_ref(&requirement),
            from_ref(&read),
            &proof,
        );
        let missing = accept_proof_evidence(&context, &goal, &[], from_ref(&read), &proof);
        assert_eq!(result.is_ok(), accepted, "{name}");
        assert!(
            missing.is_err(),
            "{name} must retain its proved requirement"
        );
    }
}

#[test]
fn float_meaning_applications_transport_across_float_and_integer_equalities() {
    use FloatSemanticValueKind::{Format, Integer, Meaning};

    let format = IeeeFloatFormat::Binary64;
    let f64_ty = ScalarType::IeeeFloat(format);
    let i32_carrier = FixedInteger::signed(32);
    let i32_type = signed_type(32);
    let i32_ty = ScalarType::Integer(i32_type);
    let context = typed_context(&[
        (1, f64_ty),
        (2, f64_ty),
        (3, f64_ty),
        (4, i32_ty),
        (5, i32_ty),
        (6, i32_ty),
    ]);

    let [subject, result, other_float] = [1, 2, 3].map(|raw| float_var(raw, format));
    let [int_first, int_second, int_other] = [4, 5, 6].map(|raw| int_var(raw, i32_type));
    let zero = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0));
    let float_op = |name, params: &[FloatSemanticValueKind]| {
        FloatSemanticOperation::from_source_identity("FloatSemantics", name, params, Meaning)
            .unwrap()
            .contract_identity()
    };
    let negate = float_op("negate", &[Format, Meaning]);
    let sqrt = float_op("square_root", &[Format, Meaning]);
    let from_i32 = float_op("from_integer", &[Format, Integer(i32_carrier)]);
    let proj_eq = |left, right| {
        Proposition::DeclarationIdentity(
            ClauseIdentity::float_projection_equality(left, right).unwrap(),
        )
    };
    let result_eq = |out, contract, arg| {
        Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(out, contract, format, [arg]).unwrap(),
        )
    };

    // Disjunction matching `core::math::abs_f64`: transporting `result = 0.0`
    // or `result = subject` rewrites `result` inside the inactive `negate` arm too.
    let eq_zero_cmp = Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::Equal,
        format,
        left: zero.clone(),
        right: subject.clone(),
    };
    let lt_zero_cmp = Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::LessThan,
        format,
        left: subject.clone(),
        right: zero.clone(),
    };
    let abs_arm_zero =
        |target: ScalarTerm| conjunction([eq_zero_cmp.clone(), proj_eq(target, zero.clone())]);
    let abs_arm_neg = |target: ScalarTerm| {
        conjunction([
            lt_zero_cmp.clone(),
            result_eq(target, negate, subject.clone()),
        ])
    };
    let abs_arm_pos = |target: ScalarTerm| proj_eq(target, subject.clone());
    let abs_goal = disjunction([
        abs_arm_zero(result.clone()),
        abs_arm_neg(result.clone()),
        abs_arm_pos(result.clone()),
    ]);

    // Case 1: `result == 0.0` with `subject == 0.0` discharges arm 0 while
    // rewriting `result -> 0.0` in the inactive `negate` and positive arms.
    let eq_result_zero = prop_eq(result.clone(), zero.clone());
    let prem_zero = disjunction([
        eq_zero_cmp.clone(),
        abs_arm_neg(zero.clone()),
        abs_arm_pos(zero.clone()),
    ]);
    let proof_zero = transport_proof(
        abs_goal.clone(),
        disj_intro_proof(prem_zero, assumption_proof(eq_zero_cmp.clone(), 0), 0),
        vec![axiom_arc(eq_result_zero.clone(), 0)],
    );
    accept_proof_evidence(
        &context,
        &abs_goal,
        from_ref(&eq_zero_cmp),
        from_ref(&eq_result_zero),
        &proof_zero,
    )
    .unwrap();

    // Case 2: `result == subject` aliases `result` and `subject` inside the
    // inactive `negate` arm (re-interning the shared projection slot).
    let eq_result_subject = prop_eq(result.clone(), subject.clone());
    let prem_subject = disjunction([
        abs_arm_zero(subject.clone()),
        abs_arm_neg(subject.clone()),
        Proposition::Truth,
    ]);
    let proof_subject = transport_proof(
        abs_goal.clone(),
        disj_intro_proof(prem_subject, truth_proof(), 2),
        vec![axiom_arc(eq_result_subject.clone(), 0)],
    );
    accept_proof_evidence(
        &context,
        &abs_goal,
        &[],
        from_ref(&eq_result_subject),
        &proof_subject,
    )
    .unwrap();

    // Case 3: Direct transport of a `FloatMeaning` application with both float
    // and integer operands (`from_integer`), plus negative twins.
    let from_int_premise = result_eq(subject.clone(), from_i32, int_second.clone());
    let from_int_goal = result_eq(result.clone(), from_i32, int_first.clone());
    let eq_int = prop_eq(int_first, int_second.clone());
    let check_from_int = |axioms: &[Proposition]| {
        let proof = transport_proof(
            from_int_goal.clone(),
            assumption_proof(from_int_premise.clone(), 0),
            axiom_arcs(axioms),
        );
        accept_proof_evidence(
            &context,
            &from_int_goal,
            from_ref(&from_int_premise),
            axioms,
            &proof,
        )
    };
    check_from_int(&[eq_result_subject.clone(), eq_int.clone()]).unwrap();
    // Negative twin 1: wrong float equality (`other_float == subject`).
    assert!(check_from_int(&[prop_eq(other_float.clone(), subject.clone()), eq_int]).is_err());
    // Negative twin 2: wrong integer equality (`int_other == int_second`).
    assert!(check_from_int(&[eq_result_subject.clone(), prop_eq(int_other, int_second)]).is_err());

    // Negative twin 3: mismatched semantic operation (`negate` premise cannot
    // transport into a `square_root` conclusion).
    let neg_premise = result_eq(subject, negate, other_float.clone());
    let sqrt_goal = result_eq(result, sqrt, other_float);
    let wrong_op_proof = transport_proof(
        sqrt_goal.clone(),
        assumption_proof(neg_premise.clone(), 0),
        vec![axiom_arc(eq_result_subject.clone(), 0)],
    );
    assert!(
        accept_proof_evidence(
            &context,
            &sqrt_goal,
            from_ref(&neg_premise),
            from_ref(&eq_result_subject),
            &wrong_op_proof
        )
        .is_err()
    );
}

#[test]
fn symmetric_ieee_float_equality_transports_across_reordered_operands() {
    use IeeeFloatComparisonKind::{Equal, LessOrEqual, LessThan, NotEqual};

    for (format, zero_val) in [
        (IeeeFloatFormat::Binary32, IeeeFloatValue::Binary32(0)),
        (IeeeFloatFormat::Binary64, IeeeFloatValue::Binary64(0)),
    ] {
        let float_ty = ScalarType::IeeeFloat(format);
        let context = typed_context(&[(1, float_ty), (2, float_ty), (3, float_ty)]);
        let [subject, temp_zero, other] = [1, 2, 3].map(|raw| float_var(raw, format));
        let zero = ScalarTerm::IeeeFloatLiteral(zero_val);
        let eq_temp_zero = prop_eq(temp_zero.clone(), zero.clone());
        let eq_other_zero = prop_eq(other, zero.clone());
        let cmp = |kind, left, right| Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        };
        let run_transport = |premise: &Proposition, goal: &Proposition, axiom: &Proposition| {
            let proof = transport_proof(
                goal.clone(),
                assumption_proof(premise.clone(), 0),
                vec![axiom_arc(axiom.clone(), 0)],
            );
            accept_proof_evidence(&context, goal, from_ref(premise), from_ref(axiom), &proof)
        };

        // Positive 1 & 2: `Equal` and `NotEqual` swap `(subject, temp_zero)` -> `(0.0, subject)`
        // when `temp_zero = 0.0` moves the literal before the value in canonical order.
        for kind in [Equal, NotEqual] {
            let premise = cmp(kind, subject.clone(), temp_zero.clone());
            let goal = cmp(kind, zero.clone(), subject.clone());
            run_transport(&premise, &goal, &eq_temp_zero).unwrap();
            assert!(run_transport(&premise, &goal, &eq_other_zero).is_err());
        }

        // Positive 3: `!(subject == temp_zero)` transports across `temp_zero == 0.0`
        // to `0.0 != subject` and `!(0.0 == subject)`.
        let neg_premise = implication(
            cmp(Equal, subject.clone(), temp_zero.clone()),
            Proposition::Falsehood,
        );
        for goal in [
            cmp(NotEqual, zero.clone(), subject.clone()),
            implication(
                cmp(Equal, zero.clone(), subject.clone()),
                Proposition::Falsehood,
            ),
        ] {
            run_transport(&neg_premise, &goal, &eq_temp_zero).unwrap();
        }

        // Negative twins: asymmetric comparisons (`<`, `<=`) must never swap operands.
        for kind in [LessThan, LessOrEqual] {
            let premise = cmp(kind, subject.clone(), temp_zero.clone());
            let swapped_goal = cmp(kind, zero.clone(), subject.clone());
            assert!(run_transport(&premise, &swapped_goal, &eq_temp_zero).is_err());
        }
    }
}

#[test]
fn declaration_identity_scalar_operands_transport_with_negative_twins() {
    let u64_ty = unsigned_type(64);
    let u64_scalar = ScalarType::Integer(u64_ty);
    let context = typed_context(&[
        (
            1,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            2,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (3, u64_scalar),
    ]);
    let kept = value(1);
    let result = value(2);
    let count = int_var(3, u64_ty);
    let seven = typed_lit(u64_ty, 7);

    let ensures_clause = |declaration: &str, arg_bool: ScalarTerm, arg_int: ScalarTerm| {
        Proposition::DeclarationIdentity(ClauseIdentity {
            values: vec![
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                    operand: ClauseOperand::Scalar(kept.clone()),
                },
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                    operand: ClauseOperand::Scalar(arg_bool),
                },
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(u64_scalar),
                    operand: ClauseOperand::Scalar(arg_int),
                },
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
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
                    carrier: ClauseCarrier::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                    operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
                },
            ],
            left: 3,
            right: 4,
        })
    };

    let premise = ensures_clause("A::ensures", result.clone(), count.clone());
    let goal = ensures_clause("A::ensures", ScalarTerm::Boolean(true), seven.clone());
    let eq_bool = prop_eq(result.clone(), ScalarTerm::Boolean(true));
    let eq_int = prop_eq(count, seven.clone());
    let run_case = |target: &Proposition, first_eq: &Proposition| {
        let assumptions = [premise.clone(), first_eq.clone(), eq_int.clone()];
        let proof = transport_proof(
            target.clone(),
            assumption_proof(premise.clone(), 0),
            vec![
                assume_arc(first_eq.clone(), 1),
                assume_arc(eq_int.clone(), 2),
            ],
        );
        accept_proof_evidence(&context, target, &assumptions, &[], &proof)
    };

    run_case(&goal, &eq_bool).unwrap();
    // Negative twin 1: wrong equality (`result == false`) must be refused.
    assert!(run_case(&goal, &prop_eq(result, ScalarTerm::Boolean(false))).is_err());
    // Negative twin 2: distinct declaration (`B::ensures` vs `A::ensures`) must
    // never share a skeleton predicate even with valid equalities.
    let other_decl_goal = ensures_clause("B::ensures", ScalarTerm::Boolean(true), seven);
    assert!(run_case(&other_decl_goal, &eq_bool).is_err());
}
