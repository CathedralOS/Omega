// Thin one-shot facade delegating directly to the single shared
// `DominatorTrailState` SoA engine in `dominator_trail.rs` (zero duplicate SoA
// storage, propagation, or proof builders).

use std::cmp::Ordering;

use proof_admission::{
    PrimitiveJudgment, ProofNode, ProofRule, compare_integer_math_terms, decide_primitive,
};
use semantic_vocabulary::{IntegerMathTerm, Proposition, PropositionContext, ScalarTerm};
#[cfg(test)]
use semantic_vocabulary::{
    IntegerType, IntegerValue, PlaceId, ScalarType, StructuralCaseId, ValueId,
};

use super::PropositionSlice;
#[cfg(test)]
use super::sorted_math_equal;
use crate::known::ProofValues;

#[derive(Default)]
pub(crate) struct FlatFacts {
    trail: super::dominator_trail::DominatorTrailState,
}

fn checked_primitive(
    context: &PropositionContext,
    goal: Proposition,
    judgment: PrimitiveJudgment,
) -> Option<ProofNode> {
    decide_primitive(context, &goal, judgment)
        .ok()
        .map(|()| ProofNode {
            conclusion: goal,
            rule: ProofRule::Primitive(judgment),
        })
}

impl FlatFacts {
    /// Before collecting a join's connected premises, try the fixed-size
    /// leaves that can be proved from the typed context alone.
    pub(crate) fn premise_free_arrival(
        context: &PropositionContext,
        _values: ProofValues<'_>,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        use IntegerMathTerm::{IntegerLiteral, MathValue};
        use ScalarTerm::{Integer, Value};
        if matches!(
            goal,
            Proposition::Truth
                | Proposition::Equal(Value { .. }, Value { .. })
                | Proposition::LessOrEqual(
                    Value { .. } | Integer { .. },
                    Value { .. } | Integer { .. }
                )
                | Proposition::LessThan(Integer { .. }, Integer { .. })
        ) {
            return Self::try_trivial_goal(context, goal);
        }
        if matches!(
            goal,
            Proposition::IntegerMathLessOrEqual(MathValue { .. }, IntegerLiteral(_))
                | Proposition::IntegerMathLessOrEqual(IntegerLiteral(_), MathValue { .. })
        ) {
            return checked_primitive(
                context,
                goal.clone(),
                PrimitiveJudgment::IntegerCarrierBound,
            );
        }
        None
    }

    /// Discharges premise-free trivial goals (`Truth`, reflexivity, closed
    /// integer literals, carrier bounds) in O(1) without touching premises.
    fn try_trivial_goal(context: &PropositionContext, goal: &Proposition) -> Option<ProofNode> {
        match goal {
            Proposition::Truth => Some(ProofNode {
                conclusion: Proposition::Truth,
                rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
            }),
            Proposition::Equal(left, right) if left == right => {
                checked_primitive(context, goal.clone(), PrimitiveJudgment::ReflexiveEquality)
            }
            Proposition::IntegerMathEqual(left, right) => {
                if left == right {
                    return checked_primitive(
                        context,
                        goal.clone(),
                        PrimitiveJudgment::ReflexiveEquality,
                    );
                }
                if let Ok(Some(Ordering::Equal)) = compare_integer_math_terms(left, right) {
                    return checked_primitive(
                        context,
                        goal.clone(),
                        PrimitiveJudgment::ClosedIntegerRelation,
                    );
                }
                None
            }
            Proposition::LessOrEqual(left, right) => {
                if left == right {
                    let eq = Proposition::Equal(left.clone(), right.clone());
                    let refl =
                        checked_primitive(context, eq, PrimitiveJudgment::ReflexiveEquality)?;
                    return Some(ProofNode {
                        conclusion: goal.clone(),
                        rule: ProofRule::IntegerOrderWeakening {
                            relation: std::sync::Arc::new(refl),
                        },
                    });
                }
                if matches!(
                    (left, right),
                    (ScalarTerm::Integer { .. }, ScalarTerm::Integer { .. })
                ) {
                    checked_primitive(
                        context,
                        goal.clone(),
                        PrimitiveJudgment::ClosedIntegerRelation,
                    )
                } else if matches!(
                    (left, right),
                    (ScalarTerm::Integer { .. }, ScalarTerm::Value { .. })
                        | (ScalarTerm::Value { .. }, ScalarTerm::Integer { .. })
                ) {
                    checked_primitive(
                        context,
                        goal.clone(),
                        PrimitiveJudgment::IntegerCarrierBound,
                    )
                } else {
                    None
                }
            }
            Proposition::LessThan(left, right) => {
                if matches!(
                    (left, right),
                    (ScalarTerm::Integer { .. }, ScalarTerm::Integer { .. })
                ) {
                    checked_primitive(
                        context,
                        goal.clone(),
                        PrimitiveJudgment::ClosedIntegerRelation,
                    )
                } else {
                    None
                }
            }
            Proposition::IntegerMathLessThan(left, right) => {
                if let Ok(Some(Ordering::Less)) = compare_integer_math_terms(left, right) {
                    return checked_primitive(
                        context,
                        goal.clone(),
                        PrimitiveJudgment::ClosedIntegerRelation,
                    );
                }
                None
            }
            Proposition::IntegerMathLessOrEqual(left, right) => {
                if let Ok(Some(Ordering::Less | Ordering::Equal)) =
                    compare_integer_math_terms(left, right)
                {
                    return checked_primitive(
                        context,
                        goal.clone(),
                        PrimitiveJudgment::ClosedIntegerRelation,
                    );
                }
                None
            }
            Proposition::Equal(..)
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => None,
        }
    }

    pub(crate) fn prove(
        &mut self,
        context: &PropositionContext,
        values: ProofValues<'_>,
        goal: &Proposition,
        assumptions: PropositionSlice<'_>,
        axioms: PropositionSlice<'_>,
    ) -> Option<ProofNode> {
        if let Some(trivial) = Self::try_trivial_goal(context, goal) {
            return Some(trivial);
        }
        self.trail
            .prove_slice(context, values, goal, assumptions, axioms)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::IntegerSign;

    #[test]
    fn premise_free_arrivals_require_exact_carrier_limits_and_identity() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let subject = ScalarTerm::value(first, kind);
        let lifted = IntegerMathTerm::MathValue {
            source_type: integer,
            value: first,
        };
        let literal = |value| IntegerMathTerm::literal(IntegerValue::Unsigned(value));
        for goal in [
            Proposition::Truth,
            Proposition::Equal(subject.clone(), subject.clone()),
            Proposition::IntegerMathLessOrEqual(literal(0), lifted.clone()),
            Proposition::IntegerMathLessOrEqual(lifted.clone(), literal(255)),
        ] {
            let proof = FlatFacts::premise_free_arrival(&context, values, &goal).unwrap();
            proof_admission::accept_proof_evidence(&context, &goal, &[], &[], &proof).unwrap();
        }
        for goal in [
            Proposition::Equal(subject, ScalarTerm::value(second, kind)),
            Proposition::IntegerMathLessOrEqual(literal(1), lifted.clone()),
            Proposition::IntegerMathLessOrEqual(lifted, literal(254)),
        ] {
            assert!(FlatFacts::premise_free_arrival(&context, values, &goal).is_none());
        }
    }

    #[test]
    fn compound_arrival_uses_exact_typed_definitions_and_math_bounds() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let left = ScalarTerm::value(first, kind);
        let right = ScalarTerm::value(second, kind);
        let literal = |value| ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap();
        let math = |value| IntegerMathTerm::literal(IntegerValue::Unsigned(value));
        let subject = IntegerMathTerm::MathValue {
            source_type: integer,
            value: first,
        };
        let equality = Proposition::Equal(left.clone(), right.clone());
        let upper = Proposition::IntegerMathLessThan(subject.clone(), math(8));
        let lower = Proposition::IntegerMathLessOrEqual(math(7), subject.clone());
        let goal = Proposition::Conjunction(vec![equality.clone(), upper, lower]);
        let assumptions = [
            Proposition::Equal(literal(7), left.clone()),
            Proposition::LessThan(left, literal(8)),
        ];
        let axioms = [Proposition::Equal(right.clone(), literal(7))];
        let mut flat = FlatFacts::default();
        let mut prove =
            |target: &Proposition, facts: &[Proposition], definitions: &[Proposition]| {
                flat.prove(
                    &context,
                    values,
                    target,
                    PropositionSlice::Contiguous(facts),
                    PropositionSlice::Contiguous(definitions),
                )
            };
        let proof = prove(&goal, &assumptions, &axioms).unwrap();
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
            .unwrap();
        let changed = [Proposition::Equal(right, literal(6))];
        assert!(
            proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &changed, &proof)
                .is_err()
        );
        assert!(prove(&goal, &assumptions, &changed).is_none());
        assert!(prove(&equality, &assumptions, &[]).is_none());
        let too_small = Proposition::IntegerMathLessThan(subject, math(7));
        assert!(prove(&too_small, &assumptions, &axioms).is_none());
    }

    #[test]
    fn lifted_equality_checks_the_signed_carrier_without_wrapping() {
        let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let subject = ValueId::new(1).unwrap();
        let context = PropositionContext::from_value_types([(subject, kind)]).unwrap();
        let fixed = ScalarTerm::value(subject, kind);
        let literal = |value| ScalarTerm::integer(integer, IntegerValue::Signed(value)).unwrap();
        let math = IntegerMathTerm::MathValue {
            source_type: integer,
            value: subject,
        };
        let goal = |value| {
            sorted_math_equal(
                math.clone(),
                IntegerMathTerm::literal(IntegerValue::Signed(value)),
            )
        };
        let mut flat = FlatFacts::default();
        for (value, wrapped) in [(-128, 128), (127, -129)] {
            let assumptions = [Proposition::Equal(fixed.clone(), literal(value))];
            let mut prove = |target: &Proposition| {
                flat.prove(
                    &context,
                    ProofValues::ScalarTypes(&[kind]),
                    target,
                    PropositionSlice::Contiguous(&assumptions),
                    PropositionSlice::Contiguous(&[]),
                )
            };
            let exact = goal(value);
            let proof = prove(&exact).unwrap();
            proof_admission::accept_proof_evidence(&context, &exact, &assumptions, &[], &proof)
                .unwrap();
            assert!(prove(&goal(wrapped)).is_none());
            assert!(
                proof_admission::accept_proof_evidence(
                    &context,
                    &goal(wrapped),
                    &assumptions,
                    &[],
                    &proof,
                )
                .is_err()
            );
        }
    }

    #[test]
    fn flat_guard_orders_require_the_exact_observation_and_typed_operands() {
        use IntegerMathTerm as Math;
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let flag = ValueId::new(3).unwrap();
        let boolean = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind), (flag, boolean)])
                .unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind, boolean]);
        let condition = ScalarTerm::value(flag, boolean);
        let left = ScalarTerm::value(first, kind);
        let right = ScalarTerm::value(second, kind);
        let strict = Proposition::LessThan(left.clone(), right.clone());
        let complement = Proposition::LessOrEqual(right.clone(), left.clone());
        let comparison = |operand| {
            Proposition::Equal(
                condition.clone(),
                ScalarTerm::IntegerLessThan {
                    scalar_type: integer,
                    left: Box::new(left.clone()),
                    right: Box::new(operand),
                },
            )
        };
        let definition = comparison(right.clone());
        let reverse = Proposition::Equal(
            condition.clone(),
            ScalarTerm::IntegerLessOrEqual {
                scalar_type: integer,
                left: Box::new(right.clone()),
                right: Box::new(left.clone()),
            },
        );
        let mut flat = FlatFacts::default();
        let mut prove =
            |goal: &Proposition, assumptions: &[Proposition], axioms: &[Proposition]| {
                let Some(proof) = flat.prove(
                    &context,
                    values,
                    goal,
                    PropositionSlice::Contiguous(assumptions),
                    PropositionSlice::Contiguous(axioms),
                ) else {
                    return false;
                };
                proof_admission::accept_proof_evidence(&context, goal, assumptions, axioms, &proof)
                    .unwrap();
                true
            };
        let literal = |value| Math::literal(IntegerValue::Unsigned(value));
        let increment = Proposition::IntegerMathLessOrEqual(
            Math::Add(
                Box::new(Math::MathValue {
                    source_type: integer,
                    value: first,
                }),
                Box::new(literal(1)),
            ),
            literal(255),
        );
        let conjunction = Proposition::Conjunction(vec![strict.clone(), increment.clone()]);
        for positive in [true, false] {
            let observed = Proposition::Equal(condition.clone(), ScalarTerm::Boolean(positive));
            let assumptions = std::slice::from_ref(&observed);
            let axioms = std::slice::from_ref(&definition);
            let (expected, rejected) = if positive {
                (&strict, &complement)
            } else {
                (&complement, &strict)
            };
            assert!(prove(expected, assumptions, axioms));
            assert!(!prove(rejected, assumptions, axioms));
            assert_eq!(prove(&increment, assumptions, axioms), positive);
            assert_eq!(prove(&conjunction, assumptions, axioms), positive);

            // Receiving a <= definition before the observation also works.
            assert!(prove(rejected, &[reverse.clone(), observed.clone()], &[]));
            assert!(!prove(expected, &[reverse.clone(), observed], &[]));
        }
        let observed = Proposition::Equal(condition.clone(), ScalarTerm::Boolean(true));
        assert!(!prove(&strict, &[], &[definition]));
        let signed = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).unwrap());
        let mismatched = comparison(ScalarTerm::value(second, signed));
        assert!(!prove(&strict, &[observed], &[mismatched]));
    }

    #[test]
    fn flat_bounds_use_only_current_typed_premises() {
        let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let left = ScalarTerm::value(first, kind);
        let right = ScalarTerm::value(second, kind);
        let literal = |value| ScalarTerm::integer(integer, IntegerValue::Signed(value)).unwrap();
        let assumptions = [Proposition::LessThan(left.clone(), literal(4))];
        let axioms = [Proposition::Equal(literal(4), right.clone())];
        let mut flat = FlatFacts::default();
        let goal = Proposition::LessThan(left.clone(), right.clone());
        let proof = flat
            .prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&assumptions),
                PropositionSlice::Contiguous(&axioms),
            )
            .unwrap();
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
            .unwrap();
        let base = flat.trail.slot_buffer_ptr();
        let weaker = [Proposition::LessOrEqual(left.clone(), literal(4))];
        assert!(
            flat.prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&weaker),
                PropositionSlice::Contiguous(&axioms),
            )
            .is_none()
        );
        assert_eq!(flat.trail.slot_buffer_ptr(), base);
        assert!(
            flat.prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&[]),
                PropositionSlice::Contiguous(&[]),
            )
            .is_none()
        );
        let fixed = [Proposition::Equal(left.clone(), literal(4))];
        let equal = Proposition::Equal(left, right);
        let proof = flat
            .prove(
                &context,
                values,
                &equal,
                PropositionSlice::Borrowed(&[&fixed[0]]),
                PropositionSlice::Contiguous(&axioms),
            )
            .unwrap();
        proof_admission::accept_proof_evidence(&context, &equal, &fixed, &axioms, &proof).unwrap();
        assert!(
            flat.prove(
                &context,
                values,
                &equal,
                PropositionSlice::Contiguous(&weaker),
                PropositionSlice::Contiguous(&axioms),
            )
            .is_none()
        );
    }

    #[test]
    fn flat_membership_requires_the_same_projection_and_current_premise() {
        use semantic_vocabulary::{CanonicalStructuralPathSegment, StructuralCaseSubject};

        let context = PropositionContext::default();
        let values = ProofValues::ScalarTypes(&[]);
        let membership = |index| Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::new(
                PlaceId::new(1).unwrap(),
                vec![CanonicalStructuralPathSegment::FixedIndex(index)],
            ),
            case: StructuralCaseId::new(2).unwrap(),
        };
        let goal = membership(0);
        let other = membership(1);
        let mut flat = FlatFacts::default();
        let present = [&goal];
        let premises = PropositionSlice::Borrowed(&present);
        let proof = flat
            .prove(
                &context,
                values,
                &goal,
                premises,
                PropositionSlice::Contiguous(&[]),
            )
            .unwrap();
        assert_eq!(proof.conclusion, goal);
        assert!(matches!(proof.rule, ProofRule::Assumption { index: 0 }));
        assert!(
            flat.prove(
                &context,
                values,
                &other,
                premises,
                PropositionSlice::Contiguous(&[]),
            )
            .is_none()
        );
        assert!(
            flat.prove(
                &context,
                values,
                &goal,
                PropositionSlice::Borrowed(&[]),
                PropositionSlice::Contiguous(&[]),
            )
            .is_none()
        );
    }

    #[test]
    fn flat_arithmetic_produces_checked_images_and_refuses_overflow() {
        use IntegerMathTerm as Math;
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let at_most = |id, value| {
            Proposition::LessOrEqual(
                ScalarTerm::value(id, kind),
                ScalarTerm::integer(integer, IntegerValue::Unsigned(value)).unwrap(),
            )
        };
        let known = [at_most(first, 10), at_most(second, 2)];
        let leaf = |value| {
            Box::new(Math::MathValue {
                source_type: integer,
                value,
            })
        };
        let mut flat = FlatFacts::default();
        for (term, maximum) in [
            (Math::Add(leaf(first), leaf(second)), 12),
            (Math::Multiply(leaf(first), leaf(second)), 20),
            (
                Math::ShiftLeft {
                    value: leaf(first),
                    count: leaf(second),
                },
                40,
            ),
        ] {
            let goal = Proposition::IntegerMathLessOrEqual(
                term.clone(),
                Math::literal(IntegerValue::Unsigned(maximum)),
            );
            let proof = flat
                .prove(
                    &context,
                    values,
                    &goal,
                    PropositionSlice::Contiguous(&known),
                    PropositionSlice::Contiguous(&[]),
                )
                .expect("flat image");
            proof_admission::accept_proof_evidence(&context, &goal, &known, &[], &proof).unwrap();
            let too_small = Proposition::IntegerMathLessOrEqual(
                term,
                Math::literal(IntegerValue::Unsigned(maximum - 1)),
            );
            assert!(
                flat.prove(
                    &context,
                    values,
                    &too_small,
                    PropositionSlice::Contiguous(&known),
                    PropositionSlice::Contiguous(&[]),
                )
                .is_none()
            );
        }
    }

    #[test]
    fn flat_simd_proves_flattened_relational_chains_successor_and_underflow() {
        use IntegerMathTerm as Math;
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let kind = ScalarType::Integer(integer);
        let start = ValueId::new(1).unwrap();
        let pos = ValueId::new(2).unwrap();
        let len = ValueId::new(3).unwrap();
        let next = ValueId::new(4).unwrap();
        let context = PropositionContext::from_value_types([
            (start, kind),
            (pos, kind),
            (len, kind),
            (next, kind),
        ])
        .unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind, kind, kind]);
        let start_t = ScalarTerm::value(start, kind);
        let pos_t = ScalarTerm::value(pos, kind);
        let len_t = ScalarTerm::value(len, kind);
        let next_t = ScalarTerm::value(next, kind);
        let one_t = ScalarTerm::integer(integer, IntegerValue::Unsigned(1)).unwrap();

        let assumptions = [Proposition::Conjunction(vec![
            Proposition::LessOrEqual(start_t.clone(), pos_t.clone()),
            Proposition::LessThan(pos_t.clone(), len_t.clone()),
            // Successor equation in an assumption conjunct (not just AxiomRoot!)
            Proposition::Equal(
                next_t.clone(),
                ScalarTerm::exact_integer_add(integer, pos_t.clone(), one_t).unwrap(),
            ),
        ])];

        let mut flat = FlatFacts::default();
        let compound_goal = Proposition::Conjunction(vec![
            Proposition::LessThan(start_t.clone(), len_t.clone()),
            Proposition::IntegerMathLessOrEqual(
                Math::Add(
                    Box::new(Math::MathValue {
                        source_type: integer,
                        value: pos,
                    }),
                    Box::new(Math::literal(IntegerValue::Unsigned(1))),
                ),
                Math::literal(IntegerValue::Unsigned(u128::from(u64::MAX))),
            ),
            Proposition::IntegerMathLessOrEqual(
                Math::literal(IntegerValue::Unsigned(0)),
                Math::Subtract(
                    Box::new(Math::MathValue {
                        source_type: integer,
                        value: len,
                    }),
                    Box::new(Math::MathValue {
                        source_type: integer,
                        value: start,
                    }),
                ),
            ),
            Proposition::LessOrEqual(next_t.clone(), len_t.clone()),
            Proposition::Disjunction(vec![
                Proposition::LessThan(len_t.clone(), start_t.clone()),
                Proposition::LessOrEqual(start_t.clone(), pos_t.clone()),
            ]),
        ]);

        let proof = flat
            .prove(
                &context,
                values,
                &compound_goal,
                PropositionSlice::Contiguous(&assumptions),
                PropositionSlice::Contiguous(&[]),
            )
            .expect("compound SIMD proof");
        proof_admission::accept_proof_evidence(&context, &compound_goal, &assumptions, &[], &proof)
            .unwrap();
    }

    #[test]
    fn flat_simd_terminates_cleanly_on_contradictory_cycle() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let kind = ScalarType::Integer(integer);
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let context =
            PropositionContext::from_value_types([(first, kind), (second, kind)]).unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind]);
        let left = ScalarTerm::value(first, kind);
        let right = ScalarTerm::value(second, kind);
        let ten = ScalarTerm::integer(integer, IntegerValue::Unsigned(10)).unwrap();
        let assumptions = [
            Proposition::LessOrEqual(left.clone(), right.clone()),
            Proposition::LessThan(right.clone(), left.clone()),
            Proposition::LessOrEqual(right.clone(), ten.clone()),
        ];
        let mut flat = FlatFacts::default();
        let goal = Proposition::LessOrEqual(left.clone(), ten);
        let proof = flat
            .prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&assumptions),
                PropositionSlice::Contiguous(&[]),
            )
            .expect("acyclic BoundStep DAG produces valid proof even on cyclic premises");
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
    }

    #[test]
    fn flat_simd_arith_def_propagation_passes_kernel_admission() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let kind = ScalarType::Integer(integer);
        let a_id = ValueId::new(1).unwrap();
        let b_id = ValueId::new(2).unwrap();
        let y_id = ValueId::new(3).unwrap();
        let z_id = ValueId::new(4).unwrap();
        let context = PropositionContext::from_value_types([
            (a_id, kind),
            (b_id, kind),
            (y_id, kind),
            (z_id, kind),
        ])
        .unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind, kind, kind]);
        let a_term = ScalarTerm::value(a_id, kind);
        let b_term = ScalarTerm::value(b_id, kind);
        let y_term = ScalarTerm::value(y_id, kind);
        let z_term = ScalarTerm::value(z_id, kind);
        let lit = |val| ScalarTerm::integer(integer, IntegerValue::Unsigned(val)).unwrap();

        let assumptions = [
            Proposition::LessOrEqual(lit(2), a_term.clone()),
            Proposition::LessOrEqual(a_term.clone(), lit(10)),
            Proposition::LessOrEqual(lit(1), b_term.clone()),
            Proposition::LessOrEqual(b_term.clone(), lit(5)),
        ];
        let axioms = [
            Proposition::Equal(
                y_term.clone(),
                ScalarTerm::exact_integer_add(integer, a_term.clone(), b_term.clone()).unwrap(),
            ),
            Proposition::Equal(
                z_term.clone(),
                ScalarTerm::exact_integer_add(integer, y_term.clone(), lit(1)).unwrap(),
            ),
        ];
        let mut flat = FlatFacts::default();
        let goal = Proposition::Conjunction(vec![
            Proposition::LessOrEqual(z_term.clone(), lit(16)),
            Proposition::LessOrEqual(lit(4), z_term.clone()),
        ]);
        let proof = flat
            .prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&assumptions),
                PropositionSlice::Contiguous(&axioms),
            )
            .expect("multi-wave ArithDef propagation proof");
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
            .unwrap();
    }

    #[test]
    fn flat_equality_bfs_and_difference_transport_pass_kernel_admission() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let kind = ScalarType::Integer(integer);
        let v1 = ValueId::new(1).unwrap();
        let v2 = ValueId::new(2).unwrap();
        let v3 = ValueId::new(3).unwrap();
        let v4 = ValueId::new(4).unwrap();
        let len = ValueId::new(5).unwrap();
        let rem = ValueId::new(6).unwrap();
        let end = ValueId::new(7).unwrap();
        let context = PropositionContext::from_value_types([
            (v1, kind),
            (v2, kind),
            (v3, kind),
            (v4, kind),
            (len, kind),
            (rem, kind),
            (end, kind),
        ])
        .unwrap();
        let values = ProofValues::ScalarTypes(&[kind, kind, kind, kind, kind, kind, kind]);
        let t = |id| ScalarTerm::value(id, kind);
        let assumptions = [
            Proposition::Equal(t(v1), t(v2)),
            Proposition::Equal(t(v3), t(v2)),
            Proposition::Equal(t(v3), t(v4)),
            Proposition::Equal(
                t(rem),
                ScalarTerm::exact_integer_subtract(integer, t(len), t(v1)).unwrap(),
            ),
            Proposition::LessOrEqual(t(v2), t(rem)),
            Proposition::Equal(
                t(end),
                ScalarTerm::exact_integer_add(integer, t(v1), t(v2)).unwrap(),
            ),
        ];
        let mut flat = FlatFacts::default();
        let goal = Proposition::Conjunction(vec![
            // 3-hop equality BFS across mixed directions
            Proposition::Equal(t(v1), t(v4)),
            // Difference-translated sum transport: end == v1 + v2 && v2 <= rem && rem == len - v1 => end <= len
            Proposition::LessOrEqual(t(end), t(len)),
            // Unsigned subtraction upper bound: rem == len - v1 => rem <= len
            Proposition::LessOrEqual(t(rem), t(len)),
        ]);
        let proof = flat
            .prove(
                &context,
                values,
                &goal,
                PropositionSlice::Contiguous(&assumptions),
                PropositionSlice::Contiguous(&[]),
            )
            .expect("equality BFS + difference transport proof");
        proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &[], &proof).unwrap();
    }
}
