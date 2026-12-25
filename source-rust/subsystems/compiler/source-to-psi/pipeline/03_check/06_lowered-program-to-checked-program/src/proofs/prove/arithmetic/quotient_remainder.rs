// Scalar-to-math order lifting/lowering and dividend-bounded quotient/remainder order rules.

use semantic_vocabulary::{IntegerMathTerm, Proposition};

use super::super::*;

fn combine_premises(mut premises: Vec<ProofNode>) -> ProofNode {
    match premises.len() {
        0 => primitive(Proposition::Truth, PrimitiveJudgment::Truth),
        1 => premises.pop().expect("one premise"),
        _ => {
            let conclusions = premises
                .iter()
                .map(|premise| premise.conclusion.clone())
                .collect();
            node(
                Proposition::Conjunction(conclusions),
                ProofRule::ConjunctionIntroduction(premises.into_iter().map(Arc::new).collect()),
            )
        }
    }
}

impl Prover<'_> {
    /// Lift a scalar integer comparison proof into the corresponding
    /// mathematical integer comparison via `restate_integer_relation`.
    pub(in crate::proofs::prove) fn lifted_scalar_math_relation(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let scalar_goal = lower_integer_math_relation(goal)?;
        let scalar_proof = self.prove_direct_subgoal(&scalar_goal).ok()?;
        Some(proof_admission::restate_integer_relation(
            goal.clone(),
            scalar_proof,
            self.assumptions.len(),
        ))
    }

    pub(in crate::proofs::prove) fn lowered_math_scalar_relation(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if let Some(proof) = self.bounded_remainder_order(goal) {
            return Some(proof);
        }
        let math_goal = proof_admission::lift_fixed_integer_relation(goal)?;
        // A fixed-width comparison has the same order in mathematical integers.
        // In floor-only mode carry its bounds across without opening a second
        // search for a symbolic identity.
        let math_proof = if self.floor_only() {
            let (strict, left, right) = ordering::premise_order::math_order(&math_goal)?;
            self.mathematical_bound_order(left, right, strict)?
        } else {
            self.prove_direct_subgoal(&math_goal).ok()?
        };
        Some(proof_admission::restate_integer_relation(
            goal.clone(),
            math_proof,
            self.assumptions.len(),
        ))
    }

    /// The ordinary fixed-width lift embeds a compound scalar as a single
    /// term. Expose the remainder to the kernel's dividend-bound rule while
    /// retaining the original scalar goal and its formation obligations.
    fn bounded_remainder_order(&mut self, goal: &Proposition) -> Option<ProofNode> {
        let (_, left, right) = order(goal)?;
        if left.integer_remainder_operands().is_none()
            && right.integer_remainder_operands().is_none()
        {
            return None;
        }
        let lifted = lift_exact_integer_order(goal)?;
        let relation = self.quotient_or_remainder_order(&lifted)?;
        // Substituting an unchanged endpoint lets the kernel check that
        // the scalar conclusion lifts to precisely the proved order.
        let (_, endpoint, _) = ordering::premise_order::math_order(&lifted)?;
        let unchanged = self.reflexive(Proposition::IntegerMathEqual(
            endpoint.clone(),
            endpoint.clone(),
        ))?;
        Some(node(
            goal.clone(),
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(relation),
                equality: Arc::new(unchanged),
                endpoint: 0,
            },
        ))
    }

    /// Prove a mathematical integer bound on `Quotient(dividend, divisor)` or
    /// `Remainder(dividend, divisor)` from proved lower/upper bounds on
    /// `dividend`, checked by the kernel's `ClosedIntegerRelation`.
    pub(in crate::proofs::prove) fn quotient_or_remainder_order(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let (left, right) = match goal {
            Proposition::IntegerMathLessOrEqual(left_term, right_term)
            | Proposition::IntegerMathLessThan(left_term, right_term) => (left_term, right_term),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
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
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        let dividend = match (left, right) {
            (IntegerMathTerm::Quotient(term, _) | IntegerMathTerm::Remainder(term, _), _)
            | (_, IntegerMathTerm::Quotient(term, _) | IntegerMathTerm::Remainder(term, _)) => {
                term.as_ref().clone()
            }
            _ => return None,
        };
        let lower = self.mathematical_term_bound(&dividend, Direction::Lower);
        let upper = self.mathematical_term_bound(&dividend, Direction::Upper);
        let mut candidates: Vec<ProofNode> = Vec::new();
        if let Some(ref low) = lower {
            candidates.push(low.clone());
        }
        if let Some(ref high) = upper {
            candidates.push(high.clone());
        }
        if let (Some(low), Some(high)) = (lower, upper) {
            candidates.push(combine_premises(vec![low, high]));
        }
        for premise in candidates {
            let implication = Proposition::Implication {
                premise: Box::new(premise.conclusion.clone()),
                conclusion: Box::new(goal.clone()),
            };
            if let Some(imp_proof) = self.closed(implication) {
                return Some(node(
                    goal.clone(),
                    ProofRule::ImplicationElimination {
                        implication: Arc::new(imp_proof),
                        premise: Arc::new(premise),
                    },
                ));
            }
        }
        None
    }

    fn mathematical_term_bound(
        &mut self,
        term: &IntegerMathTerm,
        direction: Direction,
    ) -> Option<ProofNode> {
        if let IntegerMathTerm::MathValue { value, .. } = term
            && let Some(bound) = self.bound(*value, direction)
            && let Some(lifted) =
                proof_admission::lift_fixed_integer_relation(&bound.proof.conclusion)
        {
            return Some(proof_admission::restate_integer_relation(
                lifted,
                bound.proof,
                self.assumptions.len(),
            ));
        }
        self.mathematical_relation_image(term, direction, None)
            .or_else(|| self.arithmetic_image(term, direction).ok())
    }
}
