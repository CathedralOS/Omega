// Support for `search`: translates proved integer orders across arithmetic
// offsets, maps operand intervals through `IntegerAffineBound`, and connects
// fixed-integer equalities through shared mathematical terms.

use super::super::*;

// Cached denotation and `end - start` normal form for one `<=` fact so
// `translated_fact_order` does not re-denote every order fact on every subgoal.
pub(in crate::proofs::prove) struct TranslatedOrderFact {
    index: usize,                // Index into `Prover::facts`.
    exposed: Proposition,        // Fact after unfolding `inputs` via `ValueEqualityTransport`.
    inputs: Vec<usize>, // `Prover::facts` indices of the equations used to unfold `exposed`.
    lifted: Option<Proposition>, // Fixed-carrier order lifted to `IntegerMathLessOrEqual`, if applicable.
    distance: IntegerMathTerm,   // `end - start` over mathematical integers.
    distance_form: Option<proof_admission::IntegerMathNormalForm>, // Fast pre-filter before `compare_integer_math_terms`.
}

impl<'a> Prover<'a> {
    fn build_translated_order_facts(&mut self) -> Vec<TranslatedOrderFact> {
        let arrivals = !self.arrival_equations.is_empty();
        let mut entries = Vec::new();
        for index in 0..self.facts.len() {
            let fact = self.facts[index].proposition();
            if !matches!(
                fact,
                Proposition::LessOrEqual(..) | Proposition::IntegerMathLessOrEqual(..)
            ) {
                continue;
            }
            let fact = fact.clone();
            self.select_denotation_inputs(&fact, arrivals);
            let Some((exposed, inputs)) = self.selected_denotation(&fact, arrivals) else {
                continue;
            };
            let lifted = proof_admission::lift_fixed_integer_relation(&exposed);
            let order = lifted.as_ref().unwrap_or(&exposed);
            let Proposition::IntegerMathLessOrEqual(start, end) = order else {
                continue;
            };
            let distance =
                IntegerMathTerm::Subtract(Box::new(end.clone()), Box::new(start.clone()));
            let distance_form = proof_admission::integer_math_normal_form(&distance);
            entries.push(TranslatedOrderFact {
                index,
                exposed,
                inputs,
                lifted,
                distance,
                distance_form,
            });
        }
        entries
    }

    /// From `written <= length - position`, adding `position` to each side
    /// proves `position + written <= length`. Either comparison may use a
    /// value whose checked definition supplies the sum or difference.
    pub(in crate::proofs::prove) fn translated_fact_order(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let lifted = lift_exact_integer_order(goal);
        let Proposition::IntegerMathLessOrEqual(left, right) = lifted.as_ref().unwrap_or(goal)
        else {
            return None;
        };
        let atomic = |term: &IntegerMathTerm| {
            matches!(
                term,
                IntegerMathTerm::MathValue { .. } | IntegerMathTerm::IntegerLiteral(_)
            )
        };
        if atomic(left) && atomic(right) {
            return None;
        }
        let difference = |high: &IntegerMathTerm, low: &IntegerMathTerm| {
            IntegerMathTerm::Subtract(Box::new(high.clone()), Box::new(low.clone()))
        };
        let distance = difference(right, left);
        let distance_form = proof_admission::integer_math_normal_form(&distance);
        if self.translated_order_facts.is_none() {
            let built = self.build_translated_order_facts();
            self.translated_order_facts = Some(std::sync::Arc::from(built));
        }
        let entries = self.translated_order_facts.as_deref()?;
        for entry in entries {
            if let (Some(goal_form), Some(entry_form)) =
                (distance_form.as_ref(), entry.distance_form.as_ref())
                && goal_form != entry_form
            {
                continue;
            }
            let order = entry.lifted.as_ref().unwrap_or(&entry.exposed);
            let Proposition::IntegerMathLessOrEqual(start, _) = order else {
                continue;
            };
            if compare_integer_math_terms(&distance, &entry.distance)
                .ok()
                .flatten()
                != Some(Ordering::Equal)
            {
                continue;
            }
            let Some(translation) =
                self.prepare_mathematical_order_translation(order, difference(left, start), goal)
            else {
                continue;
            };
            let mut premise = self.facts[entry.index].proof(&self.facts);
            if premise.conclusion != entry.exposed {
                premise = node(
                    entry.exposed.clone(),
                    ProofRule::ValueEqualityTransport {
                        premise: Arc::new(premise),
                        equalities: entry
                            .inputs
                            .iter()
                            .map(|&index| self.facts[index].proof_arc(&self.facts))
                            .collect(),
                    },
                );
            }
            if let Some(lifted) = &entry.lifted {
                premise = proof_admission::restate_integer_relation(
                    lifted.clone(),
                    premise,
                    self.assumptions.len(),
                );
            }
            return Some(translation.apply(premise));
        }
        None
    }

    /// Translate a checked mathematical order, then independently check the
    /// endpoint equalities that restate it as the requested order.
    pub(in crate::proofs::prove) fn translate_mathematical_order(
        &self,
        relation: ProofNode,
        addend: IntegerMathTerm,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let translation =
            self.prepare_mathematical_order_translation(&relation.conclusion, addend, goal)?;
        Some(translation.apply(relation))
    }

    pub(in crate::proofs::prove) fn prepare_mathematical_order_translation(
        &self,
        relation: &Proposition,
        addend: IntegerMathTerm,
        goal: &Proposition,
    ) -> Option<MathematicalOrderTranslation> {
        let Proposition::IntegerMathLessOrEqual(left, right) = relation else {
            return None;
        };
        let lifted = lift_exact_integer_order(goal);
        let Proposition::IntegerMathLessOrEqual(goal_left, goal_right) =
            lifted.as_ref().unwrap_or(goal)
        else {
            return None;
        };
        // Translation already has a proved order and a chosen addend. The kernel
        // checks that rewriting its endpoints preserves that same order.
        let endpoint_equality = |translated: &IntegerMathTerm, endpoint: &IntegerMathTerm| {
            let equality = sorted_math_equal(translated.clone(), endpoint.clone());
            let judgment = PrimitiveJudgment::ClosedIntegerRelation;
            decide_primitive(self.context, &equality, judgment).ok()?;
            Some(primitive(equality, judgment))
        };
        let translated_left =
            IntegerMathTerm::Add(Box::new(left.clone()), Box::new(addend.clone()));
        let left_equality = endpoint_equality(&translated_left, goal_left)?;
        let translated_right =
            IntegerMathTerm::Add(Box::new(right.clone()), Box::new(addend.clone()));
        let right_equality = endpoint_equality(&translated_right, goal_right)?;
        let translated_conclusion =
            Proposition::IntegerMathLessOrEqual(translated_left, translated_right.clone());
        let left_substituted_conclusion =
            Proposition::IntegerMathLessOrEqual(goal_left.clone(), translated_right);
        Some(MathematicalOrderTranslation {
            addend,
            translated_conclusion,
            left_substituted_conclusion,
            goal: goal.clone(),
            left_equality,
            right_equality,
        })
    }

    /// Translates `open_side <= m_val` (or `m_val <= open_side`) by `-delta`
    /// where `open_side` denotes `subject + delta`. Failed preparation returns
    /// the original relation for the unchanged monotone fallback.
    pub(in crate::proofs::prove) fn translate_offset_bound(
        &self,
        le_proof: ProofNode,
        subject: &ScalarTerm,
        integer: IntegerType,
        m_val: &BoundLiteral,
        delta: &bignum::BigInt,
        direction: Direction,
    ) -> OffsetTranslation {
        let shifted = m_val
            .compact()
            .and_then(|value| shift_integer_value(integer, value, delta.to_i128()?))
            .map(BoundLiteral::from)
            .or_else(|| BoundLiteral::from_big(integer, m_val.big().sub(delta)));
        let Some(shifted) = shifted else {
            return OffsetTranslation::Original(le_proof);
        };
        let Some(m_term) = m_val.scalar(integer) else {
            return OffsetTranslation::Original(le_proof);
        };
        let Some(target_term) = shifted.scalar(integer) else {
            return OffsetTranslation::Original(le_proof);
        };
        let Proposition::LessOrEqual(le_left, le_right) = &le_proof.conclusion else {
            return OffsetTranslation::Original(le_proof);
        };
        let Some(math_left) = IntegerMathTerm::embed(le_left.clone()) else {
            return OffsetTranslation::Original(le_proof);
        };
        let Some(math_right) = IntegerMathTerm::embed(le_right.clone()) else {
            return OffsetTranslation::Original(le_proof);
        };
        let embedded_le = Proposition::IntegerMathLessOrEqual(math_left, math_right);
        let goal = Self::oriented(subject, target_term, direction);
        let Some(m_refl) = self.reflexive_eq(&m_term) else {
            return OffsetTranslation::Original(le_proof);
        };
        let addend = IntegerMathTerm::big_literal(&delta.negate());
        let Some(translation) =
            self.prepare_mathematical_order_translation(&embedded_le, addend, &goal)
        else {
            return OffsetTranslation::Original(le_proof);
        };
        let endpoint = match direction {
            Direction::Upper => 1,
            Direction::Lower => 0,
        };
        let math_le = node(
            embedded_le,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(le_proof),
                equality: Arc::new(m_refl),
                endpoint,
            },
        );
        OffsetTranslation::Translated(Bound {
            literal: shifted,
            proof: translation.apply(math_le),
        })
    }

    /// Monotone fallback on `open_side <= m_val` (or `m_val <= open_side`) when
    /// `open_side` adds or subtracts an open nonnegative/positive value.
    pub(in crate::proofs::prove) fn monotone_open_bound(
        &mut self,
        open_side: &ScalarTerm,
        le_proof: ProofNode,
        subject: &ScalarTerm,
        integer: IntegerType,
        m_val: BoundLiteral,
        direction: Direction,
    ) -> Option<Bound> {
        let chained = match direction {
            Direction::Upper => chain(self.below_compound(subject, open_side)?, le_proof).ok()?,
            Direction::Lower => {
                if !Self::upper_subterm_can_reach(open_side, |candidate| candidate == subject) {
                    return None;
                }
                let (sup, step_out) = self.upper_subterm(open_side)?;
                if &sup != subject {
                    return None;
                }
                chain(le_proof, step_out).ok()?
            }
        };
        if !matches!(chained.conclusion, Proposition::LessThan(..)) {
            return Some(Bound {
                literal: m_val,
                proof: chained,
            });
        }
        let adjacent = m_val.stepped(integer, direction)?;
        let conclusion = Self::oriented(subject, adjacent.scalar(integer)?, direction);
        Some(Bound {
            literal: adjacent,
            proof: node(
                conclusion,
                ProofRule::IntegerOrderDiscreteness {
                    relation: Arc::new(chained),
                },
            ),
        })
    }

    /// A non-tightening relation leaves the earlier proof evidence selected.
    /// Settle its other endpoint in the original order, then avoid expanding
    /// the fact and copying that endpoint's proof when neither can be used.
    pub(in crate::proofs::prove) fn through_fact(
        &mut self,
        index: usize,
        subject: &ScalarTerm,
        other: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
        current: Option<&BoundLiteral>,
    ) -> Option<Bound> {
        let ScalarTerm::Value { id, .. } = other else {
            return None;
        };
        let mut literal = self.bound_endpoint(*id, direction)?;
        if matches!(self.facts[index].proposition(), Proposition::LessThan(..)) {
            literal = literal.stepped(integer, direction)?;
        }
        if current.is_some_and(|current| !direction.prefers(literal.compare(integer, current))) {
            return None;
        }
        let proof = self.facts[index].proof(&self.facts);
        let relation = if let Proposition::Equal(left, _) = &proof.conclusion {
            let wanted_left_is_subject = direction == Direction::Upper;
            let proof = if (left == subject) == wanted_left_is_subject {
                proof
            } else {
                flip(proof).ok()?
            };
            weaken(proof).ok()?
        } else {
            proof
        };
        self.through(relation, other, direction)
    }

    /// Bound `subject` through `relation` (`subject R other` for an upper
    /// bound, `other R subject` for a lower one) and `other`'s bound.
    pub(in crate::proofs::prove) fn through(
        &mut self,
        relation: ProofNode,
        other: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let ScalarTerm::Value { id, .. } = other else {
            return None;
        };
        let bound = self.bound(*id, direction)?;
        Self::through_bound(relation, bound, direction)
    }

    /// Bound `subject` through `relation` and `bound`, a bound already
    /// proved for the relation's other endpoint.
    pub(in crate::proofs::prove) fn through_bound(
        relation: ProofNode,
        bound: Bound,
        direction: Direction,
    ) -> Option<Bound> {
        let proof = match direction {
            Direction::Upper => chain(relation, bound.proof).ok()?,
            Direction::Lower => chain(bound.proof, relation).ok()?,
        };
        // A strict chain ends in `<`; step its literal inward so the bound is
        // stated as `<=` like every other.
        if matches!(proof.conclusion, Proposition::LessThan(..)) {
            let (_, left, right) = order(&proof.conclusion)?;
            let integer = left.scalar_type().as_integer()?;
            let literal = bound.literal.stepped(integer, direction)?;
            let literal_term = literal.scalar(integer)?;
            let conclusion = match direction {
                Direction::Upper => Proposition::LessOrEqual(left.clone(), literal_term),
                Direction::Lower => Proposition::LessOrEqual(literal_term, right.clone()),
            };
            return Some(Bound {
                literal,
                proof: node(
                    conclusion,
                    ProofRule::IntegerOrderDiscreteness {
                        relation: Arc::new(proof),
                    },
                ),
            });
        }
        Some(Bound {
            literal: bound.literal,
            proof,
        })
    }

    /// A bound on the output of an exact add, subtract or multiply from its
    /// operands' bounds, citing the result equation as the definition.
    pub(in crate::proofs::prove) fn definition(
        &mut self,
        axiom: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        expression: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let (left, right, right_direction, add) = match expression {
            ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. } => {
                return self.product(axiom, subject, integer, expression, direction);
            }
            ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. } => {
                return self
                    .four_corner_definition(axiom, subject, integer, expression, direction)
                    .or_else(|| {
                        self.chain_step(Some(axiom), subject, integer, expression, direction)
                    });
            }
            ScalarTerm::SaturatingIntegerAdd { left, right, .. } => {
                return self
                    .saturating_binary_definition(
                        axiom, subject, integer, left, right, expression, direction, true,
                    )
                    .or_else(|| {
                        self.chain_step(Some(axiom), subject, integer, expression, direction)
                    });
            }
            ScalarTerm::SaturatingIntegerSubtract { left, right, .. } => {
                return self
                    .saturating_binary_definition(
                        axiom, subject, integer, left, right, expression, direction, false,
                    )
                    .or_else(|| {
                        self.chain_step(Some(axiom), subject, integer, expression, direction)
                    });
            }
            ScalarTerm::ExactIntegerAdd { left, right, .. } => (left, right, direction, true),
            ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
                (left, right, direction.opposite(), false)
            }
            ScalarTerm::IntegerWiden { .. } | ScalarTerm::IntegerExactCast { .. } => {
                return self.cast_bound(axiom, subject, integer, expression, direction);
            }
            ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. } => {
                return self
                    .chain_step(Some(axiom), subject, integer, expression, direction)
                    .or_else(|| self.shifted(axiom, subject, integer, expression, direction));
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => {
                return self.chain_step(Some(axiom), subject, integer, expression, direction);
            }
        };
        let left_proof = self.evidence(left, direction).ok()?;
        let right_proof = self.evidence(right, right_direction).ok()?;
        let witness = IntegerAffineWitness {
            root: left.as_ref().clone(),
            target: expression.clone(),
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        let form =
            check_integer_affine_witness(self.context, self.contiguous_axioms(), &witness).ok()?;
        let evidence = Proposition::Conjunction(vec![
            left_proof.conclusion.clone(),
            right_proof.conclusion.clone(),
        ]);
        let mapped = map_integer_affine_bound(&form, &evidence).ok()?;
        let limit = match (&mapped, direction) {
            (Proposition::IntegerMathLessOrEqual(_, limit), Direction::Upper)
            | (Proposition::IntegerMathLessOrEqual(limit, _), Direction::Lower) => limit,
            _ => return None,
        };
        let scalar = proof_admission::lower_integer_math_literal(limit, integer)?;
        let literal = BoundLiteral::from_scalar(&scalar)?;
        let conclusion = Self::oriented(subject, scalar, direction);
        let rule = if add {
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound: Arc::new(left_proof),
                right_bound: Arc::new(right_proof),
                definition_axiom: axiom,
            }
        } else {
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound: Arc::new(left_proof),
                right_bound: Arc::new(right_proof),
                definition_axiom: axiom,
            }
        };
        Some(Bound {
            literal,
            proof: node(conclusion, rule),
        })
    }

    /// The kernel checks all four corner values before it bounds a wrapping
    /// or saturating product. It bounds an exact product in mathematical integers.
    pub(in crate::proofs::prove) fn product(
        &mut self,
        axiom: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        expression: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        self.four_corner_definition(axiom, subject, integer, expression, direction)
    }

    /// Bounds an operation whose kernel route takes both lower and upper
    /// bounds of both operands (`Exact`/`Wrapping`/`Saturating` multiply,
    /// `Wrapping` add/subtract, and exact/wrapping divide/remainder with a
    /// divisor of known sign).
    fn four_corner_definition(
        &mut self,
        axiom: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        expression: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let ScalarTerm::Value { id, .. } = subject else {
            return None;
        };
        let (ScalarTerm::ExactIntegerMultiply { left, right, .. }
        | ScalarTerm::WrappingIntegerMultiply { left, right, .. }
        | ScalarTerm::SaturatingIntegerMultiply { left, right, .. }
        | ScalarTerm::WrappingIntegerAdd { left, right, .. }
        | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
        | ScalarTerm::ExactIntegerDivide { left, right, .. }
        | ScalarTerm::WrappingIntegerDivide { left, right, .. }
        | ScalarTerm::ExactIntegerRemainder { left, right, .. }
        | ScalarTerm::WrappingIntegerRemainder { left, right, .. }) = expression
        else {
            return None;
        };
        let image = self
            .image(
                Arithmetic::Multiply,
                left,
                right,
                expression.clone(),
                direction,
            )
            .ok()?;
        self.transported(axiom, *id, integer, image, direction)
    }

    /// Bounds a compound policy-arithmetic (`Wrapping`/`Saturating` add,
    /// subtract, multiply) or constant-sign exact/wrapping division term
    /// directly on `expression` itself (without requiring an operation axiom),
    /// so call postconditions such as `result == a -| b` from `|numeric_policy|`
    /// operator calls receive the same interval bounds as inline operations.
    pub(in crate::proofs::prove) fn direct_policy_or_divide_bound(
        &mut self,
        expression: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> Option<Bound> {
        let image = match expression {
            ScalarTerm::WrappingIntegerMultiply {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::SaturatingIntegerMultiply {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::WrappingIntegerAdd {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::WrappingIntegerSubtract {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::ExactIntegerDivide {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::WrappingIntegerDivide {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::ExactIntegerRemainder {
                scalar_type,
                left,
                right,
            }
            | ScalarTerm::WrappingIntegerRemainder {
                scalar_type,
                left,
                right,
            } if *scalar_type == integer => self
                .image(
                    Arithmetic::Multiply,
                    left,
                    right,
                    expression.clone(),
                    direction,
                )
                .ok()?,
            ScalarTerm::SaturatingIntegerAdd {
                scalar_type,
                left,
                right,
            } if *scalar_type == integer => self
                .image(Arithmetic::Add, left, right, expression.clone(), direction)
                .ok()?,
            ScalarTerm::SaturatingIntegerSubtract {
                scalar_type,
                left,
                right,
            } if *scalar_type == integer => self
                .image(
                    Arithmetic::Subtract,
                    left,
                    right,
                    expression.clone(),
                    direction,
                )
                .ok()?,
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => return None,
        };
        let Proposition::LessOrEqual(left, right) = &image.conclusion else {
            return None;
        };
        let limit = match direction {
            Direction::Upper => right,
            Direction::Lower => left,
        };
        let literal = BoundLiteral::from_scalar(limit)?;
        Some(Bound {
            literal,
            proof: image,
        })
    }

    fn saturating_binary_definition(
        &mut self,
        axiom: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        left: &ScalarTerm,
        right: &ScalarTerm,
        expression: &ScalarTerm,
        direction: Direction,
        add: bool,
    ) -> Option<Bound> {
        let ScalarTerm::Value { id, .. } = subject else {
            return None;
        };
        let operation = if add {
            Arithmetic::Add
        } else {
            Arithmetic::Subtract
        };
        let image = self
            .image(operation, left, right, expression.clone(), direction)
            .ok()?;
        self.transported(axiom, *id, integer, image, direction)
    }

    /// Carry the checked bound of a shift expression onto its named result.
    fn shifted(
        &mut self,
        axiom: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        expression: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let ScalarTerm::Value { id, .. } = subject else {
            return None;
        };
        let image = self.shift_image(expression, direction).ok()?;
        self.transported(axiom, *id, integer, image, direction)
    }

    /// Restate a checked mathematical image at its exact carrier endpoint.
    pub(in crate::proofs::prove) fn carrier_bound_from_image(
        &self,
        subject: &ScalarTerm,
        image: ProofNode,
        equality: ProofNode,
        direction: Direction,
    ) -> Option<Bound> {
        let (limit, endpoint) = match (&image.conclusion, direction) {
            (Proposition::IntegerMathLessOrEqual(_, limit), Direction::Upper) => (limit, 0),
            (Proposition::IntegerMathLessOrEqual(limit, _), Direction::Lower) => (limit, 1),
            _ => return None,
        };
        let integer = subject.scalar_type().as_integer()?;
        let literal = match limit {
            IntegerMathTerm::IntegerLiteral(limit)
                if let Some(value) = limit.as_integer_value(integer) =>
            {
                BoundLiteral::Compact(value)
            }
            IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::MathValue { .. }
            | IntegerMathTerm::Embed(_)
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => BoundLiteral::from_big(
                integer,
                proof_admission::ClosedIntegerEvaluator::default()
                    .evaluate_closed(limit)
                    .ok()??,
            )?,
        };
        let carrier_literal = literal.scalar(integer)?;
        let carrier_limit = IntegerMathTerm::embed(carrier_literal.clone())?;
        // Substitution changes the subject. Its other endpoint must already
        // name the same literal in the target carrier.
        let image = if limit == &carrier_limit {
            image
        } else {
            match direction {
                Direction::Upper => {
                    let step = self.closed(Proposition::IntegerMathLessOrEqual(
                        limit.clone(),
                        carrier_limit,
                    ))?;
                    chain_math(image, step)?
                }
                Direction::Lower => {
                    let step = self.closed(Proposition::IntegerMathLessOrEqual(
                        carrier_limit,
                        limit.clone(),
                    ))?;
                    chain_math(step, image)?
                }
            }
        };
        let goal = Self::oriented(subject, carrier_literal, direction);
        Some(Bound {
            literal,
            proof: node(
                goal,
                ProofRule::IntegerOrderSubstitution {
                    relation: Arc::new(image),
                    equality: Arc::new(equality),
                    endpoint,
                },
            ),
        })
    }

    /// Carry the kernel's bound through the defining equation. A wrapping
    /// product already has a carrier bound. An exact product or shift has
    /// a mathematical bound whose endpoint must fit the output type.
    pub(in crate::proofs::prove) fn transported(
        &self,
        axiom: usize,
        output: ValueId,
        integer: IntegerType,
        image: ProofNode,
        direction: Direction,
    ) -> Option<Bound> {
        let subject = &ScalarTerm::value(output, ScalarType::Integer(integer));
        let equation = Arc::new(node(
            self.axioms.get(axiom)?.clone(),
            ProofRule::SemanticAxiom { index: axiom },
        ));
        if let Proposition::LessOrEqual(left, right) = &image.conclusion {
            let limit = match direction {
                Direction::Upper => right,
                Direction::Lower => left,
            };
            let literal = BoundLiteral::from_scalar(limit)?;
            return Some(Bound {
                literal,
                proof: node(
                    Self::oriented(subject, limit.clone(), direction),
                    ProofRule::ValueEqualityTransport {
                        premise: Arc::new(image),
                        equalities: vec![equation],
                    },
                ),
            });
        }
        let limit = match (&image.conclusion, direction) {
            (Proposition::IntegerMathLessOrEqual(_, limit), Direction::Upper)
            | (Proposition::IntegerMathLessOrEqual(limit, _), Direction::Lower) => limit.clone(),
            _ => return None,
        };
        let output = IntegerMathTerm::MathValue {
            source_type: integer,
            value: output,
        };
        let on_output = match direction {
            Direction::Upper => Proposition::IntegerMathLessOrEqual(output.clone(), limit),
            Direction::Lower => Proposition::IntegerMathLessOrEqual(limit, output.clone()),
        };
        let transported = node(
            on_output,
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(image),
                equalities: vec![equation],
            },
        );
        // Substituting the output for itself changes nothing mathematically.
        // The rule is used because it lets a mathematical order conclude in
        // its carrier spelling, the form every other bound has.
        let unchanged = primitive(
            Proposition::IntegerMathEqual(output.clone(), output),
            PrimitiveJudgment::ReflexiveEquality,
        );
        self.carrier_bound_from_image(subject, transported, unchanged, direction)
    }

    /// The kernel's image of the operands' bounds through `target`, an exact
    /// operation on `first` and `second`: a bound in `direction` on the
    /// operation's mathematical term.
    pub(in crate::proofs::prove) fn image(
        &mut self,
        operation: Arithmetic,
        first: &ScalarTerm,
        second: &ScalarTerm,
        target: ScalarTerm,
        direction: Direction,
    ) -> Result<ProofNode, Unproven> {
        let opposite = direction.opposite();
        let parts = match operation {
            Arithmetic::Add => vec![
                self.evidence(first, direction)?,
                self.evidence(second, direction)?,
            ],
            Arithmetic::Subtract => vec![
                self.evidence(first, direction)?,
                self.evidence(second, opposite)?,
            ],
            // Multiply takes both bounds of each operand, the goal's own
            // direction first (`map_direct_multiply_bound`).
            Arithmetic::Multiply => vec![
                self.evidence(first, direction)?,
                self.evidence(first, opposite)?,
                self.evidence(second, direction)?,
                self.evidence(second, opposite)?,
            ],
        };
        affine_image(
            self.context,
            self.contiguous_axioms(),
            first.clone(),
            target,
            parts,
        )
    }

    /// `left <= right` over mathematical integers, where one side is an
    /// exact add, subtract or multiply of two operands and the other a
    /// literal: the representability goal of an exact operation.
    pub(in crate::proofs::prove) fn arithmetic(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Result<ProofNode, Unproven> {
        let interval = self.arithmetic_interval(left, right);
        if interval.is_ok() {
            return interval;
        }
        self.correlated_subtract(left, right)
            .or_else(|| self.mathematical_offset_order(left, right))
            .or_else(|| self.equal_term_order(left, right))
            .ok_or(interval.err().unwrap_or("no bound"))
    }

    /// `left == right` over fixed integers from two mathematical equations
    /// that meet in one term: `embed(left) == X` and `X == embed(right)`.
    /// The second equation may first be transported through the value
    /// equalities among the facts, so `embed(r) + embed(m) == embed(c)` meets
    /// `embed(w) == embed(r) + embed(t)` given `m == t`. Each direction of
    /// the order starts from `embed(left) <= embed(left)` and rewrites one
    /// endpoint along the two equations; antisymmetry joins the directions.
    pub(in crate::proofs::prove) fn equal_through_equations(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::Equal(goal_left, goal_right) = goal else {
            return None;
        };
        let mut lifted = proof_admission::lift_fixed_integer_relation(goal)?;
        let Proposition::IntegerMathEqual(first, second) = &mut lifted else {
            return None;
        };
        let zero = IntegerMathTerm::literal(semantic_vocabulary::IntegerValue::Unsigned(0));
        let first = std::mem::replace(first, zero.clone());
        let second = std::mem::replace(second, zero);
        fn other<'p>(
            proposition: &'p Proposition,
            term: &IntegerMathTerm,
        ) -> Option<&'p IntegerMathTerm> {
            match proposition {
                Proposition::IntegerMathEqual(left, right) if left == term && right != term => {
                    Some(right)
                }
                Proposition::IntegerMathEqual(left, right) if right == term && left != term => {
                    Some(left)
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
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
        let math_eq_indices = self.bound_facts().math_equalities();
        if math_eq_indices.is_empty() {
            return None;
        }
        let mut starts: Vec<usize> = Vec::new();
        let mut ends: Vec<usize> = Vec::new();
        for &index in math_eq_indices {
            let prop = self.facts[index].proposition();
            if other(prop, &first).is_some() {
                starts.push(index);
            }
            if other(prop, &second).is_some() {
                ends.push(index);
            }
        }
        if starts.is_empty() || ends.is_empty() {
            return None;
        }
        // Keep the first definition per subject, matching
        // `ValueEqualities::from_semantic_axioms`, and only cite the
        // definitions transitively reachable from `end_fact` and `wanted`.
        // Passing every equality in `self.facts` expands unrelated derived
        // transport trees and duplicates them across both order directions.
        let mut value_index: Option<(
            CandidateMap<ScalarTerm, usize>,
            Vec<usize>,
            Vec<bool>,
            Vec<usize>,
            Vec<usize>,
        )> = None;
        let sorted = |left: &IntegerMathTerm, right: &IntegerMathTerm| {
            if left <= right {
                Proposition::IntegerMathEqual(left.clone(), right.clone())
            } else {
                Proposition::IntegerMathEqual(right.clone(), left.clone())
            }
        };
        for &start in &starts {
            let Some(middle) = other(self.facts[start].proposition(), &first).cloned() else {
                continue;
            };
            for &end in &ends {
                if end == start {
                    continue;
                }
                let Some(reached) = other(self.facts[end].proposition(), &second) else {
                    continue;
                };
                let joined = if reached == &middle {
                    self.compound_order_fact(end)
                } else {
                    let (subject_index, values, used, selected, pending) = value_index
                        .get_or_insert_with(|| {
                            let mut subject_index: CandidateMap<ScalarTerm, usize> =
                                CandidateMap::default();
                            let mut values: Vec<usize> = Vec::new();
                            for (index, fact) in self.facts.iter().enumerate() {
                                if let Proposition::Equal(
                                    subject @ (ScalarTerm::Value { .. }
                                    | ScalarTerm::StructuralRead { .. }),
                                    other_term,
                                ) = fact.proposition()
                                    && subject != other_term
                                    && subject.scalar_type().as_integer().is_some()
                                    && !subject_index.contains_key(subject)
                                {
                                    subject_index.insert(subject.clone(), values.len());
                                    values.push(index);
                                }
                            }
                            let used = vec![false; values.len()];
                            (subject_index, values, used, Vec::new(), Vec::<usize>::new())
                        });
                    if values.is_empty() {
                        continue;
                    }
                    let end_fact = self.facts[end].proposition();
                    let wanted = sorted(&middle, &second);
                    for value_index in selected.drain(..) {
                        used[value_index] = false;
                    }
                    pending.clear();
                    for proposition in [end_fact, &wanted] {
                        proposition.visit_scalar_terms(|term| {
                            if matches!(
                                term,
                                ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }
                            ) && let Some(&value_index) = subject_index.get(term)
                                && !std::mem::replace(&mut used[value_index], true)
                            {
                                selected.push(value_index);
                                pending.push(value_index);
                            }
                        });
                    }
                    while let Some(value_index) = pending.pop() {
                        if let Proposition::Equal(_, rhs) =
                            self.facts[values[value_index]].proposition()
                        {
                            rhs.visit_terms(|sub| {
                                if matches!(
                                    sub,
                                    ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }
                                ) && let Some(&sub_pos) = subject_index.get(sub)
                                    && !std::mem::replace(&mut used[sub_pos], true)
                                {
                                    selected.push(sub_pos);
                                    pending.push(sub_pos);
                                }
                            });
                        }
                    }
                    if selected.len() > 1 && !selected.is_sorted() {
                        selected.sort_unstable();
                    }
                    if selected.is_empty() {
                        used[0] = true;
                        selected.push(0);
                    }
                    let equalities = || {
                        selected
                            .iter()
                            .map(|&value_index| self.facts[values[value_index]].proposition())
                    };
                    let Ok(checked) = CheckedValueEquations::check(self.context, equalities())
                    else {
                        continue;
                    };
                    let (Ok(actual), Ok(needed)) =
                        (checked.denotation(end_fact), checked.denotation(&wanted))
                    else {
                        continue;
                    };
                    if actual != needed {
                        continue;
                    }
                    let premise = self.compound_order_fact_arc(end);
                    let equalities = selected
                        .iter()
                        .map(|&value_index| self.compound_order_fact_arc(values[value_index]))
                        .collect();
                    node(
                        wanted,
                        ProofRule::ValueEqualityTransport {
                            premise,
                            equalities,
                        },
                    )
                };
                let substitute = |relation: ProofNode,
                                  equality: ProofNode,
                                  endpoint: usize,
                                  to: &IntegerMathTerm| {
                    let Proposition::IntegerMathLessOrEqual(left, right) = &relation.conclusion
                    else {
                        unreachable!("only math orders are substituted here");
                    };
                    let conclusion = if endpoint == 0 {
                        Proposition::IntegerMathLessOrEqual(to.clone(), right.clone())
                    } else {
                        Proposition::IntegerMathLessOrEqual(left.clone(), to.clone())
                    };
                    node(
                        conclusion,
                        ProofRule::IntegerOrderSubstitution {
                            relation: Arc::new(relation),
                            equality: Arc::new(equality),
                            endpoint,
                        },
                    )
                };
                let begun = self.compound_order_fact(start);
                let (path, from) =
                    if IntegerMathTerm::embed(goal_left.clone()).as_ref() == Some(&first) {
                        (
                            [(begun, middle.clone()), (joined, second.clone())],
                            first.clone(),
                        )
                    } else {
                        (
                            [(joined, middle.clone()), (begun, first.clone())],
                            second.clone(),
                        )
                    };
                let reflexive = self.reflexive_math_order(goal_left, &from)?;
                let walk = |endpoint: usize| {
                    path.iter()
                        .fold(reflexive.clone(), |relation, (equality, to)| {
                            substitute(relation, equality.clone(), endpoint, to)
                        })
                };
                let assumptions = self.assumptions.len();
                let restated = |proof: ProofNode, left: &ScalarTerm, right: &ScalarTerm| {
                    proof_admission::restate_integer_relation(
                        Proposition::LessOrEqual(left.clone(), right.clone()),
                        proof,
                        assumptions,
                    )
                };
                return Some(node(
                    goal.clone(),
                    ProofRule::IntegerOrderAntisymmetry {
                        forward: Arc::new(restated(walk(1), goal_left, goal_right)),
                        backward: Arc::new(restated(walk(0), goal_right, goal_left)),
                    },
                ));
            }
        }
        None
    }

    /// `term <= term` in mathematical integers, for `term` the lift of the
    /// fixed integer `operand`: reflexive equality, weakened to an order,
    /// then restated through the lift.
    pub(in crate::proofs::prove) fn reflexive_math_order(
        &mut self,
        operand: &ScalarTerm,
        term: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let equal = self.reflexive(Proposition::Equal(operand.clone(), operand.clone()))?;
        let order = node(
            Proposition::LessOrEqual(operand.clone(), operand.clone()),
            ProofRule::IntegerOrderWeakening {
                relation: Arc::new(equal),
            },
        );
        Some(proof_admission::restate_integer_relation(
            Proposition::IntegerMathLessOrEqual(term.clone(), term.clone()),
            order,
            self.assumptions.len(),
        ))
    }

    /// `term <= limit` (or `limit <= term`) from a fact `term == other` and
    /// the same order on `other`: `embed(x) + embed(y) == embed(z)` bounds the
    /// sum by `embed(z)`'s carrier although each operand alone could reach it.
    /// The kernel replays the rewrite as `IntegerOrderSubstitution`.
    pub(in crate::proofs::prove) fn equal_term_order(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let (term, limit_literal, upper) = match (left, right) {
            (IntegerMathTerm::IntegerLiteral(_), IntegerMathTerm::IntegerLiteral(_)) => {
                return None;
            }
            (term, IntegerMathTerm::IntegerLiteral(literal)) => (term, *literal, true),
            (IntegerMathTerm::IntegerLiteral(literal), term) => (term, *literal, false),
            _ => return None,
        };
        let math_eq_count = self.bound_facts().math_equalities().len();
        if math_eq_count == 0 {
            return None;
        }
        // BFS over the `IntegerMathEqual` component of `term` so every reachable
        // equal term is tested at most once (`O(V + E)` instead of exponential
        // DFS over equality cliques whose ancestor hits evict `failed_goals`).
        let mut nodes: Vec<(IntegerMathTerm, Option<(usize, usize)>)> = vec![(term.clone(), None)];
        let mut min_fact_index = u32::MAX;
        let mut cursor = 0usize;
        while cursor < nodes.len() {
            let current = nodes[cursor].0.clone();
            let math_eqs = self.bound_facts().math_equalities();
            for &fact_index in math_eqs {
                let Proposition::IntegerMathEqual(first, second) =
                    self.facts[fact_index].proposition()
                else {
                    continue;
                };
                let next = if first == &current {
                    second
                } else if second == &current {
                    first
                } else {
                    continue;
                };
                min_fact_index = min_fact_index.min(u32::try_from(fact_index).unwrap_or(u32::MAX));
                if nodes.iter().any(|(seen, _)| seen == next) {
                    continue;
                }
                nodes.push((next.clone(), Some((cursor, fact_index))));
            }
            cursor += 1;
        }
        if nodes.len() <= 1 {
            return None;
        }
        let component_key = (upper, limit_literal, min_fact_index);
        let active_len = usize::from(self.active_equal_term_limit_len);
        if self.active_equal_term_limits[..active_len].contains(&Some(component_key)) {
            return None;
        }
        let pushed_guard = active_len < self.active_equal_term_limits.len();
        if pushed_guard {
            self.active_equal_term_limits[active_len] = Some(component_key);
            self.active_equal_term_limit_len = (active_len + 1) as u8;
        }
        let mut winning: Option<(usize, ProofNode)> = None;
        for (node_index, (candidate, _)) in nodes.iter().enumerate().skip(1) {
            let subgoal = if upper {
                Proposition::IntegerMathLessOrEqual(candidate.clone(), right.clone())
            } else {
                Proposition::IntegerMathLessOrEqual(left.clone(), candidate.clone())
            };
            if let Ok(relation) = self.prove_direct_subgoal(&subgoal) {
                winning = Some((node_index, relation));
                break;
            }
            if self.steps_exhausted {
                break;
            }
        }
        if pushed_guard {
            self.active_equal_term_limit_len = active_len as u8;
            self.active_equal_term_limits[active_len] = None;
        }
        let (mut at, mut relation) = winning?;
        let endpoint = if upper { 0 } else { 1 };
        while let Some((parent, fact_index)) = nodes[at].1 {
            let parent_term = &nodes[parent].0;
            let conclusion = if upper {
                Proposition::IntegerMathLessOrEqual(parent_term.clone(), right.clone())
            } else {
                Proposition::IntegerMathLessOrEqual(left.clone(), parent_term.clone())
            };
            let equality = self.compound_order_fact(fact_index);
            relation = node(
                conclusion,
                ProofRule::IntegerOrderSubstitution {
                    relation: Arc::new(relation),
                    equality: Arc::new(equality),
                    endpoint,
                },
            );
            at = parent;
        }
        Some(relation)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::IdTable;
    use semantic_vocabulary::{IntegerSign, OperationId};
    use terminal_check_tables::values::{ValueOrigin, ValueRow};

    #[test]
    fn translated_fact_order_caches_order_facts_and_normal_forms() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let scalar_type = ScalarType::Integer(integer);
        let mut values = IdTable::default();
        let [position, written, length, other, capacity] = [
            ValueOrigin::MachineParameter { position: 0 },
            ValueOrigin::MachineParameter { position: 1 },
            ValueOrigin::MachineParameter { position: 2 },
            ValueOrigin::MachineParameter { position: 3 },
            ValueOrigin::Operation(OperationId::new(1).unwrap()),
        ]
        .map(|origin| {
            let id = values.push(ValueRow {
                scalar_type,
                origin,
                rigid: None,
            });
            ScalarTerm::value(id, scalar_type)
        });
        let context = PropositionContext::from_value_types(
            values.iter().map(|(id, row)| (id, row.scalar_type)),
        )
        .unwrap();

        let remaining =
            ScalarTerm::exact_integer_subtract(integer, length.clone(), position.clone()).unwrap();
        let capacity_equation = Proposition::Equal(capacity.clone(), remaining);
        let assumptions = [Proposition::LessOrEqual(written.clone(), capacity)];
        let axioms = [capacity_equation];

        let sum = ScalarTerm::exact_integer_add(integer, position, written).unwrap();
        let unmatching_goal = Proposition::LessOrEqual(sum.clone(), other);
        let matching_goal = Proposition::LessOrEqual(sum, length);

        let mut activity = ProofSearchActivity::default();
        let mut prover = Prover::new(&context, &assumptions, &axioms, &values, &mut activity);
        assert!(prover.translated_order_facts.is_none());

        assert!(prover.translated_fact_order(&unmatching_goal).is_none());
        let cached = prover
            .translated_order_facts
            .as_ref()
            .expect("first translated_fact_order call populates the cache");
        assert!(!cached.is_empty());
        assert!(cached.iter().all(|entry| entry.distance_form.is_some()));

        let proof = prover
            .translated_fact_order(&matching_goal)
            .expect("cached order fact proves translated goal");
        proof_admission::accept_proof_evidence(
            &context,
            &matching_goal,
            &assumptions,
            &axioms,
            &proof,
        )
        .expect("kernel accepts translated order proof evidence");
    }
}
