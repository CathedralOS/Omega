// Support for `ordering`: proves mathematical-integer order goals via carrier
// lifting, exact arithmetic unfolding, cast chains, and product/summand bounds.

use super::super::*;

impl<'a> Prover<'a> {
    /// Lift a same-carrier order without changing either operand.
    /// Returns `(Some(proof), true)` on success, `(None, true)` when the lowered
    /// scalar relation was already searched and failed (so `lifted_scalar_math_relation`
    /// need not repeat the identical subgoal), and `(None, false)` when not applicable.
    pub(in crate::proofs::prove) fn carrier_order(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        self.carrier_order_checked(goal).0
    }

    pub(in crate::proofs::prove) fn carrier_order_checked(
        &mut self,
        goal: &Proposition,
    ) -> (Option<ProofNode>, bool) {
        let Some(relation) = lower_integer_math_relation(goal) else {
            return (None, false);
        };
        let Proposition::LessOrEqual(left, _) = &relation else {
            return (None, false);
        };
        // Compound carrier terms take the arithmetic route. A bare value
        // relation can use the existing branch and contract premises.
        let Some(unchanged) = self.reflexive_eq(left) else {
            return (None, false);
        };
        let Ok(proof) = self.prove_direct_subgoal(&relation) else {
            return (None, true);
        };
        (
            Some(node(
                goal.clone(),
                ProofRule::IntegerOrderSubstitution {
                    relation: Arc::new(proof),
                    equality: Arc::new(unchanged),
                    endpoint: 0,
                },
            )),
            true,
        )
    }

    /// For an exact sum, a strict bound on either operand leaves room for
    /// one more. Translate that bound by the other operand, then use the
    /// ordinary arithmetic prover to bound the larger sum.
    pub(in crate::proofs::prove) fn strict_sum_bound(
        &mut self,
        sum: &IntegerMathTerm,
        limit: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let IntegerMathTerm::Add(left, right) = sum else {
            return None;
        };
        for (operand, addend) in [(left, right), (right, left)] {
            let IntegerMathTerm::MathValue { source_type, value } = operand.as_ref() else {
                continue;
            };
            let scalar = ScalarTerm::value(*value, ScalarType::Integer(*source_type));
            let mut cursor = BoundFactCursor::default();
            while let Some(index) = self.bound_facts().next(*value, &mut cursor) {
                let fact = &self.facts[index];
                let Proposition::LessThan(low, high) = fact.proposition() else {
                    continue;
                };
                if low != &scalar || !is_bare_scalar(high) {
                    continue;
                }
                let Some(high) = IntegerMathTerm::embed(high.clone()) else {
                    continue;
                };
                let upper_sum = IntegerMathTerm::Add(Box::new(high.clone()), addend.clone());
                let strict = fact.proof(&self.facts);
                let Some(upper) = self.arithmetic(&upper_sum, limit).ok().or_else(|| {
                    self.bounded_product_order(&Proposition::IntegerMathLessOrEqual(
                        upper_sum.clone(),
                        limit.clone(),
                    ))
                }) else {
                    continue;
                };
                let successor = IntegerMathTerm::Add(
                    operand.clone(),
                    Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
                );
                let middle = IntegerMathTerm::Add(Box::new(successor.clone()), addend.clone());
                let Some(first) =
                    self.closed(Proposition::IntegerMathLessThan(sum.clone(), middle))
                else {
                    continue;
                };
                let discrete = node(
                    Proposition::IntegerMathLessOrEqual(successor, high),
                    ProofRule::IntegerOrderDiscreteness {
                        relation: Arc::new(strict),
                    },
                );
                let translated = translate(discrete, addend.as_ref().clone())?;
                let remaining = chain_math(translated, upper)?;
                return Some(node(
                    Proposition::IntegerMathLessThan(sum.clone(), limit.clone()),
                    ProofRule::IntegerStrictOrderTransitivity {
                        left_to_middle: Arc::new(first),
                        middle_to_right: Arc::new(remaining),
                    },
                ));
            }
        }
        None
    }

    /// Unfold exact arithmetic definitions when proving their order. Other
    /// operand definitions stay in scope for transport, including a conversion
    /// that the term names as one checked value.
    pub(in crate::proofs::prove) fn unfolded_arithmetic_order(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let (strict, left, right) = order(goal)?;
        if !self.can_unfold_exact_operand(left) && !self.can_unfold_exact_operand(right) {
            return None;
        }
        let mut truncated = false;
        if let Some(proof) =
            self.exact_arithmetic_order(goal, strict, left, right, 1, &mut truncated)
        {
            return Some(proof);
        }
        if !truncated {
            return None;
        }
        self.exact_arithmetic_order(goal, strict, left, right, 2, &mut truncated)
    }

    fn can_unfold_exact_operand(&self, operand: &ScalarTerm) -> bool {
        let mut current = operand;
        for _ in 0..8 {
            match current {
                ScalarTerm::ExactIntegerAdd { .. }
                | ScalarTerm::ExactIntegerSubtract { .. }
                | ScalarTerm::ExactIntegerMultiply { .. } => return true,
                ScalarTerm::IntegerExactCast { operand: inner, .. } => {
                    return matches!(inner.as_ref(), ScalarTerm::Integer { .. });
                }
                ScalarTerm::Value { id, .. } => {
                    let Some(Some(definition)) = self.definitions.get(*id) else {
                        return false;
                    };
                    let fact = &self.facts[self.equations[*definition]];
                    match fact.proposition() {
                        Proposition::Equal(value, alias @ ScalarTerm::Value { .. })
                            if value == current && alias != current =>
                        {
                            current = alias;
                        }
                        Proposition::Equal(
                            value,
                            ScalarTerm::ExactIntegerAdd { .. }
                            | ScalarTerm::ExactIntegerSubtract { .. }
                            | ScalarTerm::ExactIntegerMultiply { .. },
                        ) if value == current => return true,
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
                        | Proposition::ModelSpecificWritten { .. } => return false,
                    }
                }
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::Application { .. }
                | ScalarTerm::StructuralRead { .. }
                | ScalarTerm::IeeeFloatLiteral(_)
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
                | ScalarTerm::IntegerBitwiseOr { .. }
                | ScalarTerm::IntegerBitwiseXor { .. }
                | ScalarTerm::WrappingIntegerShiftLeft { .. }
                | ScalarTerm::WrappingIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerShiftLeft { .. }
                | ScalarTerm::ExactIntegerShiftRight { .. }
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
                | ScalarTerm::IeeeFloatBits { .. } => return false,
            }
        }
        true
    }

    pub(in crate::proofs::prove) fn exact_arithmetic_order(
        &mut self,
        goal: &Proposition,
        strict: bool,
        left: &ScalarTerm,
        right: &ScalarTerm,
        depth: usize,
        truncated: &mut bool,
    ) -> Option<ProofNode> {
        let mut equalities = Vec::new();
        let mut seen = Vec::new();
        let left = self.unfold_exact_arithmetic_operand(
            left,
            depth,
            &mut seen,
            &mut equalities,
            truncated,
        );
        let right = self.unfold_exact_arithmetic_operand(
            right,
            depth,
            &mut seen,
            &mut equalities,
            truncated,
        );
        let unfolded = if strict {
            Proposition::LessThan(left, right)
        } else {
            Proposition::LessOrEqual(left, right)
        };
        let lifted = lift_exact_integer_order(&unfolded)?;
        let (left, right) = match &lifted {
            Proposition::IntegerMathLessOrEqual(left, right)
            | Proposition::IntegerMathLessThan(left, right) => (left, right),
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
        let endpoint = match (left, right) {
            (
                IntegerMathTerm::Add(..)
                | IntegerMathTerm::Subtract(..)
                | IntegerMathTerm::Multiply(..),
                _,
            ) => 0,
            (
                _,
                IntegerMathTerm::Add(..)
                | IntegerMathTerm::Subtract(..)
                | IntegerMathTerm::Multiply(..),
            ) => 1,
            _ => return None,
        };
        let term = if endpoint == 0 { left } else { right };
        let unchanged = primitive(
            Proposition::IntegerMathEqual(term.clone(), term.clone()),
            PrimitiveJudgment::ReflexiveEquality,
        );
        let relation = if self.floor_only() {
            let limit = if endpoint == 0 { right } else { left };
            if strict
                || proof_admission::ClosedIntegerEvaluator::default()
                    .evaluate_closed(limit)
                    .ok()?
                    .is_none()
            {
                return None;
            }
            self.arithmetic_interval(left, right).ok()?
        } else {
            self.prove_direct_subgoal(&lifted)
                .ok()
                .or_else(|| self.strict_sum_order(&unfolded, &lifted))
                .or_else(|| self.bounded_addend_order(&lifted))
                .or_else(|| self.strict_difference_descent(&lifted))
                .or_else(|| self.difference_pair_order(&lifted))?
        };
        let proof = node(
            unfolded,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(relation),
                equality: Arc::new(unchanged),
                endpoint,
            },
        );
        if equalities.is_empty() {
            return Some(proof);
        }
        Some(node(
            goal.clone(),
            ProofRule::ValueEqualityTransport {
                premise: Arc::new(proof),
                equalities,
            },
        ))
    }

    pub(in crate::proofs::prove) fn unfold_exact_arithmetic_operand(
        &self,
        operand: &ScalarTerm,
        depth: usize,
        seen: &mut Vec<usize>,
        equalities: &mut Vec<Arc<ProofNode>>,
        truncated: &mut bool,
    ) -> ScalarTerm {
        if let ScalarTerm::IntegerExactCast {
            source_type,
            target_type,
            operand: inner,
        } = operand
            && matches!(inner.as_ref(), ScalarTerm::Integer { .. })
            && let Some((cast_value, _, cast_equalities)) =
                self.rebind_cast_literal(*source_type, *target_type, inner)
        {
            equalities.extend(cast_equalities);
            return cast_value;
        }
        let ScalarTerm::Value { id, .. } = operand else {
            return operand.clone();
        };
        let Some(Some(definition)) = self.definitions.get(*id) else {
            return operand.clone();
        };
        let fact_index = self.equations[*definition];
        let fact = &self.facts[fact_index];
        if depth == 0 {
            if matches!(
                fact.proposition(),
                Proposition::Equal(value, alias @ ScalarTerm::Value { .. })
                    if value == operand && alias != operand
            ) || matches!(
                fact.proposition(),
                Proposition::Equal(
                    value,
                    ScalarTerm::ExactIntegerAdd { .. }
                        | ScalarTerm::ExactIntegerSubtract { .. }
                        | ScalarTerm::ExactIntegerMultiply { .. },
                ) if value == operand
            ) {
                *truncated = true;
            }
            return operand.clone();
        }
        let mut expression = match fact.proposition() {
            Proposition::Equal(value, alias @ ScalarTerm::Value { .. })
                if value == operand && alias != operand =>
            {
                if !seen.contains(&fact_index) {
                    seen.push(fact_index);
                    equalities.push(fact.proof_arc(&self.facts));
                }
                return self
                    .unfold_exact_arithmetic_operand(alias, depth, seen, equalities, truncated);
            }
            Proposition::Equal(
                value,
                expression @ (ScalarTerm::ExactIntegerAdd { .. }
                | ScalarTerm::ExactIntegerSubtract { .. }
                | ScalarTerm::ExactIntegerMultiply { .. }),
            ) if value == operand => expression.clone(),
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
            | Proposition::ModelSpecificWritten { .. } => return operand.clone(),
        };
        if !seen.contains(&fact_index) {
            seen.push(fact_index);
            equalities.push(fact.proof_arc(&self.facts));
        }
        match &mut expression {
            ScalarTerm::ExactIntegerAdd { left, right, .. }
            | ScalarTerm::ExactIntegerSubtract { left, right, .. }
            | ScalarTerm::ExactIntegerMultiply { left, right, .. } => {
                **left = self.unfold_exact_arithmetic_operand(
                    left,
                    depth - 1,
                    seen,
                    equalities,
                    truncated,
                );
                **right = self.unfold_exact_arithmetic_operand(
                    right,
                    depth - 1,
                    seen,
                    equalities,
                    truncated,
                );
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
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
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
            | ScalarTerm::IeeeFloatBits { .. } => {}
        }
        expression
    }

    /// Proves `a - d < a` from `1 <= d`, or `a - d <= b` from `a <= b` and
    /// `0 <= d` (covering parameter-width and address subtractions where `d`
    /// is a positive/nonnegative offset or cast literal).
    pub(in crate::proofs::prove) fn strict_difference_descent(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        match goal {
            Proposition::IntegerMathLessThan(
                lhs @ IntegerMathTerm::Subtract(minuend, offset),
                rhs,
            ) if minuend.as_ref() == rhs => {
                let one = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
                let positive = self
                    .prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(
                        one.clone(),
                        offset.as_ref().clone(),
                    ))
                    .ok()?;
                let shift = IntegerMathTerm::Subtract(Box::new(lhs.clone()), Box::new(one));
                let translated = translate(positive, shift)?;
                let (trans_low, trans_high) = ends(&translated)?;
                let into = self.closed_math_le(lhs, trans_low)?;
                let step_strict = self.closed_math_lt(trans_high, rhs)?;
                let at_most = chain_math(into, translated)?;
                Some(node(
                    goal.clone(),
                    ProofRule::IntegerStrictOrderTransitivity {
                        left_to_middle: Arc::new(at_most),
                        middle_to_right: Arc::new(step_strict),
                    },
                ))
            }
            Proposition::IntegerMathLessOrEqual(
                lhs @ IntegerMathTerm::Subtract(minuend, offset),
                rhs,
            ) => {
                let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
                let base_order = self
                    .prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(
                        minuend.as_ref().clone(),
                        rhs.clone(),
                    ))
                    .ok()?;
                let nonneg = self
                    .prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(
                        zero.clone(),
                        offset.as_ref().clone(),
                    ))
                    .ok()?;
                let moved_base = translate(
                    base_order,
                    IntegerMathTerm::Subtract(Box::new(zero), offset.clone()),
                )?;
                let moved_off = translate(
                    nonneg,
                    IntegerMathTerm::Subtract(Box::new(rhs.clone()), offset.clone()),
                )?;
                let (start, mid1) = ends(&moved_base)?;
                let (mid2, end) = ends(&moved_off)?;
                let into = self.closed_math_le(lhs, start)?;
                let join = self.closed_math_le(mid1, mid2)?;
                let out = self.closed_math_le(end, rhs)?;
                chain_math(
                    chain_math(chain_math(chain_math(into, moved_base)?, join)?, moved_off)?,
                    out,
                )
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

    /// Proves `a - b < c - d` (or `<=`) by monotonicity in the minuend and
    /// antitonicity in the subtrahend, using only existing kernel rules
    /// (`IntegerOrderDiscreteness`, `IntegerMathOrderTranslation`, and closed
    /// ring identities).
    pub(in crate::proofs::prove) fn difference_pair_order(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let (strict, left_term, right_term) = match goal {
            Proposition::IntegerMathLessThan(left_term, right_term) => {
                (true, left_term, right_term)
            }
            Proposition::IntegerMathLessOrEqual(left_term, right_term) => {
                (false, left_term, right_term)
            }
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
        let (
            IntegerMathTerm::Subtract(left_minuend, left_subtrahend),
            IntegerMathTerm::Subtract(right_minuend, right_subtrahend),
        ) = (left_term, right_term)
        else {
            return None;
        };
        let same_minuend = left_minuend == right_minuend;
        let same_subtrahend = left_subtrahend == right_subtrahend;
        if same_minuend && same_subtrahend {
            return None;
        }
        if same_minuend {
            return self.subtract_same_minuend_order(
                left_term,
                right_term,
                left_minuend,
                left_subtrahend,
                right_subtrahend,
                strict,
            );
        }
        if same_subtrahend {
            return self.subtract_same_subtrahend_order(
                left_term,
                right_term,
                left_minuend,
                right_minuend,
                left_subtrahend,
                strict,
            );
        }
        let bridge = IntegerMathTerm::Subtract(right_minuend.clone(), left_subtrahend.clone());
        if strict {
            if let Some(first) = self.subtract_same_subtrahend_order(
                left_term,
                &bridge,
                left_minuend,
                right_minuend,
                left_subtrahend,
                true,
            ) && let Some(second) = self.subtract_same_minuend_order(
                &bridge,
                right_term,
                right_minuend,
                left_subtrahend,
                right_subtrahend,
                false,
            ) {
                return chain_math(first, second);
            }
            let first = self.subtract_same_subtrahend_order(
                left_term,
                &bridge,
                left_minuend,
                right_minuend,
                left_subtrahend,
                false,
            )?;
            let second = self.subtract_same_minuend_order(
                &bridge,
                right_term,
                right_minuend,
                left_subtrahend,
                right_subtrahend,
                true,
            )?;
            chain_math(first, second)
        } else {
            let first = self.subtract_same_subtrahend_order(
                left_term,
                &bridge,
                left_minuend,
                right_minuend,
                left_subtrahend,
                false,
            )?;
            let second = self.subtract_same_minuend_order(
                &bridge,
                right_term,
                right_minuend,
                left_subtrahend,
                right_subtrahend,
                false,
            )?;
            chain_math(first, second)
        }
    }

    fn subtract_same_minuend_order(
        &mut self,
        left_term: &IntegerMathTerm,
        right_term: &IntegerMathTerm,
        minuend: &IntegerMathTerm,
        left_subtrahend: &IntegerMathTerm,
        right_subtrahend: &IntegerMathTerm,
        strict: bool,
    ) -> Option<ProofNode> {
        let shift = IntegerMathTerm::Subtract(
            Box::new(IntegerMathTerm::Subtract(
                Box::new(minuend.clone()),
                Box::new(left_subtrahend.clone()),
            )),
            Box::new(right_subtrahend.clone()),
        );
        if strict {
            let subtrahend_order = self
                .prove_direct_subgoal(&Proposition::IntegerMathLessThan(
                    right_subtrahend.clone(),
                    left_subtrahend.clone(),
                ))
                .ok()?;
            let successor = IntegerMathTerm::Add(
                Box::new(right_subtrahend.clone()),
                Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
            );
            let discrete = node(
                Proposition::IntegerMathLessOrEqual(successor, left_subtrahend.clone()),
                ProofRule::IntegerOrderDiscreteness {
                    relation: Arc::new(subtrahend_order),
                },
            );
            let translated = translate(discrete, shift)?;
            let (translated_low, translated_high) = ends(&translated)?;
            let into = self.closed_math_lt(left_term, translated_low)?;
            let out = self.closed_math_le(translated_high, right_term)?;
            chain_math(chain_math(into, translated)?, out)
        } else {
            let subtrahend_order = self
                .prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(
                    right_subtrahend.clone(),
                    left_subtrahend.clone(),
                ))
                .ok()?;
            let translated = translate(subtrahend_order, shift)?;
            let (translated_low, translated_high) = ends(&translated)?;
            let into = self.closed_math_le(left_term, translated_low)?;
            let out = self.closed_math_le(translated_high, right_term)?;
            chain_math(chain_math(into, translated)?, out)
        }
    }

    fn subtract_same_subtrahend_order(
        &mut self,
        left_term: &IntegerMathTerm,
        right_term: &IntegerMathTerm,
        left_minuend: &IntegerMathTerm,
        right_minuend: &IntegerMathTerm,
        subtrahend: &IntegerMathTerm,
        strict: bool,
    ) -> Option<ProofNode> {
        let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
        let shift = IntegerMathTerm::Subtract(Box::new(zero), Box::new(subtrahend.clone()));
        if strict {
            let minuend_order = self
                .prove_direct_subgoal(&Proposition::IntegerMathLessThan(
                    left_minuend.clone(),
                    right_minuend.clone(),
                ))
                .ok()?;
            let successor = IntegerMathTerm::Add(
                Box::new(left_minuend.clone()),
                Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
            );
            let discrete = node(
                Proposition::IntegerMathLessOrEqual(successor, right_minuend.clone()),
                ProofRule::IntegerOrderDiscreteness {
                    relation: Arc::new(minuend_order),
                },
            );
            let translated = translate(discrete, shift)?;
            let (translated_low, translated_high) = ends(&translated)?;
            let into = self.closed_math_lt(left_term, translated_low)?;
            let out = self.closed_math_le(translated_high, right_term)?;
            chain_math(chain_math(into, translated)?, out)
        } else {
            let minuend_order = self
                .prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(
                    left_minuend.clone(),
                    right_minuend.clone(),
                ))
                .ok()?;
            let translated = translate(minuend_order, shift)?;
            let (translated_low, translated_high) = ends(&translated)?;
            let into = self.closed_math_le(left_term, translated_low)?;
            let out = self.closed_math_le(translated_high, right_term)?;
            chain_math(chain_math(into, translated)?, out)
        }
    }

    /// Preserve a symbolic bound on one addend while bounding the other.
    /// For instance, used <= count * stride and next <= stride imply
    /// used + next <= (count + 1) * stride.
    pub(in crate::proofs::prove) fn bounded_addend_order(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::IntegerMathLessOrEqual(
            sum @ IntegerMathTerm::Add(left_addend, right_addend),
            limit,
        ) = goal
        else {
            return None;
        };
        for (part, other) in [
            (left_addend.as_ref(), right_addend.as_ref()),
            (right_addend.as_ref(), left_addend.as_ref()),
        ] {
            let IntegerMathTerm::MathValue { source_type, value } = part else {
                continue;
            };
            let mut other_bound = None;
            let mut cursor = BoundFactCursor::default();
            while let Some(index) = self.bound_facts().next(*value, &mut cursor) {
                let premise = self.facts[index].proposition();
                let Proposition::LessOrEqual(left, right) = premise else {
                    continue;
                };
                let ScalarTerm::Value {
                    id: left_id,
                    scalar_type: ScalarType::Integer(left_ty),
                } = left
                else {
                    continue;
                };
                if is_bare_scalar(right) || left_id != value || left_ty != source_type {
                    continue;
                }
                let Some(lifted) = proof_admission::lift_fixed_integer_relation(premise) else {
                    continue;
                };
                let Proposition::IntegerMathLessOrEqual(_, high) = &lifted else {
                    continue;
                };
                let Some(bound) = other_bound
                    .get_or_insert_with(|| self.arithmetic_image(other, Direction::Upper).ok())
                    .as_ref()
                else {
                    break;
                };
                let (_, other_limit) = ends(bound)?;
                let total =
                    IntegerMathTerm::Add(Box::new(high.clone()), Box::new(other_limit.clone()));
                let Some(closing) = self.closed_math_le(&total, limit) else {
                    continue;
                };
                let middle = IntegerMathTerm::Add(Box::new(high.clone()), Box::new(other.clone()));
                let first_goal = Proposition::IntegerMathLessOrEqual(sum.clone(), middle.clone());
                let second_goal = Proposition::IntegerMathLessOrEqual(middle, total);
                let first = self.prepare_mathematical_order_translation(
                    &lifted,
                    other.clone(),
                    &first_goal,
                )?;
                let second =
                    self.translate_mathematical_order(bound.clone(), high.clone(), &second_goal)?;
                let first = first.apply(proof_admission::restate_integer_relation(
                    lifted,
                    self.facts[index].proof(&self.facts),
                    self.assumptions.len(),
                ));
                return chain_math(chain_math(first, second)?, closing);
            }
        }
        None
    }

    /// Prove a mathematical product inequality `a * b <= c * d` (including
    /// unit-factor forms `a <= a * d` and `a * b <= a`, and cross-oriented
    /// shared factors `b * a <= a * c`) via `IntegerMultiplyOrder`.
    pub(in crate::proofs::prove) fn bounded_product_order(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::IntegerMathLessOrEqual(left, right) = goal else {
            return None;
        };
        let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
        let prove_nonneg = |this: &mut Self, factor: &IntegerMathTerm| -> Option<ProofNode> {
            this.prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(
                zero.clone(),
                factor.clone(),
            ))
            .ok()
        };
        let prove_le = |this: &mut Self,
                        left_term: &IntegerMathTerm,
                        right_term: &IntegerMathTerm|
         -> Option<ProofNode> {
            this.prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(
                left_term.clone(),
                right_term.clone(),
            ))
            .ok()
        };
        let mul_step = |nonneg: ProofNode,
                        rel: ProofNode,
                        left_term: IntegerMathTerm,
                        right_term: IntegerMathTerm| {
            node(
                Proposition::IntegerMathLessOrEqual(left_term, right_term),
                ProofRule::IntegerMultiplyOrder {
                    nonnegative: Arc::new(nonneg),
                    relation: Arc::new(rel),
                },
            )
        };
        match (left, right) {
            (
                IntegerMathTerm::Multiply(left_first, left_second),
                IntegerMathTerm::Multiply(right_first, right_second),
            ) => {
                if left_first == right_first
                    && let Some(nonneg) = prove_nonneg(self, left_first)
                    && let Some(rel) = prove_le(self, left_second, right_second)
                {
                    return Some(mul_step(nonneg, rel, left.clone(), right.clone()));
                }
                if left_second == right_second
                    && let Some(nonneg) = prove_nonneg(self, left_second)
                    && let Some(rel) = prove_le(self, left_first, right_first)
                {
                    return Some(mul_step(nonneg, rel, left.clone(), right.clone()));
                }
                if left_first == right_second
                    && let Some(nonneg) = prove_nonneg(self, left_first)
                    && let Some(rel) = prove_le(self, left_second, right_first)
                {
                    let mid = IntegerMathTerm::Multiply(left_first.clone(), right_first.clone());
                    let step = mul_step(nonneg, rel, left.clone(), mid.clone());
                    let close =
                        self.closed(Proposition::IntegerMathLessOrEqual(mid, right.clone()))?;
                    return chain_math(step, close);
                }
                if left_second == right_first
                    && let Some(nonneg) = prove_nonneg(self, left_second)
                    && let Some(rel) = prove_le(self, left_first, right_second)
                {
                    let mid = IntegerMathTerm::Multiply(right_second.clone(), left_second.clone());
                    let step = mul_step(nonneg, rel, left.clone(), mid.clone());
                    let close =
                        self.closed(Proposition::IntegerMathLessOrEqual(mid, right.clone()))?;
                    return chain_math(step, close);
                }
                if let Some(nonneg_a) = prove_nonneg(self, left_first)
                    && let Some(rel_bd) = prove_le(self, left_second, right_second)
                    && let Some(nonneg_d) = prove_nonneg(self, right_second)
                    && let Some(rel_ac) = prove_le(self, left_first, right_first)
                {
                    let mid = IntegerMathTerm::Multiply(left_first.clone(), right_second.clone());
                    let first = mul_step(nonneg_a, rel_bd, left.clone(), mid.clone());
                    let second = mul_step(nonneg_d, rel_ac, mid, right.clone());
                    return chain_math(first, second);
                }
            }
            (sum, IntegerMathTerm::Multiply(left_factor, right_factor))
            | (IntegerMathTerm::Multiply(left_factor, right_factor), sum) => {
                for factor in [left_factor, right_factor] {
                    let Some(coefficient) = factor_coefficient(sum, factor) else {
                        continue;
                    };
                    let factored = IntegerMathTerm::Multiply(Box::new(coefficient), factor.clone());
                    let order = |left_term: &IntegerMathTerm, right_term: &IntegerMathTerm| {
                        Proposition::IntegerMathLessOrEqual(left_term.clone(), right_term.clone())
                    };
                    if matches!(right, IntegerMathTerm::Multiply(..)) {
                        if let Some(regroup) = self.closed(order(left, &factored))
                            && let Some(step) = self.bounded_product_order(&order(&factored, right))
                        {
                            return chain_math(regroup, step);
                        }
                    } else if let Some(regroup) = self.closed(order(&factored, right))
                        && let Some(step) = self.bounded_product_order(&order(left, &factored))
                    {
                        return chain_math(step, regroup);
                    }
                }
            }
            _ => {}
        }
        None
    }
    /// Preserve a strict remaining-capacity relation that separate literal
    /// operand ranges lose. Search only existing order edges and equations;
    /// the requested sum is never a premise of that search.
    pub(in crate::proofs::prove) fn strict_sum_order(
        &mut self,
        finite: &Proposition,
        mathematical: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::LessThan(
            ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            },
            limit,
        ) = finite
        else {
            return None;
        };
        if !scalar_type.is_computational() {
            return None;
        }
        let Proposition::IntegerMathLessThan(sum, upper) = mathematical else {
            return None;
        };
        for (subject, offset) in [(left, right), (right, left)] {
            if !matches!(subject.as_ref(), ScalarTerm::Value { .. }) {
                continue;
            }
            let Ok(remaining) =
                ScalarTerm::exact_integer_subtract(*scalar_type, limit.clone(), (**offset).clone())
            else {
                continue;
            };
            // The strict path must cite existing order facts or equations for
            // this exact difference. A <= path is not enough.
            let Some(strict) = self.relation(subject, &remaining, true) else {
                continue;
            };
            let one = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
            let discrete = node(
                Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::Add(
                        Box::new(IntegerMathTerm::embed((**subject).clone())?),
                        Box::new(one.clone()),
                    ),
                    IntegerMathTerm::embed(remaining)?,
                ),
                ProofRule::IntegerOrderDiscreteness {
                    relation: Arc::new(strict),
                },
            );
            let successor = IntegerMathTerm::Add(Box::new(sum.clone()), Box::new(one));
            let Some(at_most) = self.translate_mathematical_order(
                discrete,
                IntegerMathTerm::embed((**offset).clone())?,
                &Proposition::IntegerMathLessOrEqual(successor.clone(), upper.clone()),
            ) else {
                continue;
            };
            let below_successor =
                self.closed(Proposition::IntegerMathLessThan(sum.clone(), successor))?;
            return Some(node(
                mathematical.clone(),
                ProofRule::IntegerStrictOrderTransitivity {
                    left_to_middle: Arc::new(below_successor),
                    middle_to_right: Arc::new(at_most),
                },
            ));
        }
        None
    }

    /// An admitted exact conversion preserves the mathematical value in
    /// either endpoint of an inequality. Prove the original order with the
    /// other operand unchanged, then cite the defining conversion in the
    /// kernel's checked cast chain. Lossy conversions have no such witness.
    pub(in crate::proofs::prove) fn order_through_cast(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let math;
        let (left, right, strict) = match goal {
            Proposition::IntegerMathLessOrEqual(left, right) => (left, right, false),
            Proposition::IntegerMathLessThan(left, right) => (left, right, true),
            Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right) => {
                if ![left, right].iter().any(|term| matches!(term, ScalarTerm::Value { id, .. } if self.cast_definition(*id).is_some())) {
                    return None;
                }
                math = proof_admission::lift_fixed_integer_relation(goal)?;
                match &math {
                    Proposition::IntegerMathLessOrEqual(left, right) => (left, right, false),
                    Proposition::IntegerMathLessThan(left, right) => (left, right, true),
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
                }
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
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
        for (endpoint, at_left) in [(left, true), (right, false)] {
            let IntegerMathTerm::MathValue { value, source_type } = endpoint else {
                continue;
            };
            let Some((index, operand)) = self.cast_definition(*value) else {
                continue;
            };
            let root = operand.clone();
            let witness = proof_admission::IntegerCastChainWitness {
                root: root.clone(),
                target: ScalarTerm::value(*value, ScalarType::Integer(*source_type)),
                definition_axioms: vec![index],
            };
            let Ok(chain) = proof_admission::check_integer_cast_chain_witness(
                self.context,
                self.axioms,
                &witness,
            ) else {
                continue;
            };
            let Some(origin) = IntegerMathTerm::embed(root) else {
                continue;
            };
            let (low, high) = if at_left {
                (origin, right.clone())
            } else {
                (left.clone(), origin)
            };
            let source = if strict {
                Proposition::IntegerMathLessThan(low, high)
            } else {
                Proposition::IntegerMathLessOrEqual(low, high)
            };
            let upstream = lower_integer_math_relation(&source)
                .and_then(|finite| self.prove_direct_subgoal(&finite).ok())
                .or_else(|| self.prove_direct_subgoal(&source).ok());
            if let Some(premise) = upstream
                && proof_admission::check_integer_cast_bound_conversion(
                    &chain,
                    &premise.conclusion,
                    goal,
                )
                .is_ok()
            {
                return Some(node(
                    goal.clone(),
                    ProofRule::IntegerCastBound {
                        root_bound: Arc::new(premise),
                        witness: std::sync::Arc::new(witness),
                    },
                ));
            }
        }
        None
    }

    pub(in crate::proofs::prove) fn value_definition(
        &self,
        value: ValueId,
    ) -> Option<(usize, &ScalarTerm)> {
        let equation = self.equations[(*self.definitions.get(value)?)?];
        let fact = &self.facts[equation];
        let Proposition::Equal(ScalarTerm::Value { id, .. }, definition) = fact.proposition()
        else {
            return None;
        };
        (*id == value).then_some((fact.axiom?, definition))
    }

    pub(in crate::proofs::prove) fn cast_definition(
        &self,
        value: ValueId,
    ) -> Option<(usize, &ScalarTerm)> {
        let (axiom, definition) = self.value_definition(value)?;
        match definition {
            ScalarTerm::IntegerExactCast { operand, .. }
            | ScalarTerm::IntegerWiden { operand, .. } => Some((axiom, operand)),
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
            | ScalarTerm::IeeeFloatBits { .. } => None,
        }
    }

    /// Prove the requested order by comparing the left upper bound with the
    /// right lower bound. Only a strict comparison can bridge a strict goal.
    pub(in crate::proofs::prove) fn mathematical_bound_order(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
        strict: bool,
    ) -> Option<ProofNode> {
        let upper = self.arithmetic_image(left, Direction::Upper).ok()?;
        let lower = self.arithmetic_image(right, Direction::Lower).ok()?;
        let (_, high) = ends(&upper)?;
        let (low, _) = ends(&lower)?;
        let bridge = if strict {
            self.closed_math_lt(high, low)?
        } else {
            self.closed_math_le(high, low)?
        };
        chain_math(chain_math(upper, bridge)?, lower)
    }

    /// Chain a literal-bounded mathematical order with an existing mathematical
    /// order premise (for example, `1 <= embed(remaining)` and
    /// `embed(remaining) <= embed(addr)` prove `embed(one) <= embed(addr)`).
    /// `left <= right` where a product summand of `right` bounds one summand
    /// of `left` and the other summands agree by ring normalization: `acc + 2
    /// * n <= acc + (n + 1) * n` translates `2 * n <= (n + 1) * n` by the
    /// rest of `right`.
    pub(in crate::proofs::prove) fn summand_product_order(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let order = |low: &IntegerMathTerm, high: &IntegerMathTerm| {
            Proposition::IntegerMathLessOrEqual(low.clone(), high.clone())
        };
        let sum = |first: &IntegerMathTerm, second: &IntegerMathTerm| {
            IntegerMathTerm::Add(Box::new(first.clone()), Box::new(second.clone()))
        };
        let mut right_parts = Vec::new();
        summands(right, &mut right_parts);
        if right_parts.len() < 2 {
            return None;
        }
        let mut left_parts = Vec::new();
        summands(left, &mut left_parts);
        for product in right_parts {
            if !matches!(product, IntegerMathTerm::Multiply(..)) {
                continue;
            }
            let rest =
                IntegerMathTerm::Subtract(Box::new(right.clone()), Box::new(product.clone()));
            for part in &left_parts {
                // The regrouping must close before the product step is searched.
                let Some(into) = self.closed(order(left, &sum(part, &rest))) else {
                    continue;
                };
                let Some(out) = self.closed(order(&sum(product, &rest), right)) else {
                    continue;
                };
                let Some(step) = self.bounded_product_order(&order(part, product)) else {
                    continue;
                };
                return chain_math(chain_math(into, translate(step, rest.clone())?)?, out);
            }
        }
        None
    }

    /// `left <= right` through an order premise `p <= q` whose `p` holds a
    /// product and whose `q` is at most `right` by ring normalization: the
    /// premise closes the chain once `left <= p` is proved, typically by a
    /// product step such as `acc + 2 * n <= acc + (n + 1) * n`. The lower
    /// half is searched once, without nesting another such step.
    pub(in crate::proofs::prove) fn product_premise_order(
        &mut self,
        goal: &Proposition,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        if self.slack_search {
            return None;
        }
        let order = |low: &IntegerMathTerm, high: &IntegerMathTerm| {
            Proposition::IntegerMathLessOrEqual(low.clone(), high.clone())
        };
        let candidates: Vec<(usize, Proposition, IntegerMathTerm)> = self
            .facts
            .iter()
            .enumerate()
            .filter_map(|(index, fact)| {
                let premise = fact.proposition();
                let lifted = match premise {
                    Proposition::IntegerMathLessOrEqual(low, _) => {
                        if low == left || !expanded_contains_product(low) {
                            return None;
                        }
                        premise.clone()
                    }
                    Proposition::LessOrEqual(low, _) => {
                        if !scalar_contains_exact_product(low) {
                            return None;
                        }
                        proof_admission::lift_fixed_integer_relation(premise)?
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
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
                let Proposition::IntegerMathLessOrEqual(low, _) = &lifted else {
                    return None;
                };
                if low == left {
                    return None;
                }
                let expanded = expand_exact(low);
                contains_product(&expanded).then_some((index, lifted, expanded))
            })
            .collect();
        for (index, lifted, expanded) in candidates {
            let Proposition::IntegerMathLessOrEqual(low, high) = &lifted else {
                continue;
            };
            let Some(closing) = self.closed(order(high, right)) else {
                continue;
            };
            self.slack_search = true;
            let first = self.prove_direct_subgoal(&order(left, &expanded));
            self.slack_search = false;
            let Ok(mut first) = first else {
                continue;
            };
            if &expanded != low {
                let Some(regrouped) = self
                    .closed(order(&expanded, low))
                    .and_then(|bridge| chain_math(first, bridge))
                else {
                    continue;
                };
                first = regrouped;
            }
            let premise = self.facts[index].proof(&self.facts);
            let premise = if premise.conclusion == lifted {
                premise
            } else {
                proof_admission::restate_integer_relation(
                    lifted.clone(),
                    premise,
                    self.assumptions.len(),
                )
            };
            if let Some(chained) = chain_math(chain_math(first, premise)?, closing)
                && chained.conclusion == *goal
            {
                return Some(chained);
            }
        }
        None
    }

    pub(in crate::proofs::prove) fn mathematical_transitive_order(
        &mut self,
        goal: &Proposition,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let prove_endpoint_order = |prover: &mut Self,
                                    low: &IntegerMathTerm,
                                    high: &IntegerMathTerm|
         -> Option<ProofNode> {
            let subgoal = Proposition::IntegerMathLessOrEqual(low.clone(), high.clone());
            if let Some(proof) = prover.closed(subgoal.clone()) {
                return Some(proof);
            }
            if let Some(proof) = prover.carrier_order(&subgoal) {
                return Some(proof);
            }
            prover.mathematical_bound_order(low, high, false)
        };

        if !self.bound_facts().has_mixed_or_shifted_order {
            return None;
        }
        for index in 0..self.facts.len() {
            let (mid_l, mid_r) = match self.facts[index].proposition() {
                Proposition::IntegerMathLessOrEqual(mid_left, mid_right) => {
                    (mid_left.clone(), mid_right.clone())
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
                | Proposition::ModelSpecificWritten { .. } => continue,
            };
            if &mid_r == right
                && &mid_l != right
                && &mid_l != left
                && let Some(first) = prove_endpoint_order(self, left, &mid_l)
            {
                let second = self.facts[index].proof(&self.facts);
                if let Some(chained) = chain_math(first, second)
                    && chained.conclusion == *goal
                {
                    return Some(chained);
                }
            } else if &mid_l == left
                && &mid_r != left
                && &mid_r != right
                && let Some(second) = prove_endpoint_order(self, &mid_r, right)
            {
                let first = self.facts[index].proof(&self.facts);
                if let Some(chained) = chain_math(first, second)
                    && chained.conclusion == *goal
                {
                    return Some(chained);
                }
            }
        }
        None
    }

    /// Prove `embed(l) <= embed(r)` when both `l` and `r` are defined by
    /// matching exact additions or subtractions (`a - d1`, `b - d2` or
    /// `a + d1`, `b + d2`), `embed(a) <= embed(b)` holds, and the offsets are
    /// ordered accordingly (`embed(d2) <= embed(d1)` for subtract,
    /// `embed(d1) <= embed(d2)` for add).
    pub(in crate::proofs::prove) fn translated_exact_math_order(
        &mut self,
        goal: &Proposition,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let (
            IntegerMathTerm::MathValue {
                source_type: left_ty,
                value: left_id,
            },
            IntegerMathTerm::MathValue {
                source_type: right_ty,
                value: right_id,
            },
        ) = (left, right)
        else {
            return None;
        };
        // Cap alias-chasing at 4 hops so cyclic or long alias chains cannot
        // spin while looking for a matching exact add/subtract definition.
        let unwrap_def = |prover: &Self, id: ValueId, ty: IntegerType| {
            let mut cur_id = id;
            let mut equalities = Vec::new();
            let (is_add, base, offset, rhs) = loop {
                if equalities.len() >= 4 {
                    return None;
                }
                let def_slot = (*prover.definitions.get(cur_id)?)?;
                let fact = &prover.facts[prover.equations[def_slot]];
                let scalar = ScalarTerm::value(cur_id, ScalarType::Integer(ty));
                let Proposition::Equal(value, rhs) = fact.proposition() else {
                    return None;
                };
                if value != &scalar {
                    return None;
                }
                match rhs {
                    ScalarTerm::Value { id: alias_id, .. } if *alias_id != cur_id => {
                        equalities.push(fact.proof_arc(&prover.facts));
                        cur_id = *alias_id;
                    }
                    ScalarTerm::ExactIntegerAdd { left, right, .. } => {
                        equalities.push(fact.proof_arc(&prover.facts));
                        break (
                            true,
                            left.as_ref().clone(),
                            right.as_ref().clone(),
                            rhs.clone(),
                        );
                    }
                    ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
                        equalities.push(fact.proof_arc(&prover.facts));
                        break (
                            false,
                            left.as_ref().clone(),
                            right.as_ref().clone(),
                            rhs.clone(),
                        );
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
                    | ScalarTerm::IntegerWiden { .. }
                    | ScalarTerm::IntegerExactCast { .. }
                    | ScalarTerm::IntegerBitwiseOr { .. }
                    | ScalarTerm::IntegerBitwiseXor { .. }
                    | ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | ScalarTerm::WrappingIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerShiftLeft { .. }
                    | ScalarTerm::ExactIntegerShiftRight { .. }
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
                }
            };
            let base_math = IntegerMathTerm::embed(base)?;
            let offset_math = IntegerMathTerm::embed(offset)?;
            let expanded = if is_add {
                IntegerMathTerm::Add(Box::new(base_math.clone()), Box::new(offset_math.clone()))
            } else {
                IntegerMathTerm::Subtract(
                    Box::new(base_math.clone()),
                    Box::new(offset_math.clone()),
                )
            };
            let embedded_rhs = IntegerMathTerm::embed(rhs)?;
            let closed_eq = prover.closed(sorted_math_equal(embedded_rhs, expanded.clone()))?;
            let lifted_eq = node(
                sorted_math_equal(
                    IntegerMathTerm::MathValue {
                        source_type: ty,
                        value: id,
                    },
                    expanded.clone(),
                ),
                ProofRule::ValueEqualityTransport {
                    premise: Arc::new(closed_eq),
                    equalities,
                },
            );
            Some((is_add, base_math, offset_math, expanded, lifted_eq))
        };
        let (left_add, left_base, d1, left_expanded, left_eq) =
            unwrap_def(self, *left_id, *left_ty)?;
        let (right_add, right_base, d2, right_expanded, right_eq) =
            unwrap_def(self, *right_id, *right_ty)?;
        if left_add != right_add {
            return None;
        }
        let base_goal = Proposition::IntegerMathLessOrEqual(left_base.clone(), right_base.clone());
        let base_order = self
            .exact_fact(&base_goal)
            .map(|fact_index| self.facts[fact_index].proof(&self.facts))
            .or_else(|| self.by_transport(&base_goal))?;
        let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
        let expanded_order = if left_add {
            let offset_order = self
                .prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(d1.clone(), d2.clone()))
                .ok()?;
            let moved_base = translate(base_order, d1.clone())?;
            let moved_off = translate(offset_order, right_base.clone())?;
            let (_, mid1) = ends(&moved_base)?;
            let (mid2, end) = ends(&moved_off)?;
            let join = self.closed(Proposition::IntegerMathLessOrEqual(
                mid1.clone(),
                mid2.clone(),
            ))?;
            let out = self.closed(Proposition::IntegerMathLessOrEqual(
                end.clone(),
                right_expanded.clone(),
            ))?;
            chain_math(chain_math(chain_math(moved_base, join)?, moved_off)?, out)?
        } else {
            let offset_order = self
                .prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(d2.clone(), d1.clone()))
                .ok()?;
            let moved_base = translate(
                base_order,
                IntegerMathTerm::Subtract(Box::new(zero), Box::new(d1.clone())),
            )?;
            let moved_off = translate(
                offset_order,
                IntegerMathTerm::Subtract(
                    Box::new(right_base.clone()),
                    Box::new(IntegerMathTerm::Add(
                        Box::new(d1.clone()),
                        Box::new(d2.clone()),
                    )),
                ),
            )?;
            let (start, mid1) = ends(&moved_base)?;
            let (mid2, end) = ends(&moved_off)?;
            let into = self.closed(Proposition::IntegerMathLessOrEqual(
                left_expanded.clone(),
                start.clone(),
            ))?;
            let join = self.closed(Proposition::IntegerMathLessOrEqual(
                mid1.clone(),
                mid2.clone(),
            ))?;
            let out = self.closed(Proposition::IntegerMathLessOrEqual(
                end.clone(),
                right_expanded.clone(),
            ))?;
            chain_math(
                chain_math(chain_math(chain_math(into, moved_base)?, join)?, moved_off)?,
                out,
            )?
        };
        let step = node(
            Proposition::IntegerMathLessOrEqual(left.clone(), right_expanded),
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(expanded_order),
                equality: Arc::new(left_eq),
                endpoint: 0,
            },
        );
        Some(node(
            goal.clone(),
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(step),
                equality: Arc::new(right_eq),
                endpoint: 1,
            },
        ))
    }
}

/// `term` with each embedded exact add, subtract, or multiply read as its
/// mathematical operation, which the closed relation identifies with the
/// embedding: an exact operation exists only once representable.
fn expand_exact(term: &IntegerMathTerm) -> IntegerMathTerm {
    let IntegerMathTerm::Embed(scalar) = term else {
        return term.clone();
    };
    let both = |left: &ScalarTerm, right: &ScalarTerm| {
        Some((
            expand_exact(&IntegerMathTerm::embed(left.clone())?),
            expand_exact(&IntegerMathTerm::embed(right.clone())?),
        ))
    };
    let expanded = match scalar.as_ref() {
        ScalarTerm::ExactIntegerAdd { left, right, .. } => both(left, right)
            .map(|(left, right)| IntegerMathTerm::Add(Box::new(left), Box::new(right))),
        ScalarTerm::ExactIntegerSubtract { left, right, .. } => both(left, right)
            .map(|(left, right)| IntegerMathTerm::Subtract(Box::new(left), Box::new(right))),
        ScalarTerm::ExactIntegerMultiply { left, right, .. } => both(left, right)
            .map(|(left, right)| IntegerMathTerm::Multiply(Box::new(left), Box::new(right))),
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
        | ScalarTerm::IeeeFloatBits { .. } => None,
    };
    expanded.unwrap_or_else(|| term.clone())
}

/// Recover the coefficient of a common factor in a sum such as `n + i * n`.
/// The closed integer judgment checks the regrouped product before it is used.
fn factor_coefficient(term: &IntegerMathTerm, factor: &IntegerMathTerm) -> Option<IntegerMathTerm> {
    match term {
        _ if term == factor => Some(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
        IntegerMathTerm::Multiply(left_term, right_term) if left_term.as_ref() == factor => {
            Some(right_term.as_ref().clone())
        }
        IntegerMathTerm::Multiply(left_term, right_term) if right_term.as_ref() == factor => {
            Some(left_term.as_ref().clone())
        }
        IntegerMathTerm::Add(left_term, right_term) => Some(IntegerMathTerm::Add(
            Box::new(factor_coefficient(left_term, factor)?),
            Box::new(factor_coefficient(right_term, factor)?),
        )),
        IntegerMathTerm::IntegerLiteral(_)
        | IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Embed(_)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => None,
    }
}

/// The operands of the additions at the root of `term`, left to right.
fn summands<'a>(term: &'a IntegerMathTerm, parts: &mut Vec<&'a IntegerMathTerm>) {
    if let IntegerMathTerm::Add(first, second) = term {
        summands(first, parts);
        summands(second, parts);
    } else {
        parts.push(term);
    }
}

/// Whether `term` multiplies anywhere, so an order premise over it may need a
/// product step to reach.
fn contains_product(term: &IntegerMathTerm) -> bool {
    match term {
        IntegerMathTerm::Multiply(..) => true,
        IntegerMathTerm::Add(first, second) | IntegerMathTerm::Subtract(first, second) => {
            contains_product(first) || contains_product(second)
        }
        IntegerMathTerm::IntegerLiteral(_)
        | IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Embed(_)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => false,
    }
}

fn scalar_contains_exact_product(term: &ScalarTerm) -> bool {
    match term {
        ScalarTerm::ExactIntegerMultiply { .. } => true,
        ScalarTerm::ExactIntegerAdd { left, right, .. }
        | ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
            scalar_contains_exact_product(left) || scalar_contains_exact_product(right)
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
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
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
        | ScalarTerm::IeeeFloatBits { .. } => false,
    }
}

fn expanded_contains_product(term: &IntegerMathTerm) -> bool {
    match term {
        IntegerMathTerm::Embed(scalar) => scalar_contains_exact_product(scalar),
        IntegerMathTerm::IntegerLiteral(_)
        | IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => contains_product(term),
    }
}
