// Mathematical-integer bound projection, sum/difference interval composition, and cached fact-relation indexing.

use super::super::*;
use proof_admission::ClosedIntegerEvaluator;
use semantic_vocabulary::IntegerMathLiteral;

/// Collect guaranteed non-cancelling `(ValueId, IntegerType)` entries in a
/// linear mathematical expression (`MathValue`, `IntegerLiteral`, `Add`,
/// `Subtract`, and `Multiply` by a nonzero `IntegerLiteral`). Returns `false`
/// for any other form so callers scan all integer relation facts.
fn accumulate_linear_values(
    term: &IntegerMathTerm,
    scale: i128,
    counts: &mut [Option<(ValueId, IntegerType, i128)>; 8],
    len: &mut usize,
) -> bool {
    match term {
        IntegerMathTerm::IntegerLiteral(_) => true,
        IntegerMathTerm::MathValue { value, source_type } => {
            for slot in &mut counts[..*len] {
                if let Some((existing_value, existing_type, existing_coeff)) = slot
                    && *existing_value == *value
                    && *existing_type == *source_type
                {
                    let Some(sum) = existing_coeff.checked_add(scale) else {
                        return false;
                    };
                    *existing_coeff = sum;
                    return true;
                }
            }
            if *len == counts.len() {
                return false;
            }
            counts[*len] = Some((*value, *source_type, scale));
            *len += 1;
            true
        }
        IntegerMathTerm::Add(left, right) => {
            accumulate_linear_values(left, scale, counts, len)
                && accumulate_linear_values(right, scale, counts, len)
        }
        IntegerMathTerm::Subtract(left, right) => {
            let Some(neg_scale) = scale.checked_neg() else {
                return false;
            };
            accumulate_linear_values(left, scale, counts, len)
                && accumulate_linear_values(right, neg_scale, counts, len)
        }
        IntegerMathTerm::Multiply(left, right) => {
            let (inner, literal) = match (left.as_ref(), right.as_ref()) {
                (IntegerMathTerm::IntegerLiteral(lit), inner)
                | (inner, IntegerMathTerm::IntegerLiteral(lit)) => (inner, *lit),
                _ => return false,
            };
            if literal.magnitude() == 0 {
                return false;
            }
            let Ok(magnitude) = i128::try_from(literal.magnitude()) else {
                return false;
            };
            let factor = if literal.negative() {
                let Some(neg) = magnitude.checked_neg() else {
                    return false;
                };
                neg
            } else {
                magnitude
            };
            let Some(next_scale) = scale.checked_mul(factor) else {
                return false;
            };
            accumulate_linear_values(inner, next_scale, counts, len)
        }
        IntegerMathTerm::Embed(_)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => false,
    }
}

/// Find the offset left after isolating one occurrence of the subject in
/// exact addition and subtraction. The remaining terms keep their own bounds.
fn offset_from(term: &IntegerMathTerm, subject: &IntegerMathTerm) -> Option<IntegerMathTerm> {
    if term == subject {
        return Some(IntegerMathTerm::literal(IntegerValue::Unsigned(0)));
    }
    match term {
        IntegerMathTerm::Add(left, right) => {
            for (base, offset) in [(left, right), (right, left)] {
                if base.as_ref() == subject {
                    return Some(offset.as_ref().clone());
                }
                if let Some(inner) = offset_from(base, subject) {
                    return Some(IntegerMathTerm::Add(Box::new(inner), offset.clone()));
                }
            }
            None
        }
        IntegerMathTerm::Subtract(left, right) => Some(IntegerMathTerm::Subtract(
            Box::new(offset_from(left, subject)?),
            right.clone(),
        )),
        IntegerMathTerm::Embed(scalar)
            if matches!(
                scalar.as_ref(),
                ScalarTerm::ExactIntegerAdd { .. } | ScalarTerm::ExactIntegerSubtract { .. }
            ) =>
        {
            let reflexive =
                Proposition::LessOrEqual(scalar.as_ref().clone(), scalar.as_ref().clone());
            let Proposition::IntegerMathLessOrEqual(ref expanded, _) =
                lift_exact_integer_order(&reflexive)?
            else {
                return None;
            };
            (expanded != term)
                .then(|| offset_from(expanded, subject))
                .flatten()
        }
        IntegerMathTerm::IntegerLiteral(_)
        | IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Embed(_)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => None,
    }
}

impl Prover<'_> {
    /// A sum's bound and an addend's range bound the remaining operand. Cancel
    /// the addend in mathematical integers before returning to the carrier.
    pub(in crate::proofs::prove) fn project_arithmetic_bound(
        &mut self,
        subject: &ScalarTerm,
        order: &Proposition,
        direction: Direction,
        proof: impl FnOnce(&Self) -> ProofNode,
    ) -> Option<Bound> {
        let subject_math = IntegerMathTerm::embed(subject.clone())?;
        let (_, left, right) = ordering::premise_order::math_order(order)?;
        let open = match direction {
            Direction::Upper => left,
            Direction::Lower => right,
        };
        if open == &subject_math {
            return None;
        }
        let offset = offset_from(open, &subject_math)?;
        let relation = self.mathematical_order_image(proof(self), open, direction)?;
        let (left, right) = ends(&relation)?;
        let limit = match direction {
            Direction::Upper => right,
            Direction::Lower => left,
        };
        let limit_image = self
            .mathematical_difference_image(limit, &offset, direction)
            .ok()?;
        let (low, high) = ends(&limit_image)?;
        let shifted = match direction {
            Direction::Upper => low,
            Direction::Lower => high,
        };
        let projected = match direction {
            Direction::Upper => {
                Proposition::IntegerMathLessOrEqual(subject_math.clone(), shifted.clone())
            }
            Direction::Lower => {
                Proposition::IntegerMathLessOrEqual(shifted.clone(), subject_math.clone())
            }
        };
        let cancel = IntegerMathTerm::Subtract(
            Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(0))),
            Box::new(offset),
        );
        let projected = self.translate_mathematical_order(relation, cancel, &projected)?;
        let image = match direction {
            Direction::Upper => chain_math(projected, limit_image)?,
            Direction::Lower => chain_math(limit_image, projected)?,
        };
        let unchanged = self.reflexive(Proposition::IntegerMathEqual(
            subject_math.clone(),
            subject_math,
        ))?;
        self.carrier_bound_from_image(subject, image, unchanged, direction)
    }

    /// An offset with a checked sign orders a base and its translated endpoint.
    /// The kernel checks the sign and the translation on mathematical integers.
    pub(in crate::proofs::prove) fn mathematical_offset_order(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let mut pending = left.operands();
        pending.extend(right.operands());
        if pending.is_empty() {
            return None;
        }
        let (pos_diff, neg_diff) = if self.floor_only() {
            (None, None)
        } else {
            let pos = proof_admission::integer_math_normal_form(&IntegerMathTerm::Subtract(
                Box::new(right.clone()),
                Box::new(left.clone()),
            ));
            let neg = proof_admission::integer_math_normal_form(&IntegerMathTerm::Subtract(
                Box::new(left.clone()),
                Box::new(right.clone()),
            ));
            (pos, neg)
        };
        let mut seen: Vec<&IntegerMathTerm> = Vec::new();
        while let Some(offset) = pending.pop() {
            pending.extend(offset.operands());
            if offset == left || offset == right || seen.contains(&offset) {
                continue;
            }
            seen.push(offset);
            let offset_form = if self.floor_only() {
                None
            } else {
                proof_admission::integer_math_normal_form(offset)
            };
            for (base, sum, extend_right, expected_form) in [
                (left, right, true, pos_diff.as_ref()),
                (right, left, false, neg_diff.as_ref()),
            ] {
                let matches = if self.floor_only() {
                    matches!(
                        sum,
                        IntegerMathTerm::Add(first, second)
                            if (first.as_ref() == base && second.as_ref() == offset)
                                || (first.as_ref() == offset && second.as_ref() == base)
                    )
                } else {
                    if let (Some(offset_nf), Some(expected_nf)) =
                        (offset_form.as_ref(), expected_form)
                        && offset_nf != expected_nf
                    {
                        continue;
                    }
                    let translated =
                        IntegerMathTerm::Add(Box::new(base.clone()), Box::new(offset.clone()));
                    compare_integer_math_terms(&translated, sum).ok().flatten()
                        == Some(Ordering::Equal)
                };
                if !matches {
                    continue;
                }
                let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
                let bound = if extend_right {
                    Proposition::IntegerMathLessOrEqual(zero, offset.clone())
                } else {
                    Proposition::IntegerMathLessOrEqual(offset.clone(), zero)
                };
                let Ok(proof) = self.prove_direct_subgoal(&bound) else {
                    continue;
                };
                if let Some(translated) = self.translate_mathematical_order(
                    proof,
                    base.clone(),
                    &Proposition::IntegerMathLessOrEqual(left.clone(), right.clone()),
                ) {
                    return Some(translated);
                }
            }
        }
        None
    }

    pub(in crate::proofs::prove) fn mathematical_sum_image(
        &mut self,
        first: &IntegerMathTerm,
        second: &IntegerMathTerm,
        direction: Direction,
    ) -> Result<ProofNode, Unproven> {
        let term = IntegerMathTerm::Add(Box::new(first.clone()), Box::new(second.clone()));
        let first = self.arithmetic_image(first, direction)?;
        let second = self.arithmetic_image(second, direction)?;
        let (
            Proposition::IntegerMathLessOrEqual(first_low, first_high),
            Proposition::IntegerMathLessOrEqual(second_low, second_high),
        ) = (&first.conclusion, &second.conclusion)
        else {
            return Err("sum operand bounds are not mathematical orders");
        };
        let add = |left: &IntegerMathTerm, right: &IntegerMathTerm| {
            IntegerMathTerm::Add(Box::new(left.clone()), Box::new(right.clone()))
        };
        let left = add(first_low, second_low);
        let middle = add(first_high, second_low);
        let right = add(first_high, second_high);
        let first_goal = Proposition::IntegerMathLessOrEqual(left.clone(), middle.clone());
        let second_goal = Proposition::IntegerMathLessOrEqual(middle, right.clone());
        let (second_low_term, first_high_term) = (second_low.clone(), first_high.clone());
        let first = self
            .translate_mathematical_order(first, second_low_term, &first_goal)
            .ok_or("the kernel cannot translate the first sum bound")?;
        let second = self
            .translate_mathematical_order(second, first_high_term, &second_goal)
            .ok_or("the kernel cannot translate the second sum bound")?;
        let image = node(
            Proposition::IntegerMathLessOrEqual(left, right),
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: Arc::new(first),
                middle_less_or_equal_right: Arc::new(second),
            },
        );
        let image = self.normalize_image_endpoint(image, direction);
        if !image_makes_progress(&term, &image, direction) {
            return Err("sum bound image makes no progress");
        }
        Ok(image)
    }

    pub(in crate::proofs::prove) fn mathematical_difference_image(
        &mut self,
        first: &IntegerMathTerm,
        second: &IntegerMathTerm,
        direction: Direction,
    ) -> Result<ProofNode, Unproven> {
        let term = IntegerMathTerm::Subtract(Box::new(first.clone()), Box::new(second.clone()));
        let opposite = match direction {
            Direction::Upper => Direction::Lower,
            Direction::Lower => Direction::Upper,
        };
        let first = self.arithmetic_image(first, direction)?;
        let second = self.arithmetic_image(second, opposite)?;
        let (
            Proposition::IntegerMathLessOrEqual(first_low, first_high),
            Proposition::IntegerMathLessOrEqual(second_low, second_high),
        ) = (&first.conclusion, &second.conclusion)
        else {
            return Err("difference operand bounds are not mathematical orders");
        };
        let sub = |left: &IntegerMathTerm, right: &IntegerMathTerm| {
            IntegerMathTerm::Subtract(Box::new(left.clone()), Box::new(right.clone()))
        };
        let left = sub(first_low, second_high);
        let middle = sub(first_high, second_high);
        let right = sub(first_high, second_low);
        let first_goal = Proposition::IntegerMathLessOrEqual(left.clone(), middle.clone());
        let second_goal = Proposition::IntegerMathLessOrEqual(middle, right.clone());
        let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
        let first_addend = sub(&zero, second_high);
        let second_addend = sub(&right, second_high);
        let first = self
            .translate_mathematical_order(first, first_addend, &first_goal)
            .ok_or("the kernel cannot translate the first difference bound")?;
        let second = self
            .translate_mathematical_order(second, second_addend, &second_goal)
            .ok_or("the kernel cannot translate the second difference bound")?;
        let image = node(
            Proposition::IntegerMathLessOrEqual(left, right),
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: Arc::new(first),
                middle_less_or_equal_right: Arc::new(second),
            },
        );
        let image = self.normalize_image_endpoint(image, direction);
        if !image_makes_progress(&term, &image, direction) {
            return Err("difference bound image makes no progress");
        }
        Ok(image)
    }

    /// Keep the exact authored mathematical relation. A strict upper bound
    /// supplies its predecessor; no fit premise is invented from the goal.
    pub(in crate::proofs::prove) fn mathematical_relation_image(
        &mut self,
        term: &IntegerMathTerm,
        direction: Direction,
        preferred: Option<&IntegerMathTerm>,
    ) -> Option<ProofNode> {
        let indices = self.facts_bounding(term, direction)?;
        let mut fallback = None;
        for &index in indices.iter() {
            let Some(candidate) = self.mathematical_fact_image(index, term, direction) else {
                continue;
            };
            if !image_makes_progress(term, &candidate, direction) {
                continue;
            }
            if preferred.is_some_and(|limit| image_satisfies(&candidate, limit, direction)) {
                return Some(candidate);
            }
            if direction.improves_image(&candidate, fallback.as_ref()) {
                fallback = Some(candidate);
            }
        }
        fallback
    }

    /// Pick a tracked `ValueId` guaranteed to survive polynomial normalization
    /// of `term` with the fewest indexed facts. Any fact bounding `term` must
    /// mention this value (or appear in `BoundFacts::fallback`).
    fn best_bound_value(&self, term: &IntegerMathTerm) -> Option<ValueId> {
        match term {
            IntegerMathTerm::MathValue { value, .. } => {
                return self.bound_facts().tracks_value(*value).then_some(*value);
            }
            IntegerMathTerm::Add(left, right) => match (left.as_ref(), right.as_ref()) {
                (IntegerMathTerm::MathValue { value, .. }, IntegerMathTerm::IntegerLiteral(_))
                | (IntegerMathTerm::IntegerLiteral(_), IntegerMathTerm::MathValue { value, .. }) => {
                    return self.bound_facts().tracks_value(*value).then_some(*value);
                }
                (
                    IntegerMathTerm::MathValue { value: v1, .. },
                    IntegerMathTerm::MathValue { value: v2, .. },
                ) => {
                    let mut best: Option<(ValueId, usize)> = None;
                    for &candidate in [v1, v2] {
                        if self.bound_facts().tracks_value(candidate) {
                            let len = self.bound_facts().value_facts_len(candidate);
                            if !best.is_some_and(|(_, best_len)| len >= best_len) {
                                best = Some((candidate, len));
                            }
                        }
                    }
                    return best.map(|(candidate, _)| candidate);
                }
                (
                    IntegerMathTerm::IntegerLiteral(..)
                    | IntegerMathTerm::MathValue { .. }
                    | IntegerMathTerm::Embed(..)
                    | IntegerMathTerm::Add(..)
                    | IntegerMathTerm::Subtract(..)
                    | IntegerMathTerm::Multiply(..)
                    | IntegerMathTerm::ShiftLeft { .. }
                    | IntegerMathTerm::Quotient(..)
                    | IntegerMathTerm::Remainder(..),
                    IntegerMathTerm::IntegerLiteral(..)
                    | IntegerMathTerm::MathValue { .. }
                    | IntegerMathTerm::Embed(..)
                    | IntegerMathTerm::Add(..)
                    | IntegerMathTerm::Subtract(..)
                    | IntegerMathTerm::Multiply(..)
                    | IntegerMathTerm::ShiftLeft { .. }
                    | IntegerMathTerm::Quotient(..)
                    | IntegerMathTerm::Remainder(..),
                ) => {}
            },
            IntegerMathTerm::Subtract(left, right) => match (left.as_ref(), right.as_ref()) {
                (IntegerMathTerm::MathValue { value, .. }, IntegerMathTerm::IntegerLiteral(_))
                | (IntegerMathTerm::IntegerLiteral(_), IntegerMathTerm::MathValue { value, .. }) => {
                    return self.bound_facts().tracks_value(*value).then_some(*value);
                }
                (
                    IntegerMathTerm::MathValue { value: v1, .. },
                    IntegerMathTerm::MathValue { value: v2, .. },
                ) if v1 != v2 => {
                    let mut best: Option<(ValueId, usize)> = None;
                    for &candidate in [v1, v2] {
                        if self.bound_facts().tracks_value(candidate) {
                            let len = self.bound_facts().value_facts_len(candidate);
                            if !best.is_some_and(|(_, best_len)| len >= best_len) {
                                best = Some((candidate, len));
                            }
                        }
                    }
                    return best.map(|(candidate, _)| candidate);
                }
                (
                    IntegerMathTerm::IntegerLiteral(..)
                    | IntegerMathTerm::MathValue { .. }
                    | IntegerMathTerm::Embed(..)
                    | IntegerMathTerm::Add(..)
                    | IntegerMathTerm::Subtract(..)
                    | IntegerMathTerm::Multiply(..)
                    | IntegerMathTerm::ShiftLeft { .. }
                    | IntegerMathTerm::Quotient(..)
                    | IntegerMathTerm::Remainder(..),
                    IntegerMathTerm::IntegerLiteral(..)
                    | IntegerMathTerm::MathValue { .. }
                    | IntegerMathTerm::Embed(..)
                    | IntegerMathTerm::Add(..)
                    | IntegerMathTerm::Subtract(..)
                    | IntegerMathTerm::Multiply(..)
                    | IntegerMathTerm::ShiftLeft { .. }
                    | IntegerMathTerm::Quotient(..)
                    | IntegerMathTerm::Remainder(..),
                ) => {}
            },
            IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::Embed(_)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => {}
        }
        let mut counts: [Option<(ValueId, IntegerType, i128)>; 8] = [None; 8];
        let mut len = 0usize;
        if !accumulate_linear_values(term, 1, &mut counts, &mut len) {
            return None;
        }
        let mut best: Option<(ValueId, usize)> = None;
        for (value, _, coeff) in counts[..len].iter().flatten().copied() {
            if coeff == 0 || !self.bound_facts().tracks_value(value) {
                continue;
            }
            let count = self.bound_facts().value_facts_len(value);
            if !best.is_some_and(|(_, best_len)| count >= best_len) {
                best = Some((value, count));
            }
        }
        best.map(|(value, _)| value)
    }

    fn integer_relation_facts(&self) -> &[usize] {
        self.integer_relation_facts.get_or_init(|| {
            self.facts
                .iter()
                .enumerate()
                .filter_map(|(index, fact)| {
                    search::fact_tables::is_integer_relation_proposition(fact.proposition())
                        .then_some(index)
                })
                .collect()
        })
    }

    /// The facts that state a bound on `term` in `direction`, in fact order.
    /// The same terms are asked about under the same fixed facts many times,
    /// so the prover keeps each answer. It keeps no proof.
    fn facts_bounding(
        &mut self,
        term: &IntegerMathTerm,
        direction: Direction,
    ) -> Option<Arc<[usize]>> {
        if !self.bound_facts().has_integer_relation() {
            return None;
        }
        let best_value = self.best_bound_value(term);
        if let Some(value) = best_value
            && self.bound_facts().value_facts_len(value) == 0
            && self.bound_facts().fallback.is_empty()
        {
            return None;
        }
        if let Some(found) = self.facts_bounding[direction.index()].get(term) {
            return found.clone();
        }
        let mut term_form: Option<Option<proof_admission::IntegerMathNormalForm>> = None;
        let mut matches: Vec<usize> = Vec::new();
        if let Some(value) = best_value {
            let mut cursor = BoundFactCursor::default();
            while let Some(index) = self.bound_facts().next(value, &mut cursor) {
                let proposition = self.facts[index].proposition();
                if !search::fact_tables::is_integer_relation_proposition(proposition) {
                    continue;
                }
                if self.fact_relation(index).is_some_and(|relation| {
                    relation.bounds_in(proposition, term, &mut term_form, direction)
                }) {
                    matches.push(index);
                }
            }
        } else {
            for &index in self.integer_relation_facts() {
                let proposition = self.facts[index].proposition();
                if self.fact_relation(index).is_some_and(|relation| {
                    relation.bounds_in(proposition, term, &mut term_form, direction)
                }) {
                    matches.push(index);
                }
            }
        }
        let found: Option<Arc<[usize]>> = (!matches.is_empty()).then(|| Arc::from(matches));
        self.facts_bounding[direction.index()].insert(term.clone(), found.clone());
        found
    }

    /// The fact as a mathematical relation, read once for this prover.
    fn fact_relation(&self, index: usize) -> Option<&FactRelation> {
        let proposition = self.facts[index].proposition();
        if !search::fact_tables::is_integer_relation_proposition(proposition) {
            return None;
        }
        let relations = self.fact_relations.get_or_init(|| {
            (0..self.facts.len())
                .map(|_| std::sync::OnceLock::new())
                .collect()
        });
        relations[index]
            .get_or_init(|| {
                let lifted = match proposition {
                    scalar @ (Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)) => {
                        Some(proof_admission::lift_fixed_integer_relation(scalar)?)
                    }
                    semantic_vocabulary::Proposition::Truth
                    | semantic_vocabulary::Proposition::Falsehood
                    | semantic_vocabulary::Proposition::Atom(_)
                    | semantic_vocabulary::Proposition::CpuSupports(_)
                    | semantic_vocabulary::Proposition::IntegerMathEqual(..)
                    | semantic_vocabulary::Proposition::IntegerMathLessThan(..)
                    | semantic_vocabulary::Proposition::IntegerMathLessOrEqual(..)
                    | semantic_vocabulary::Proposition::IeeeFloatComparison { .. }
                    | semantic_vocabulary::Proposition::ScalarIeeeFloatComparison { .. }
                    | semantic_vocabulary::Proposition::StructuralCaseMembership { .. }
                    | semantic_vocabulary::Proposition::Conjunction(_)
                    | semantic_vocabulary::Proposition::Disjunction(_)
                    | semantic_vocabulary::Proposition::Implication { .. }
                    | semantic_vocabulary::Proposition::ContentConservation(_)
                    | semantic_vocabulary::Proposition::FloatIntegerConversion(_)
                    | semantic_vocabulary::Proposition::IeeeFloatIntegerExact { .. }
                    | semantic_vocabulary::Proposition::IntegerIeeeFloatExact { .. }
                    | semantic_vocabulary::Proposition::DeclarationIdentity(_)
                    | semantic_vocabulary::Proposition::IsMere(_)
                    | semantic_vocabulary::Proposition::Squash(_)
                    | semantic_vocabulary::Proposition::Boxed(_)
                    | semantic_vocabulary::Proposition::Universal { .. }
                    | semantic_vocabulary::Proposition::PortWritten { .. }
                    | semantic_vocabulary::Proposition::ModelSpecificWritten { .. } => None,
                };
                Some(FactRelation {
                    lifted,
                    forms: [std::sync::OnceLock::new(), std::sync::OnceLock::new()],
                })
            })
            .as_ref()
    }

    /// Build a bound image from a fact already confirmed by `facts_bounding`
    /// to bound `term` in `direction`.
    fn mathematical_fact_image(
        &self,
        index: usize,
        term: &IntegerMathTerm,
        direction: Direction,
    ) -> Option<ProofNode> {
        let fact = &self.facts[index];
        let relation = self.fact_relation(index)?;
        let lifted = relation.lifted.is_some();
        let order = relation.lifted.as_ref().unwrap_or(fact.proposition());
        let proof = || {
            let original = fact.proof(&self.facts);
            if lifted {
                proof_admission::restate_integer_relation(
                    order.clone(),
                    original,
                    self.assumptions.len(),
                )
            } else {
                original
            }
        };
        // An equality supplies both bounds on an exact value. Its endpoint
        // retains the precision of the expression in the original proof.
        if let Proposition::IntegerMathEqual(left, right) = order {
            let bound = if left == term { right } else { left };
            ClosedIntegerEvaluator::default()
                .evaluate_closed(bound)
                .ok()??;
            let (from, to) = match direction {
                Direction::Upper => (term, bound),
                Direction::Lower => (bound, term),
            };
            return self.order_from_math_equality(proof(), from.clone(), to.clone());
        }
        self.mathematical_order_image(proof(), term, direction)
    }

    /// Express an order as an inclusive bound on the requested term. Strict
    /// integer orders tighten the bound by one in mathematical integers.
    pub(in crate::proofs::prove) fn mathematical_order_image(
        &self,
        mut relation: ProofNode,
        term: &IntegerMathTerm,
        direction: Direction,
    ) -> Option<ProofNode> {
        let (strict, left, right) = ordering::premise_order::math_order(&relation.conclusion)?;
        if !strict
            && match direction {
                Direction::Upper => left == term,
                Direction::Lower => right == term,
            }
        {
            return Some(self.normalize_image_endpoint(relation, direction));
        }
        let (left, right) = (left.clone(), right.clone());
        let one = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
        if strict {
            relation = node(
                Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::Add(Box::new(left.clone()), Box::new(one.clone())),
                    right.clone(),
                ),
                ProofRule::IntegerOrderDiscreteness {
                    relation: Arc::new(relation),
                },
            );
        }
        let (addend, goal) = match (direction, strict) {
            (Direction::Upper, true) => (
                IntegerMathTerm::literal(IntegerValue::Signed(-1)),
                Proposition::IntegerMathLessOrEqual(
                    term.clone(),
                    IntegerMathTerm::Subtract(Box::new(right.clone()), Box::new(one)),
                ),
            ),
            (Direction::Lower, true) => (
                IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
                Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::Add(Box::new(left.clone()), Box::new(one)),
                    term.clone(),
                ),
            ),
            (Direction::Upper, false) => (
                IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
                Proposition::IntegerMathLessOrEqual(term.clone(), right.clone()),
            ),
            (Direction::Lower, false) => (
                IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
                Proposition::IntegerMathLessOrEqual(left.clone(), term.clone()),
            ),
        };
        self.translate_mathematical_order(relation, addend, &goal)
            .map(|image| self.normalize_image_endpoint(image, direction))
    }

    /// A retained bound on base + capacity also bounds base + requested when
    /// the actual requested count is smaller. Every order and endpoint rewrite
    /// is ordinary checked evidence; the bound itself is never assumed.
    pub(in crate::proofs::prove) fn mathematical_composed_image(
        &mut self,
        term: &IntegerMathTerm,
        direction: Direction,
        preferred: Option<&IntegerMathTerm>,
    ) -> Option<ProofNode> {
        // Without an endpoint to target, the only bridge is a common sum.
        if preferred.is_none() && !matches!(term, IntegerMathTerm::Add(..)) {
            return None;
        }
        if !self.bound_facts().has_math_composed_order(direction) {
            return None;
        }
        let composed_count = self.math_composed_order_facts(direction).len();
        let mut fallback = None;
        for slot in 0..composed_count {
            let index = self.math_composed_order_facts(direction)[slot];
            let actual = match (self.facts[index].proposition(), direction) {
                (
                    Proposition::IntegerMathLessOrEqual(left, _)
                    | Proposition::IntegerMathLessThan(left, _),
                    Direction::Upper,
                ) => left,
                (
                    Proposition::IntegerMathLessOrEqual(_, right)
                    | Proposition::IntegerMathLessThan(_, right),
                    Direction::Lower,
                ) => right,
                (
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(..)
                    | Proposition::CpuSupports(..)
                    | Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(..)
                    | Proposition::Disjunction(..)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(..)
                    | Proposition::FloatIntegerConversion(..)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(..)
                    | Proposition::IsMere(..)
                    | Proposition::Squash(..)
                    | Proposition::Boxed(..)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. },
                    Direction::Lower | Direction::Upper,
                ) => continue,
            };
            if actual == term {
                continue;
            }
            let actual = actual.clone();
            let Some(existing) = self.mathematical_order_image(
                self.facts[index].proof(&self.facts),
                &actual,
                direction,
            ) else {
                continue;
            };
            let (left, right) = match direction {
                Direction::Upper => (term, &actual),
                Direction::Lower => (&actual, term),
            };
            let bridge = self
                .common_sum_order(left, right, direction == Direction::Upper)
                .or_else(|| {
                    if !preferred.is_some_and(|limit| image_satisfies(&existing, limit, direction))
                    {
                        return None;
                    }
                    self.translated_equality_order(left, right)
                        .map(|proof| (proof, false))
                });
            let Some((bridge, strict)) = bridge else {
                continue;
            };
            let Proposition::IntegerMathLessOrEqual(first, middle) = &bridge.conclusion else {
                continue;
            };
            let Proposition::IntegerMathLessOrEqual(bound_left, bound_right) = &existing.conclusion
            else {
                continue;
            };
            let (goal, first_proof, second_proof) = match direction {
                Direction::Upper if middle == bound_left => (
                    Proposition::IntegerMathLessOrEqual(first.clone(), bound_right.clone()),
                    bridge,
                    existing,
                ),
                Direction::Lower if bound_right == first => (
                    Proposition::IntegerMathLessOrEqual(bound_left.clone(), middle.clone()),
                    existing,
                    bridge,
                ),
                Direction::Upper | Direction::Lower => continue,
            };
            let mut image = node(
                goal,
                ProofRule::IntegerLessOrEqualTransitivity {
                    left_less_or_equal_middle: Arc::new(first_proof),
                    middle_less_or_equal_right: Arc::new(second_proof),
                },
            );
            if strict {
                let Proposition::IntegerMathLessOrEqual(_, bound) = &image.conclusion else {
                    continue;
                };
                let goal = Proposition::IntegerMathLessOrEqual(
                    term.clone(),
                    IntegerMathTerm::Subtract(
                        Box::new(bound.clone()),
                        Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
                    ),
                );
                let Some(translated) = self.translate_mathematical_order(
                    image,
                    IntegerMathTerm::literal(IntegerValue::Signed(-1)),
                    &goal,
                ) else {
                    continue;
                };
                image = translated;
            }
            let image = self.normalize_image_endpoint(image, direction);
            if !image_makes_progress(term, &image, direction) {
                continue;
            }
            if preferred.is_some_and(|limit| image_satisfies(&image, limit, direction)) {
                return Some(image);
            }
            if direction.improves_image(&image, fallback.as_ref()) {
                fallback = Some(image);
            }
        }
        fallback
    }

    /// If the two endpoints differ by a retained equality, translating that
    /// equality by their common offset preserves the bound. For example,
    /// `a + x == b` lets a bound on `b + y` bound `a + (x + y)`.
    fn math_composed_order_facts(&self, direction: Direction) -> &[usize] {
        let lists = self.math_composed_orders.get_or_init(|| {
            let mut upper = Vec::new();
            let mut lower = Vec::new();
            for (index, fact) in self.facts.iter().enumerate() {
                match fact.proposition() {
                    Proposition::IntegerMathLessOrEqual(left, right)
                    | Proposition::IntegerMathLessThan(left, right) => {
                        if matches!(left, IntegerMathTerm::Add(..)) {
                            upper.push(index);
                        }
                        if matches!(right, IntegerMathTerm::Add(..)) {
                            lower.push(index);
                        }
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
                    | Proposition::ModelSpecificWritten { .. } => {}
                }
            }
            [upper.into_boxed_slice(), lower.into_boxed_slice()]
        });
        &lists[direction.index()]
    }

    fn equality_diff_index(&self) -> &EqualityDiffIndex {
        self.math_equality_diffs.get_or_init(|| {
            let mut entries: Vec<EqualityDiffEntry> = Vec::new();
            let mut unnormalized: Vec<usize> = Vec::new();
            for &index in self.integer_relation_facts() {
                let fact = &self.facts[index];
                let lifted;
                let (first_term, second_term) = match fact.proposition() {
                    Proposition::IntegerMathEqual(first_term, second_term) => {
                        (first_term, second_term)
                    }
                    scalar @ Proposition::Equal(..) => {
                        lifted = proof_admission::lift_fixed_integer_relation(scalar);
                        let Some(Proposition::IntegerMathEqual(first_term, second_term)) = &lifted
                        else {
                            continue;
                        };
                        (first_term, second_term)
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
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
                    | Proposition::ModelSpecificWritten { .. } => continue,
                };
                let fwd = proof_admission::integer_math_normal_form(&IntegerMathTerm::Subtract(
                    Box::new(second_term.clone()),
                    Box::new(first_term.clone()),
                ));
                let rev = proof_admission::integer_math_normal_form(&IntegerMathTerm::Subtract(
                    Box::new(first_term.clone()),
                    Box::new(second_term.clone()),
                ));
                if let (Some(fwd_form), Some(rev_form)) = (fwd, rev) {
                    entries.push(EqualityDiffEntry {
                        fact_index: index,
                        reversed: false,
                        diff_form: fwd_form,
                    });
                    entries.push(EqualityDiffEntry {
                        fact_index: index,
                        reversed: true,
                        diff_form: rev_form,
                    });
                } else {
                    unnormalized.push(index);
                }
            }
            Arc::new(EqualityDiffIndex {
                entries: entries.into_boxed_slice(),
                unnormalized: unnormalized.into_boxed_slice(),
            })
        })
    }

    fn try_translated_equality_candidate(
        &self,
        index: usize,
        reversed: bool,
        left: &IntegerMathTerm,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let fact = &self.facts[index];
        let lifted;
        let (first_term, second_term) = match fact.proposition() {
            Proposition::IntegerMathEqual(first_term, second_term) => (first_term, second_term),
            scalar @ Proposition::Equal(..) => {
                lifted = proof_admission::lift_fixed_integer_relation(scalar);
                let Some(Proposition::IntegerMathEqual(first_term, second_term)) = &lifted else {
                    return None;
                };
                (first_term, second_term)
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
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
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        let (start, end) = if reversed {
            (second_term, first_term)
        } else {
            (first_term, second_term)
        };
        let offset = IntegerMathTerm::Subtract(Box::new(left.clone()), Box::new(start.clone()));
        let order = Proposition::IntegerMathLessOrEqual(start.clone(), end.clone());
        let translation = self.prepare_mathematical_order_translation(&order, offset, goal)?;
        let equality = fact.proof(&self.facts);
        let relation = if let Proposition::Equal(equal_left, _) = &equality.conclusion {
            let equality = if IntegerMathTerm::embed(equal_left.clone()).as_ref() == Some(start) {
                equality
            } else {
                flip(equality).ok()?
            };
            super::ranges::lift_endpoint_order(weaken(equality).ok()?)?
        } else {
            let reflexive = self.closed(Proposition::IntegerMathLessOrEqual(
                start.clone(),
                start.clone(),
            ))?;
            node(
                order,
                ProofRule::IntegerOrderSubstitution {
                    relation: Arc::new(reflexive),
                    equality: Arc::new(equality),
                    endpoint: 1,
                },
            )
        };
        Some(translation.apply(relation))
    }

    fn translated_equality_order(
        &self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let goal = Proposition::IntegerMathLessOrEqual(left.clone(), right.clone());
        let index = self.equality_diff_index();
        let goal_diff = proof_admission::integer_math_normal_form(&IntegerMathTerm::Subtract(
            Box::new(right.clone()),
            Box::new(left.clone()),
        ));
        if let Some(goal_form) = goal_diff {
            for entry in index.entries.iter() {
                if entry.diff_form == goal_form
                    && let Some(proof) = self.try_translated_equality_candidate(
                        entry.fact_index,
                        entry.reversed,
                        left,
                        &goal,
                    )
                {
                    return Some(proof);
                }
            }
            for &fact_index in index.unnormalized.iter() {
                for reversed in [false, true] {
                    if let Some(proof) =
                        self.try_translated_equality_candidate(fact_index, reversed, left, &goal)
                    {
                        return Some(proof);
                    }
                }
            }
            return None;
        }
        for &fact_index in self.integer_relation_facts() {
            for reversed in [false, true] {
                if let Some(proof) =
                    self.try_translated_equality_candidate(fact_index, reversed, left, &goal)
                {
                    return Some(proof);
                }
            }
        }
        None
    }

    fn common_sum_order(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
        prefer_strict: bool,
    ) -> Option<(ProofNode, bool)> {
        let (
            IntegerMathTerm::Add(left_first, left_second),
            IntegerMathTerm::Add(right_first, right_second),
        ) = (left, right)
        else {
            return None;
        };
        for (common, smaller) in [(left_first, left_second), (left_second, left_first)] {
            for (other_common, larger) in [(right_first, right_second), (right_second, right_first)]
            {
                if common != other_common {
                    if matches!(
                        common.as_ref(),
                        IntegerMathTerm::MathValue { .. } | IntegerMathTerm::IntegerLiteral(_)
                    ) && matches!(
                        other_common.as_ref(),
                        IntegerMathTerm::MathValue { .. } | IntegerMathTerm::IntegerLiteral(_)
                    ) {
                        continue;
                    }
                    if compare_integer_math_terms(common, other_common)
                        .ok()
                        .flatten()
                        != Some(Ordering::Equal)
                    {
                        continue;
                    }
                }
                if prefer_strict {
                    let strict =
                        Proposition::IntegerMathLessThan((**smaller).clone(), (**larger).clone());
                    if let Some(scalar) = lower_integer_math_relation(&strict)
                        && let Ok(proof) = self.prove_direct_subgoal(&scalar)
                    {
                        let one = IntegerMathTerm::literal(IntegerValue::Unsigned(1));
                        let relation = node(
                            Proposition::IntegerMathLessOrEqual(
                                IntegerMathTerm::Add(smaller.clone(), Box::new(one.clone())),
                                (**larger).clone(),
                            ),
                            ProofRule::IntegerOrderDiscreteness {
                                relation: Arc::new(proof),
                            },
                        );
                        let goal = Proposition::IntegerMathLessOrEqual(
                            IntegerMathTerm::Add(Box::new(left.clone()), Box::new(one)),
                            right.clone(),
                        );
                        if let Some(proof) =
                            self.translate_mathematical_order(relation, (**common).clone(), &goal)
                        {
                            return Some((proof, true));
                        }
                    }
                }
                if let Ok(proof) = self.prove_direct_subgoal(&Proposition::IntegerMathLessOrEqual(
                    (**smaller).clone(),
                    (**larger).clone(),
                )) && let Some(proof) = self.translate_mathematical_order(
                    proof,
                    (**common).clone(),
                    &Proposition::IntegerMathLessOrEqual(left.clone(), right.clone()),
                ) {
                    return Some((proof, false));
                }
            }
        }
        None
    }

    pub(super) fn normalize_image_endpoint(
        &self,
        image: ProofNode,
        direction: Direction,
    ) -> ProofNode {
        let (left, right, endpoint) = match (&image.conclusion, direction) {
            (Proposition::IntegerMathLessOrEqual(left, right), Direction::Upper) => {
                (left, right, 1)
            }
            (Proposition::IntegerMathLessOrEqual(left, right), Direction::Lower) => {
                (left, right, 0)
            }
            _ => return image,
        };
        let actual = if endpoint == 0 { left } else { right };
        let Some(value) = ClosedIntegerEvaluator::default()
            .evaluate_closed(actual)
            .ok()
            .flatten()
        else {
            return image;
        };
        let Some(magnitude) = value.abs().to_u128() else {
            return image;
        };
        let Ok(literal) = IntegerMathLiteral::new(value.is_negative(), magnitude) else {
            return image;
        };
        let literal = IntegerMathTerm::IntegerLiteral(literal);
        if &literal == actual {
            return image;
        }
        let Some(equality) = self.closed(sorted_math_equal(actual.clone(), literal.clone())) else {
            return image;
        };
        let goal = if endpoint == 0 {
            Proposition::IntegerMathLessOrEqual(literal, right.clone())
        } else {
            Proposition::IntegerMathLessOrEqual(left.clone(), literal)
        };
        node(
            goal,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(image),
                equality: Arc::new(equality),
                endpoint,
            },
        )
    }
}

impl Direction {
    fn image_endpoint(self, proof: &ProofNode) -> Option<&IntegerMathTerm> {
        let (left, right) = ends(proof)?;
        Some(match self {
            Direction::Upper => right,
            Direction::Lower => left,
        })
    }

    pub(super) fn improves_image(self, candidate: &ProofNode, current: Option<&ProofNode>) -> bool {
        let Some(current) = current.and_then(|proof| self.image_endpoint(proof)) else {
            return true;
        };
        self.image_endpoint(candidate).is_some_and(|next| {
            self.prefers(compare_integer_math_terms(next, current).ok().flatten())
        })
    }
}

pub(in crate::proofs::prove) fn image_satisfies(
    image: &ProofNode,
    limit: &IntegerMathTerm,
    direction: Direction,
) -> bool {
    let Some(bound) = direction.image_endpoint(image) else {
        return false;
    };
    compare_integer_math_terms(bound, limit)
        .ok()
        .flatten()
        .is_some_and(|ordering| match direction {
            Direction::Upper => ordering.is_le(),
            Direction::Lower => ordering.is_ge(),
        })
}

/// An open bound endpoint that is already equivalent to or strictly weaker
/// than `term` itself (for example `E <= Embed(E) + 16`) adds no upper/lower
/// information and can loop through `land` and `by_transport`.
pub(super) fn image_makes_progress(
    term: &IntegerMathTerm,
    image: &ProofNode,
    direction: Direction,
) -> bool {
    let Some(endpoint) = direction.image_endpoint(image) else {
        return false;
    };
    if matches!(endpoint, IntegerMathTerm::IntegerLiteral(_))
        || ClosedIntegerEvaluator::default()
            .evaluate_closed(endpoint)
            .ok()
            .flatten()
            .is_some()
    {
        return true;
    }
    let Some(ordering) = compare_integer_math_terms(endpoint, term).ok().flatten() else {
        return true;
    };
    match direction {
        Direction::Upper => ordering == Ordering::Less,
        Direction::Lower => ordering == Ordering::Greater,
    }
}

/// One fact as `mathematical_relation_image` reads it.
pub(in crate::proofs::prove) struct FactRelation {
    /// The mathematical relation a scalar comparison lifts to.
    lifted: Option<Proposition>,
    /// The normal forms of an order's lesser and greater side, computed on demand.
    forms: [std::sync::OnceLock<Option<proof_admission::IntegerMathNormalForm>>; 2],
}

impl FactRelation {
    /// Whether the fact has `term` at the endpoint that bounds it in
    /// `direction`: either side of an equality, the lesser side for an upper
    /// bound and the greater side for a lower bound. `original` is the fact's
    /// own proposition. Sides whose normal forms differ are not equal, so
    /// only the others reach the kernel's comparison.
    fn bounds_in(
        &self,
        original: &Proposition,
        term: &IntegerMathTerm,
        form: &mut Option<Option<proof_admission::IntegerMathNormalForm>>,
        direction: Direction,
    ) -> bool {
        let order = self.lifted.as_ref().unwrap_or(original);
        if let Proposition::IntegerMathEqual(left, right) = order {
            return left == term || right == term;
        }
        let Some((_, left, right)) = ordering::premise_order::math_order(order) else {
            return false;
        };
        let (actual, side) = match direction {
            Direction::Upper => (left, 0),
            Direction::Lower => (right, 1),
        };
        if actual == term {
            return true;
        }
        if matches!(
            actual,
            IntegerMathTerm::MathValue { .. } | IntegerMathTerm::IntegerLiteral(_)
        ) && matches!(
            term,
            IntegerMathTerm::MathValue { .. } | IntegerMathTerm::IntegerLiteral(_)
        ) {
            return false;
        }
        let term_form = form
            .get_or_insert_with(|| proof_admission::integer_math_normal_form(term))
            .as_ref();
        let actual_form = self.forms[side]
            .get_or_init(|| proof_admission::integer_math_normal_form(actual))
            .as_ref();
        if let (Some(term_form), Some(actual_form)) = (term_form, actual_form)
            && term_form != actual_form
        {
            return false;
        }
        compare_integer_math_terms(actual, term).ok().flatten() == Some(Ordering::Equal)
    }
}

struct EqualityDiffEntry {
    fact_index: usize,
    reversed: bool,
    diff_form: proof_admission::IntegerMathNormalForm,
}

pub(in crate::proofs::prove) struct EqualityDiffIndex {
    entries: Box<[EqualityDiffEntry]>,
    unnormalized: Box<[usize]>,
}
