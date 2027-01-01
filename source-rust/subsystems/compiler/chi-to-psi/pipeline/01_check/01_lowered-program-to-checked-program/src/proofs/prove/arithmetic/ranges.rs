// Range propagation through one-step `IntegerAffineBound` and `IntegerCastBound` endpoint chains, remainders, quotients, shifts, bitwise masks, and guarded saturating cancellations.
//
// `wiki/spec/proofs/contracts.md`, "Required automatic discharge": "Each integer
// value defined by add, subtract, multiply, divide, remainder, shift or cast
// receives bounds from its operands' bounds, once, in definition order, by the
// arithmetic of `IntegerAffineBound`." The kernel replays one such operation as
// a one-step endpoint chain: the witness roots at the operand that is a value,
// cites the operation's result equation as the only definition, and lands the
// other operand on the earlier equation that fixes it to a literal
// (`wiki/spec/terminal-psi/integer_proof_evidence.md`, "IntegerAffineBound"). We
// supply the root's own bound and read the image the kernel computes
// (`map_integer_affine_bound`); we do no endpoint arithmetic ourselves.
//
// When a shift count has no earlier literal definition, the kernel applies
// `shift_image` to the expression's value and count bounds, and the result
// equation carries that proof to the output. A left shift also uses the
// mathematical image to discharge representability.
//
// Relational and provisional rules handled here:
// - `remainder_below_divisor`: `result < divisor` from `0 < divisor` (and
//   `0 <= dividend` for signed exact remainders).
// - `remainder_within_dividend`: exact remainder lies between zero and its
//   dividend once the divisor is proved `> 0` or `< -1` (provisional rule).
// - `quotient_order`: exact quotient is at most its dividend when the dividend
//   is nonnegative and the divisor is positive (provisional rule).
// - `multiple_remainder_bound`: exact remainder by a nonzero literal divisor
//   (excluding signed `-1`) is zero when the dividend expands into a polynomial
//   whose coefficients are all divisible by the divisor
//   (`AcceptedProofRule::IntegerMultipleRemainder`).
// - `bitwise_within_prefix`: bitwise `&` or `|` with a nonnegative literal
//   preserves high bits shared by the operand's lower and upper bounds
//   (`AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix`).

use std::cmp::Ordering;
use std::sync::Arc;

use proof_admission::{
    CheckedIntegerAffineForm, IntegerAffineBoundConversionError, IntegerAffineWitness,
    IntegerCastChainWitness, PrimitiveJudgment, ProofRule, check_integer_affine_bound_conversion,
    check_integer_affine_witness, check_integer_affine_witness_with_premise,
    check_integer_cast_bound_conversion, check_integer_cast_chain_witness,
    integer_affine_wrapping_evidence, map_integer_affine_bound,
};
use semantic_vocabulary::{
    IntegerMathTerm, IntegerSign, IntegerType, Proposition, ScalarTerm, ScalarType,
};

use super::super::{
    Bound, BoundFactCursor, BoundLiteral, CandidateMap, Direction, ProofNode, Prover, Unproven,
    node, primitive,
};

/// Returns `(root, sibling)` operand pairs for one-step endpoint chains
/// (shifts always root at the value, never the count).
fn chain_operands(expression: &ScalarTerm) -> [Option<(&ScalarTerm, &ScalarTerm)>; 2] {
    match expression {
        ScalarTerm::ExactIntegerDivide { left, right, .. }
        | ScalarTerm::WrappingIntegerDivide { left, right, .. }
        | ScalarTerm::SaturatingIntegerDivide { left, right, .. }
        | ScalarTerm::ExactIntegerRemainder { left, right, .. }
        | ScalarTerm::WrappingIntegerRemainder { left, right, .. }
        | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
        | ScalarTerm::SaturatingIntegerSubtract { left, right, .. } => [Some((left, right)), None],
        ScalarTerm::WrappingIntegerAdd { left, right, .. }
        | ScalarTerm::SaturatingIntegerAdd { left, right, .. }
        | ScalarTerm::IntegerBitwiseAnd { left, right, .. }
        | ScalarTerm::IntegerBitwiseOr { left, right, .. } => {
            [Some((left, right)), Some((right, left))]
        }
        ScalarTerm::ExactIntegerShiftLeft { value, count, .. }
        | ScalarTerm::ExactIntegerShiftRight { value, count, .. } => [Some((value, count)), None],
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
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => [None, None],
    }
}

pub(in crate::proofs::prove) fn lift_endpoint_order(relation: ProofNode) -> Option<ProofNode> {
    let Proposition::LessOrEqual(left, right) = &relation.conclusion else {
        return None;
    };
    let conclusion = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::embed(left.clone())?,
        IntegerMathTerm::embed(right.clone())?,
    );
    let unchanged = primitive(
        Proposition::Equal(left.clone(), left.clone()),
        PrimitiveJudgment::ReflexiveEquality,
    );
    Some(node(
        conclusion,
        ProofRule::IntegerOrderSubstitution {
            relation: Arc::new(relation),
            equality: Arc::new(unchanged),
            endpoint: 0,
        },
    ))
}

/// Gap `end - origin` matching an addition's origin.
#[derive(PartialEq)]
struct OffsetRoom {
    origin: ScalarTerm, // Base addend of the exact sum (`origin + offset`).
    offset: ScalarTerm, // Sibling addend compared against `gap`.
    gap: ScalarTerm,    // `ExactIntegerSubtract(end, origin)` found in a retained fact.
    end: ScalarTerm,    // Upper bound endpoint of the interval.
}

impl Prover<'_> {
    /// Maps an affine bound through `form`, proving any wrapping guards the kernel requests.
    fn affine_image_with_guards(
        &mut self,
        form: &CheckedIntegerAffineForm,
        root_bound: ProofNode,
    ) -> Option<(Proposition, ProofNode)> {
        match map_integer_affine_bound(form, &root_bound.conclusion) {
            Ok(image) => Some((image, root_bound)),
            Err(IntegerAffineBoundConversionError::WrappingEvidenceMissing) => {
                let guards = integer_affine_wrapping_evidence(form, &root_bound.conclusion).ok()?;
                let mut proofs = vec![root_bound];
                // Wrapping guards inside bound derivation must stay direct: an outer
                // obligation that genuinely depends on case-splitting splits first and
                // then proves each arm's guard directly, whereas nested splitting here
                // explodes across chained join disjunctions during `literal_bounds`.
                for guard in guards {
                    proofs.push(self.prove_direct_subgoal(&guard).ok()?);
                }
                let premises = Proposition::Conjunction(
                    proofs
                        .iter()
                        .map(|proof| proof.conclusion.clone())
                        .collect(),
                );
                let image = map_integer_affine_bound(form, &premises).ok()?;
                Some((
                    image,
                    node(
                        premises,
                        ProofRule::ConjunctionIntroduction(
                            proofs.into_iter().map(Arc::new).collect(),
                        ),
                    ),
                ))
            }
            Err(_) => None,
        }
    }

    /// Proves a guarded wrapping comparison by collecting input bounds on its words.
    pub(in crate::proofs::prove) fn guarded_wrapping_order(
        &self,
        goal: &Proposition,
        left: &ScalarTerm,
        right: &ScalarTerm,
    ) -> Option<ProofNode> {
        if ![left, right].iter().any(|term| {
            matches!(
                term,
                ScalarTerm::WrappingIntegerAdd { .. } | ScalarTerm::WrappingIntegerSubtract { .. }
            )
        }) {
            return None;
        }
        let mut inputs = Vec::new();
        for operand in [left, right] {
            if !operand.visit_value_ids(|id| {
                if !inputs.contains(&id) {
                    inputs.push(id);
                }
                inputs.len() <= proof_admission::MAX_GUARDED_WORD_INPUTS
            }) {
                return None;
            }
        }
        let same_input = |term: &ScalarTerm| match term {
            ScalarTerm::Value { id, .. } => inputs.contains(id),
            ScalarTerm::Integer { .. } => true,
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
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => false,
        };
        let mut indices = Vec::new();
        let mut guards = Vec::new();
        for id in &inputs {
            let mut candidates = BoundFactCursor::default();
            while let Some(index) = self.bound_facts().next(*id, &mut candidates) {
                let relation = self.facts[index].proposition();
                let (Proposition::LessThan(bound_left, bound_right)
                | Proposition::LessOrEqual(bound_left, bound_right)
                | Proposition::Equal(bound_left, bound_right)) = relation
                else {
                    continue;
                };
                if bound_left.scalar_type() == left.scalar_type()
                    && same_input(bound_left)
                    && same_input(bound_right)
                    && !guards.contains(&relation)
                {
                    if guards.len() == proof_admission::MAX_GUARDED_WORD_GUARDS {
                        return None;
                    }
                    indices.push(index);
                    guards.push(relation);
                }
            }
        }
        if indices.is_empty() {
            return None;
        }
        // Use the recorded fact order for stable conjunction and proof evidence types.
        if indices.len() > 1 && !indices.is_sorted() {
            indices.sort_unstable();
        }
        let premise = match indices.as_slice() {
            [one] => self.facts[*one].proposition().clone(),
            _ => Proposition::Conjunction(
                indices
                    .iter()
                    .map(|&fact_index| self.facts[fact_index].proposition().clone())
                    .collect(),
            ),
        };
        let implication = self.closed(Proposition::Implication {
            premise: Box::new(premise.clone()),
            conclusion: Box::new(goal.clone()),
        })?;
        let mut proofs = indices
            .into_iter()
            .map(|fact_index| self.facts[fact_index].proof_arc(&self.facts));
        let premise = if matches!(premise, Proposition::Conjunction(_)) {
            Arc::new(node(
                premise,
                ProofRule::ConjunctionIntroduction(proofs.collect()),
            ))
        } else {
            proofs.next()?
        };
        Some(node(
            goal.clone(),
            ProofRule::ImplicationElimination {
                implication: Arc::new(implication),
                premise,
            },
        ))
    }

    /// Orders a wrapped add/sub against its input when an affine step proves no wrap.
    pub(in crate::proofs::prove) fn relative_wrapping_order(
        &mut self,
        root: &ScalarTerm,
        target: &ScalarTerm,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        if !matches!(root, ScalarTerm::Value { .. }) {
            return None;
        }
        let (definition, expression) = if let ScalarTerm::Value { id, .. } = target {
            let (axiom, expression) = self.value_definition(*id)?;
            (Some(axiom), expression)
        } else {
            (None, target)
        };
        let (left, right) = match expression {
            ScalarTerm::WrappingIntegerAdd { left, right, .. }
            | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
                if left.as_ref() == root =>
            {
                (left, right)
            }
            ScalarTerm::WrappingIntegerAdd { left, right, .. } if right.as_ref() == root => {
                (right, left)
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
        let witness = self.step_witness(left, right, target, definition)?;
        let form =
            check_integer_affine_witness(self.context, self.contiguous_axioms(), &witness).ok()?;
        let equal = self.reflexive(Proposition::Equal(root.clone(), root.clone()))?;
        let base = node(
            Proposition::LessOrEqual(root.clone(), root.clone()),
            ProofRule::IntegerOrderWeakening {
                relation: Arc::new(equal),
            },
        );
        let (image, root_bound) = self.affine_image_with_guards(&form, base)?;
        let proof = node(
            image.clone(),
            ProofRule::IntegerAffineBound {
                root_bound: Arc::new(root_bound),
                witness: std::sync::Arc::new(witness),
            },
        );
        if &image == goal {
            return Some(proof);
        }
        let weak = super::super::weaken(proof).ok()?;
        (&weak.conclusion == goal).then_some(weak)
    }

    fn step_witness(
        &self,
        root: &ScalarTerm,
        sibling: &ScalarTerm,
        target: &ScalarTerm,
        definition: Option<usize>,
    ) -> Option<IntegerAffineWitness> {
        let mut witness = IntegerAffineWitness {
            root: root.clone(),
            target: target.clone(),
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        if let Some(axiom) = definition {
            witness.definition_axioms.push(axiom);
            witness.literal_axioms.push(match sibling {
                semantic_vocabulary::scalar_integer_literal!() => None,
                semantic_vocabulary::ScalarTerm::DeclarationApplication { .. }
                | semantic_vocabulary::ScalarTerm::Application { .. }
                | semantic_vocabulary::ScalarTerm::StructuralRead { .. }
                | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
                | semantic_vocabulary::ScalarTerm::Value { .. }
                | semantic_vocabulary::ScalarTerm::BooleanField { .. }
                | semantic_vocabulary::ScalarTerm::IntegerField { .. }
                | semantic_vocabulary::ScalarTerm::IeeeFloatField { .. }
                | semantic_vocabulary::ScalarTerm::ViewExtent { .. }
                | semantic_vocabulary::ScalarTerm::Boolean(_)
                | semantic_vocabulary::ScalarTerm::BooleanNot { .. }
                | semantic_vocabulary::ScalarTerm::BooleanEqual { .. }
                | semantic_vocabulary::ScalarTerm::IntegerEqual { .. }
                | semantic_vocabulary::ScalarTerm::IntegerLessThan { .. }
                | semantic_vocabulary::ScalarTerm::IntegerLessOrEqual { .. }
                | semantic_vocabulary::ScalarTerm::IntegerBitwiseAnd { .. }
                | semantic_vocabulary::ScalarTerm::IntegerBitwiseNot { .. }
                | semantic_vocabulary::ScalarTerm::IntegerWiden { .. }
                | semantic_vocabulary::ScalarTerm::IntegerExactCast { .. }
                | semantic_vocabulary::ScalarTerm::IntegerBitwiseOr { .. }
                | semantic_vocabulary::ScalarTerm::IntegerBitwiseXor { .. }
                | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftLeft { .. }
                | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftRight { .. }
                | semantic_vocabulary::ScalarTerm::ExactIntegerShiftLeft { .. }
                | semantic_vocabulary::ScalarTerm::ExactIntegerShiftRight { .. }
                | semantic_vocabulary::ScalarTerm::ExactIntegerAdd { .. }
                | semantic_vocabulary::ScalarTerm::ExactIntegerSubtract { .. }
                | semantic_vocabulary::ScalarTerm::ExactIntegerMultiply { .. }
                | semantic_vocabulary::ScalarTerm::ExactIntegerDivide { .. }
                | semantic_vocabulary::ScalarTerm::ExactIntegerRemainder { .. }
                | semantic_vocabulary::ScalarTerm::WrappingIntegerDivide { .. }
                | semantic_vocabulary::ScalarTerm::WrappingIntegerRemainder { .. }
                | semantic_vocabulary::ScalarTerm::SaturatingIntegerDivide { .. }
                | semantic_vocabulary::ScalarTerm::SaturatingIntegerRemainder { .. }
                | semantic_vocabulary::ScalarTerm::WrappingIntegerAdd { .. }
                | semantic_vocabulary::ScalarTerm::SaturatingIntegerAdd { .. }
                | semantic_vocabulary::ScalarTerm::WrappingIntegerSubtract { .. }
                | semantic_vocabulary::ScalarTerm::SaturatingIntegerSubtract { .. }
                | semantic_vocabulary::ScalarTerm::WrappingIntegerMultiply { .. }
                | semantic_vocabulary::ScalarTerm::SaturatingIntegerMultiply { .. }
                | semantic_vocabulary::ScalarTerm::ByteSequencePredicate { .. }
                | semantic_vocabulary::ScalarTerm::IeeeFloatBits { .. } => {
                    Some(self.landing(sibling, axiom)?)
                }
            });
        }
        Some(witness)
    }

    /// Finds an earlier axiom fixing `term` to a literal.
    pub(in crate::proofs::prove) fn landing(
        &self,
        term: &ScalarTerm,
        before: usize,
    ) -> Option<usize> {
        const LITERAL_LANDING_LINEAR_LIMIT: usize = 8;
        if before == 0 || before > self.axioms.len() {
            return None;
        }
        if self.axioms.len() <= LITERAL_LANDING_LINEAR_LIMIT {
            return self
                .axioms
                .iter()
                .take(before)
                .position(is_literal_landing_for(term));
        }
        let landings = self
            .literal_landings
            .get_or_init(|| build_literal_landing_table(self.axioms));
        lookup_literal_landing(landings, self.axioms.len(), term, before)
    }

    /// Bounds an expression by replaying one operation from either operand bound.
    pub(in crate::proofs::prove) fn chain_step(
        &mut self,
        axiom: Option<usize>,
        subject: &ScalarTerm,
        integer: IntegerType,
        expression: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let mut best: Option<Bound> = None;
        for (root, sibling) in chain_operands(expression).into_iter().flatten() {
            if !matches!(root, ScalarTerm::Value { .. }) {
                continue;
            }
            let Some(witness) = self.step_witness(root, sibling, subject, axiom) else {
                continue;
            };
            let Ok(form) =
                check_integer_affine_witness(self.context, self.contiguous_axioms(), &witness)
            else {
                continue;
            };
            for root_direction in [Direction::Upper, Direction::Lower] {
                let Ok(root_bound) = self.evidence(root, root_direction) else {
                    continue;
                };
                let Some((image, root_bound)) = self.affine_image_with_guards(&form, root_bound)
                else {
                    continue;
                };
                let literal = match (&image, direction) {
                    (Proposition::LessOrEqual(left, right), Direction::Upper)
                        if left == subject =>
                    {
                        BoundLiteral::from_scalar(right)
                    }
                    (Proposition::LessOrEqual(left, right), Direction::Lower)
                        if right == subject =>
                    {
                        BoundLiteral::from_scalar(left)
                    }
                    _ => None,
                };
                let Some(literal) = literal else {
                    continue;
                };
                let better = !best.as_ref().is_some_and(|best| {
                    !matches!(
                        (literal.compare(integer, &best.literal), direction),
                        (Some(Ordering::Less), Direction::Upper)
                            | (Some(Ordering::Greater), Direction::Lower)
                    )
                });
                if better {
                    best = Some(Bound {
                        literal,
                        proof: node(
                            image,
                            ProofRule::IntegerAffineBound {
                                root_bound: Arc::new(root_bound),
                                witness: std::sync::Arc::new(witness.clone()),
                            },
                        ),
                    });
                }
            }
            if matches!(
                expression,
                ScalarTerm::IntegerBitwiseAnd { .. } | ScalarTerm::IntegerBitwiseOr { .. }
            ) && let Some(within) =
                self.bitwise_within_prefix(&form, &witness, root, subject, direction)
            {
                best = Some(match best.take() {
                    Some(previous) => direction.tighter(integer, previous, within),
                    None => within,
                });
            }
        }
        best
    }

    /// Proves `output < divisor` for unsigned (`0 < divisor`) or signed exact
    /// (`0 <= dividend && 0 < divisor`) remainders.
    pub(in crate::proofs::prove) fn remainder_below_divisor(
        &mut self,
        axiom: Option<usize>,
        output: &ScalarTerm,
        expression: &ScalarTerm,
    ) -> Option<(ScalarTerm, ProofNode)> {
        let (integer, dividend, divisor) = expression.integer_remainder_operands()?;
        if !matches!(divisor, ScalarTerm::Value { .. }) || divisor == output {
            return None;
        }
        let witness = IntegerAffineWitness {
            root: divisor.clone(),
            target: output.clone(),
            definition_axioms: axiom.into_iter().collect(),
            literal_axioms: axiom.map(|_| None).into_iter().collect(),
        };
        let form =
            check_integer_affine_witness(self.context, self.contiguous_axioms(), &witness).ok()?;
        let root_bound = match integer.sign() {
            IntegerSign::Unsigned => self.positive(integer, divisor)?,
            IntegerSign::Signed => {
                let nonneg = match dividend {
                    ScalarTerm::Integer {
                        value: semantic_vocabulary::IntegerValue::Signed(signed_value),
                        ..
                    } if *signed_value >= 0 => {
                        primitive(Proposition::Truth, PrimitiveJudgment::Truth)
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
                    | ScalarTerm::IeeeFloatBits { .. } => self.nonnegative(integer, dividend)?,
                };
                let positive = self.positive(integer, divisor)?;
                let premise = Proposition::Conjunction(vec![
                    nonneg.conclusion.clone(),
                    positive.conclusion.clone(),
                ]);
                node(
                    premise,
                    ProofRule::ConjunctionIntroduction(vec![Arc::new(nonneg), Arc::new(positive)]),
                )
            }
        };
        let image = map_integer_affine_bound(&form, &root_bound.conclusion).ok()?;
        matches!(&image, Proposition::LessThan(left, right) if left == output && right == divisor)
            .then(|| {
                (
                    divisor.clone(),
                    node(
                        image,
                        ProofRule::IntegerAffineBound {
                            root_bound: Arc::new(root_bound),
                            witness: std::sync::Arc::new(witness),
                        },
                    ),
                )
            })
    }

    /// Bounds `root & literal` or `root | literal` using both endpoints of `root`
    /// (`AcceptedProofRule::IntegerBitwiseLiteralWithinPrefix`). Shared high bits
    /// are preserved, e.g. `112 <= raw <= 127` implies `48 <= raw & 63`.
    fn bitwise_within_prefix(
        &mut self,
        form: &CheckedIntegerAffineForm,
        witness: &IntegerAffineWitness,
        root: &ScalarTerm,
        output: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let other = match direction {
            Direction::Upper => Direction::Lower,
            Direction::Lower => Direction::Upper,
        };
        let parts = vec![
            self.evidence(root, direction).ok()?,
            self.evidence(root, other).ok()?,
        ];
        let premises =
            Proposition::Conjunction(parts.iter().map(|part| part.conclusion.clone()).collect());
        let image = map_integer_affine_bound(form, &premises).ok()?;
        let literal = match (&image, direction) {
            (Proposition::LessOrEqual(left, right), Direction::Upper) if left == output => {
                BoundLiteral::from_scalar(right)
            }
            (Proposition::LessOrEqual(left, right), Direction::Lower) if right == output => {
                BoundLiteral::from_scalar(left)
            }
            _ => None,
        }?;
        Some(Bound {
            literal,
            proof: node(
                image,
                ProofRule::IntegerAffineBound {
                    root_bound: Arc::new(node(
                        premises,
                        ProofRule::ConjunctionIntroduction(
                            parts.into_iter().map(Arc::new).collect(),
                        ),
                    )),
                    witness: std::sync::Arc::new(witness.clone()),
                },
            ),
        })
    }

    /// Bounds a direct `root & literal` or `root | literal` term without a definition axiom.
    pub(in crate::proofs::prove) fn bitwise_literal_expression_bound(
        &mut self,
        term: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let (ScalarTerm::IntegerBitwiseAnd { left, right, .. }
        | ScalarTerm::IntegerBitwiseOr { left, right, .. }) = term
        else {
            return None;
        };
        let root = [left.as_ref(), right.as_ref()]
            .into_iter()
            .find(|operand| matches!(operand, ScalarTerm::Value { .. }))?;
        let witness = IntegerAffineWitness {
            root: root.clone(),
            target: term.clone(),
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        let form =
            check_integer_affine_witness(self.context, self.contiguous_axioms(), &witness).ok()?;
        self.bitwise_within_prefix(&form, &witness, root, term, direction)
    }

    /// Bounds `output == root & mask` or `root | mask` when `mask` has matching
    /// upper/lower bounds, proving the literal form and transporting via `index`.
    pub(in crate::proofs::prove) fn bitwise_with_fixed_operand(
        &mut self,
        index: usize,
        output: &ScalarTerm,
        integer: IntegerType,
        expression: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        for (root, sibling) in chain_operands(expression).into_iter().flatten() {
            let (ScalarTerm::Value { .. }, ScalarTerm::Value { id, .. }) = (root, sibling) else {
                continue;
            };
            if root == sibling {
                continue;
            }
            let Some(literal) = self
                .landed_literal(*id, integer)
                .and_then(|literal| literal.scalar(integer))
            else {
                continue;
            };
            // The same operation with the literal in the mask's place.
            let place = |operand: &ScalarTerm| {
                Box::new(if operand == sibling {
                    literal.clone()
                } else {
                    operand.clone()
                })
            };
            let closed = match expression {
                ScalarTerm::IntegerBitwiseAnd {
                    scalar_type,
                    left,
                    right,
                } => ScalarTerm::IntegerBitwiseAnd {
                    scalar_type: *scalar_type,
                    left: place(left),
                    right: place(right),
                },
                ScalarTerm::IntegerBitwiseOr {
                    scalar_type,
                    left,
                    right,
                } => ScalarTerm::IntegerBitwiseOr {
                    scalar_type: *scalar_type,
                    left: place(left),
                    right: place(right),
                },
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
                | ScalarTerm::IntegerBitwiseNot { .. }
                | ScalarTerm::IntegerWiden { .. }
                | ScalarTerm::IntegerExactCast { .. }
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
                | ScalarTerm::IeeeFloatBits { .. } => continue,
            };
            let Some(bound) = self.bitwise_literal_expression_bound(&closed, direction) else {
                continue;
            };
            let Some(endpoint) = bound.literal.scalar(integer) else {
                continue;
            };
            let goal = Self::oriented(output, endpoint, direction);
            let Some(fixed) = self.landing_equality(*id, integer) else {
                continue;
            };
            let equalities = vec![self.facts[index].proof_arc(&self.facts), Arc::new(fixed)];
            let denotation = proof_admission::check_value_equality_denotation(
                self.context,
                &goal,
                equalities.iter().map(|equality| &equality.conclusion),
            );
            if denotation.as_ref() == Ok(&bound.proof.conclusion) {
                return Some(Bound {
                    literal: bound.literal,
                    proof: node(
                        goal,
                        ProofRule::ValueEqualityTransport {
                            premise: Arc::new(bound.proof),
                            equalities,
                        },
                    ),
                });
            }
        }
        None
    }

    /// Bounds exact `dividend % divisor` from `dividend`'s bound when `divisor` is
    /// positive or `< -1` (`AcceptedProofRule::IntegerRemainderWithinDividend`):
    /// `dividend <= U` gives `output <= max(U, 0)` and `L <= dividend` gives `min(L, 0) <= output`.
    pub(in crate::proofs::prove) fn remainder_within_dividend(
        &mut self,
        axiom: usize,
        output: &ScalarTerm,
        expression: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        } = expression
        else {
            return None;
        };
        let (dividend, divisor) = (left.as_ref(), right.as_ref());
        let witness = IntegerAffineWitness {
            root: dividend.clone(),
            target: output.clone(),
            definition_axioms: vec![axiom],
            literal_axioms: vec![None],
        };
        let form =
            check_integer_affine_witness(self.context, self.contiguous_axioms(), &witness).ok()?;
        let dividend_bound = self.evidence(dividend, direction).ok()?;
        let nonzero = match self.positive(*scalar_type, divisor) {
            Some(positive) => positive,
            None if scalar_type.sign() == IntegerSign::Signed => {
                let minus_one = ScalarTerm::integer(
                    *scalar_type,
                    semantic_vocabulary::IntegerValue::Signed(-1),
                )
                .ok()?;
                self.prove_direct_subgoal(&Proposition::LessThan(divisor.clone(), minus_one))
                    .ok()?
            }
            None => return None,
        };
        let parts = vec![dividend_bound, nonzero];
        let root =
            Proposition::Conjunction(parts.iter().map(|part| part.conclusion.clone()).collect());
        let image = map_integer_affine_bound(&form, &root).ok()?;
        let literal = match (&image, direction) {
            (Proposition::LessOrEqual(left, right), Direction::Upper) if left == output => {
                right.integer_value()
            }
            (Proposition::LessOrEqual(left, right), Direction::Lower) if right == output => {
                left.integer_value()
            }
            _ => None,
        }?
        .1;
        Some(Bound {
            literal: literal.into(),
            proof: node(
                image,
                ProofRule::IntegerAffineBound {
                    root_bound: Arc::new(node(
                        root,
                        ProofRule::ConjunctionIntroduction(
                            parts.into_iter().map(Arc::new).collect(),
                        ),
                    )),
                    witness: std::sync::Arc::new(witness),
                },
            ),
        })
    }

    /// Proves guarded unsigned non-clamping saturating cancellations:
    /// - `(a -| b) +| b == a` (and `<= a`) when `b <= a`
    /// - `(a +| b) -| b == a` (and `<= a`) when `a + b <= max`
    pub(in crate::proofs::prove) fn guarded_saturating_cancellation(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let (left, right) = match goal {
            Proposition::Equal(left, right) | Proposition::LessOrEqual(left, right) => {
                (left, right)
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::LessThan(..)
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
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        for (expression, target) in [(left, right), (right, left)] {
            if let Some(proof) = self.guarded_saturating_subtract_then_add(goal, expression, target)
            {
                return Some(proof);
            }
            if let Some(proof) = self.guarded_saturating_add_then_subtract(goal, expression, target)
            {
                return Some(proof);
            }
        }
        None
    }

    fn saturating_term_in_unsigned_range(term: &ScalarTerm, carrier: IntegerType) -> bool {
        match term {
            ScalarTerm::Value { scalar_type, .. }
            | ScalarTerm::StructuralRead { scalar_type, .. } => {
                *scalar_type == ScalarType::Integer(carrier)
            }
            ScalarTerm::Integer { scalar_type, value } => {
                *scalar_type == carrier && carrier.admits(*value)
            }
            ScalarTerm::SaturatingIntegerAdd { scalar_type, .. }
            | ScalarTerm::SaturatingIntegerMultiply { scalar_type, .. }
            | ScalarTerm::WrappingIntegerAdd { scalar_type, .. }
            | ScalarTerm::WrappingIntegerSubtract { scalar_type, .. }
            | ScalarTerm::WrappingIntegerMultiply { scalar_type, .. } => *scalar_type == carrier,
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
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
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => false,
        }
    }

    fn prove_unsigned_carrier_range(
        &mut self,
        term: &ScalarTerm,
        carrier: IntegerType,
    ) -> Option<Vec<ProofNode>> {
        if Self::saturating_term_in_unsigned_range(term, carrier) {
            return Some(Vec::new());
        }
        let math_term = IntegerMathTerm::embed(term.clone())?;
        let zero = IntegerMathTerm::literal(semantic_vocabulary::IntegerValue::Unsigned(0));
        let max_value = carrier.maximum_value()?;
        let max = IntegerMathTerm::literal(max_value);
        let lower = self
            .prove(&Proposition::IntegerMathLessOrEqual(
                zero,
                math_term.clone(),
            ))
            .ok()?;
        let upper = self
            .prove(&Proposition::IntegerMathLessOrEqual(math_term, max))
            .ok()?;
        Some(vec![lower, upper])
    }

    fn combine_saturating_cancellation_premise(mut parts: Vec<ProofNode>) -> ProofNode {
        match parts.len() {
            0 => primitive(Proposition::Truth, PrimitiveJudgment::Truth),
            1 => parts.pop().expect("single premise part"),
            _ => {
                let conclusions = parts.iter().map(|part| part.conclusion.clone()).collect();
                node(
                    Proposition::Conjunction(conclusions),
                    ProofRule::ConjunctionIntroduction(parts.into_iter().map(Arc::new).collect()),
                )
            }
        }
    }

    fn guarded_saturating_subtract_then_add(
        &mut self,
        goal: &Proposition,
        expression: &ScalarTerm,
        target: &ScalarTerm,
    ) -> Option<ProofNode> {
        let ScalarTerm::SaturatingIntegerAdd {
            scalar_type: carrier,
            left,
            right,
        } = expression
        else {
            return None;
        };
        if carrier.sign() != IntegerSign::Unsigned
            || carrier.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
            || carrier.bits().is_none()
        {
            return None;
        }
        let extract = |sub: &ScalarTerm, sibling: &ScalarTerm| -> Option<ScalarTerm> {
            let ScalarTerm::SaturatingIntegerSubtract {
                scalar_type: inner_carrier,
                left: inner_left,
                right: inner_right,
            } = sub
            else {
                return None;
            };
            if inner_carrier == carrier
                && inner_left.as_ref() == target
                && inner_right.as_ref() == sibling
            {
                Some(sibling.clone())
            } else {
                None
            }
        };
        let subtrahend = extract(left, right).or_else(|| extract(right, left))?;
        let guard = self
            .prove(&Proposition::LessOrEqual(
                subtrahend.clone(),
                target.clone(),
            ))
            .ok()?;
        let mut parts = vec![guard];
        parts.extend(self.prove_unsigned_carrier_range(target, *carrier)?);
        parts.extend(self.prove_unsigned_carrier_range(&subtrahend, *carrier)?);
        let premise_node = Self::combine_saturating_cancellation_premise(parts);
        let implication = primitive(
            Proposition::Implication {
                premise: Box::new(premise_node.conclusion.clone()),
                conclusion: Box::new(goal.clone()),
            },
            PrimitiveJudgment::ClosedIntegerRelation,
        );
        Some(node(
            goal.clone(),
            ProofRule::ImplicationElimination {
                implication: Arc::new(implication),
                premise: Arc::new(premise_node),
            },
        ))
    }

    fn guarded_saturating_add_then_subtract(
        &mut self,
        goal: &Proposition,
        expression: &ScalarTerm,
        target: &ScalarTerm,
    ) -> Option<ProofNode> {
        let ScalarTerm::SaturatingIntegerSubtract {
            scalar_type: carrier,
            left,
            right,
        } = expression
        else {
            return None;
        };
        if carrier.sign() != IntegerSign::Unsigned
            || carrier.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
            || carrier.bits().is_none()
        {
            return None;
        }
        let ScalarTerm::SaturatingIntegerAdd {
            scalar_type: inner_carrier,
            left: inner_left,
            right: inner_right,
        } = left.as_ref()
        else {
            return None;
        };
        if inner_carrier != carrier {
            return None;
        }
        let addend = right.as_ref();
        let matches_operands = (inner_left.as_ref() == target && inner_right.as_ref() == addend)
            || (inner_right.as_ref() == target && inner_left.as_ref() == addend);
        if !matches_operands {
            return None;
        }
        let math_target = IntegerMathTerm::embed(target.clone())?;
        let math_addend = IntegerMathTerm::embed(addend.clone())?;
        let max_math = carrier
            .maximum_value()
            .map(IntegerMathTerm::literal)
            .or_else(|| IntegerMathTerm::carrier_maximum(*carrier))?;
        let sum_goal = Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::Add(Box::new(math_target), Box::new(math_addend)),
            max_math,
        );
        let sum_proof = self.prove(&sum_goal).ok()?;
        let mut parts = vec![sum_proof];
        parts.extend(self.prove_unsigned_carrier_range(target, *carrier)?);
        parts.extend(self.prove_unsigned_carrier_range(addend, *carrier)?);
        let premise_node = Self::combine_saturating_cancellation_premise(parts);
        let implication = primitive(
            Proposition::Implication {
                premise: Box::new(premise_node.conclusion.clone()),
                conclusion: Box::new(goal.clone()),
            },
            PrimitiveJudgment::ClosedIntegerRelation,
        );
        Some(node(
            goal.clone(),
            ProofRule::ImplicationElimination {
                implication: Arc::new(implication),
                premise: Arc::new(premise_node),
            },
        ))
    }

    /// Proves `0 < upper - lower` from `lower < upper` via integer discreteness.
    pub(in crate::proofs::prove) fn positive_difference(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::LessThan(zero, value) = goal else {
            return None;
        };
        let (integer, literal) = zero.integer_value()?;
        if literal != integer.zero() {
            return None;
        }
        let (difference, equation) = if let ScalarTerm::Value { id, .. } = value {
            let index = self.equations[(*self.definitions.get(*id)?)?];
            let Proposition::Equal(result, difference @ ScalarTerm::ExactIntegerSubtract { .. }) =
                self.facts[index].proposition()
            else {
                return None;
            };
            if result != value {
                return None;
            }
            (difference.clone(), Some(index))
        } else {
            (value.clone(), None)
        };
        let ScalarTerm::ExactIntegerSubtract {
            left: upper,
            right: lower,
            ..
        } = &difference
        else {
            return None;
        };
        let strict = self
            .prove_direct_subgoal(&Proposition::LessThan(
                lower.as_ref().clone(),
                upper.as_ref().clone(),
            ))
            .ok()?;
        let lower = IntegerMathTerm::embed(lower.as_ref().clone())?;
        let one = IntegerMathTerm::literal(semantic_vocabulary::IntegerValue::Unsigned(1));
        let finite_order = Proposition::LessThan(zero.clone(), difference.clone());
        let lifted = proof_admission::lift_exact_integer_order(&finite_order)?;
        let Proposition::IntegerMathLessThan(zero_math, difference_math) = &lifted else {
            return None;
        };
        let zero_math = zero_math.clone();
        let difference_math = difference_math.clone();
        let successor = IntegerMathTerm::Add(Box::new(lower.clone()), Box::new(one.clone()));
        let discrete = node(
            Proposition::IntegerMathLessOrEqual(
                successor,
                IntegerMathTerm::embed(upper.as_ref().clone())?,
            ),
            ProofRule::IntegerOrderDiscreteness {
                relation: Arc::new(strict),
            },
        );
        let at_least_one = self.translate_mathematical_order(
            discrete,
            IntegerMathTerm::Subtract(Box::new(zero_math.clone()), Box::new(lower)),
            &Proposition::IntegerMathLessOrEqual(one.clone(), difference_math.clone()),
        )?;
        let zero_below_one =
            self.closed(Proposition::IntegerMathLessThan(zero_math.clone(), one))?;
        let positive = node(
            Proposition::IntegerMathLessThan(zero_math, difference_math.clone()),
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: Arc::new(zero_below_one),
                middle_to_right: Arc::new(at_least_one),
            },
        );
        let same = primitive(
            Proposition::IntegerMathEqual(difference_math.clone(), difference_math),
            PrimitiveJudgment::ReflexiveEquality,
        );
        let finite = node(
            finite_order,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(positive),
                equality: Arc::new(same),
                endpoint: 1,
            },
        );
        Some(match equation {
            Some(index) => node(
                goal.clone(),
                ProofRule::ValueEqualityTransport {
                    premise: Arc::new(finite),
                    equalities: vec![self.facts[index].proof_arc(&self.facts)],
                },
            ),
            None => finite,
        })
    }

    /// Finds interval gaps `end - origin` bounding `origin` for an exact sum.
    fn offset_rooms(&self, sum: &ScalarTerm) -> Vec<OffsetRoom> {
        let mut rooms = Vec::new();
        let ScalarTerm::ExactIntegerAdd { left, right, .. } = sum else {
            return rooms;
        };
        for (origin, offset) in [
            (left.as_ref(), right.as_ref()),
            (right.as_ref(), left.as_ref()),
        ] {
            let ScalarTerm::Value { id, .. } = origin else {
                continue;
            };
            let mut cursor = super::super::BoundFactCursor::default();
            while let Some(index) = self.bound_facts().next(*id, &mut cursor) {
                let (Proposition::Equal(_, gap)
                | Proposition::LessThan(_, gap)
                | Proposition::LessOrEqual(_, gap)) = self.facts[index].proposition()
                else {
                    continue;
                };
                let ScalarTerm::ExactIntegerSubtract {
                    left: end,
                    right: base,
                    ..
                } = gap
                else {
                    continue;
                };
                if base.as_ref() == origin {
                    let room = OffsetRoom {
                        origin: origin.clone(),
                        offset: offset.clone(),
                        gap: gap.clone(),
                        end: end.as_ref().clone(),
                    };
                    if !rooms.contains(&room) {
                        rooms.push(room);
                    }
                }
            }
        }
        rooms
    }

    /// Proves `output < end` for exact sums so later bounds can chain through `end`.
    /// Searched at most once along an active subgoal chain so offset rooms do not
    /// multiply work recursively across nested ordering queries.
    pub(in crate::proofs::prove) fn interior_sum_edges(
        &mut self,
        output: &ScalarTerm,
        sum: &ScalarTerm,
    ) -> Vec<(ScalarTerm, ProofNode, bool)> {
        let mut edges = Vec::new();
        for room in self.offset_rooms(sum) {
            if output != &room.end && matches!(room.end, ScalarTerm::Value { .. }) {
                if self.interior_sum_search {
                    return edges;
                }
                let goal = Proposition::LessThan(output.clone(), room.end.clone());
                self.interior_sum_search = true;
                let proved = self.prove_direct_subgoal(&goal);
                self.interior_sum_search = false;
                if let Ok(proof) = proved {
                    edges.push((room.end, proof, true));
                }
            }
        }
        edges
    }

    /// Bounds a mathematical sum via an interval gap before overflow is proved.
    pub(in crate::proofs::prove) fn remaining_capacity_image(
        &mut self,
        target: &ScalarTerm,
        sum: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        for room in self.offset_rooms(target) {
            let Some(order) = self
                .relation(&room.offset, &room.gap, false)
                .and_then(lift_endpoint_order)
            else {
                continue;
            };
            let bound = Proposition::IntegerMathLessOrEqual(
                sum.clone(),
                IntegerMathTerm::embed(room.end.clone())?,
            );
            let Some(to_limit) = self.translate_mathematical_order(
                order,
                IntegerMathTerm::embed(room.origin)?,
                &bound,
            ) else {
                continue;
            };
            if room.end.integer_value().is_some() {
                return Some(to_limit);
            }
            if let Some(cap) = self
                .evidence(&room.end, Direction::Upper)
                .ok()
                .and_then(lift_endpoint_order)
                && let Some(result) = super::super::chain_math(to_limit, cap)
            {
                return Some(result);
            }
        }
        None
    }

    /// Proves exact `output <= dividend` (or `<` when `dividend > 0` and `divisor > 1`).
    pub(in crate::proofs::prove) fn quotient_order(
        &mut self,
        axiom: usize,
        output: &ScalarTerm,
        expression: &ScalarTerm,
        strict: bool,
    ) -> Option<(ScalarTerm, ProofNode)> {
        let ScalarTerm::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        } = expression
        else {
            return None;
        };
        let (dividend, divisor) = (left.as_ref(), right.as_ref());
        let witness = IntegerAffineWitness {
            root: dividend.clone(),
            target: output.clone(),
            definition_axioms: vec![axiom],
            literal_axioms: vec![None],
        };
        let form =
            check_integer_affine_witness(self.context, self.contiguous_axioms(), &witness).ok()?;
        let (numerator, denominator) = if strict {
            let one = ScalarTerm::integer(*scalar_type, scalar_type.one()).ok()?;
            let denominator = self
                .prove_direct_subgoal(&Proposition::LessThan(one, divisor.clone()))
                .ok()?;
            (self.positive(*scalar_type, dividend)?, denominator)
        } else {
            (
                self.evidence(dividend, Direction::Lower).ok()?,
                self.positive(*scalar_type, divisor)?,
            )
        };
        let premises = vec![numerator, denominator];
        let root = Proposition::Conjunction(
            premises
                .iter()
                .map(|part| part.conclusion.clone())
                .collect(),
        );
        let image = map_integer_affine_bound(&form, &root).ok()?;
        let proof = node(
            image,
            ProofRule::IntegerAffineBound {
                root_bound: Arc::new(node(
                    root,
                    ProofRule::ConjunctionIntroduction(
                        premises.into_iter().map(Arc::new).collect(),
                    ),
                )),
                witness: std::sync::Arc::new(witness),
            },
        );
        Some((dividend.clone(), proof))
    }

    /// Bounds an exact shift using value bounds and count equality or bounds.
    pub(in crate::proofs::prove) fn shift_image(
        &mut self,
        target: &ScalarTerm,
        direction: Direction,
    ) -> Result<ProofNode, Unproven> {
        let (count_type, value, count, right_shift) = match target {
            ScalarTerm::ExactIntegerShiftLeft {
                count_type,
                value,
                count,
                ..
            } => (*count_type, value.as_ref(), count.as_ref(), false),
            ScalarTerm::ExactIntegerShiftRight {
                count_type,
                value,
                count,
                ..
            } => (*count_type, value.as_ref(), count.as_ref(), true),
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
            | ScalarTerm::IeeeFloatBits { .. } => return Err("expected an exact shift"),
        };
        let mut parts = vec![self.evidence(value, direction)?];
        let fixed = self
            .facts
            .iter()
            .find(|fact| {
                // Either orientation: the kernel reads the count's literal
                // from whichever side it stands on.
                matches!(
                    fact.proposition(),
                    Proposition::Equal(left, right)
                        if (left == count && right.integer_value().is_some())
                            || (right == count && left.integer_value().is_some())
                )
            })
            .map(|fact| fact.proof(&self.facts));
        if let Some(fixed) = fixed {
            parts.push(fixed);
        } else if !matches!(count, semantic_vocabulary::scalar_integer_literal!()) {
            parts.push(self.evidence(count, Direction::Upper)?);
            if right_shift {
                parts.push(self.evidence(count, Direction::Lower)?);
            } else if count_type.sign() == IntegerSign::Signed {
                let zero = ScalarTerm::integer(count_type, count_type.zero())
                    .map_err(|_| "shift count zero")?;
                parts.push(
                    self.prove_direct_subgoal(&Proposition::LessOrEqual(zero, count.clone()))?,
                );
            }
        }
        let witness = IntegerAffineWitness {
            root: value.clone(),
            target: target.clone(),
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        let form = check_integer_affine_witness(self.context, self.contiguous_axioms(), &witness)
            .map_err(|_| "the kernel refuses the shift's witness")?;
        let root_bound = if parts.len() == 1 {
            parts.pop().expect("the shift has a value bound")
        } else {
            let root = Proposition::Conjunction(
                parts.iter().map(|part| part.conclusion.clone()).collect(),
            );
            node(
                root,
                ProofRule::ConjunctionIntroduction(parts.into_iter().map(Arc::new).collect()),
            )
        };
        let image = map_integer_affine_bound(&form, &root_bound.conclusion)
            .map_err(|_| "the kernel maps no bound through the shift")?;
        Ok(node(
            image,
            ProofRule::IntegerAffineBound {
                root_bound: Arc::new(root_bound),
                witness: std::sync::Arc::new(witness),
            },
        ))
    }

    /// Maps a widening or exact cast operand's bound into the target integer type
    /// via `IntegerCastBound` when the endpoint fits.
    pub(in crate::proofs::prove) fn cast_bound(
        &mut self,
        axiom: usize,
        subject: &ScalarTerm,
        integer: IntegerType,
        expression: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let (ScalarTerm::IntegerWiden {
            source_type,
            operand,
            ..
        }
        | ScalarTerm::IntegerExactCast {
            source_type,
            operand,
            ..
        }) = expression
        else {
            return None;
        };
        let ScalarTerm::Value { id, .. } = operand.as_ref() else {
            return None;
        };
        let root = self.bound(*id, direction)?;
        let literal = source_type.exact_cast_value_to(integer, root.literal.compact()?)?;
        let conclusion = Self::oriented(
            subject,
            ScalarTerm::integer(integer, literal).ok()?,
            direction,
        );
        let witness = IntegerCastChainWitness {
            root: operand.as_ref().clone(),
            target: subject.clone(),
            definition_axioms: vec![axiom],
        };
        let chain =
            check_integer_cast_chain_witness(self.context, self.contiguous_axioms(), &witness)
                .ok()?;
        check_integer_cast_bound_conversion(&chain, &root.proof.conclusion, &conclusion).ok()?;
        Some(Bound {
            literal: literal.into(),
            proof: node(
                conclusion,
                ProofRule::IntegerCastBound {
                    root_bound: Arc::new(root.proof),
                    witness: std::sync::Arc::new(witness),
                },
            ),
        })
    }

    /// Lifts a value's integer bound to its mathematical embedding.
    pub(in crate::proofs::prove) fn value_image(
        &mut self,
        source_type: IntegerType,
        value: semantic_vocabulary::ValueId,
        term: &IntegerMathTerm,
        direction: Direction,
    ) -> Result<ProofNode, Unproven> {
        let subject = ScalarTerm::value(value, ScalarType::Integer(source_type));
        // A value's bound applies only to its declared integer type.
        let declared = self.values.scalar_type(value) == Some(ScalarType::Integer(source_type));
        let Some(bound) = declared.then(|| self.bound(value, direction)).flatten() else {
            // For types without scalar comparisons (such as addresses), ask the kernel
            // directly for the mathematical type bound.
            let endpoint = match direction {
                Direction::Lower => IntegerMathTerm::carrier_minimum(source_type),
                Direction::Upper => IntegerMathTerm::carrier_maximum(source_type),
            }
            .ok_or("the declared integer type has no endpoint in this direction")?;
            let goal = match direction {
                Direction::Lower => Proposition::IntegerMathLessOrEqual(endpoint, term.clone()),
                Direction::Upper => Proposition::IntegerMathLessOrEqual(term.clone(), endpoint),
            };
            proof_admission::decide_primitive(
                self.context,
                &goal,
                PrimitiveJudgment::IntegerCarrierBound,
            )
            .map_err(|_| "the kernel refuses this mathematical carrier bound")?;
            return Ok(primitive(goal, PrimitiveJudgment::IntegerCarrierBound));
        };
        let literal = bound
            .literal
            .scalar(source_type)
            .and_then(IntegerMathTerm::embed)
            .ok_or("the bound is outside the declared carrier")?;
        let (restated, endpoint) = match direction {
            Direction::Upper => (
                Proposition::IntegerMathLessOrEqual(term.clone(), literal),
                0,
            ),
            Direction::Lower => (
                Proposition::IntegerMathLessOrEqual(literal, term.clone()),
                1,
            ),
        };
        // Reflexive equality lets `IntegerOrderSubstitution` lift to math integers.
        let unchanged = super::super::primitive(
            Proposition::Equal(subject.clone(), subject),
            PrimitiveJudgment::ReflexiveEquality,
        );
        Ok(node(
            restated,
            ProofRule::IntegerOrderSubstitution {
                relation: Arc::new(bound.proof),
                equality: Arc::new(unchanged),
                endpoint,
            },
        ))
    }
}

impl Prover<'_> {
    /// Bounds `dividend % divisor` when `divisor`'s bounds fix it to a literal:
    /// proves `dividend % lit` and transports via `ValueEqualityTransport`.
    pub(in crate::proofs::prove) fn remainder_by_fixed_divisor(
        &mut self,
        axiom: usize,
        output: &ScalarTerm,
        expression: &ScalarTerm,
        direction: Direction,
    ) -> Option<Bound> {
        let ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        } = expression
        else {
            return None;
        };
        let (dividend, divisor) = (left.as_ref(), right.as_ref());
        let ScalarTerm::Value { id: divisor_id, .. } = divisor else {
            return None;
        };
        if !matches!(dividend, ScalarTerm::Value { .. }) || divisor == output {
            return None;
        }
        let lower = self.bound(*divisor_id, Direction::Lower)?;
        let upper = self.bound(*divisor_id, Direction::Upper)?;
        if lower.literal.compare(*scalar_type, &upper.literal) != Some(Ordering::Equal) {
            return None;
        }
        let literal = lower.literal.scalar(*scalar_type)?;
        let fixed = Arc::new(node(
            Proposition::Equal(divisor.clone(), literal.clone()),
            ProofRule::IntegerOrderAntisymmetry {
                forward: Arc::new(upper.proof),
                backward: Arc::new(lower.proof),
            },
        ));
        let target =
            ScalarTerm::exact_integer_remainder(*scalar_type, dividend.clone(), literal).ok()?;
        let witness = IntegerAffineWitness {
            root: dividend.clone(),
            target: target.clone(),
            definition_axioms: Vec::new(),
            literal_axioms: Vec::new(),
        };
        let form =
            check_integer_affine_witness(self.context, self.contiguous_axioms(), &witness).ok()?;
        let equation = Arc::new(node(
            self.axioms.get(axiom)?.clone(),
            ProofRule::SemanticAxiom { index: axiom },
        ));
        let mut best: Option<Bound> = None;
        for root_direction in [Direction::Upper, Direction::Lower] {
            let Ok(root_bound) = self.evidence(dividend, root_direction) else {
                continue;
            };
            let Ok(image) = map_integer_affine_bound(&form, &root_bound.conclusion) else {
                continue;
            };
            let found = match (&image, direction) {
                (Proposition::LessOrEqual(left, right), Direction::Upper) if left == &target => {
                    right.integer_value()
                }
                (Proposition::LessOrEqual(left, right), Direction::Lower) if right == &target => {
                    left.integer_value()
                }
                _ => None,
            };
            let Some((_, found)) = found else {
                continue;
            };
            let Ok(found_term) = ScalarTerm::integer(*scalar_type, found) else {
                continue;
            };
            let conclusion = Self::oriented(output, found_term, direction);
            let denotes = proof_admission::check_value_equality_denotation(
                self.context,
                &conclusion,
                [&equation.conclusion, &fixed.conclusion],
            );
            if denotes.as_ref() != Ok(&image) {
                continue;
            }
            let better = !best.as_ref().is_some_and(|best| {
                !matches!(
                    (
                        BoundLiteral::from(found).compare(*scalar_type, &best.literal),
                        direction
                    ),
                    (Some(Ordering::Less), Direction::Upper)
                        | (Some(Ordering::Greater), Direction::Lower)
                )
            });
            if better {
                best = Some(Bound {
                    literal: found.into(),
                    proof: node(
                        conclusion,
                        ProofRule::ValueEqualityTransport {
                            premise: Arc::new(node(
                                image,
                                ProofRule::IntegerAffineBound {
                                    root_bound: Arc::new(root_bound),
                                    witness: std::sync::Arc::new(witness.clone()),
                                },
                            )),
                            equalities: vec![Arc::clone(&equation), Arc::clone(&fixed)],
                        },
                    ),
                });
            }
        }
        best
    }

    /// Proves remainder is zero when the dividend is a polynomial multiple of
    /// the literal divisor (`AcceptedProofRule::IntegerMultipleRemainder`).
    pub(in crate::proofs::prove) fn multiple_remainder_bound(
        &mut self,
        target: &ScalarTerm,
        remainder_axiom: Option<usize>,
        direction: Direction,
    ) -> Option<Bound> {
        let (scalar_type, dividend, divisor, upper_axiom) = match remainder_axiom {
            Some(index) => match self.axioms.get(index)? {
                Proposition::Equal(
                    lhs,
                    ScalarTerm::ExactIntegerRemainder {
                        scalar_type,
                        left,
                        right,
                    },
                ) if lhs == target => (*scalar_type, left.as_ref(), right.as_ref(), index),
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
                | Proposition::ModelSpecificWritten { .. } => return None,
            },
            None => match target {
                ScalarTerm::ExactIntegerRemainder {
                    scalar_type,
                    left,
                    right,
                } => (*scalar_type, left.as_ref(), right.as_ref(), usize::MAX),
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
            },
        };
        let mut seen = vec![false; self.axioms.len()];
        let mut definition_axioms = Vec::new();
        if let Some(index) = remainder_axiom {
            seen[index] = true;
            definition_axioms.push(index);
        }
        if let ScalarTerm::Value { .. } = divisor
            && let Some(index) = self.find_axiom_before(divisor, upper_axiom)
            && matches!(
                self.axioms.get(index),
                Some(Proposition::Equal(
                    _,
                    semantic_vocabulary::scalar_integer_literal!()
                ))
            )
            && !std::mem::replace(&mut seen[index], true)
        {
            definition_axioms.push(index);
        }
        fn is_expandable_scalar(term: &ScalarTerm) -> bool {
            match term {
                ScalarTerm::Value {
                    scalar_type: ScalarType::Integer(ty),
                    ..
                }
                | ScalarTerm::Integer {
                    scalar_type: ty, ..
                } => ty.is_computational(),
                ScalarTerm::IntegerWiden {
                    source_type,
                    target_type,
                    operand,
                } => {
                    source_type.is_computational()
                        && target_type.is_computational()
                        && is_expandable_scalar(operand)
                }
                ScalarTerm::IntegerExactCast {
                    source_type,
                    target_type,
                    operand,
                } => {
                    source_type.is_computational()
                        && target_type.is_computational()
                        && is_expandable_scalar(operand)
                }
                ScalarTerm::ExactIntegerAdd {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::ExactIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::ExactIntegerMultiply {
                    scalar_type,
                    left,
                    right,
                } => {
                    scalar_type.is_computational()
                        && is_expandable_scalar(left)
                        && is_expandable_scalar(right)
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
                | ScalarTerm::ExactIntegerShiftLeft { .. }
                | ScalarTerm::ExactIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerDivide { .. }
                | ScalarTerm::ExactIntegerRemainder { .. }
                | ScalarTerm::WrappingIntegerDivide { .. }
                | ScalarTerm::WrappingIntegerRemainder { .. }
                | ScalarTerm::SaturatingIntegerDivide { .. }
                | ScalarTerm::SaturatingIntegerRemainder { .. }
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

        fn is_polynomial_math(term: &IntegerMathTerm) -> bool {
            match term {
                IntegerMathTerm::MathValue { source_type, .. } => source_type.is_computational(),
                IntegerMathTerm::IntegerLiteral(_) => true,
                IntegerMathTerm::Embed(scalar) => is_expandable_scalar(scalar),
                IntegerMathTerm::Add(left, right)
                | IntegerMathTerm::Subtract(left, right)
                | IntegerMathTerm::Multiply(left, right) => {
                    is_polynomial_math(left) && is_polynomial_math(right)
                }
                IntegerMathTerm::ShiftLeft { .. }
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..) => false,
            }
        }

        enum PendingTerm<'a> {
            Scalar(&'a ScalarTerm, usize),
            Math(&'a IntegerMathTerm, usize),
        }

        let mut seen_math_vars: Vec<(IntegerType, semantic_vocabulary::ValueId)> = Vec::new();
        let mut seen_math_facts = vec![false; self.facts.len()];
        let mut math_equalities: Vec<Proposition> = Vec::new();
        let mut pending = vec![PendingTerm::Scalar(dividend, upper_axiom)];
        while let Some(item) = pending.pop() {
            match item {
                PendingTerm::Scalar(
                    ScalarTerm::Value {
                        id,
                        scalar_type: ScalarType::Integer(ty),
                    },
                    limit,
                )
                | PendingTerm::Math(
                    IntegerMathTerm::MathValue {
                        source_type: ty,
                        value: id,
                    },
                    limit,
                ) if ty.is_computational() => {
                    let scalar = ScalarTerm::value(*id, ScalarType::Integer(*ty));
                    if let Some(index) = self.find_axiom_before(&scalar, limit)
                        && let Some(Proposition::Equal(_, rhs)) = self.axioms.get(index)
                    {
                        let expandable = matches!(
                            rhs,
                            ScalarTerm::Value { .. }
                                | semantic_vocabulary::scalar_integer_literal!()
                                | ScalarTerm::IntegerWiden { .. }
                                | ScalarTerm::IntegerExactCast { .. }
                                | ScalarTerm::ExactIntegerAdd { .. }
                                | ScalarTerm::ExactIntegerSubtract { .. }
                                | ScalarTerm::ExactIntegerMultiply { .. }
                        );
                        if expandable && !std::mem::replace(&mut seen[index], true) {
                            definition_axioms.push(index);
                            pending.push(PendingTerm::Scalar(rhs, index));
                        }
                        continue;
                    }
                    let var = (*ty, *id);
                    if seen_math_vars.contains(&var) || math_equalities.len() >= 16 {
                        continue;
                    }
                    let math_value = IntegerMathTerm::MathValue {
                        source_type: *ty,
                        value: *id,
                    };
                    let mut best: Option<(usize, &IntegerMathTerm, bool)> = None;
                    for (fact_index, fact) in self.facts.iter().enumerate() {
                        if seen_math_facts[fact_index] {
                            continue;
                        }
                        let Proposition::IntegerMathEqual(left, right) = fact.proposition() else {
                            continue;
                        };
                        let other = if left == &math_value && right != &math_value {
                            right
                        } else if right == &math_value && left != &math_value {
                            left
                        } else {
                            continue;
                        };
                        if !is_polynomial_math(other) {
                            continue;
                        }
                        let is_compound = !matches!(other, IntegerMathTerm::MathValue { .. });
                        if best.is_none() || (is_compound && !best.expect("best").2) {
                            best = Some((fact_index, other, is_compound));
                            if is_compound {
                                break;
                            }
                        }
                    }
                    if let Some((fact_index, other, _)) = best {
                        seen_math_vars.push(var);
                        seen_math_facts[fact_index] = true;
                        math_equalities.push(self.facts[fact_index].proposition().clone());
                        pending.push(PendingTerm::Math(other, limit));
                    }
                }
                PendingTerm::Scalar(
                    ScalarTerm::IntegerWiden { operand, .. }
                    | ScalarTerm::IntegerExactCast { operand, .. },
                    limit,
                ) => {
                    pending.push(PendingTerm::Scalar(operand, limit));
                }
                PendingTerm::Scalar(
                    ScalarTerm::ExactIntegerAdd { left, right, .. }
                    | ScalarTerm::ExactIntegerSubtract { left, right, .. }
                    | ScalarTerm::ExactIntegerMultiply { left, right, .. },
                    limit,
                ) => {
                    pending.push(PendingTerm::Scalar(left, limit));
                    pending.push(PendingTerm::Scalar(right, limit));
                }
                PendingTerm::Math(IntegerMathTerm::Embed(scalar), limit) => {
                    pending.push(PendingTerm::Scalar(scalar, limit));
                }
                PendingTerm::Math(
                    IntegerMathTerm::Add(left, right)
                    | IntegerMathTerm::Subtract(left, right)
                    | IntegerMathTerm::Multiply(left, right),
                    limit,
                ) => {
                    pending.push(PendingTerm::Math(left, limit));
                    pending.push(PendingTerm::Math(right, limit));
                }
                PendingTerm::Scalar(..) | PendingTerm::Math(..) => {}
            }
        }
        if definition_axioms.len() > 1 && !definition_axioms.is_sorted() {
            definition_axioms.sort_unstable();
        }
        let literal_axioms = vec![None; definition_axioms.len()];
        let witness = IntegerAffineWitness {
            root: target.clone(),
            target: target.clone(),
            definition_axioms,
            literal_axioms,
        };
        let math_premise = match math_equalities.as_slice() {
            [] => None,
            [single] => Some(single.clone()),
            many => Some(Proposition::Conjunction(many.to_vec())),
        };
        let form = check_integer_affine_witness_with_premise(
            self.context,
            self.contiguous_axioms(),
            &witness,
            math_premise.as_ref(),
        )
        .ok()?;
        let required = form.multiple_remainder_bounds()?.to_vec();
        let root_bound = match required.as_slice() {
            [] => primitive(Proposition::Truth, PrimitiveJudgment::Truth),
            [single] => self.prove(single).ok()?,
            many => {
                let parts = many
                    .iter()
                    .map(|part| self.prove(part))
                    .collect::<Result<Vec<_>, _>>()
                    .ok()?;
                node(
                    Proposition::Conjunction(many.to_vec()),
                    ProofRule::ConjunctionIntroduction(parts.into_iter().map(Arc::new).collect()),
                )
            }
        };
        let zero_literal = scalar_type.zero();
        let zero = ScalarTerm::integer(scalar_type, zero_literal).ok()?;
        let conclusion = match direction {
            Direction::Upper => Proposition::LessOrEqual(target.clone(), zero),
            Direction::Lower => Proposition::LessOrEqual(zero, target.clone()),
        };
        check_integer_affine_bound_conversion(&form, &root_bound.conclusion, &conclusion).ok()?;
        Some(Bound {
            literal: zero_literal.into(),
            proof: node(
                conclusion,
                ProofRule::IntegerAffineBound {
                    root_bound: Arc::new(root_bound),
                    witness: std::sync::Arc::new(witness),
                },
            ),
        })
    }

    pub(in crate::proofs::prove) fn multiple_remainder(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let (remainder, zero, direction) = match goal {
            Proposition::LessOrEqual(
                remainder @ ScalarTerm::ExactIntegerRemainder { .. },
                zero,
            ) => (remainder, zero, Direction::Upper),
            Proposition::LessOrEqual(
                zero,
                remainder @ ScalarTerm::ExactIntegerRemainder { .. },
            ) => (remainder, zero, Direction::Lower),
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
            | Proposition::ModelSpecificWritten { .. } => return None,
        };
        let integer = remainder.scalar_type().as_integer()?;
        let expected_zero = ScalarTerm::integer(integer, integer.zero()).ok()?;
        if zero != &expected_zero {
            return None;
        }
        self.multiple_remainder_bound(remainder, None, direction)
            .map(|bound| bound.proof)
    }

    /// Prove `dividend % d == 0` (or `0 == dividend % d`) in unbounded
    /// mathematical `Int` by collecting equality definitions and factor
    /// divisibility premises from `self.facts` (supporting `address` and
    /// computational integer carriers as well as divisor refinement
    /// `d_prem % d == 0`).
    pub(in crate::proofs::prove) fn math_remainder_zero(
        &mut self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let Proposition::IntegerMathEqual(left, right) = goal else {
            return None;
        };
        let is_zero_math = |term: &IntegerMathTerm| match term {
            IntegerMathTerm::IntegerLiteral(literal) => {
                proof_admission::big_integer_literal(*literal).is_zero()
            }
            IntegerMathTerm::MathValue { .. }
            | IntegerMathTerm::Embed(_)
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => false,
        };
        let (dividend, divisor) = match (left, right) {
            (IntegerMathTerm::Remainder(dividend, divisor), zero) if is_zero_math(zero) => {
                (dividend.as_ref(), divisor.as_ref())
            }
            (zero, IntegerMathTerm::Remainder(dividend, divisor)) if is_zero_math(zero) => {
                (dividend.as_ref(), divisor.as_ref())
            }
            _ => return None,
        };

        let closed_math_big = |term: &IntegerMathTerm| match term {
            IntegerMathTerm::IntegerLiteral(literal) => {
                Some(proof_admission::big_integer_literal(*literal))
            }
            IntegerMathTerm::Embed(scalar) => scalar.integer_big().map(|(_, value)| value),
            IntegerMathTerm::MathValue { .. }
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => None,
        };

        let mut premises: Vec<Arc<ProofNode>> = Vec::new();
        let divisor_big = if let Some(value) = closed_math_big(divisor) {
            if value.is_zero() {
                return None;
            }
            value
        } else {
            let mut resolved = None;
            for (fact_index, fact) in self.facts.iter().enumerate() {
                match fact.proposition() {
                    Proposition::IntegerMathEqual(eq_left, eq_right) => {
                        let candidate = if eq_left == divisor {
                            eq_right
                        } else if eq_right == divisor {
                            eq_left
                        } else {
                            continue;
                        };
                        if let Some(value) = closed_math_big(candidate)
                            && !value.is_zero()
                        {
                            resolved = Some((value, fact_index));
                            break;
                        }
                    }
                    Proposition::Equal(eq_left, eq_right) => {
                        let IntegerMathTerm::MathValue { source_type, value } = divisor else {
                            continue;
                        };
                        let target = ScalarTerm::value(*value, ScalarType::Integer(*source_type));
                        let candidate = if eq_left == &target {
                            eq_right
                        } else if eq_right == &target {
                            eq_left
                        } else {
                            continue;
                        };
                        if let Some((_, big)) = candidate.integer_big()
                            && !big.is_zero()
                        {
                            resolved = Some((big, fact_index));
                            break;
                        }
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
                    | Proposition::ModelSpecificWritten { .. } => {}
                }
            }
            let (value, fact_index) = resolved?;
            premises.push(self.facts[fact_index].proof_arc(&self.facts));
            value
        };

        type VarKey = (IntegerType, semantic_vocabulary::ValueId);

        fn push_math_vars(term: &IntegerMathTerm, out: &mut Vec<VarKey>) {
            match term {
                IntegerMathTerm::MathValue { source_type, value } => {
                    let key = (*source_type, *value);
                    if !out.contains(&key) {
                        out.push(key);
                    }
                }
                IntegerMathTerm::Embed(scalar) => push_scalar_vars(scalar, out),
                IntegerMathTerm::Add(left, right)
                | IntegerMathTerm::Subtract(left, right)
                | IntegerMathTerm::Multiply(left, right) => {
                    push_math_vars(left, out);
                    push_math_vars(right, out);
                }
                IntegerMathTerm::IntegerLiteral(_)
                | IntegerMathTerm::ShiftLeft { .. }
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..) => {}
            }
        }

        fn push_scalar_vars(term: &ScalarTerm, out: &mut Vec<VarKey>) {
            match term {
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(ty),
                } => {
                    let key = (*ty, *id);
                    if !out.contains(&key) {
                        out.push(key);
                    }
                }
                ScalarTerm::IntegerWiden { operand, .. }
                | ScalarTerm::IntegerExactCast { operand, .. } => push_scalar_vars(operand, out),
                ScalarTerm::ExactIntegerAdd { left, right, .. }
                | ScalarTerm::ExactIntegerSubtract { left, right, .. }
                | ScalarTerm::ExactIntegerMultiply { left, right, .. } => {
                    push_scalar_vars(left, out);
                    push_scalar_vars(right, out);
                }
                ScalarTerm::Value { .. }
                | ScalarTerm::DeclarationApplication { .. }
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
        }

        fn is_expandable_math(term: &IntegerMathTerm) -> bool {
            match term {
                IntegerMathTerm::IntegerLiteral(_) | IntegerMathTerm::MathValue { .. } => true,
                IntegerMathTerm::Embed(scalar) => is_expandable_scalar(scalar),
                IntegerMathTerm::Add(left, right)
                | IntegerMathTerm::Subtract(left, right)
                | IntegerMathTerm::Multiply(left, right) => {
                    is_expandable_math(left) && is_expandable_math(right)
                }
                IntegerMathTerm::ShiftLeft { .. }
                | IntegerMathTerm::Quotient(..)
                | IntegerMathTerm::Remainder(..) => false,
            }
        }

        fn is_expandable_scalar(term: &ScalarTerm) -> bool {
            match term {
                ScalarTerm::Value {
                    scalar_type: ScalarType::Integer(_),
                    ..
                }
                | ScalarTerm::Integer { .. }
                | ScalarTerm::WideInteger { .. } => true,
                ScalarTerm::IntegerWiden {
                    source_type,
                    target_type,
                    operand,
                } => {
                    source_type != target_type
                        && source_type.can_widen_to(*target_type)
                        && operand.scalar_type() == ScalarType::Integer(*source_type)
                        && is_expandable_scalar(operand)
                }
                ScalarTerm::IntegerExactCast {
                    source_type,
                    target_type,
                    operand,
                } => {
                    source_type != target_type
                        && source_type.can_exact_cast_to(*target_type)
                        && !source_type.can_widen_to(*target_type)
                        && operand.scalar_type() == ScalarType::Integer(*source_type)
                        && is_expandable_scalar(operand)
                }
                ScalarTerm::ExactIntegerAdd {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::ExactIntegerSubtract {
                    scalar_type,
                    left,
                    right,
                }
                | ScalarTerm::ExactIntegerMultiply {
                    scalar_type,
                    left,
                    right,
                } => {
                    left.scalar_type() == ScalarType::Integer(*scalar_type)
                        && right.scalar_type() == ScalarType::Integer(*scalar_type)
                        && is_expandable_scalar(left)
                        && is_expandable_scalar(right)
                }
                ScalarTerm::Value { .. }
                | ScalarTerm::DeclarationApplication { .. }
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
                | ScalarTerm::WrappingIntegerAdd { .. }
                | ScalarTerm::SaturatingIntegerAdd { .. }
                | ScalarTerm::WrappingIntegerSubtract { .. }
                | ScalarTerm::SaturatingIntegerSubtract { .. }
                | ScalarTerm::WrappingIntegerMultiply { .. }
                | ScalarTerm::SaturatingIntegerMultiply { .. }
                | ScalarTerm::ByteSequencePredicate { .. }
                | ScalarTerm::IeeeFloatBits { .. } => false,
            }
        }

        let mut worklist: Vec<VarKey> = Vec::new();
        push_math_vars(dividend, &mut worklist);
        let mut processed: Vec<VarKey> = Vec::new();
        let mut cursor = 0usize;
        let mut used_fact_indices: Vec<usize> = Vec::new();

        while cursor < worklist.len() && processed.len() < 64 {
            let key = worklist[cursor];
            cursor += 1;
            if processed.contains(&key) {
                continue;
            }
            processed.push(key);
            let (ty, id) = key;
            let math_var = IntegerMathTerm::MathValue {
                source_type: ty,
                value: id,
            };
            let scalar_var = ScalarTerm::value(id, ScalarType::Integer(ty));

            // 1. Check if `key` is already known divisible by a multiple of `divisor_big`.
            let mut found_divisible = None;
            for (fact_index, fact) in self.facts.iter().enumerate() {
                let prop = fact.proposition();
                let prem_div = match prop {
                    Proposition::IntegerMathEqual(left_term, right_term) => {
                        let remainder_term = if is_zero_math(right_term) {
                            left_term
                        } else if is_zero_math(left_term) {
                            right_term
                        } else {
                            continue;
                        };
                        let IntegerMathTerm::Remainder(d_term, m_term) = remainder_term else {
                            continue;
                        };
                        if d_term.as_ref() != &math_var {
                            continue;
                        }
                        closed_math_big(m_term)
                    }
                    Proposition::Equal(left_term, right_term) => {
                        let is_zero_scalar = |scalar: &ScalarTerm| {
                            scalar
                                .integer_big()
                                .is_some_and(|(_, value)| value.is_zero())
                        };
                        let remainder_term = if is_zero_scalar(right_term) {
                            left_term
                        } else if is_zero_scalar(left_term) {
                            right_term
                        } else {
                            continue;
                        };
                        let ScalarTerm::ExactIntegerRemainder {
                            scalar_type,
                            left: d_term,
                            right: m_term,
                        } = remainder_term
                        else {
                            continue;
                        };
                        if *scalar_type != ty || d_term.as_ref() != &scalar_var {
                            continue;
                        }
                        m_term.integer_big().map(|(_, value)| value)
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
                    | Proposition::ModelSpecificWritten { .. } => None,
                };
                if let Some(prem_d) = prem_div
                    && !prem_d.is_zero()
                    && prem_d
                        .div_rem(&divisor_big)
                        .is_some_and(|(_, remainder)| remainder.is_zero())
                {
                    found_divisible = Some(fact_index);
                    break;
                }
            }
            if let Some(fact_index) = found_divisible {
                if !used_fact_indices.contains(&fact_index) {
                    used_fact_indices.push(fact_index);
                    premises.push(self.facts[fact_index].proof_arc(&self.facts));
                }
                continue;
            }

            // 2. Otherwise look for an expandable equality defining `key`, preferring
            // compound arithmetic definitions or literals over bare variable aliases.
            let mut best_def: Option<(usize, bool, Vec<VarKey>)> = None;
            for (fact_index, fact) in self.facts.iter().enumerate() {
                if used_fact_indices.contains(&fact_index) {
                    continue;
                }
                match fact.proposition() {
                    Proposition::IntegerMathEqual(left_term, right_term) => {
                        let other = if left_term == &math_var && right_term != &math_var {
                            right_term
                        } else if right_term == &math_var && left_term != &math_var {
                            left_term
                        } else {
                            continue;
                        };
                        if !is_expandable_math(other) {
                            continue;
                        }
                        let mut vars = Vec::new();
                        push_math_vars(other, &mut vars);
                        if vars.contains(&key) {
                            continue;
                        }
                        let is_preferred = !matches!(other, IntegerMathTerm::MathValue { .. });
                        if best_def.is_none() || is_preferred {
                            best_def = Some((fact_index, is_preferred, vars));
                            if is_preferred {
                                break;
                            }
                        }
                    }
                    Proposition::Equal(left_term, right_term) => {
                        let other = if left_term == &scalar_var && right_term != &scalar_var {
                            right_term
                        } else if right_term == &scalar_var && left_term != &scalar_var {
                            left_term
                        } else {
                            continue;
                        };
                        if !is_expandable_scalar(other) {
                            continue;
                        }
                        let mut vars = Vec::new();
                        push_scalar_vars(other, &mut vars);
                        if vars.contains(&key) {
                            continue;
                        }
                        let is_preferred = !matches!(other, ScalarTerm::Value { .. });
                        if best_def.is_none() || is_preferred {
                            best_def = Some((fact_index, is_preferred, vars));
                            if is_preferred {
                                break;
                            }
                        }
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
                    | Proposition::ModelSpecificWritten { .. } => {}
                }
            }
            if let Some((fact_index, _, new_vars)) = best_def {
                used_fact_indices.push(fact_index);
                premises.push(self.facts[fact_index].proof_arc(&self.facts));
                for var in new_vars {
                    if !worklist.contains(&var) {
                        worklist.push(var);
                    }
                }
            }
        }

        proof_admission::check_math_remainder_zero(
            goal,
            premises.iter().map(|premise| &premise.conclusion),
        )
        .ok()?;
        Some(node(
            goal.clone(),
            ProofRule::IntegerMathRemainderZero(premises),
        ))
    }

    fn find_axiom_before(&self, subject: &ScalarTerm, upper: usize) -> Option<usize> {
        if let ScalarTerm::Value { id, .. } = subject
            && let Some(Some(equation)) = self.definitions.get(*id)
            && let Some(index) = self.facts[self.equations[*equation]].axiom
            && index < upper
            && matches!(self.axioms.get(index), Some(Proposition::Equal(lhs, _)) if lhs == subject)
        {
            return Some(index);
        }
        let end = upper.min(self.axioms.len());
        self.axioms
            .iter()
            .take(end)
            .enumerate()
            .rev()
            .find_map(|(index, axiom)| match axiom {
                Proposition::Equal(lhs, _) if lhs == subject => Some(index),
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
            })
    }
}

fn is_integer_literal_term(literal: &ScalarTerm) -> bool {
    matches!(literal, semantic_vocabulary::scalar_integer_literal!())
        || literal.integer_big().is_some()
}

fn is_literal_landing_for(term: &ScalarTerm) -> impl Fn(&Proposition) -> bool + '_ {
    move |axiom| {
        matches!(
            axiom,
            Proposition::Equal(subject, literal)
                if subject == term && is_integer_literal_term(literal)
        )
    }
}

fn build_literal_landing_table<'a>(
    axioms: crate::prove::PropositionSlice<'a>,
) -> CandidateMap<&'a ScalarTerm, usize> {
    let mut table = CandidateMap::default();
    for (axiom_index, axiom) in axioms.iter().enumerate() {
        if let Proposition::Equal(subject, literal) = axiom
            && is_integer_literal_term(literal)
            && !table.contains_key(subject)
        {
            table.insert(subject, axiom_index);
        }
    }
    table
}

fn lookup_literal_landing(
    landings: &CandidateMap<&ScalarTerm, usize>,
    axiom_count: usize,
    term: &ScalarTerm,
    before: usize,
) -> Option<usize> {
    if before == 0 || before > axiom_count {
        return None;
    }
    landings
        .get(term)
        .copied()
        .filter(|&axiom_index| axiom_index < before)
}

#[cfg(test)]
mod landing_index_tests {
    use super::*;
    use semantic_vocabulary::ValueId;

    #[test]
    fn literal_landing_table_matches_earliest_axiom_before_cutoff() {
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let val =
            |raw: u64| ScalarTerm::value(ValueId::new(raw).unwrap(), ScalarType::Integer(u64_type));
        let lit = |raw: u128| {
            ScalarTerm::integer(u64_type, semantic_vocabulary::IntegerValue::Unsigned(raw)).unwrap()
        };

        let axioms = vec![
            Proposition::Equal(val(2), val(9)),  // non-literal equation at 0
            Proposition::Equal(val(1), lit(10)), // earliest landing for v1 at 1
            Proposition::Equal(val(2), lit(20)), // earliest landing for v2 at 2
            Proposition::Equal(val(1), lit(30)), // later duplicate for v1 at 3
            Proposition::Equal(val(4), lit(40)), // landing for v4 at 4
            Proposition::Equal(val(3), val(8)),  // non-literal equation at 5
        ];
        let table = build_literal_landing_table(
            crate::proofs::prove::PropositionSlice::Contiguous(&axioms),
        );

        assert_eq!(
            lookup_literal_landing(&table, axioms.len(), &val(1), 0),
            None
        );
        assert_eq!(
            lookup_literal_landing(&table, axioms.len(), &val(1), 1),
            None
        );
        assert_eq!(
            lookup_literal_landing(&table, axioms.len(), &val(1), 2),
            Some(1)
        );
        assert_eq!(
            lookup_literal_landing(&table, axioms.len(), &val(1), 6),
            Some(1)
        );
        assert_eq!(
            lookup_literal_landing(&table, axioms.len(), &val(1), 7),
            None
        );

        assert_eq!(
            lookup_literal_landing(&table, axioms.len(), &val(2), 2),
            None
        );
        assert_eq!(
            lookup_literal_landing(&table, axioms.len(), &val(2), 3),
            Some(2)
        );
        assert_eq!(
            lookup_literal_landing(&table, axioms.len(), &val(3), 6),
            None
        );
        assert_eq!(
            lookup_literal_landing(&table, axioms.len(), &val(4), 5),
            Some(4)
        );
    }
}
