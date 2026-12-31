use std::collections::VecDeque;
use std::sync::Arc;

use proof_admission::{ProofNode, ProofRule};
use semantic_vocabulary::{
    IntegerMathTerm, Proposition, PropositionContext, ScalarTerm, ScalarType, ValueId,
};
use terminal_psi::PrimitiveJudgment;

use super::{
    DefinitionSubject, EMPTY_FACT_INDEX, EMPTY_FACT_SLOT, Fact, FactHashIndex, FactHashSlot,
    FactProp, KnownScratch, MAX_KNOWN_SCRATCH_CAPACITY, Origin, ProofCell, TransportInputs,
    ValueRows,
};

impl DefinitionSubject {
    pub(super) fn of(term: &ScalarTerm) -> Option<Self> {
        match *term {
            ScalarTerm::Value { id, .. } => Some(Self::Value(id)),
            ScalarTerm::Application {
                application,
                scalar_type,
            } => Some(Self::Application(application, scalar_type)),
            ScalarTerm::DeclarationApplication { .. }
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
}

impl TransportInputs {
    pub(crate) fn new(equations: usize) -> Self {
        Self {
            used: vec![false; equations],
            selected: Vec::new(),
            matched: false,
            pending: Vec::new(),
            special_equations: Vec::new(),
            indexed_equations: 0,
        }
    }
}

pub(super) fn needs_closed_normalization(proposition: &Proposition) -> bool {
    let is_int_lit =
        |term: &ScalarTerm| matches!(term, semantic_vocabulary::scalar_integer_literal!());
    match proposition {
        Proposition::Equal(left, right) => {
            left.scalar_type() == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                || left > right
                || (is_int_lit(left) && is_int_lit(right))
        }
        Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
            is_int_lit(left) && is_int_lit(right)
        }
        Proposition::DeclarationIdentity(_) => true,
        Proposition::Conjunction(children) => {
            children.len() < 2
                || children.iter().any(|child| {
                    matches!(
                        child,
                        Proposition::Truth | Proposition::Falsehood | Proposition::Conjunction(_)
                    ) || needs_closed_normalization(child)
                })
                || children.windows(2).any(|pair| pair[0] >= pair[1])
        }
        Proposition::Disjunction(children) => {
            children.len() < 2
                || children.iter().any(|child| {
                    matches!(
                        child,
                        Proposition::Truth | Proposition::Falsehood | Proposition::Disjunction(_)
                    ) || needs_closed_normalization(child)
                })
                || children.windows(2).any(|pair| pair[0] >= pair[1])
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            (matches!(**conclusion, Proposition::Falsehood)
                && matches!(**premise, Proposition::ScalarIeeeFloatComparison { .. }))
                || needs_closed_normalization(premise)
                || needs_closed_normalization(conclusion)
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

/// Whether `proposition` equates each term with itself and states nothing
/// else, so the kernel's reflexivity judgment proves it with no premise.
pub(super) fn holds_by_reflexivity(proposition: &Proposition) -> bool {
    let reflexive = |proposition: &Proposition| match proposition {
        Proposition::Equal(left, right) => left == right,
        Proposition::IntegerMathEqual(left, right) => left == right,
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
        | Proposition::ModelSpecificWritten { .. } => false,
    };
    match proposition {
        Proposition::Conjunction(parts) => !parts.is_empty() && parts.iter().all(reflexive),
        proposition @ Proposition::Truth
        | proposition @ Proposition::Falsehood
        | proposition @ Proposition::Atom(_)
        | proposition @ Proposition::CpuSupports(_)
        | proposition @ Proposition::Equal(..)
        | proposition @ Proposition::LessThan(..)
        | proposition @ Proposition::LessOrEqual(..)
        | proposition @ Proposition::IntegerMathEqual(..)
        | proposition @ Proposition::IntegerMathLessThan(..)
        | proposition @ Proposition::IntegerMathLessOrEqual(..)
        | proposition @ Proposition::IeeeFloatComparison { .. }
        | proposition @ Proposition::ScalarIeeeFloatComparison { .. }
        | proposition @ Proposition::StructuralCaseMembership { .. }
        | proposition @ Proposition::Disjunction(_)
        | proposition @ Proposition::Implication { .. }
        | proposition @ Proposition::ContentConservation(_)
        | proposition @ Proposition::FloatIntegerConversion(_)
        | proposition @ Proposition::IeeeFloatIntegerExact { .. }
        | proposition @ Proposition::IntegerIeeeFloatExact { .. }
        | proposition @ Proposition::DeclarationIdentity(_)
        | proposition @ Proposition::IsMere(_)
        | proposition @ Proposition::Squash(_)
        | proposition @ Proposition::Boxed(_)
        | proposition @ Proposition::Universal { .. }
        | proposition @ Proposition::PortWritten { .. }
        | proposition @ Proposition::ModelSpecificWritten { .. } => reflexive(proposition),
    }
}

/// Proves a closed constant premise (such as `10u32 < 25u32` or `25u32 < 0u32 || 0u32 < 25u32`
/// after `ValueEqualityTransport` substitutes a call argument) directly with kernel-checked
/// primitive rules so guarded postconditions flatten into usable equations and bounds.
pub(super) fn prove_closed_premise(
    context: &PropositionContext,
    proposition: &Proposition,
) -> Option<ProofNode> {
    match proposition {
        Proposition::Truth => Some(ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        }),
        Proposition::Conjunction(parts) => {
            let mut proofs = Vec::with_capacity(parts.len());
            for part in parts {
                proofs.push(Arc::new(prove_closed_premise(context, part)?));
            }
            Some(ProofNode {
                conclusion: proposition.clone(),
                rule: ProofRule::ConjunctionIntroduction(proofs),
            })
        }
        Proposition::Disjunction(parts) => {
            for (index, part) in parts.iter().enumerate() {
                if let Some(proof) = prove_closed_premise(context, part) {
                    return Some(ProofNode {
                        conclusion: proposition.clone(),
                        rule: ProofRule::DisjunctionIntroduction {
                            disjunct: Arc::new(proof),
                            index,
                        },
                    });
                }
            }
            None
        }
        Proposition::Equal(left, right) if left == right => Some(ProofNode {
            conclusion: proposition.clone(),
            rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
        }),
        Proposition::IntegerMathEqual(left, right) if left == right => Some(ProofNode {
            conclusion: proposition.clone(),
            rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
        }),
        Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::Implication { .. } => {
            let mut has_free_value = false;
            proposition.visit_value_ids(|_| has_free_value = true);
            if has_free_value {
                return None;
            }
            proof_admission::decide_primitive(
                context,
                proposition,
                PrimitiveJudgment::ClosedIntegerRelation,
            )
            .ok()
            .map(|()| ProofNode {
                conclusion: proposition.clone(),
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            })
        }
        Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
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

/// Premise rows borrow the input tree. A transport result has a shorter lifetime
/// and supplies owned propositions for its new derivation.
pub(super) fn flatten<'input, 'source>(
    proposition: &'input Proposition,
    retain: impl Fn(&'input Proposition) -> FactProp<'source> + Copy,
    origin: Origin,
    axiom: Option<usize>,
    facts: &mut Vec<Fact<'source>>,
    conjuncts: &mut Vec<usize>,
) -> usize {
    let first = conjuncts.len();
    if let Proposition::Conjunction(parts) = proposition {
        for part in parts {
            let child = flatten(
                part,
                retain,
                Origin::PendingConjunct,
                None,
                facts,
                conjuncts,
            );
            conjuncts.push(child);
        }
    }
    let parent = facts.len();
    facts.push(Fact {
        proof_cell: ProofCell::new(),
        proposition: retain(proposition),
        origin,
        axiom,
    });
    // Keep the original children-before-parent search order. Parent references
    // point forward until this batch completes; no consumer sees pending
    // origins. One scratch stack serves all conjunctions, including nesting.
    for (conjunct, child) in conjuncts.drain(first..).enumerate() {
        facts[child].origin = Origin::Conjunction { parent, conjunct };
    }
    parent
}

/// Move an already-owned proposition into `facts` without deep-cloning
/// non-conjunction results (such as normalized disjunctions or implications).
pub(super) fn flatten_owned<'source>(
    proposition: Proposition,
    origin: Origin,
    axiom: Option<usize>,
    facts: &mut Vec<Fact<'source>>,
    conjuncts: &mut Vec<usize>,
) -> usize {
    flatten_shared(Arc::new(proposition), origin, axiom, facts, conjuncts)
}

/// Push a shared derived proposition into `facts` without deep-cloning
/// non-conjunction results (such as inherited normalized disjunctions).
pub(super) fn flatten_shared<'source>(
    proposition: Arc<Proposition>,
    origin: Origin,
    axiom: Option<usize>,
    facts: &mut Vec<Fact<'source>>,
    conjuncts: &mut Vec<usize>,
) -> usize {
    if !matches!(proposition.as_ref(), Proposition::Conjunction(_)) {
        let parent = facts.len();
        facts.push(Fact {
            proof_cell: ProofCell::new(),
            proposition: FactProp::Shared(proposition),
            origin,
            axiom,
        });
        return parent;
    }
    let first = conjuncts.len();
    if let Proposition::Conjunction(parts) = proposition.as_ref() {
        for part in parts {
            let child = flatten(
                part,
                |derived| FactProp::Shared(Arc::new(derived.clone())),
                Origin::PendingConjunct,
                None,
                facts,
                conjuncts,
            );
            conjuncts.push(child);
        }
    }
    let parent = facts.len();
    facts.push(Fact {
        proof_cell: ProofCell::new(),
        proposition: FactProp::Shared(proposition),
        origin,
        axiom,
    });
    for (conjunct, child) in conjuncts.drain(first..).enumerate() {
        facts[child].origin = Origin::Conjunction { parent, conjunct };
    }
    parent
}

/// Integer equality and equality of its embeddings have the same meaning.
/// Reuse the kernel's existing equality composition/normalization rule rather
/// than treating a callee's value equality as a new definition or assumption.
pub(super) fn integer_equality(proposition: &Proposition) -> Option<Proposition> {
    let Proposition::Equal(left, right) = proposition else {
        return None;
    };
    for operand in [left, right] {
        let integer = operand.scalar_type().as_integer()?;
        if !integer.is_computational() {
            return None;
        }
    }
    let mut first = IntegerMathTerm::embed(left.clone())?;
    let mut second = IntegerMathTerm::embed(right.clone())?;
    if first > second {
        std::mem::swap(&mut first, &mut second);
    }
    Some(Proposition::IntegerMathEqual(first, second))
}

pub(crate) fn is_branch_fact(proposition: &Proposition) -> bool {
    matches!(
        proposition,
        Proposition::Equal(
            ScalarTerm::Value {
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ..
            },
            ScalarTerm::Boolean(_),
        )
    )
}

impl KnownScratch {
    pub(crate) fn reset(&mut self) {
        if self.conjuncts.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.conjuncts = Vec::new();
        } else {
            self.conjuncts.clear();
        }
        if self.pending_implications.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.pending_implications = Vec::new();
        } else {
            self.pending_implications.clear();
        }
        if self.discharged_implications.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.discharged_implications = Vec::new();
        } else {
            self.discharged_implications.clear();
        }
        if self.next_pending.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.next_pending = Vec::new();
        } else {
            self.next_pending.clear();
        }
        if self.new_implications.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.new_implications = Vec::new();
        } else {
            self.new_implications.clear();
        }
        if self.fact_hash_slots.len() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.fact_hash_slots = Vec::new();
            self.fact_hash_dirty = Vec::new();
        } else {
            for bucket in self.fact_hash_dirty.drain(..) {
                self.fact_hash_slots[bucket as usize] = EMPTY_FACT_SLOT;
            }
        }
        if self.queued.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.queued = Vec::new();
        } else {
            self.queued.clear();
        }
        if self.pending_queue.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.pending_queue = VecDeque::new();
        } else {
            self.pending_queue.clear();
        }
        if self.user_nodes.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.user_nodes = Vec::new();
        } else {
            self.user_nodes.clear();
        }
        if self.user_drain.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.user_drain = Vec::new();
        } else {
            self.user_drain.clear();
        }
        if self.undefined_ids.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.undefined_ids = Vec::new();
        } else {
            self.undefined_ids.clear();
        }
        if self.deferred_storage_aliases.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.deferred_storage_aliases = Vec::new();
        } else {
            self.deferred_storage_aliases.clear();
        }
        if self.application_equations.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.application_equations = Vec::new();
        } else {
            self.application_equations.clear();
        }
        if self.selected_applications.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.selected_applications = Vec::new();
        } else {
            self.selected_applications.clear();
        }
        if self.bool_states.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.bool_states = Vec::new();
        } else {
            self.bool_states.clear();
        }
        if self.inactive_implications.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.inactive_implications = Vec::new();
        } else {
            self.inactive_implications.clear();
        }
        if self.fast_eq_map.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.fast_eq_map = Vec::new();
        } else {
            self.fast_eq_map.clear();
        }
        if self.fast_child_equations.capacity() > MAX_KNOWN_SCRATCH_CAPACITY {
            self.fast_child_equations = Vec::new();
        } else {
            self.fast_child_equations.clear();
        }
    }
}

impl<'scratch> FactHashIndex<'scratch> {
    pub(super) fn reset_for(
        slots: &'scratch mut Vec<FactHashSlot>,
        dirty: &'scratch mut Vec<u32>,
        count: usize,
    ) -> Self {
        for bucket in dirty.drain(..) {
            slots[bucket as usize] = EMPTY_FACT_SLOT;
        }
        let needed = count.saturating_mul(2).next_power_of_two().max(16);
        if slots.len() < needed {
            slots.resize(needed, EMPTY_FACT_SLOT);
        }
        Self {
            slots,
            dirty,
            len: 0,
        }
    }

    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(16);
        let old = std::mem::replace(self.slots, vec![EMPTY_FACT_SLOT; new_cap]);
        self.dirty.clear();
        let mask = new_cap - 1;
        for entry in old {
            if entry.index == EMPTY_FACT_INDEX {
                continue;
            }
            let mut slot = entry.hash as usize & mask;
            while self.slots[slot].index != EMPTY_FACT_INDEX {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] = entry;
            self.dirty.push(slot as u32);
        }
    }

    pub(super) fn insert_if_absent(&mut self, hash: u64, value: usize) {
        let index = u32::try_from(value).expect("fact table exceeds u32::MAX entries");
        assert_ne!(index, EMPTY_FACT_INDEX, "fact index collided with sentinel");
        if (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        while self.slots[slot].index != EMPTY_FACT_INDEX {
            if self.slots[slot].hash == hash {
                return;
            }
            slot = (slot + 1) & mask;
        }
        self.slots[slot] = FactHashSlot { hash, index };
        self.dirty.push(slot as u32);
        self.len += 1;
    }

    pub(super) fn get(&self, hash: u64) -> Option<usize> {
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            let entry = self.slots[slot];
            if entry.index == EMPTY_FACT_INDEX {
                return None;
            }
            if entry.hash == hash {
                return Some(entry.index as usize);
            }
            slot = (slot + 1) & mask;
        }
    }
}

#[inline]
pub(super) fn hash_scalar_term(term: &ScalarTerm) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(term)
}

/// Returns true when assigning `subject -> definition` in `defined` would form
/// a directed cycle through existing definitions (including any canonical
/// `StructuralRead -> Value` equations in `equations`).
pub(super) fn would_create_cycle(
    facts: &[Fact<'_>],
    equations: &[usize],
    defined: &ValueRows<Option<usize>>,
    subject: ValueId,
    definition: &ScalarTerm,
) -> bool {
    let mut pending_values = Vec::new();
    let mut visited_values = Vec::new();
    let mut pending_terms: Vec<&ScalarTerm> = vec![definition];
    while let Some(term) = pending_terms.pop() {
        term.visit_terms(|subterm| match subterm {
            ScalarTerm::Value { id, .. } => pending_values.push(*id),
            ScalarTerm::StructuralRead { .. } => {
                for &eq_fact in equations {
                    if let Proposition::Equal(lhs, rhs) = facts[eq_fact].proposition()
                        && lhs == subterm
                    {
                        rhs.visit_value_ids(|value| {
                            pending_values.push(value);
                            true
                        });
                    }
                }
            }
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
        });
        while let Some(value) = pending_values.pop() {
            if value == subject {
                return true;
            }
            if visited_values.contains(&value) {
                continue;
            }
            visited_values.push(value);
            if let Some(Some(eq_index)) = defined.get(value)
                && let Proposition::Equal(_, rhs) = facts[equations[*eq_index]].proposition()
            {
                pending_terms.push(rhs);
            }
        }
    }
    false
}

/// Returns true when registering `subject (StructuralRead) -> target_value`
/// could form a substitution cycle through `defined` or `equations`.
pub(super) fn structural_read_would_create_cycle(
    facts: &[Fact<'_>],
    equations: &[usize],
    defined: &ValueRows<Option<usize>>,
    subject: &ScalarTerm,
    target_value: ValueId,
) -> bool {
    let mut subject_mentions_target = false;
    subject.visit_value_ids(|id| {
        if id == target_value {
            subject_mentions_target = true;
            return false;
        }
        true
    });
    if subject_mentions_target {
        return true;
    }
    if !matches!(defined.get(target_value), Some(Some(_))) {
        return false;
    }
    let mut pending_values = vec![target_value];
    let mut visited_values = Vec::new();
    let mut pending_apps = Vec::new();
    let mut visited_apps = Vec::new();
    while let Some(value) = pending_values.pop() {
        if visited_values.contains(&value) {
            continue;
        }
        visited_values.push(value);
        if let Some(Some(eq_index)) = defined.get(value)
            && let Proposition::Equal(_, rhs) = facts[equations[*eq_index]].proposition()
        {
            let mut reaches_subject = false;
            rhs.visit_terms(|term| {
                if term == subject {
                    reaches_subject = true;
                } else if let ScalarTerm::Value { id, .. } = term {
                    pending_values.push(*id);
                } else if let ScalarTerm::Application {
                    application,
                    scalar_type,
                } = term
                {
                    pending_apps.push((*application, *scalar_type));
                }
            });
            if reaches_subject {
                return true;
            }
        }
        while let Some(app_key) = pending_apps.pop() {
            if visited_apps.contains(&app_key) {
                continue;
            }
            visited_apps.push(app_key);
            for &eq_fact in equations {
                if let Proposition::Equal(
                    ScalarTerm::Application {
                        application,
                        scalar_type,
                    },
                    rhs,
                ) = facts[eq_fact].proposition()
                    && (*application, *scalar_type) == app_key
                {
                    let mut reaches_subject = false;
                    rhs.visit_terms(|term| {
                        if term == subject {
                            reaches_subject = true;
                        } else if let ScalarTerm::Value { id, .. } = term {
                            pending_values.push(*id);
                        } else if let ScalarTerm::Application {
                            application,
                            scalar_type,
                        } = term
                        {
                            pending_apps.push((*application, *scalar_type));
                        }
                    });
                    if reaches_subject {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Returns true when substituting `subject -> definition` would lead back to
/// `subject` through the value definitions and the application equations
/// already selected.
pub(super) fn application_would_create_cycle(
    facts: &[Fact<'_>],
    equations: &[usize],
    defined: &ValueRows<Option<usize>>,
    selected: &[(DefinitionSubject, usize)],
    subject: DefinitionSubject,
    definition: &ScalarTerm,
) -> bool {
    let mut pending = Vec::new();
    let mut visited = Vec::new();
    definition.visit_terms(|term| pending.extend(DefinitionSubject::of(term)));
    while let Some(next) = pending.pop() {
        if next == subject {
            return true;
        }
        if visited.contains(&next) {
            continue;
        }
        visited.push(next);
        let fact = match next {
            DefinitionSubject::Value(value) => defined
                .get(value)
                .copied()
                .flatten()
                .map(|equation| equations[equation]),
            DefinitionSubject::Application(..) => selected
                .iter()
                .find(|(application, _)| *application == next)
                .map(|(_, fact)| *fact),
        };
        if let Some(fact) = fact
            && let Proposition::Equal(_, rhs) = facts[fact].proposition()
        {
            rhs.visit_terms(|term| pending.extend(DefinitionSubject::of(term)));
        }
    }
    false
}
