// Collects dominating hypotheses, compacts proof-node premise indices, verifies obligations with the kernel, and derives closed contract/theorem proofs.

use super::goals::concrete;
use super::knowledge_index::{extra_observation_axioms, formed_observation_axioms, unproved};
use super::substitution::knowledge_proposition;
use super::{Evidence, refusal};
use crate::ProofSearchActivity;
use crate::control_flow::graph::Graph;
use crate::proofs::prove;
use arena::IdTable;
use proof_admission::{
    AcceptedFact, EvidenceRoute, Obligation, ObligationClass, ProofEvidenceEnvelope,
    ProofSystemMarker, verify_obligation,
};
use semantic_vocabulary::{
    EvidenceIdentity, MachineId, ObligationId, Proposition, PropositionContext, ScalarType, ValueId,
};
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, Refusal, RefusalReason,
    UnprovedCause,
};

/// The knowledge available where an obligation sits, split as the kernel
/// takes it: assumptions and semantic axioms, with their rows.
#[derive(Clone)]
pub(crate) struct Hypotheses<Assumption = Proposition, Axiom = Proposition> {
    pub(crate) assumption_rows: Vec<KnowledgeId>, // Aligned 1:1 with assumptions; source KnowledgeIds for evidence/sealing.
    pub(crate) axiom_rows: Vec<KnowledgeId>, // Aligned 1:1 with axioms; source KnowledgeIds for evidence/sealing.
    pub(crate) assumptions: Vec<Assumption>, // Ambient assumptions passed to prover/kernel.
    pub(crate) axioms: Vec<Axiom>, // Graph semantic axioms (operation/defining-call equations); observation bounds append dynamically.
}

/// Zero-clone view of borrowed graph axioms plus any dynamic observation bounds
/// appended for the goal (`extra` is empty in the common case).
pub(crate) struct BorrowedAxioms<'a> {
    base: &'a [&'a Proposition],
    extra: Vec<Proposition>,
}

impl<'a> BorrowedAxioms<'a> {
    #[inline]
    pub(crate) fn slice(&self) -> prove::PropositionSlice<'_> {
        if self.extra.is_empty() {
            prove::PropositionSlice::Borrowed(self.base)
        } else {
            prove::PropositionSlice::BorrowedPlus(self.base, &self.extra)
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.base.len() + self.extra.len()
    }

    #[inline]
    pub(crate) fn extra(&self) -> &[Proposition] {
        &self.extra
    }
}

impl<Assumption> Hypotheses<Assumption, &Proposition> {
    pub(crate) fn axioms_for(&self, formed_goal: &Proposition) -> BorrowedAxioms<'_> {
        BorrowedAxioms {
            base: self.axioms.as_slice(),
            extra: extra_observation_axioms(formed_goal),
        }
    }
}

pub(crate) fn hypotheses(
    graph: &Graph,
    tables: &MachineTables,
    id: MachineId,
    obligation: ObligationId,
    point: ProgramPoint,
) -> Checked<Hypotheses> {
    let mut assumption_rows = Vec::new();
    let mut axiom_rows = Vec::new();
    let mut assumptions = Vec::new();
    let mut axioms = Vec::new();
    for (row, knowledge_row) in tables.knowledge.iter() {
        if !graph.dominates(knowledge_row.available_from, point)? {
            continue;
        }
        let proposition = knowledge_proposition(tables, row).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Obligation(obligation),
                "knowledge row has no proposition",
            )
        })?;
        concrete(tables, id, Construct::Obligation(obligation), &proposition)?;
        if super::knowledge_index::definition(tables, knowledge_row, &[]).0 {
            axiom_rows.push(row);
            axioms.push(proposition);
        } else {
            assumption_rows.push(row);
            assumptions.push(proposition);
        }
    }
    Ok(Hypotheses {
        assumption_rows,
        axiom_rows,
        assumptions,
        axioms,
    })
}

const EMPTY_SLOT: u32 = u32::MAX;

struct PtrMap<V> {
    entries: Vec<(usize, V)>, // Dense (node_ptr_addr, value) pairs indexed by slots.
    slots: Vec<u32>, // Power-of-two open-addressed table (EMPTY_SLOT when vacant); resized at >=70% load.
}

impl<V> Default for PtrMap<V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: Vec::new(),
        }
    }
}

impl<V> PtrMap<V> {
    fn clear(&mut self) {
        self.entries.clear();
        self.slots.fill(EMPTY_SLOT);
    }

    fn hash_key(key: usize) -> usize {
        use std::hash::BuildHasher;
        let hash = arena::BuildIndexHasher.hash_one(key);
        // Linear probing masks off the high bits. Fold them back in because
        // aligned proof-node addresses share low bits even after multiplying.
        (hash ^ (hash >> 32)) as usize
    }

    fn grow(&mut self) {
        let target = if self.slots.is_empty() {
            8
        } else {
            self.slots.len() * 2
        };
        let mut next = vec![EMPTY_SLOT; target];
        let mask = target - 1;
        for (index, (key, _)) in self.entries.iter().enumerate() {
            let entry_slot = u32::try_from(index).expect("pointer map exceeded u32 limit");
            assert!(entry_slot != EMPTY_SLOT, "pointer map exceeded u32 limit");
            let mut slot = Self::hash_key(*key) & mask;
            while next[slot] != EMPTY_SLOT {
                slot = (slot + 1) & mask;
            }
            next[slot] = entry_slot;
        }
        self.slots = next;
    }

    fn get(&self, key: &usize) -> Option<&V> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_key(*key) & mask;
        loop {
            let entry_slot = self.slots[slot];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let index = entry_slot as usize;
            if self.entries[index].0 == *key {
                return Some(&self.entries[index].1);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(&mut self, key: usize, value: V) {
        if self.slots.is_empty() || (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_key(key) & mask;
        loop {
            let entry_slot = self.slots[slot];
            if entry_slot == EMPTY_SLOT {
                let index = self.entries.len();
                let next_slot = u32::try_from(index).expect("pointer map exceeded u32 limit");
                assert!(next_slot != EMPTY_SLOT, "pointer map exceeded u32 limit");
                self.entries.push((key, value));
                self.slots[slot] = next_slot;
                return;
            }
            let index = entry_slot as usize;
            if self.entries[index].0 == key {
                self.entries[index].1 = value;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }
}

/// Collect every ambient assumption index (`< ambient_count`) and graph axiom
/// index (`< graph_axiom_count`) referenced by `node`. Returns `false` if a
/// rule with non-standard indexing is present so the caller keeps the full
/// hypotheses intact.
#[inline(always)]
fn mark_bit(bits: &mut [u64], index: usize) {
    bits[index >> 6] |= 1u64 << (index & 63);
}

#[inline]
fn extract_set_bits(bits: &[u64], out: &mut Vec<usize>) {
    out.clear();
    for (word_index, &word) in bits.iter().enumerate() {
        let mut active = word;
        let base = word_index << 6;
        while active != 0 {
            let bit = active.trailing_zeros() as usize;
            out.push(base + bit);
            active &= active - 1;
        }
    }
}

fn collect_referenced_indices(
    node: &terminal_psi::ProofNode,
    ambient_count: usize,
    graph_axiom_count: usize,
    assumption_bits: &mut [u64],
    axiom_bits: &mut [u64],
    seen: &mut PtrMap<bool>,
) -> bool {
    use terminal_psi::ProofRule;
    let node_address = node as *const terminal_psi::ProofNode as usize;
    if let Some(&ok) = seen.get(&node_address) {
        return ok;
    }
    let visit = |child: &terminal_psi::ProofNode,
                 assumption_bits: &mut [u64],
                 axiom_bits: &mut [u64],
                 seen: &mut PtrMap<bool>| {
        collect_referenced_indices(
            child,
            ambient_count,
            graph_axiom_count,
            assumption_bits,
            axiom_bits,
            seen,
        )
    };
    let ok = match &node.rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_) => true,
        ProofRule::Assumption { index } => {
            if *index < ambient_count {
                mark_bit(assumption_bits, *index);
            }
            true
        }
        ProofRule::SemanticAxiom { index } => {
            if *index < graph_axiom_count {
                mark_bit(axiom_bits, *index);
            }
            true
        }
        ProofRule::FloatIntegerConversion { premise, computed } => {
            visit(premise, assumption_bits, axiom_bits, seen)
                && !computed.as_deref().is_some_and(|computed_node| {
                    !visit(computed_node, assumption_bits, axiom_bits, seen)
                })
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            visit(premise, assumption_bits, axiom_bits, seen)
                && equalities
                    .iter()
                    .all(|equality| visit(equality, assumption_bits, axiom_bits, seen))
        }
        ProofRule::PredicateDenotation { premise }
        | ProofRule::ConjunctionElimination {
            conjunction: premise,
            ..
        }
        | ProofRule::DisjunctionIntroduction {
            disjunct: premise, ..
        }
        | ProofRule::ImplicationIntroduction { body: premise }
        | ProofRule::EqualitySymmetry { equality: premise }
        | ProofRule::IntegerOrderWeakening { relation: premise }
        | ProofRule::IntegerOrderDiscreteness { relation: premise }
        | ProofRule::IntegerMathOrderTranslation {
            relation: premise, ..
        }
        | ProofRule::IntegerPowerOfTwoOrder { order: premise } => {
            visit(premise, assumption_bits, axiom_bits, seen)
        }
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes) => nodes
            .iter()
            .all(|sub_node| visit(sub_node, assumption_bits, axiom_bits, seen)),
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            visit(disjunction, assumption_bits, axiom_bits, seen)
                && branches
                    .iter()
                    .all(|branch| visit(branch, assumption_bits, axiom_bits, seen))
        }
        ProofRule::ImplicationElimination {
            implication: first,
            premise: second,
        }
        | ProofRule::EqualityTransitivity {
            left_equals_middle: first,
            middle_equals_right: second,
        }
        | ProofRule::IntegerMultiplyOrder {
            nonnegative: first,
            relation: second,
        }
        | ProofRule::IntegerOrderAntisymmetry {
            forward: first,
            backward: second,
        }
        | ProofRule::IntegerSubtractOrder {
            difference: first,
            positive: second,
        }
        | ProofRule::IntegerAddOrder {
            sum: first,
            positive: second,
        }
        | ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: first,
            middle_less_or_equal_right: second,
        }
        | ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: first,
            middle_to_right: second,
        }
        | ProofRule::IntegerOrderSubstitution {
            relation: first,
            equality: second,
            ..
        } => {
            visit(first, assumption_bits, axiom_bits, seen)
                && visit(second, assumption_bits, axiom_bits, seen)
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            visit(smaller, assumption_bits, axiom_bits, seen)
                && visit(larger, assumption_bits, axiom_bits, seen)
                && visit(order, assumption_bits, axiom_bits, seen)
        }
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => {
            for &axiom_index in &witness.definition_axioms {
                if axiom_index < graph_axiom_count {
                    mark_bit(axiom_bits, axiom_index);
                }
            }
            for axiom_index in witness.literal_axioms.iter().flatten().copied() {
                if axiom_index < graph_axiom_count {
                    mark_bit(axiom_bits, axiom_index);
                }
            }
            visit(root_bound, assumption_bits, axiom_bits, seen)
        }
        ProofRule::IntegerExactAddDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        }
        | ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => {
            if *definition_axiom < graph_axiom_count {
                mark_bit(axiom_bits, *definition_axiom);
            }
            visit(left_bound, assumption_bits, axiom_bits, seen)
                && visit(right_bound, assumption_bits, axiom_bits, seen)
        }
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => {
            for &axiom_index in &witness.definition_axioms {
                if axiom_index < graph_axiom_count {
                    mark_bit(axiom_bits, axiom_index);
                }
            }
            visit(root_bound, assumption_bits, axiom_bits, seen)
        }
        ProofRule::IntegerMathRemainderZero(premises) => premises
            .iter()
            .all(|premise| visit(premise, assumption_bits, axiom_bits, seen)),
        ProofRule::IntegerCorrelatedForbiddenRoots { .. } => false,
    };
    seen.insert(node_address, ok);
    ok
}

type RemappedProofNodes = PtrMap<(
    std::sync::Arc<terminal_psi::ProofNode>,
    std::sync::Arc<terminal_psi::ProofNode>,
)>;

#[allow(clippy::too_many_arguments)]
fn remap_shared_proof_node(
    child: &mut std::sync::Arc<terminal_psi::ProofNode>,
    old_ambient: usize,
    old_graph_axioms: usize,
    new_ambient: usize,
    new_graph_axioms: usize,
    assumption_remap: &[usize],
    axiom_remap: &[usize],
    remapped: &mut RemappedProofNodes,
) {
    // A unique child has no other incoming edge to remap. Its conclusion
    // can stay in place, including any large predicate it owns.
    if let Some(node) = std::sync::Arc::get_mut(child) {
        remap_proof_indices(
            node,
            old_ambient,
            old_graph_axioms,
            new_ambient,
            new_graph_axioms,
            assumption_remap,
            axiom_remap,
            remapped,
        );
        return;
    }
    // Preserve shared `Arc<ProofNode>` DAGs across every reference to one
    // subproof rather than cloning each reference independently. Keep the
    // original `Arc` alive in `remapped` until traversal ends so freed
    // addresses cannot collide with later allocations.
    let child_address = std::sync::Arc::as_ptr(child) as usize;
    if let Some((_, existing)) = remapped.get(&child_address) {
        *child = existing.clone();
    } else {
        let original = std::sync::Arc::clone(child);
        let mut inner = (**child).clone();
        remap_proof_indices(
            &mut inner,
            old_ambient,
            old_graph_axioms,
            new_ambient,
            new_graph_axioms,
            assumption_remap,
            axiom_remap,
            remapped,
        );
        let replacement = std::sync::Arc::new(inner);
        remapped.insert(child_address, (original, replacement.clone()));
        *child = replacement;
    }
}

#[allow(clippy::too_many_arguments)]
fn remap_proof_indices(
    node: &mut terminal_psi::ProofNode,
    old_ambient: usize,
    old_graph_axioms: usize,
    new_ambient: usize,
    new_graph_axioms: usize,
    assumption_remap: &[usize],
    axiom_remap: &[usize],
    remapped: &mut RemappedProofNodes,
) {
    use terminal_psi::ProofRule;
    let map_assumption = |index: &mut usize| {
        if *index < old_ambient {
            let mapped = assumption_remap[*index];
            debug_assert_ne!(mapped, usize::MAX);
            *index = mapped;
        } else {
            *index = new_ambient + (*index - old_ambient);
        }
    };
    let map_axiom = |index: &mut usize| {
        if *index < old_graph_axioms {
            let mapped = axiom_remap[*index];
            debug_assert_ne!(mapped, usize::MAX);
            *index = mapped;
        } else {
            *index = new_graph_axioms + (*index - old_graph_axioms);
        }
    };
    let mut remap = |child: &mut std::sync::Arc<terminal_psi::ProofNode>| {
        remap_shared_proof_node(
            child,
            old_ambient,
            old_graph_axioms,
            new_ambient,
            new_graph_axioms,
            assumption_remap,
            axiom_remap,
            remapped,
        );
    };
    match &mut node.rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_)
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {}
        ProofRule::Assumption { index } => map_assumption(index),
        ProofRule::SemanticAxiom { index } => map_axiom(index),
        ProofRule::FloatIntegerConversion { premise, computed } => {
            remap(premise);
            if let Some(computed_node) = computed {
                remap(computed_node);
            }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            remap(premise);
            for equality in equalities {
                remap(equality);
            }
        }
        ProofRule::PredicateDenotation { premise }
        | ProofRule::ConjunctionElimination {
            conjunction: premise,
            ..
        }
        | ProofRule::DisjunctionIntroduction {
            disjunct: premise, ..
        }
        | ProofRule::ImplicationIntroduction { body: premise }
        | ProofRule::EqualitySymmetry { equality: premise }
        | ProofRule::IntegerOrderWeakening { relation: premise }
        | ProofRule::IntegerOrderDiscreteness { relation: premise }
        | ProofRule::IntegerMathOrderTranslation {
            relation: premise, ..
        }
        | ProofRule::IntegerPowerOfTwoOrder { order: premise } => remap(premise),
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes)
        | ProofRule::IntegerMathRemainderZero(nodes) => {
            for sub_node in nodes {
                remap(sub_node);
            }
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            remap(disjunction);
            for branch in branches {
                remap(branch);
            }
        }
        ProofRule::ImplicationElimination {
            implication: first,
            premise: second,
        }
        | ProofRule::EqualityTransitivity {
            left_equals_middle: first,
            middle_equals_right: second,
        }
        | ProofRule::IntegerMultiplyOrder {
            nonnegative: first,
            relation: second,
        }
        | ProofRule::IntegerOrderAntisymmetry {
            forward: first,
            backward: second,
        }
        | ProofRule::IntegerSubtractOrder {
            difference: first,
            positive: second,
        }
        | ProofRule::IntegerAddOrder {
            sum: first,
            positive: second,
        }
        | ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: first,
            middle_less_or_equal_right: second,
        }
        | ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: first,
            middle_to_right: second,
        }
        | ProofRule::IntegerOrderSubstitution {
            relation: first,
            equality: second,
            ..
        } => {
            remap(first);
            remap(second);
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            remap(smaller);
            remap(larger);
            remap(order);
        }
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => {
            let witness = std::sync::Arc::make_mut(witness);
            for axiom_index in &mut witness.definition_axioms {
                map_axiom(axiom_index);
            }
            for axiom_index in witness.literal_axioms.iter_mut().flatten() {
                map_axiom(axiom_index);
            }
            remap(root_bound);
        }
        ProofRule::IntegerExactAddDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        }
        | ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => {
            map_axiom(definition_axiom);
            remap(left_bound);
            remap(right_bound);
        }
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => {
            let witness = std::sync::Arc::make_mut(witness);
            for axiom_index in &mut witness.definition_axioms {
                map_axiom(axiom_index);
            }
            remap(root_bound);
        }
    }
}

fn retain_sorted_indices<T>(items: &mut Vec<T>, kept: &[usize]) {
    let mut keep = kept.iter().copied().peekable();
    let mut index = 0usize;
    items.retain(|_| {
        let keep_this = keep.peek().copied() == Some(index);
        if keep_this {
            keep.next();
        }
        index += 1;
        keep_this
    });
}

enum InlineBitset {
    Inline([u64; 8], usize),
    Heap(Vec<u64>),
}

impl InlineBitset {
    #[inline]
    fn new(bit_count: usize) -> Self {
        let words = bit_count.div_ceil(64);
        if words <= 8 {
            Self::Inline([0; 8], words)
        } else {
            Self::Heap(vec![0; words])
        }
    }

    #[inline]
    fn as_slice(&self) -> &[u64] {
        match self {
            Self::Inline(buf, len) => &buf[..*len],
            Self::Heap(vec) => vec.as_slice(),
        }
    }

    #[inline]
    fn as_mut_slice(&mut self) -> &mut [u64] {
        match self {
            Self::Inline(buf, len) => &mut buf[..*len],
            Self::Heap(vec) => vec.as_mut_slice(),
        }
    }
}

enum InlineRemap {
    Small([usize; 16]),
    Heap(Vec<usize>),
}

impl InlineRemap {
    #[inline]
    fn new(len: usize) -> Self {
        if len <= 16 {
            Self::Small([usize::MAX; 16])
        } else {
            Self::Heap(vec![usize::MAX; len])
        }
    }

    #[inline]
    fn as_slice(&self) -> &[usize] {
        match self {
            Self::Small(buf) => buf.as_slice(),
            Self::Heap(vec) => vec.as_slice(),
        }
    }

    #[inline]
    fn as_mut_slice(&mut self) -> &mut [usize] {
        match self {
            Self::Small(buf) => buf.as_mut_slice(),
            Self::Heap(vec) => vec.as_mut_slice(),
        }
    }
}

fn compact_proof_indices_in_place(
    old_ambient: usize,
    old_graph_axioms: usize,
    proof: &mut terminal_psi::ProofNode,
) -> Option<(Vec<usize>, Vec<usize>)> {
    if old_ambient == 0 && old_graph_axioms == 0 {
        return None;
    }
    // 5-cycle leaf-proof fast path: skips InlineBitset, InlineRemap, PtrMap,
    // and RemappedProofNodes entirely for single-node primitive/assumption/axiom leaves.
    match &mut proof.rule {
        terminal_psi::ProofRule::Primitive(_)
        | terminal_psi::ProofRule::IntegerFloatExact
        | terminal_psi::ProofRule::StructuralCaseExhaustion => {
            return Some((Vec::new(), Vec::new()));
        }
        terminal_psi::ProofRule::Assumption { index } => {
            if *index < old_ambient {
                if old_ambient == 1 && old_graph_axioms == 0 {
                    return None;
                }
                let kept = *index;
                *index = 0;
                return Some((vec![kept], Vec::new()));
            }
            *index -= old_ambient;
            return Some((Vec::new(), Vec::new()));
        }
        terminal_psi::ProofRule::SemanticAxiom { index } => {
            if *index < old_graph_axioms {
                if old_ambient == 0 && old_graph_axioms == 1 {
                    return None;
                }
                let kept = *index;
                *index = 0;
                return Some((Vec::new(), vec![kept]));
            }
            *index -= old_graph_axioms;
            return Some((Vec::new(), Vec::new()));
        }
        terminal_psi::ProofRule::IntegerCorrelatedForbiddenRoots { .. }
        | terminal_psi::ProofRule::FloatIntegerConversion { .. }
        | terminal_psi::ProofRule::ValueEqualityTransport { .. }
        | terminal_psi::ProofRule::PredicateDenotation { .. }
        | terminal_psi::ProofRule::ConjunctionElimination { .. }
        | terminal_psi::ProofRule::DisjunctionIntroduction { .. }
        | terminal_psi::ProofRule::ImplicationIntroduction { .. }
        | terminal_psi::ProofRule::EqualitySymmetry { .. }
        | terminal_psi::ProofRule::IntegerOrderWeakening { .. }
        | terminal_psi::ProofRule::IntegerOrderDiscreteness { .. }
        | terminal_psi::ProofRule::IntegerMathOrderTranslation { .. }
        | terminal_psi::ProofRule::IntegerPowerOfTwoOrder { .. }
        | terminal_psi::ProofRule::ConjunctionIntroduction(..)
        | terminal_psi::ProofRule::IeeeFloatOrderChain(..)
        | terminal_psi::ProofRule::FloatMeaningNormalization(..)
        | terminal_psi::ProofRule::IntegerMathRemainderZero(..)
        | terminal_psi::ProofRule::DisjunctionElimination { .. }
        | terminal_psi::ProofRule::ImplicationElimination { .. }
        | terminal_psi::ProofRule::EqualityTransitivity { .. }
        | terminal_psi::ProofRule::IntegerMultiplyOrder { .. }
        | terminal_psi::ProofRule::IntegerOrderAntisymmetry { .. }
        | terminal_psi::ProofRule::IntegerSubtractOrder { .. }
        | terminal_psi::ProofRule::IntegerAddOrder { .. }
        | terminal_psi::ProofRule::IntegerLessOrEqualTransitivity { .. }
        | terminal_psi::ProofRule::IntegerStrictOrderTransitivity { .. }
        | terminal_psi::ProofRule::IntegerOrderSubstitution { .. }
        | terminal_psi::ProofRule::IntegerSubtractAntitone { .. }
        | terminal_psi::ProofRule::IntegerAffineBound { .. }
        | terminal_psi::ProofRule::IntegerExactAddDefinitionBound { .. }
        | terminal_psi::ProofRule::IntegerExactSubtractDefinitionBound { .. }
        | terminal_psi::ProofRule::IntegerCastBound { .. } => {}
    }
    let mut assumption_bits = InlineBitset::new(old_ambient);
    let mut axiom_bits = InlineBitset::new(old_graph_axioms);
    let mut seen = PtrMap::default();
    if !collect_referenced_indices(
        proof,
        old_ambient,
        old_graph_axioms,
        assumption_bits.as_mut_slice(),
        axiom_bits.as_mut_slice(),
        &mut seen,
    ) {
        return None;
    }
    let kept_assumption_count: usize = assumption_bits
        .as_slice()
        .iter()
        .map(|word| word.count_ones() as usize)
        .sum();
    let kept_axiom_count: usize = axiom_bits
        .as_slice()
        .iter()
        .map(|word| word.count_ones() as usize)
        .sum();
    if kept_assumption_count == old_ambient && kept_axiom_count == old_graph_axioms {
        return None;
    }
    let mut kept_assumptions = Vec::with_capacity(kept_assumption_count);
    extract_set_bits(assumption_bits.as_slice(), &mut kept_assumptions);
    let mut kept_axioms = Vec::with_capacity(kept_axiom_count);
    extract_set_bits(axiom_bits.as_slice(), &mut kept_axioms);

    let mut assumption_remap = InlineRemap::new(old_ambient);
    let assumption_remap_slice = assumption_remap.as_mut_slice();
    for (new_idx, &old_idx) in kept_assumptions.iter().enumerate() {
        assumption_remap_slice[old_idx] = new_idx;
    }
    let mut axiom_remap = InlineRemap::new(old_graph_axioms);
    let axiom_remap_slice = axiom_remap.as_mut_slice();
    for (new_idx, &old_idx) in kept_axioms.iter().enumerate() {
        axiom_remap_slice[old_idx] = new_idx;
    }
    let mut remapped = RemappedProofNodes::default();
    remap_proof_indices(
        proof,
        old_ambient,
        old_graph_axioms,
        kept_assumptions.len(),
        kept_axioms.len(),
        assumption_remap.as_slice(),
        axiom_remap.as_slice(),
        &mut remapped,
    );
    Some((kept_assumptions, kept_axioms))
}

/// Inspect `proof_evidence` read-only first and clone + remap it ONLY when
/// compaction actually drops at least one unused assumption or axiom.
fn compact_proof_evidence_if_smaller(
    old_ambient: usize,
    old_graph_axioms: usize,
    proof_evidence: &ProofEvidenceEnvelope,
) -> Option<(Vec<usize>, Vec<usize>, ProofEvidenceEnvelope)> {
    if old_ambient == 0 && old_graph_axioms == 0 {
        return None;
    }
    match &proof_evidence.proof.rule {
        terminal_psi::ProofRule::Primitive(_)
        | terminal_psi::ProofRule::IntegerFloatExact
        | terminal_psi::ProofRule::StructuralCaseExhaustion => {
            return Some((Vec::new(), Vec::new(), proof_evidence.clone()));
        }
        terminal_psi::ProofRule::Assumption { index } => {
            if *index < old_ambient {
                if old_ambient == 1 && old_graph_axioms == 0 {
                    return None;
                }
                let mut cloned = proof_evidence.clone();
                cloned.proof.rule = terminal_psi::ProofRule::Assumption { index: 0 };
                return Some((vec![*index], Vec::new(), cloned));
            }
            let mut cloned = proof_evidence.clone();
            cloned.proof.rule = terminal_psi::ProofRule::Assumption {
                index: *index - old_ambient,
            };
            return Some((Vec::new(), Vec::new(), cloned));
        }
        terminal_psi::ProofRule::SemanticAxiom { index } => {
            if *index < old_graph_axioms {
                if old_ambient == 0 && old_graph_axioms == 1 {
                    return None;
                }
                let mut cloned = proof_evidence.clone();
                cloned.proof.rule = terminal_psi::ProofRule::SemanticAxiom { index: 0 };
                return Some((Vec::new(), vec![*index], cloned));
            }
            let mut cloned = proof_evidence.clone();
            cloned.proof.rule = terminal_psi::ProofRule::SemanticAxiom {
                index: *index - old_graph_axioms,
            };
            return Some((Vec::new(), Vec::new(), cloned));
        }
        terminal_psi::ProofRule::IntegerCorrelatedForbiddenRoots { .. }
        | terminal_psi::ProofRule::FloatIntegerConversion { .. }
        | terminal_psi::ProofRule::ValueEqualityTransport { .. }
        | terminal_psi::ProofRule::PredicateDenotation { .. }
        | terminal_psi::ProofRule::ConjunctionElimination { .. }
        | terminal_psi::ProofRule::DisjunctionIntroduction { .. }
        | terminal_psi::ProofRule::ImplicationIntroduction { .. }
        | terminal_psi::ProofRule::EqualitySymmetry { .. }
        | terminal_psi::ProofRule::IntegerOrderWeakening { .. }
        | terminal_psi::ProofRule::IntegerOrderDiscreteness { .. }
        | terminal_psi::ProofRule::IntegerMathOrderTranslation { .. }
        | terminal_psi::ProofRule::IntegerPowerOfTwoOrder { .. }
        | terminal_psi::ProofRule::ConjunctionIntroduction(..)
        | terminal_psi::ProofRule::IeeeFloatOrderChain(..)
        | terminal_psi::ProofRule::FloatMeaningNormalization(..)
        | terminal_psi::ProofRule::IntegerMathRemainderZero(..)
        | terminal_psi::ProofRule::DisjunctionElimination { .. }
        | terminal_psi::ProofRule::ImplicationElimination { .. }
        | terminal_psi::ProofRule::EqualityTransitivity { .. }
        | terminal_psi::ProofRule::IntegerMultiplyOrder { .. }
        | terminal_psi::ProofRule::IntegerOrderAntisymmetry { .. }
        | terminal_psi::ProofRule::IntegerSubtractOrder { .. }
        | terminal_psi::ProofRule::IntegerAddOrder { .. }
        | terminal_psi::ProofRule::IntegerLessOrEqualTransitivity { .. }
        | terminal_psi::ProofRule::IntegerStrictOrderTransitivity { .. }
        | terminal_psi::ProofRule::IntegerOrderSubstitution { .. }
        | terminal_psi::ProofRule::IntegerSubtractAntitone { .. }
        | terminal_psi::ProofRule::IntegerAffineBound { .. }
        | terminal_psi::ProofRule::IntegerExactAddDefinitionBound { .. }
        | terminal_psi::ProofRule::IntegerExactSubtractDefinitionBound { .. }
        | terminal_psi::ProofRule::IntegerCastBound { .. } => {}
    }
    let mut assumption_bits = InlineBitset::new(old_ambient);
    let mut axiom_bits = InlineBitset::new(old_graph_axioms);
    let mut seen = PtrMap::default();
    if !collect_referenced_indices(
        &proof_evidence.proof,
        old_ambient,
        old_graph_axioms,
        assumption_bits.as_mut_slice(),
        axiom_bits.as_mut_slice(),
        &mut seen,
    ) {
        return None;
    }
    let kept_assumption_count: usize = assumption_bits
        .as_slice()
        .iter()
        .map(|word| word.count_ones() as usize)
        .sum();
    let kept_axiom_count: usize = axiom_bits
        .as_slice()
        .iter()
        .map(|word| word.count_ones() as usize)
        .sum();
    if kept_assumption_count == old_ambient && kept_axiom_count == old_graph_axioms {
        return None;
    }
    let mut kept_assumptions = Vec::with_capacity(kept_assumption_count);
    extract_set_bits(assumption_bits.as_slice(), &mut kept_assumptions);
    let mut kept_axioms = Vec::with_capacity(kept_axiom_count);
    extract_set_bits(axiom_bits.as_slice(), &mut kept_axioms);

    let mut assumption_remap = InlineRemap::new(old_ambient);
    let assumption_remap_slice = assumption_remap.as_mut_slice();
    for (new_idx, &old_idx) in kept_assumptions.iter().enumerate() {
        assumption_remap_slice[old_idx] = new_idx;
    }
    let mut axiom_remap = InlineRemap::new(old_graph_axioms);
    let axiom_remap_slice = axiom_remap.as_mut_slice();
    for (new_idx, &old_idx) in kept_axioms.iter().enumerate() {
        axiom_remap_slice[old_idx] = new_idx;
    }
    let mut cloned = proof_evidence.clone();
    let mut remapped = RemappedProofNodes::default();
    remap_proof_indices(
        &mut cloned.proof,
        old_ambient,
        old_graph_axioms,
        kept_assumptions.len(),
        kept_axioms.len(),
        assumption_remap.as_slice(),
        axiom_remap.as_slice(),
        &mut remapped,
    );
    Some((kept_assumptions, kept_axioms, cloned))
}

/// Keep the premise rows cited by this proof evidence and renumber their
/// references in place before resolving knowledge rows to propositions.
pub(super) fn compact_premise_rows<'a>(
    proof_evidence: &mut ProofEvidenceEnvelope,
    assumption_rows: &'a [KnowledgeId],
    axiom_rows: &'a [KnowledgeId],
) -> (
    std::borrow::Cow<'a, [KnowledgeId]>,
    std::borrow::Cow<'a, [KnowledgeId]>,
) {
    let old_ambient = assumption_rows.len();
    let old_graph_axioms = axiom_rows.len();
    let Some((kept_assumptions, kept_axioms)) =
        compact_proof_indices_in_place(old_ambient, old_graph_axioms, &mut proof_evidence.proof)
    else {
        return (
            std::borrow::Cow::Borrowed(assumption_rows),
            std::borrow::Cow::Borrowed(axiom_rows),
        );
    };
    let kept_assumption_rows = kept_assumptions
        .iter()
        .map(|&assumption_index| assumption_rows[assumption_index])
        .collect();
    let kept_axiom_rows = kept_axioms
        .iter()
        .map(|&axiom_index| axiom_rows[axiom_index])
        .collect();
    (
        std::borrow::Cow::Owned(kept_assumption_rows),
        std::borrow::Cow::Owned(kept_axiom_rows),
    )
}

/// Keep the premises cited by this proof evidence and renumber their references.
pub(super) fn compact_premises<Assumption, Axiom>(
    proof_evidence: &mut ProofEvidenceEnvelope,
    assumptions: &mut Vec<Assumption>,
    axioms: &mut Vec<Axiom>,
) -> Option<(Vec<usize>, Vec<usize>)> {
    let old_ambient = assumptions.len();
    let old_graph_axioms = axioms.len();
    let (kept_assumptions, kept_axioms) =
        compact_proof_indices_in_place(old_ambient, old_graph_axioms, &mut proof_evidence.proof)?;
    retain_sorted_indices(assumptions, &kept_assumptions);
    retain_sorted_indices(axioms, &kept_axioms);
    Some((kept_assumptions, kept_axioms))
}

fn compact_for_verification<Assumption, Axiom>(
    hypotheses: &mut Hypotheses<Assumption, Axiom>,
    proof_evidence: &mut ProofEvidenceEnvelope,
) {
    if let Some((assumptions, axioms)) = compact_premises(
        proof_evidence,
        &mut hypotheses.assumptions,
        &mut hypotheses.axioms,
    ) {
        retain_sorted_indices(&mut hypotheses.assumption_rows, &assumptions);
        retain_sorted_indices(&mut hypotheses.axiom_rows, &axioms);
    }
}

/// Untrusted per-machine optimization hints recorded by `optimization::apply_closure`
/// for Pass 2 certificate grafting. Every remapped proof MUST still pass
/// independent `proof_admission` kernel verification against Pass 2's live
/// dominating rows (or type-checked live-premise resolution for Pass 1
/// `VerifiedGoalTable` entries).
#[derive(Debug, Clone, Default)]
pub(crate) struct PassOneOptHints {
    /// Sorted, deduplicated functional `(old_value, new_value)` scalar
    /// substitutions applied by CopyProp / GVN (for example `v12 -> v5`).
    pub(crate) value_substitutions: Box<[(ValueId, ValueId)]>,
    /// Sorted, deduplicated pure `ProofCheckElision` boolean rewrites
    /// (for example `!(a < b) -> b <= a`, `x == false -> !x`, `x <= x -> true`).
    pub(crate) elided_booleans: Box<[ElidedBooleanHint]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ElidedBooleanHint {
    pub(crate) result: ValueId,
    pub(crate) kind: ElidedBooleanKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ElidedBooleanKind {
    NegatedLessThan {
        negated_comparison: ValueId,
        left: ValueId,
        right: ValueId,
    },
    NegatedLessOrEqual {
        negated_comparison: ValueId,
        left: ValueId,
        right: ValueId,
    },
    EqualFalseToNot {
        operand: ValueId,
    },
    Constant(bool),
}

#[inline]
pub(super) fn lookup_value_substitution(
    substitutions: &[(ValueId, ValueId)],
    value_id: ValueId,
) -> Option<ValueId> {
    if substitutions.is_empty() {
        return None;
    }
    if substitutions.len() <= 8 {
        substitutions
            .iter()
            .find_map(|&(old_value, new_value)| (old_value == value_id).then_some(new_value))
    } else {
        substitutions
            .binary_search_by_key(&value_id, |&(old_value, _)| old_value)
            .ok()
            .map(|position| substitutions[position].1)
    }
}

#[inline]
fn is_elided_boolean_hint(elided_booleans: &[ElidedBooleanHint], value_id: ValueId) -> bool {
    if elided_booleans.is_empty() {
        return false;
    }
    if elided_booleans.len() <= 8 {
        elided_booleans.iter().any(|hint| hint.result == value_id)
    } else {
        elided_booleans
            .binary_search_by_key(&value_id, |hint| hint.result)
            .is_ok()
    }
}

/// Filters candidate `(old_value, new_value)` substitutions against `values`,
/// keeping only distinct, non-rigid scalar values with identical `ScalarType`.
pub(super) fn filter_type_checked_substitutions(
    raw_substitutions: &[(ValueId, ValueId)],
    values: &terminal_check_tables::MachineValues,
) -> Vec<(ValueId, ValueId)> {
    let mut filtered = Vec::with_capacity(raw_substitutions.len());
    for &(old_value, new_value) in raw_substitutions {
        if old_value == new_value {
            continue;
        }
        let (Some(old_row), Some(new_row)) = (values.get(old_value), values.get(new_value)) else {
            continue;
        };
        if old_row.rigid.is_none()
            && new_row.rigid.is_none()
            && old_row.scalar_type == new_row.scalar_type
        {
            filtered.push((old_value, new_value));
        }
    }
    if filtered.len() > 1 && !filtered.is_sorted_by_key(|&(old_value, _)| old_value) {
        filtered.sort_unstable_by_key(|&(old_value, _)| old_value);
    }
    filtered
}

/// Returns `true` when `proposition` consists solely of scalar / logical forms
/// whose free `ValueId`s can be uniformly alpha-renamed across matching
/// `ScalarType`s without consulting declaration or binder metadata.
pub(super) fn proposition_supports_scalar_alpha_substitution(proposition: &Proposition) -> bool {
    let mut stack = vec![proposition];
    while let Some(current) = stack.pop() {
        match current {
            Proposition::Truth
            | Proposition::Falsehood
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
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
            Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                stack.extend(parts.iter());
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                stack.push(premise.as_ref());
                stack.push(conclusion.as_ref());
            }
            Proposition::Atom(_)
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. } => return false,
        }
    }
    true
}

fn collect_substituted_scalar_types_in_term(
    term: &semantic_vocabulary::ScalarTerm,
    substitutions: &[(ValueId, ValueId)],
    required_checks: &mut Vec<(ValueId, ValueId, semantic_vocabulary::ScalarType)>,
) {
    use semantic_vocabulary::ScalarTerm;
    let mut stack = vec![term];
    while let Some(current) = stack.pop() {
        match current {
            ScalarTerm::Value { id, scalar_type } => {
                if let Some(new_value) = lookup_value_substitution(substitutions, *id) {
                    let check = (*id, new_value, *scalar_type);
                    if !required_checks.contains(&check) {
                        required_checks.push(check);
                    }
                }
            }
            semantic_vocabulary::scalar_term_unary_operand!(operand) => {
                stack.push(operand.as_ref());
            }
            semantic_vocabulary::scalar_term_binary_operands!(left, right) => {
                stack.push(left.as_ref());
                stack.push(right.as_ref());
            }
            ScalarTerm::DeclarationApplication { arguments, .. } => {
                stack.extend(arguments.iter());
            }
            ScalarTerm::StructuralRead { path, .. } => {
                for segment in path {
                    if let semantic_vocabulary::ScalarReadProjection::Index(index) = segment {
                        stack.push(index.as_ref());
                    }
                }
            }
            semantic_vocabulary::scalar_term_non_value_leaf_pattern!() => {}
        }
    }
}

fn collect_substituted_scalar_types_in_math(
    term: &semantic_vocabulary::IntegerMathTerm,
    substitutions: &[(ValueId, ValueId)],
    required_checks: &mut Vec<(ValueId, ValueId, semantic_vocabulary::ScalarType)>,
) {
    use semantic_vocabulary::IntegerMathTerm;
    let mut stack = vec![term];
    while let Some(current) = stack.pop() {
        match current {
            IntegerMathTerm::IntegerLiteral(_) => {}
            IntegerMathTerm::MathValue { source_type, value } => {
                if let Some(new_value) = lookup_value_substitution(substitutions, *value) {
                    let check = (
                        *value,
                        new_value,
                        semantic_vocabulary::ScalarType::Integer(*source_type),
                    );
                    if !required_checks.contains(&check) {
                        required_checks.push(check);
                    }
                }
            }
            IntegerMathTerm::Embed(scalar) => {
                collect_substituted_scalar_types_in_term(scalar, substitutions, required_checks);
            }
            IntegerMathTerm::Add(left, right)
            | IntegerMathTerm::Subtract(left, right)
            | IntegerMathTerm::Multiply(left, right)
            | IntegerMathTerm::Quotient(left, right)
            | IntegerMathTerm::Remainder(left, right)
            | IntegerMathTerm::ShiftLeft {
                value: left,
                count: right,
            } => {
                stack.push(left.as_ref());
                stack.push(right.as_ref());
            }
        }
    }
}

/// Remaps `proposition` using `substitutions` only when every node supports
/// pure scalar alpha-substitution, appending every exercised
/// `(old_value, new_value, expected_scalar_type)` check to `required_checks`.
pub(super) fn remap_scalar_proposition_collecting_types(
    proposition: &Proposition,
    substitutions: &[(ValueId, ValueId)],
    required_checks: &mut Vec<(ValueId, ValueId, semantic_vocabulary::ScalarType)>,
) -> Option<Proposition> {
    if !proposition_supports_scalar_alpha_substitution(proposition) {
        return None;
    }
    if !proposition.any_value_id(|id| lookup_value_substitution(substitutions, id).is_some()) {
        return Some(proposition.clone());
    }
    let mut stack = vec![proposition];
    while let Some(current) = stack.pop() {
        match current {
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. } => {}
            Proposition::Equal(left, right)
            | Proposition::LessThan(left, right)
            | Proposition::LessOrEqual(left, right)
            | Proposition::ScalarIeeeFloatComparison { left, right, .. }
            | Proposition::PortWritten {
                port: left,
                byte: right,
            }
            | Proposition::ModelSpecificWritten {
                index: left,
                value: right,
            } => {
                collect_substituted_scalar_types_in_term(left, substitutions, required_checks);
                collect_substituted_scalar_types_in_term(right, substitutions, required_checks);
            }
            Proposition::IeeeFloatIntegerExact { source, .. }
            | Proposition::IntegerIeeeFloatExact { source, .. } => {
                collect_substituted_scalar_types_in_term(source, substitutions, required_checks);
            }
            Proposition::IntegerMathEqual(left, right)
            | Proposition::IntegerMathLessThan(left, right)
            | Proposition::IntegerMathLessOrEqual(left, right) => {
                collect_substituted_scalar_types_in_math(left, substitutions, required_checks);
                collect_substituted_scalar_types_in_math(right, substitutions, required_checks);
            }
            Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                stack.extend(parts.iter());
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                stack.push(premise.as_ref());
                stack.push(conclusion.as_ref());
            }
            Proposition::Atom(_)
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. } => return None,
        }
    }
    proposition
        .clone()
        .remapped_value_ids(|id| lookup_value_substitution(substitutions, id).unwrap_or(id))
        .ok()
}

pub(super) fn remap_proposition_with_subst<'a>(
    proposition: &'a Proposition,
    substitutions: &[(ValueId, ValueId)],
) -> Option<std::borrow::Cow<'a, Proposition>> {
    if substitutions.is_empty()
        || !proposition.any_value_id(|id| lookup_value_substitution(substitutions, id).is_some())
    {
        return Some(std::borrow::Cow::Borrowed(proposition));
    }
    proposition
        .clone()
        .remapped_value_ids(|id| lookup_value_substitution(substitutions, id).unwrap_or(id))
        .ok()
        .map(std::borrow::Cow::Owned)
}

fn remap_math_term_with_subst(
    term: &std::sync::Arc<semantic_vocabulary::IntegerMathTerm>,
    substitutions: &[(ValueId, ValueId)],
) -> std::sync::Arc<semantic_vocabulary::IntegerMathTerm> {
    use semantic_vocabulary::IntegerMathTerm;
    if substitutions.is_empty() {
        return std::sync::Arc::clone(term);
    }
    fn remap_owned(term: &mut IntegerMathTerm, substitutions: &[(ValueId, ValueId)]) {
        let mut stack = vec![term];
        while let Some(current) = stack.pop() {
            match current {
                IntegerMathTerm::IntegerLiteral(_) => {}
                IntegerMathTerm::MathValue { value, .. } => {
                    if let Some(new_value) = lookup_value_substitution(substitutions, *value) {
                        *value = new_value;
                    }
                }
                IntegerMathTerm::Embed(scalar) => {
                    scalar.remap_value_ids(|id| {
                        lookup_value_substitution(substitutions, id).unwrap_or(id)
                    });
                }
                IntegerMathTerm::Add(left, right)
                | IntegerMathTerm::Subtract(left, right)
                | IntegerMathTerm::Multiply(left, right)
                | IntegerMathTerm::Quotient(left, right)
                | IntegerMathTerm::Remainder(left, right)
                | IntegerMathTerm::ShiftLeft {
                    value: left,
                    count: right,
                } => {
                    stack.push(right.as_mut());
                    stack.push(left.as_mut());
                }
            }
        }
    }
    let mut cloned = (**term).clone();
    remap_owned(&mut cloned, substitutions);
    std::sync::Arc::new(cloned)
}

/// Returns `(subject_id, rhs_term, subject_on_left)` when `proposition` is a
/// scalar value definition `Value(id) == rhs` (or symmetric `rhs == Value(id)`).
fn extract_value_definition(
    proposition: &Proposition,
    target_value: ValueId,
) -> Option<(&semantic_vocabulary::ScalarTerm, bool)> {
    use semantic_vocabulary::ScalarTerm;
    let Proposition::Equal(left, right) = proposition else {
        return None;
    };
    if matches!(left, ScalarTerm::Value { id, .. } if *id == target_value) {
        Some((right, true))
    } else if matches!(right, ScalarTerm::Value { id, .. } if *id == target_value) {
        Some((left, false))
    } else {
        None
    }
}

/// Returns the first `ValueId` defined on either side of `Equal(Value(id), _)`.
fn extract_defined_value_id(proposition: &Proposition) -> Option<ValueId> {
    use semantic_vocabulary::ScalarTerm;
    let Proposition::Equal(left, right) = proposition else {
        return None;
    };
    if let ScalarTerm::Value { id, .. } = left {
        Some(*id)
    } else if let ScalarTerm::Value { id, .. } = right {
        Some(*id)
    } else {
        None
    }
}

/// A folded comparison can replace the entire negation/comparison chain.
/// Check the live definition against the goal before building a fresh
/// one-step transport. The hint alone cannot justify missing equalities.
fn live_comparison_proves_goal(
    premise: &Proposition,
    subject: ValueId,
    definition: &Proposition,
    goal: &Proposition,
) -> bool {
    use semantic_vocabulary::ScalarTerm;
    if !matches!(GraftContext::extract_boolean_equality(premise),
        Some((ScalarTerm::Value { id, .. }, true)) if *id == subject)
    {
        return false;
    }
    let Some((rhs, _)) = extract_value_definition(definition, subject) else {
        return false;
    };
    matches!((rhs, goal),
        (ScalarTerm::IntegerLessOrEqual { left, right, .. }, Proposition::LessOrEqual(goal_left, goal_right))
        | (ScalarTerm::IntegerLessThan { left, right, .. }, Proposition::LessThan(goal_left, goal_right))
        if left.as_ref() == goal_left && right.as_ref() == goal_right)
}

fn orient_value_definition_node(
    node: std::sync::Arc<terminal_psi::ProofNode>,
    subject_on_left: bool,
) -> std::sync::Arc<terminal_psi::ProofNode> {
    if subject_on_left {
        return node;
    }
    let Proposition::Equal(left, right) = &node.conclusion else {
        return node;
    };
    std::sync::Arc::new(terminal_psi::ProofNode {
        conclusion: Proposition::Equal(right.clone(), left.clone()),
        rule: terminal_psi::ProofRule::EqualitySymmetry { equality: node },
    })
}

pub(super) struct GraftedProof {
    pub(super) assumptions: Vec<Proposition>,
    pub(super) assumption_rows: Vec<KnowledgeId>,
    pub(super) axioms: Vec<Proposition>,
    pub(super) axiom_rows: Vec<KnowledgeId>,
    pub(super) proof_evidence: ProofEvidenceEnvelope,
}

const GRAFT_SENTINEL_THRESHOLD: usize = usize::MAX / 2;

struct GraftContext<'a> {
    old_assumptions: &'a [Proposition],
    old_axioms: &'a [Proposition],
    live_axioms: &'a [&'a Proposition],
    substitutions: &'a [(ValueId, ValueId)],
    elided_booleans: &'a [ElidedBooleanHint],
    assumption_bucket: &'a super::goals::HypothesisRows<'a, &'a Proposition>,
    axiom_bucket: &'a super::goals::HypothesisRows<'a, &'a Proposition>,
    used_assumptions: Vec<usize>,
    used_axioms: Vec<usize>,
    has_bound_assumptions: bool,
    has_observation_axioms: bool,
    memo: PtrMap<std::sync::Arc<terminal_psi::ProofNode>>,
}

impl<'a> GraftContext<'a> {
    fn intern_assumption(&mut self, live_position: usize) -> usize {
        if let Some(existing) = self
            .used_assumptions
            .iter()
            .position(|&position| position == live_position)
        {
            return existing;
        }
        let next = self.used_assumptions.len();
        self.used_assumptions.push(live_position);
        next
    }

    fn intern_axiom(&mut self, live_position: usize) -> usize {
        if let Some(existing) = self
            .used_axioms
            .iter()
            .position(|&position| position == live_position)
        {
            return existing;
        }
        let next = self.used_axioms.len();
        self.used_axioms.push(live_position);
        next
    }

    fn find_live_assumption(&self, proposition: &Proposition) -> Option<usize> {
        use std::hash::BuildHasher;
        let hash = arena::BuildIndexHasher.hash_one(proposition) | 1;
        self.assumption_bucket.position(proposition, hash)
    }

    fn find_live_axiom(&self, proposition: &Proposition) -> Option<usize> {
        use std::hash::BuildHasher;
        let hash = arena::BuildIndexHasher.hash_one(proposition) | 1;
        self.axiom_bucket.position(proposition, hash)
    }

    fn extract_boolean_equality(
        proposition: &Proposition,
    ) -> Option<(&semantic_vocabulary::ScalarTerm, bool)> {
        match proposition {
            Proposition::Equal(term, semantic_vocabulary::ScalarTerm::Boolean(value))
            | Proposition::Equal(semantic_vocabulary::ScalarTerm::Boolean(value), term) => {
                Some((term, *value))
            }
            // The prover normalizes `v == false` to `Implication(v == true, Falsehood)`
            // before passing it as a `ValueEqualityTransport` premise.
            Proposition::Implication {
                premise,
                conclusion,
            } if matches!(**conclusion, Proposition::Falsehood) => {
                if let Proposition::Equal(term, semantic_vocabulary::ScalarTerm::Boolean(value))
                | Proposition::Equal(semantic_vocabulary::ScalarTerm::Boolean(value), term) =
                    premise.as_ref()
                {
                    Some((term, !*value))
                } else {
                    None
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

    fn find_live_boolean_assumption(
        &self,
        term: &semantic_vocabulary::ScalarTerm,
        polarity: bool,
    ) -> Option<(Proposition, usize)> {
        let direct = Proposition::Equal(
            term.clone(),
            semantic_vocabulary::ScalarTerm::Boolean(polarity),
        );
        if let Some(position) = self.find_live_assumption(&direct) {
            return Some((direct, position));
        }
        if !polarity {
            let negated = Proposition::Implication {
                premise: Box::new(Proposition::Equal(
                    term.clone(),
                    semantic_vocabulary::ScalarTerm::Boolean(true),
                )),
                conclusion: Box::new(Proposition::Falsehood),
            };
            if let Some(position) = self.find_live_assumption(&negated) {
                return Some((negated, position));
            }
        }
        None
    }

    fn unwrap_boolean_rhs<Meta>(
        rhs: &semantic_vocabulary::ScalarTerm,
        polarity: bool,
        mut find_const: impl FnMut(ValueId) -> Option<(bool, Meta)>,
    ) -> Option<(&semantic_vocabulary::ScalarTerm, bool, Option<Meta>)> {
        use semantic_vocabulary::ScalarTerm;
        if let ScalarTerm::BooleanNot { operand } = rhs {
            return Some((operand.as_ref(), !polarity, None));
        }
        if let ScalarTerm::BooleanEqual { left, right } = rhs {
            if let (inner, ScalarTerm::Boolean(constant)) | (ScalarTerm::Boolean(constant), inner) =
                (left.as_ref(), right.as_ref())
            {
                return Some((inner, polarity == *constant, None));
            }
            if let ScalarTerm::Value { id: const_id, .. } = right.as_ref()
                && let Some((constant, meta)) = find_const(*const_id)
            {
                return Some((left.as_ref(), polarity == constant, Some(meta)));
            }
            if let ScalarTerm::Value { id: const_id, .. } = left.as_ref()
                && let Some((constant, meta)) = find_const(*const_id)
            {
                return Some((right.as_ref(), polarity == constant, Some(meta)));
            }
        }
        None
    }

    /// When a branch polarity flip kept a protected Boolean value `v` alive
    /// (with live axiom `v == !u` or `v == (u == c)`) while replacing the
    /// branch assumption `v == b` with `u == b'`, synthesize the one-step
    /// `ValueEqualityTransport` proof for `v == b` from live Pass 2 premises.
    fn synthesize_boolean_polarity_leaf(
        &mut self,
        target: &Proposition,
    ) -> Option<terminal_psi::ProofNode> {
        use semantic_vocabulary::ScalarTerm;
        use terminal_psi::{ProofNode, ProofRule};
        let (target_term, target_bool) = Self::extract_boolean_equality(target)?;
        if !matches!(target_term, ScalarTerm::Value { .. }) {
            return None;
        }
        let find_const_axiom = |value_id: ValueId| -> Option<(bool, usize)> {
            self.live_axioms
                .iter()
                .enumerate()
                .find_map(|(pos, axiom)| {
                    let (term, boolean_value) = Self::extract_boolean_equality(axiom)?;
                    matches!(term, ScalarTerm::Value { id, .. } if *id == value_id)
                        .then_some((boolean_value, pos))
                })
        };
        let mut current = target_term.clone();
        let mut expected_bool = target_bool;
        let mut collected_axioms: Vec<usize> = Vec::new();
        for _ in 0..8 {
            let ScalarTerm::Value {
                id: current_value, ..
            } = current
            else {
                break;
            };
            let mut stepped = false;
            for (axiom_position, &axiom) in self.live_axioms.iter().enumerate() {
                let Proposition::Equal(left, right) = axiom else {
                    continue;
                };
                let rhs = if matches!(left, ScalarTerm::Value { id, .. } if *id == current_value) {
                    right
                } else if matches!(right, ScalarTerm::Value { id, .. } if *id == current_value) {
                    left
                } else {
                    continue;
                };
                let Some((inner_term, next_bool, const_axiom_pos)) =
                    Self::unwrap_boolean_rhs(rhs, expected_bool, find_const_axiom)
                else {
                    continue;
                };
                collected_axioms.push(axiom_position);
                if let Some(const_pos) = const_axiom_pos {
                    collected_axioms.push(const_pos);
                }
                current = inner_term.clone();
                expected_bool = next_bool;
                stepped = true;
                break;
            }
            if !stepped {
                break;
            }
            if let Some((live_premise, live_assumption_pos)) =
                self.find_live_boolean_assumption(&current, expected_bool)
            {
                let premise_index = self.intern_assumption(live_assumption_pos);
                let mut equalities = Vec::with_capacity(collected_axioms.len());
                for axiom_position in collected_axioms {
                    let axiom_index = self.intern_axiom(axiom_position);
                    equalities.push(std::sync::Arc::new(ProofNode {
                        conclusion: (*self.live_axioms[axiom_position]).clone(),
                        rule: ProofRule::SemanticAxiom { index: axiom_index },
                    }));
                }
                return Some(ProofNode {
                    conclusion: target.clone(),
                    rule: ProofRule::ValueEqualityTransport {
                        premise: std::sync::Arc::new(ProofNode {
                            conclusion: live_premise,
                            rule: ProofRule::Assumption {
                                index: premise_index,
                            },
                        }),
                        equalities,
                    },
                });
            }
        }
        None
    }

    fn find_live_definition_axiom_node(
        &mut self,
        value_id: ValueId,
    ) -> Option<std::sync::Arc<terminal_psi::ProofNode>> {
        use semantic_vocabulary::ScalarTerm;
        use terminal_psi::{ProofNode, ProofRule};
        for (axiom_position, &axiom) in self.live_axioms.iter().enumerate() {
            let Some((rhs, subject_on_left)) = extract_value_definition(axiom, value_id) else {
                continue;
            };
            if matches!(
                rhs,
                ScalarTerm::IntegerLessThan { .. }
                    | ScalarTerm::IntegerLessOrEqual { .. }
                    | ScalarTerm::IntegerEqual { .. }
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::BooleanEqual { .. }
                    | ScalarTerm::Boolean(_)
            ) {
                let axiom_index = self.intern_axiom(axiom_position);
                let node = std::sync::Arc::new(ProofNode {
                    conclusion: axiom.clone(),
                    rule: ProofRule::SemanticAxiom { index: axiom_index },
                });
                return Some(orient_value_definition_node(node, subject_on_left));
            }
        }
        None
    }

    /// Collects live Pass 2 `ValueEqualityTransport` equalities justifying
    /// `old_value == new_value` (either a direct live equality or two live
    /// definitions with the exact same RHS).
    fn collect_live_value_equality_bridge(
        &mut self,
        old_value: ValueId,
        new_value: ValueId,
    ) -> Option<Vec<std::sync::Arc<terminal_psi::ProofNode>>> {
        use semantic_vocabulary::ScalarTerm;
        use terminal_psi::{ProofNode, ProofRule};
        let mut old_defs: Vec<(usize, &ScalarTerm, bool)> = Vec::new();
        let mut new_defs: Vec<(usize, &ScalarTerm, bool)> = Vec::new();
        for (axiom_position, &axiom) in self.live_axioms.iter().enumerate() {
            if let Some((rhs, subject_on_left)) = extract_value_definition(axiom, old_value) {
                if matches!(rhs, ScalarTerm::Value { id, .. } if *id == new_value) {
                    let index = self.intern_axiom(axiom_position);
                    let node = std::sync::Arc::new(ProofNode {
                        conclusion: axiom.clone(),
                        rule: ProofRule::SemanticAxiom { index },
                    });
                    return Some(vec![orient_value_definition_node(node, subject_on_left)]);
                }
                old_defs.push((axiom_position, rhs, subject_on_left));
            }
            if let Some((rhs, subject_on_left)) = extract_value_definition(axiom, new_value) {
                if matches!(rhs, ScalarTerm::Value { id, .. } if *id == old_value) {
                    let index = self.intern_axiom(axiom_position);
                    let node = std::sync::Arc::new(ProofNode {
                        conclusion: axiom.clone(),
                        rule: ProofRule::SemanticAxiom { index },
                    });
                    return Some(vec![orient_value_definition_node(node, subject_on_left)]);
                }
                new_defs.push((axiom_position, rhs, subject_on_left));
            }
        }
        for &(old_pos, old_rhs, old_left) in &old_defs {
            for &(new_pos, new_rhs, new_left) in &new_defs {
                if old_rhs == new_rhs {
                    let old_idx = self.intern_axiom(old_pos);
                    let new_idx = self.intern_axiom(new_pos);
                    let old_node = orient_value_definition_node(
                        std::sync::Arc::new(ProofNode {
                            conclusion: (*self.live_axioms[old_pos]).clone(),
                            rule: ProofRule::SemanticAxiom { index: old_idx },
                        }),
                        old_left,
                    );
                    let new_node = orient_value_definition_node(
                        std::sync::Arc::new(ProofNode {
                            conclusion: (*self.live_axioms[new_pos]).clone(),
                            rule: ProofRule::SemanticAxiom { index: new_idx },
                        }),
                        new_left,
                    );
                    return Some(vec![old_node, new_node]);
                }
            }
        }
        None
    }

    /// When a Pass 1 assumption or axiom still exists verbatim in Pass 2 (for
    /// example on `v12` while the goal moved to `v5`), bridge `old_prop` to
    /// `target_prop` via live `v12 == v5` / shared-RHS `ValueEqualityTransport`.
    fn synthesize_value_equality_leaf(
        &mut self,
        old_proposition: &Proposition,
        target_proposition: &Proposition,
        is_axiom: bool,
    ) -> Option<terminal_psi::ProofNode> {
        use terminal_psi::{ProofNode, ProofRule};
        if self.substitutions.is_empty() || old_proposition == target_proposition {
            return None;
        }
        let base_node = if is_axiom {
            let live_pos = self.find_live_axiom(old_proposition)?;
            let index = self.intern_axiom(live_pos);
            std::sync::Arc::new(ProofNode {
                conclusion: old_proposition.clone(),
                rule: ProofRule::SemanticAxiom { index },
            })
        } else {
            let live_pos = self.find_live_assumption(old_proposition)?;
            let index = self.intern_assumption(live_pos);
            std::sync::Arc::new(ProofNode {
                conclusion: old_proposition.clone(),
                rule: ProofRule::Assumption { index },
            })
        };
        let mut equalities = Vec::new();
        let mut covered_pairs = Vec::new();
        let mut all_bridged = true;
        old_proposition.visit_value_ids(|value_id| {
            if !all_bridged {
                return;
            }
            if let Some(new_value) = lookup_value_substitution(self.substitutions, value_id)
                && !covered_pairs.contains(&(value_id, new_value))
            {
                covered_pairs.push((value_id, new_value));
                match self.collect_live_value_equality_bridge(value_id, new_value) {
                    Some(nodes) => equalities.extend(nodes),
                    None => all_bridged = false,
                }
            }
        });
        if !all_bridged || equalities.is_empty() {
            return None;
        }
        Some(ProofNode {
            conclusion: target_proposition.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: base_node,
                equalities,
            },
        })
    }

    /// When a Pass 1 `ValueEqualityTransport` started from a negated branch
    /// assumption `v_neg == b` that optimization unwrapped to `v_inner == b'`,
    /// or when `ProofCheckElision` rewrote `v_neg` from `!(a < b)` to `b <= a`
    /// (or `x == false` to `!x` / tautology to constant), locate the live
    /// Pass 2 premise and live defining axioms and rebuild the transport.
    fn graft_polarity_transport(
        &mut self,
        conclusion: &Proposition,
        premise: &std::sync::Arc<terminal_psi::ProofNode>,
        equalities: &[std::sync::Arc<terminal_psi::ProofNode>],
    ) -> Option<terminal_psi::ProofNode> {
        use semantic_vocabulary::ScalarTerm;
        use terminal_psi::{ProofNode, ProofRule};
        let remapped_premise_conclusion =
            remap_proposition_with_subst(&premise.conclusion, self.substitutions)?;
        let maybe_direct_premise = self.graft_arc(premise);
        let start_boolean = Self::extract_boolean_equality(&remapped_premise_conclusion);
        let premise_unwrapped = maybe_direct_premise.is_none();
        let mut live_premise = maybe_direct_premise;
        let mut unwrapped_subject_value: Option<ValueId> = start_boolean.and_then(|(term, _)| {
            if let ScalarTerm::Value { id, .. } = term {
                Some(*id)
            } else {
                None
            }
        });

        if premise_unwrapped && let Some((start_term, mut polarity)) = start_boolean {
            let mut current = start_term.clone();
            let find_eq_const =
                |value_id: ValueId| -> Option<(bool, ())> {
                    equalities
                        .iter()
                        .filter_map(|eq_node| {
                            remap_proposition_with_subst(&eq_node.conclusion, self.substitutions)
                        })
                        .chain(self.old_axioms.iter().filter_map(|prop| {
                            remap_proposition_with_subst(prop, self.substitutions)
                        }))
                        .chain(
                            self.live_axioms
                                .iter()
                                .copied()
                                .map(std::borrow::Cow::Borrowed),
                        )
                        .find_map(|proposition| {
                            let (term, boolean_value) =
                                Self::extract_boolean_equality(proposition.as_ref())?;
                            matches!(term, ScalarTerm::Value { id, .. } if *id == value_id)
                                .then_some((boolean_value, ()))
                        })
                };
            let mut matched_live: Option<(Proposition, usize)> = None;
            for _ in 0..16 {
                let mut stepped = false;
                for eq_node in equalities {
                    let Some(remapped_eq) =
                        remap_proposition_with_subst(&eq_node.conclusion, self.substitutions)
                    else {
                        continue;
                    };
                    let Proposition::Equal(left, right) = remapped_eq.as_ref() else {
                        continue;
                    };
                    let rhs = if *left == current {
                        right
                    } else if *right == current {
                        left
                    } else {
                        continue;
                    };
                    if let Some((inner_term, next_polarity, _)) =
                        Self::unwrap_boolean_rhs(rhs, polarity, find_eq_const)
                    {
                        current = inner_term.clone();
                        polarity = next_polarity;
                        stepped = true;
                        break;
                    }
                }
                if !stepped {
                    break;
                }
                if let Some((live_prop, live_position)) =
                    self.find_live_boolean_assumption(&current, polarity)
                {
                    if let ScalarTerm::Value { id, .. } = current {
                        unwrapped_subject_value = Some(id);
                    }
                    matched_live = Some((live_prop, live_position));
                    break;
                }
            }
            if let Some((live_prop, live_position)) = matched_live {
                let premise_index = self.intern_assumption(live_position);
                live_premise = Some(std::sync::Arc::new(ProofNode {
                    conclusion: live_prop,
                    rule: ProofRule::Assumption {
                        index: premise_index,
                    },
                }));
            }
        }
        let new_premise = live_premise?;
        if !premise_unwrapped
            && let Some(subject) = unwrapped_subject_value
            && is_elided_boolean_hint(self.elided_booleans, subject)
            && let Some(live_def_node) = self.find_live_definition_axiom_node(subject)
            && live_comparison_proves_goal(
                &new_premise.conclusion,
                subject,
                &live_def_node.conclusion,
                conclusion,
            )
        {
            return Some(ProofNode {
                conclusion: conclusion.clone(),
                rule: ProofRule::ValueEqualityTransport {
                    premise: new_premise,
                    equalities: vec![live_def_node],
                },
            });
        }
        // Keep every equality in the original transport that still grafts
        // cleanly onto live Pass 2 premises; for dead definitions whose
        // subject is the active branch value or an elided Boolean value
        // (`ProofCheckElision`: `!(a < b) -> b <= a`, `x == false -> !x`,
        // tautology constants), substitute Pass 2's live defining axiom.
        let mut live_equalities = Vec::with_capacity(equalities.len());
        let mut substituted_any_elision = false;
        let mut dropped_unexplained_equality = false;
        let mut covered_subjects: Vec<ValueId> = Vec::new();
        for eq_node in equalities {
            if let Some(grafted_eq) = self.graft_arc(eq_node) {
                if let Some(subject) = extract_defined_value_id(&grafted_eq.conclusion) {
                    covered_subjects.push(subject);
                }
                live_equalities.push(grafted_eq);
            } else if let Some(remapped_eq) =
                remap_proposition_with_subst(&eq_node.conclusion, self.substitutions)
                && let Some(subject) = extract_defined_value_id(remapped_eq.as_ref())
                && !covered_subjects.contains(&subject)
                && (unwrapped_subject_value == Some(subject)
                    || is_elided_boolean_hint(self.elided_booleans, subject))
                && let Some(live_def_node) = self.find_live_definition_axiom_node(subject)
            {
                covered_subjects.push(subject);
                live_equalities.push(live_def_node);
                substituted_any_elision = true;
            } else if !premise_unwrapped {
                dropped_unexplained_equality = true;
            }
        }
        if let Some(active_subject) = unwrapped_subject_value
            && !covered_subjects.contains(&active_subject)
            && is_elided_boolean_hint(self.elided_booleans, active_subject)
            && let Some(live_def_node) = self.find_live_definition_axiom_node(active_subject)
        {
            live_equalities.push(live_def_node);
            substituted_any_elision = true;
        }
        // A live premise still needs the entire equality chain, including
        // a replacement for every definition removed by elision.
        if !premise_unwrapped
            && (!substituted_any_elision
                || dropped_unexplained_equality
                || (live_equalities.is_empty() && new_premise.conclusion != *conclusion))
        {
            return None;
        }
        if live_equalities.is_empty() {
            if new_premise.conclusion == *conclusion {
                return Some((*new_premise).clone());
            }
            return Some(ProofNode {
                conclusion: conclusion.clone(),
                rule: ProofRule::PredicateDenotation {
                    premise: new_premise,
                },
            });
        }
        Some(ProofNode {
            conclusion: conclusion.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: new_premise,
                equalities: live_equalities,
            },
        })
    }

    fn remap_old_assumption(&mut self, old_index: usize) -> Option<usize> {
        if old_index < self.old_assumptions.len() {
            let remapped =
                remap_proposition_with_subst(&self.old_assumptions[old_index], self.substitutions)?;
            let live_position = self.find_live_assumption(remapped.as_ref())?;
            Some(self.intern_assumption(live_position))
        } else {
            let offset = old_index - self.old_assumptions.len();
            if offset >= GRAFT_SENTINEL_THRESHOLD {
                return None;
            }
            self.has_bound_assumptions = true;
            Some(usize::MAX - offset)
        }
    }

    fn remap_old_axiom(&mut self, old_index: usize) -> Option<usize> {
        if old_index < self.old_axioms.len() {
            let remapped =
                remap_proposition_with_subst(&self.old_axioms[old_index], self.substitutions)?;
            let live_position = self.find_live_axiom(remapped.as_ref())?;
            Some(self.intern_axiom(live_position))
        } else {
            let offset = old_index - self.old_axioms.len();
            if offset >= GRAFT_SENTINEL_THRESHOLD {
                return None;
            }
            self.has_observation_axioms = true;
            Some(usize::MAX - offset)
        }
    }

    fn graft_arc(
        &mut self,
        node: &std::sync::Arc<terminal_psi::ProofNode>,
    ) -> Option<std::sync::Arc<terminal_psi::ProofNode>> {
        let key = std::sync::Arc::as_ptr(node) as usize;
        if let Some(cached) = self.memo.get(&key) {
            return Some(std::sync::Arc::clone(cached));
        }
        let rewritten = std::sync::Arc::new(self.graft_node(node)?);
        self.memo.insert(key, std::sync::Arc::clone(&rewritten));
        Some(rewritten)
    }

    fn graft_node(&mut self, node: &terminal_psi::ProofNode) -> Option<terminal_psi::ProofNode> {
        use terminal_psi::{ProofNode, ProofRule};
        let target_conclusion = remap_proposition_with_subst(&node.conclusion, self.substitutions)?;
        // If this intermediate conclusion is already directly live at the
        // current Pass 2 program point (for example after branch polarity
        // inversion or constant/copy propagation), graft the live premise and
        // drop the obsolete Pass 1 sub-derivation.
        if let Some(live_position) = self.find_live_assumption(target_conclusion.as_ref()) {
            let index = self.intern_assumption(live_position);
            return Some(ProofNode {
                conclusion: target_conclusion.into_owned(),
                rule: ProofRule::Assumption { index },
            });
        }
        if let Some(live_position) = self.find_live_axiom(target_conclusion.as_ref()) {
            let index = self.intern_axiom(live_position);
            return Some(ProofNode {
                conclusion: target_conclusion.into_owned(),
                rule: ProofRule::SemanticAxiom { index },
            });
        }
        let rule = match &node.rule {
            ProofRule::IntegerFloatExact => ProofRule::IntegerFloatExact,
            ProofRule::StructuralCaseExhaustion => ProofRule::StructuralCaseExhaustion,
            ProofRule::Primitive(judgment) => ProofRule::Primitive(*judgment),
            ProofRule::Assumption { index } => match self.remap_old_assumption(*index) {
                Some(new_index) => ProofRule::Assumption { index: new_index },
                None => {
                    return self
                        .synthesize_boolean_polarity_leaf(target_conclusion.as_ref())
                        .or_else(|| {
                            self.synthesize_value_equality_leaf(
                                &node.conclusion,
                                target_conclusion.as_ref(),
                                false,
                            )
                        });
                }
            },
            ProofRule::SemanticAxiom { index } => match self.remap_old_axiom(*index) {
                Some(new_index) => ProofRule::SemanticAxiom { index: new_index },
                None => {
                    return self.synthesize_value_equality_leaf(
                        &node.conclusion,
                        target_conclusion.as_ref(),
                        true,
                    );
                }
            },
            ProofRule::FloatIntegerConversion { premise, computed } => {
                ProofRule::FloatIntegerConversion {
                    premise: self.graft_arc(premise)?,
                    computed: match computed {
                        Some(computed_node) => Some(self.graft_arc(computed_node)?),
                        None => None,
                    },
                }
            }
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            } => {
                let direct = (|| -> Option<ProofRule> {
                    Some(ProofRule::ValueEqualityTransport {
                        premise: self.graft_arc(premise)?,
                        equalities: equalities
                            .iter()
                            .map(|equality| self.graft_arc(equality))
                            .collect::<Option<Vec<_>>>()?,
                    })
                })();
                match direct {
                    Some(rule) => rule,
                    None => {
                        return self.graft_polarity_transport(
                            target_conclusion.as_ref(),
                            premise,
                            equalities,
                        );
                    }
                }
            }
            ProofRule::PredicateDenotation { premise } => ProofRule::PredicateDenotation {
                premise: self.graft_arc(premise)?,
            },
            ProofRule::ConjunctionIntroduction(nodes) => ProofRule::ConjunctionIntroduction(
                nodes
                    .iter()
                    .map(|sub_node| self.graft_arc(sub_node))
                    .collect::<Option<Vec<_>>>()?,
            ),
            ProofRule::ConjunctionElimination {
                conjunction,
                conjunct,
            } => ProofRule::ConjunctionElimination {
                conjunction: self.graft_arc(conjunction)?,
                conjunct: *conjunct,
            },
            ProofRule::DisjunctionIntroduction { disjunct, index } => {
                ProofRule::DisjunctionIntroduction {
                    disjunct: self.graft_arc(disjunct)?,
                    index: *index,
                }
            }
            ProofRule::DisjunctionElimination {
                disjunction,
                branches,
            } => ProofRule::DisjunctionElimination {
                disjunction: self.graft_arc(disjunction)?,
                branches: branches
                    .iter()
                    .map(|branch| self.graft_arc(branch))
                    .collect::<Option<Vec<_>>>()?,
            },
            ProofRule::ImplicationIntroduction { body } => ProofRule::ImplicationIntroduction {
                body: self.graft_arc(body)?,
            },
            ProofRule::ImplicationElimination {
                implication,
                premise,
            } => ProofRule::ImplicationElimination {
                implication: self.graft_arc(implication)?,
                premise: self.graft_arc(premise)?,
            },
            ProofRule::EqualityTransitivity {
                left_equals_middle,
                middle_equals_right,
            } => ProofRule::EqualityTransitivity {
                left_equals_middle: self.graft_arc(left_equals_middle)?,
                middle_equals_right: self.graft_arc(middle_equals_right)?,
            },
            ProofRule::EqualitySymmetry { equality } => ProofRule::EqualitySymmetry {
                equality: self.graft_arc(equality)?,
            },
            ProofRule::IntegerOrderWeakening { relation } => ProofRule::IntegerOrderWeakening {
                relation: self.graft_arc(relation)?,
            },
            ProofRule::IntegerOrderDiscreteness { relation } => {
                ProofRule::IntegerOrderDiscreteness {
                    relation: self.graft_arc(relation)?,
                }
            }
            ProofRule::IntegerMathOrderTranslation { relation, addend } => {
                ProofRule::IntegerMathOrderTranslation {
                    relation: self.graft_arc(relation)?,
                    addend: remap_math_term_with_subst(addend, self.substitutions),
                }
            }
            ProofRule::IntegerMultiplyOrder {
                nonnegative,
                relation,
            } => ProofRule::IntegerMultiplyOrder {
                nonnegative: self.graft_arc(nonnegative)?,
                relation: self.graft_arc(relation)?,
            },
            ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
                ProofRule::IntegerOrderAntisymmetry {
                    forward: self.graft_arc(forward)?,
                    backward: self.graft_arc(backward)?,
                }
            }
            ProofRule::IntegerSubtractOrder {
                difference,
                positive,
            } => ProofRule::IntegerSubtractOrder {
                difference: self.graft_arc(difference)?,
                positive: self.graft_arc(positive)?,
            },
            ProofRule::IntegerAddOrder { sum, positive } => ProofRule::IntegerAddOrder {
                sum: self.graft_arc(sum)?,
                positive: self.graft_arc(positive)?,
            },
            ProofRule::IntegerSubtractAntitone {
                smaller,
                larger,
                order,
            } => ProofRule::IntegerSubtractAntitone {
                smaller: self.graft_arc(smaller)?,
                larger: self.graft_arc(larger)?,
                order: self.graft_arc(order)?,
            },
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle,
                middle_less_or_equal_right,
            } => ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: self.graft_arc(left_less_or_equal_middle)?,
                middle_less_or_equal_right: self.graft_arc(middle_less_or_equal_right)?,
            },
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle,
                middle_to_right,
            } => ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: self.graft_arc(left_to_middle)?,
                middle_to_right: self.graft_arc(middle_to_right)?,
            },
            ProofRule::IntegerOrderSubstitution {
                relation,
                equality,
                endpoint,
            } => ProofRule::IntegerOrderSubstitution {
                relation: self.graft_arc(relation)?,
                equality: self.graft_arc(equality)?,
                endpoint: *endpoint,
            },
            ProofRule::IntegerAffineBound {
                root_bound,
                witness,
            } => {
                let mut updated_witness = (**witness).clone();
                if !self.substitutions.is_empty() {
                    updated_witness.root.remap_value_ids(|id| {
                        lookup_value_substitution(self.substitutions, id).unwrap_or(id)
                    });
                    updated_witness.target.remap_value_ids(|id| {
                        lookup_value_substitution(self.substitutions, id).unwrap_or(id)
                    });
                }
                for axiom_index in &mut updated_witness.definition_axioms {
                    *axiom_index = self.remap_old_axiom(*axiom_index)?;
                }
                for axiom_index in updated_witness.literal_axioms.iter_mut().flatten() {
                    *axiom_index = self.remap_old_axiom(*axiom_index)?;
                }
                ProofRule::IntegerAffineBound {
                    root_bound: self.graft_arc(root_bound)?,
                    witness: std::sync::Arc::new(updated_witness),
                }
            }
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            } => ProofRule::IntegerExactAddDefinitionBound {
                left_bound: self.graft_arc(left_bound)?,
                right_bound: self.graft_arc(right_bound)?,
                definition_axiom: self.remap_old_axiom(*definition_axiom)?,
            },
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            } => ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound: self.graft_arc(left_bound)?,
                right_bound: self.graft_arc(right_bound)?,
                definition_axiom: self.remap_old_axiom(*definition_axiom)?,
            },
            ProofRule::IntegerCastBound {
                root_bound,
                witness,
            } => {
                let mut updated_witness = (**witness).clone();
                if !self.substitutions.is_empty() {
                    updated_witness.root.remap_value_ids(|id| {
                        lookup_value_substitution(self.substitutions, id).unwrap_or(id)
                    });
                    updated_witness.target.remap_value_ids(|id| {
                        lookup_value_substitution(self.substitutions, id).unwrap_or(id)
                    });
                }
                for axiom_index in &mut updated_witness.definition_axioms {
                    *axiom_index = self.remap_old_axiom(*axiom_index)?;
                }
                ProofRule::IntegerCastBound {
                    root_bound: self.graft_arc(root_bound)?,
                    witness: std::sync::Arc::new(updated_witness),
                }
            }
            ProofRule::IntegerPowerOfTwoOrder { order } => ProofRule::IntegerPowerOfTwoOrder {
                order: self.graft_arc(order)?,
            },
            ProofRule::IeeeFloatOrderChain(nodes) => ProofRule::IeeeFloatOrderChain(
                nodes
                    .iter()
                    .map(|sub_node| self.graft_arc(sub_node))
                    .collect::<Option<Vec<_>>>()?,
            ),
            ProofRule::FloatMeaningNormalization(nodes) => ProofRule::FloatMeaningNormalization(
                nodes
                    .iter()
                    .map(|sub_node| self.graft_arc(sub_node))
                    .collect::<Option<Vec<_>>>()?,
            ),
            ProofRule::IntegerMathRemainderZero(nodes) => ProofRule::IntegerMathRemainderZero(
                nodes
                    .iter()
                    .map(|sub_node| self.graft_arc(sub_node))
                    .collect::<Option<Vec<_>>>()?,
            ),
            ProofRule::IntegerCorrelatedForbiddenRoots { .. } => return None,
        };
        Some(ProofNode {
            conclusion: target_conclusion.into_owned(),
            rule,
        })
    }
}

fn resolve_graft_sentinels_arc(
    child: &mut std::sync::Arc<terminal_psi::ProofNode>,
    new_ambient: usize,
    new_graph_axioms: usize,
    remapped: &mut RemappedProofNodes,
) {
    if let Some(node) = std::sync::Arc::get_mut(child) {
        resolve_graft_sentinels(node, new_ambient, new_graph_axioms, remapped);
        return;
    }
    let child_address = std::sync::Arc::as_ptr(child) as usize;
    if let Some((_, existing)) = remapped.get(&child_address) {
        *child = std::sync::Arc::clone(existing);
    } else {
        let original = std::sync::Arc::clone(child);
        let mut inner = (**child).clone();
        resolve_graft_sentinels(&mut inner, new_ambient, new_graph_axioms, remapped);
        let replacement = std::sync::Arc::new(inner);
        remapped.insert(
            child_address,
            (original, std::sync::Arc::clone(&replacement)),
        );
        *child = replacement;
    }
}

fn resolve_graft_sentinels(
    node: &mut terminal_psi::ProofNode,
    new_ambient: usize,
    new_graph_axioms: usize,
    remapped: &mut RemappedProofNodes,
) {
    use terminal_psi::ProofRule;
    let decode_assumption = |index: &mut usize| {
        if *index >= GRAFT_SENTINEL_THRESHOLD {
            *index = new_ambient + (usize::MAX - *index);
        }
    };
    let decode_axiom = |index: &mut usize| {
        if *index >= GRAFT_SENTINEL_THRESHOLD {
            *index = new_graph_axioms + (usize::MAX - *index);
        }
    };
    let mut visit = |child: &mut std::sync::Arc<terminal_psi::ProofNode>| {
        resolve_graft_sentinels_arc(child, new_ambient, new_graph_axioms, remapped);
    };
    match &mut node.rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_)
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {}
        ProofRule::Assumption { index } => decode_assumption(index),
        ProofRule::SemanticAxiom { index } => decode_axiom(index),
        ProofRule::FloatIntegerConversion { premise, computed } => {
            visit(premise);
            if let Some(computed_node) = computed {
                visit(computed_node);
            }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            visit(premise);
            for equality in equalities {
                visit(equality);
            }
        }
        ProofRule::PredicateDenotation { premise }
        | ProofRule::ConjunctionElimination {
            conjunction: premise,
            ..
        }
        | ProofRule::DisjunctionIntroduction {
            disjunct: premise, ..
        }
        | ProofRule::ImplicationIntroduction { body: premise }
        | ProofRule::EqualitySymmetry { equality: premise }
        | ProofRule::IntegerOrderWeakening { relation: premise }
        | ProofRule::IntegerOrderDiscreteness { relation: premise }
        | ProofRule::IntegerMathOrderTranslation {
            relation: premise, ..
        }
        | ProofRule::IntegerPowerOfTwoOrder { order: premise } => visit(premise),
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes)
        | ProofRule::IntegerMathRemainderZero(nodes) => {
            for sub_node in nodes {
                visit(sub_node);
            }
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            visit(disjunction);
            for branch in branches {
                visit(branch);
            }
        }
        ProofRule::ImplicationElimination {
            implication: first,
            premise: second,
        }
        | ProofRule::EqualityTransitivity {
            left_equals_middle: first,
            middle_equals_right: second,
        }
        | ProofRule::IntegerMultiplyOrder {
            nonnegative: first,
            relation: second,
        }
        | ProofRule::IntegerOrderAntisymmetry {
            forward: first,
            backward: second,
        }
        | ProofRule::IntegerSubtractOrder {
            difference: first,
            positive: second,
        }
        | ProofRule::IntegerAddOrder {
            sum: first,
            positive: second,
        }
        | ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: first,
            middle_less_or_equal_right: second,
        }
        | ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: first,
            middle_to_right: second,
        }
        | ProofRule::IntegerOrderSubstitution {
            relation: first,
            equality: second,
            ..
        } => {
            visit(first);
            visit(second);
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            visit(smaller);
            visit(larger);
            visit(order);
        }
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => {
            let witness = std::sync::Arc::make_mut(witness);
            for axiom_index in &mut witness.definition_axioms {
                decode_axiom(axiom_index);
            }
            for axiom_index in witness.literal_axioms.iter_mut().flatten() {
                decode_axiom(axiom_index);
            }
            visit(root_bound);
        }
        ProofRule::IntegerExactAddDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        }
        | ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => {
            decode_axiom(definition_axiom);
            visit(left_bound);
            visit(right_bound);
        }
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => {
            let witness = std::sync::Arc::make_mut(witness);
            for axiom_index in &mut witness.definition_axioms {
                decode_axiom(axiom_index);
            }
            visit(root_bound);
        }
    }
}

/// Rewrites a Pass 1 proof certificate top-down against Pass 2's live premises
/// by grafting any subproof whose conclusion is already directly live, then
/// remapping all remaining assumption/axiom leaves. The caller must still
/// verify the resulting envelope through the proof kernel.
#[cfg(test)]
pub(super) fn graft_live_subproofs(
    old_assumptions: &[Proposition],
    old_axioms: &[Proposition],
    proof_evidence: &ProofEvidenceEnvelope,
    live: &Hypotheses<&Proposition, &Proposition>,
    shared_knowledge: Option<&super::knowledge_index::SharedKnowledgeIndex>,
    needs_rows: bool,
) -> Option<GraftedProof> {
    graft_live_subproofs_with_hints(
        old_assumptions,
        old_axioms,
        proof_evidence,
        &proof_evidence.proof.conclusion,
        live,
        shared_knowledge,
        needs_rows,
        None,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn graft_live_subproofs_with_hints(
    old_assumptions: &[Proposition],
    old_axioms: &[Proposition],
    proof_evidence: &ProofEvidenceEnvelope,
    target_goal: &Proposition,
    live: &Hypotheses<&Proposition, &Proposition>,
    shared_knowledge: Option<&super::knowledge_index::SharedKnowledgeIndex>,
    needs_rows: bool,
    opt_hints: Option<&PassOneOptHints>,
    machine_values: Option<&terminal_check_tables::MachineValues>,
) -> Option<GraftedProof> {
    let raw_substitutions = opt_hints.map_or(&[][..], |hints| &hints.value_substitutions);
    let elided_booleans = opt_hints.map_or(&[][..], |hints| &hints.elided_booleans);
    let owned_filtered: Vec<(ValueId, ValueId)>;
    let substitutions: &[(ValueId, ValueId)] = match machine_values {
        Some(values) if !raw_substitutions.is_empty() => {
            owned_filtered = filter_type_checked_substitutions(raw_substitutions, values);
            &owned_filtered
        }
        Some(_) | None => raw_substitutions,
    };
    let goal_changed = *target_goal != proof_evidence.proof.conclusion;
    if goal_changed {
        let remapped_goal =
            remap_proposition_with_subst(&proof_evidence.proof.conclusion, substitutions)?;
        if remapped_goal.as_ref() != target_goal {
            return None;
        }
    }
    let assumption_bucket = super::goals::HypothesisRows::new(
        shared_knowledge,
        &live.assumptions,
        &live.assumption_rows,
        true,
    )?;
    let axiom_bucket =
        super::goals::HypothesisRows::new(shared_knowledge, &live.axioms, &live.axiom_rows, true)?;
    let run_pass = |active_substitutions: &[(ValueId, ValueId)],
                    bridge_goal_to_target: bool|
     -> Option<GraftedProof> {
        let mut graft_context = GraftContext {
            old_assumptions,
            old_axioms,
            live_axioms: &live.axioms,
            substitutions: active_substitutions,
            elided_booleans,
            assumption_bucket: &assumption_bucket,
            axiom_bucket: &axiom_bucket,
            used_assumptions: Vec::new(),
            used_axioms: Vec::new(),
            has_bound_assumptions: false,
            has_observation_axioms: false,
            memo: PtrMap::default(),
        };
        let mut rewritten_root = graft_context.graft_node(&proof_evidence.proof)?;
        if bridge_goal_to_target && rewritten_root.conclusion != *target_goal {
            let mut equalities = Vec::new();
            let mut covered_pairs = Vec::new();
            let mut all_bridged = true;
            rewritten_root.conclusion.visit_value_ids(|value_id| {
                if !all_bridged {
                    return;
                }
                if let Some(new_value) = lookup_value_substitution(substitutions, value_id)
                    && !covered_pairs.contains(&(value_id, new_value))
                {
                    covered_pairs.push((value_id, new_value));
                    match graft_context.collect_live_value_equality_bridge(value_id, new_value) {
                        Some(nodes) => equalities.extend(nodes),
                        None => all_bridged = false,
                    }
                }
            });
            if !all_bridged || equalities.is_empty() {
                return None;
            }
            rewritten_root = terminal_psi::ProofNode {
                conclusion: target_goal.clone(),
                rule: terminal_psi::ProofRule::ValueEqualityTransport {
                    premise: std::sync::Arc::new(rewritten_root),
                    equalities,
                },
            };
        }
        if rewritten_root.conclusion != *target_goal {
            return None;
        }
        if graft_context.has_bound_assumptions || graft_context.has_observation_axioms {
            let mut remapped = RemappedProofNodes::default();
            resolve_graft_sentinels(
                &mut rewritten_root,
                graft_context.used_assumptions.len(),
                graft_context.used_axioms.len(),
                &mut remapped,
            );
        }
        let mut assumptions: Vec<Proposition> = graft_context
            .used_assumptions
            .iter()
            .map(|&position| (*live.assumptions[position]).clone())
            .collect();
        let mut assumption_rows: Vec<KnowledgeId> = if needs_rows {
            graft_context
                .used_assumptions
                .iter()
                .map(|&position| live.assumption_rows[position])
                .collect()
        } else {
            Vec::new()
        };
        let mut axioms: Vec<Proposition> = graft_context
            .used_axioms
            .iter()
            .map(|&position| (*live.axioms[position]).clone())
            .collect();
        let mut axiom_rows: Vec<KnowledgeId> = if needs_rows {
            graft_context
                .used_axioms
                .iter()
                .map(|&position| live.axiom_rows[position])
                .collect()
        } else {
            Vec::new()
        };
        let mut grafted_envelope = ProofEvidenceEnvelope {
            identity: proof_evidence.identity,
            proof_system_marker: proof_evidence.proof_system_marker,
            proof: rewritten_root,
        };
        if let Some((kept_assumptions, kept_axioms)) =
            compact_premises(&mut grafted_envelope, &mut assumptions, &mut axioms)
            && needs_rows
        {
            retain_sorted_indices(&mut assumption_rows, &kept_assumptions);
            retain_sorted_indices(&mut axiom_rows, &kept_axioms);
        }
        Some(GraftedProof {
            assumptions,
            assumption_rows,
            axioms,
            axiom_rows,
            proof_evidence: grafted_envelope,
        })
    };
    run_pass(substitutions, false).or_else(|| {
        if !substitutions.is_empty() {
            run_pass(&[], goal_changed)
        } else {
            None
        }
    })
}

struct DirectGraftContext<'a> {
    shared: &'a super::knowledge_index::SharedKnowledgeIndex,
    graph: &'a Graph,
    tables: &'a MachineTables,
    point: ProgramPoint,
    used_block: semantic_vocabulary::BlockId,
    used_pos: usize,
    used_dom: &'a terminal_semantics::control_graph::DominanceInterval,
    old_assumptions: &'a [Proposition],
    old_axioms: &'a [Proposition],
    substitutions: &'a [(ValueId, ValueId)],
    elided_booleans: &'a [ElidedBooleanHint],
    used_assumptions: Vec<u32>,
    used_axioms: Vec<u32>,
    has_bound_assumptions: bool,
    has_observation_axioms: bool,
    memo: PtrMap<std::sync::Arc<terminal_psi::ProofNode>>,
}

impl<'a> DirectGraftContext<'a> {
    fn intern_assumption(&mut self, row_idx: u32) -> usize {
        if let Some(existing) = self
            .used_assumptions
            .iter()
            .position(|&existing_idx| existing_idx == row_idx)
        {
            return existing;
        }
        let next = self.used_assumptions.len();
        self.used_assumptions.push(row_idx);
        next
    }

    fn intern_axiom(&mut self, row_idx: u32) -> usize {
        if let Some(existing) = self
            .used_axioms
            .iter()
            .position(|&existing_idx| existing_idx == row_idx)
        {
            return existing;
        }
        let next = self.used_axioms.len();
        self.used_axioms.push(row_idx);
        next
    }

    fn find_live_assumption(&self, proposition: &Proposition) -> Checked<Option<u32>> {
        use std::hash::BuildHasher;
        let hash = arena::BuildIndexHasher.hash_one(proposition) | 1;
        self.shared.find_dominating_row_for_proposition(
            self.graph,
            self.tables,
            self.point,
            self.used_block,
            self.used_pos,
            self.used_dom,
            proposition,
            hash,
            false,
        )
    }

    fn find_live_axiom(&self, proposition: &Proposition) -> Checked<Option<u32>> {
        use std::hash::BuildHasher;
        let hash = arena::BuildIndexHasher.hash_one(proposition) | 1;
        self.shared.find_dominating_row_for_proposition(
            self.graph,
            self.tables,
            self.point,
            self.used_block,
            self.used_pos,
            self.used_dom,
            proposition,
            hash,
            true,
        )
    }

    fn find_live_boolean_assumption(
        &self,
        term: &semantic_vocabulary::ScalarTerm,
        polarity: bool,
    ) -> Checked<Option<(Proposition, u32)>> {
        let direct = Proposition::Equal(
            term.clone(),
            semantic_vocabulary::ScalarTerm::Boolean(polarity),
        );
        if let Some(row_idx) = self.find_live_assumption(&direct)? {
            return Ok(Some((direct, row_idx)));
        }
        if !polarity {
            let negated = Proposition::Implication {
                premise: Box::new(Proposition::Equal(
                    term.clone(),
                    semantic_vocabulary::ScalarTerm::Boolean(true),
                )),
                conclusion: Box::new(Proposition::Falsehood),
            };
            if let Some(row_idx) = self.find_live_assumption(&negated)? {
                return Ok(Some((negated, row_idx)));
            }
        }
        Ok(None)
    }

    fn find_live_const_axiom(&self, value_id: ValueId) -> Checked<Option<(bool, u32)>> {
        use semantic_vocabulary::ScalarTerm;
        let mut found: Option<(bool, u32)> = None;
        self.shared.for_each_dominating_axiom_mentioning(
            self.graph,
            self.tables,
            self.point,
            self.used_block,
            self.used_pos,
            self.used_dom,
            value_id,
            |row_idx, axiom| {
                if let Some((term, boolean_value)) = GraftContext::extract_boolean_equality(axiom)
                    && matches!(term, ScalarTerm::Value { id, .. } if *id == value_id)
                {
                    found = Some((boolean_value, row_idx));
                    return true;
                }
                false
            },
        )?;
        Ok(found)
    }

    fn synthesize_boolean_polarity_leaf(
        &mut self,
        target: &Proposition,
    ) -> Checked<Option<terminal_psi::ProofNode>> {
        use semantic_vocabulary::ScalarTerm;
        use terminal_psi::{ProofNode, ProofRule};
        let Some((target_term, target_bool)) = GraftContext::extract_boolean_equality(target)
        else {
            return Ok(None);
        };
        if !matches!(target_term, ScalarTerm::Value { .. }) {
            return Ok(None);
        }
        let mut current = target_term.clone();
        let mut expected_bool = target_bool;
        let mut collected_axioms: Vec<u32> = Vec::new();
        for _ in 0..8 {
            let ScalarTerm::Value {
                id: current_value, ..
            } = current
            else {
                break;
            };
            let mut next_step: Option<(ScalarTerm, bool, u32, Option<u32>)> = None;
            let mut graph_err: Option<Refusal> = None;
            self.shared.for_each_dominating_axiom_mentioning(
                self.graph,
                self.tables,
                self.point,
                self.used_block,
                self.used_pos,
                self.used_dom,
                current_value,
                |row_idx, axiom| {
                    let Proposition::Equal(left, right) = axiom else {
                        return false;
                    };
                    let rhs =
                        if matches!(left, ScalarTerm::Value { id, .. } if *id == current_value) {
                            right
                        } else if matches!(right, ScalarTerm::Value { id, .. } if *id == current_value)
                        {
                            left
                        } else {
                            return false;
                        };
                    let unwrapped = GraftContext::unwrap_boolean_rhs(
                        rhs,
                        expected_bool,
                        |const_id| match self.find_live_const_axiom(const_id) {
                            Ok(found) => found,
                            Err(err) => {
                                graph_err = Some(err);
                                None
                            }
                        },
                    );
                    if graph_err.is_some() {
                        return true;
                    }
                    if let Some((inner_term, next_bool, const_row)) = unwrapped {
                        next_step = Some((inner_term.clone(), next_bool, row_idx, const_row));
                        return true;
                    }
                    false
                },
            )?;
            if let Some(err) = graph_err {
                return Err(err);
            }
            let Some((inner_term, next_bool, axiom_row, const_row)) = next_step else {
                break;
            };
            collected_axioms.push(axiom_row);
            if let Some(const_axiom_row) = const_row {
                collected_axioms.push(const_axiom_row);
            }
            current = inner_term;
            expected_bool = next_bool;
            if let Some((live_premise, live_assumption_row)) =
                self.find_live_boolean_assumption(&current, expected_bool)?
            {
                let premise_index = self.intern_assumption(live_assumption_row);
                let mut equalities = Vec::with_capacity(collected_axioms.len());
                for axiom_row_idx in collected_axioms {
                    let axiom_index = self.intern_axiom(axiom_row_idx);
                    equalities.push(std::sync::Arc::new(ProofNode {
                        conclusion: self
                            .shared
                            .row_proposition(self.tables, axiom_row_idx)
                            .clone(),
                        rule: ProofRule::SemanticAxiom { index: axiom_index },
                    }));
                }
                return Ok(Some(ProofNode {
                    conclusion: target.clone(),
                    rule: ProofRule::ValueEqualityTransport {
                        premise: std::sync::Arc::new(ProofNode {
                            conclusion: live_premise,
                            rule: ProofRule::Assumption {
                                index: premise_index,
                            },
                        }),
                        equalities,
                    },
                }));
            }
        }
        Ok(None)
    }

    fn find_live_definition_axiom_node(
        &mut self,
        value_id: ValueId,
    ) -> Checked<Option<std::sync::Arc<terminal_psi::ProofNode>>> {
        use semantic_vocabulary::ScalarTerm;
        use terminal_psi::{ProofNode, ProofRule};
        let mut matched: Option<(u32, bool)> = None;
        self.shared.for_each_dominating_axiom_mentioning(
            self.graph,
            self.tables,
            self.point,
            self.used_block,
            self.used_pos,
            self.used_dom,
            value_id,
            |row_idx, axiom| {
                let Some((rhs, subject_on_left)) = extract_value_definition(axiom, value_id) else {
                    return false;
                };
                if matches!(
                    rhs,
                    ScalarTerm::IntegerLessThan { .. }
                        | ScalarTerm::IntegerLessOrEqual { .. }
                        | ScalarTerm::IntegerEqual { .. }
                        | ScalarTerm::BooleanNot { .. }
                        | ScalarTerm::BooleanEqual { .. }
                        | ScalarTerm::Boolean(_)
                ) {
                    matched = Some((row_idx, subject_on_left));
                    return true;
                }
                false
            },
        )?;
        let Some((row_idx, subject_on_left)) = matched else {
            return Ok(None);
        };
        let axiom_index = self.intern_axiom(row_idx);
        let node = std::sync::Arc::new(ProofNode {
            conclusion: self.shared.row_proposition(self.tables, row_idx).clone(),
            rule: ProofRule::SemanticAxiom { index: axiom_index },
        });
        Ok(Some(orient_value_definition_node(node, subject_on_left)))
    }

    fn collect_live_value_equality_bridge(
        &mut self,
        old_value: ValueId,
        new_value: ValueId,
    ) -> Checked<Option<Vec<std::sync::Arc<terminal_psi::ProofNode>>>> {
        use semantic_vocabulary::ScalarTerm;
        use terminal_psi::{ProofNode, ProofRule};
        let mut direct: Option<(u32, bool)> = None;
        let mut old_defs: Vec<(u32, ScalarTerm, bool)> = Vec::new();
        self.shared.for_each_dominating_axiom_mentioning(
            self.graph,
            self.tables,
            self.point,
            self.used_block,
            self.used_pos,
            self.used_dom,
            old_value,
            |row_idx, axiom| {
                if let Some((rhs, subject_on_left)) = extract_value_definition(axiom, old_value) {
                    if matches!(rhs, ScalarTerm::Value { id, .. } if *id == new_value) {
                        direct = Some((row_idx, subject_on_left));
                        return true;
                    }
                    old_defs.push((row_idx, rhs.clone(), subject_on_left));
                }
                false
            },
        )?;
        if let Some((row_idx, subject_on_left)) = direct {
            let index = self.intern_axiom(row_idx);
            let node = std::sync::Arc::new(ProofNode {
                conclusion: self.shared.row_proposition(self.tables, row_idx).clone(),
                rule: ProofRule::SemanticAxiom { index },
            });
            return Ok(Some(vec![orient_value_definition_node(
                node,
                subject_on_left,
            )]));
        }
        let mut matched_pair: Option<((u32, bool), (u32, bool))> = None;
        self.shared.for_each_dominating_axiom_mentioning(
            self.graph,
            self.tables,
            self.point,
            self.used_block,
            self.used_pos,
            self.used_dom,
            new_value,
            |row_idx, axiom| {
                if let Some((rhs, subject_on_left)) = extract_value_definition(axiom, new_value) {
                    if matches!(rhs, ScalarTerm::Value { id, .. } if *id == old_value) {
                        direct = Some((row_idx, subject_on_left));
                        return true;
                    }
                    if let Some(&(old_row, _, old_left)) =
                        old_defs.iter().find(|(_, old_rhs, _)| old_rhs == rhs)
                    {
                        matched_pair = Some(((old_row, old_left), (row_idx, subject_on_left)));
                        return true;
                    }
                }
                false
            },
        )?;
        if let Some((row_idx, subject_on_left)) = direct {
            let index = self.intern_axiom(row_idx);
            let node = std::sync::Arc::new(ProofNode {
                conclusion: self.shared.row_proposition(self.tables, row_idx).clone(),
                rule: ProofRule::SemanticAxiom { index },
            });
            return Ok(Some(vec![orient_value_definition_node(
                node,
                subject_on_left,
            )]));
        }
        if let Some(((old_row, old_left), (new_row, new_left))) = matched_pair {
            let old_index = self.intern_axiom(old_row);
            let new_index = self.intern_axiom(new_row);
            let old_node = orient_value_definition_node(
                std::sync::Arc::new(ProofNode {
                    conclusion: self.shared.row_proposition(self.tables, old_row).clone(),
                    rule: ProofRule::SemanticAxiom { index: old_index },
                }),
                old_left,
            );
            let new_node = orient_value_definition_node(
                std::sync::Arc::new(ProofNode {
                    conclusion: self.shared.row_proposition(self.tables, new_row).clone(),
                    rule: ProofRule::SemanticAxiom { index: new_index },
                }),
                new_left,
            );
            return Ok(Some(vec![old_node, new_node]));
        }
        Ok(None)
    }

    fn synthesize_value_equality_leaf(
        &mut self,
        old_proposition: &Proposition,
        target_proposition: &Proposition,
        is_axiom: bool,
    ) -> Checked<Option<terminal_psi::ProofNode>> {
        use terminal_psi::{ProofNode, ProofRule};
        if self.substitutions.is_empty() || old_proposition == target_proposition {
            return Ok(None);
        }
        let base_node = if is_axiom {
            let Some(live_row) = self.find_live_axiom(old_proposition)? else {
                return Ok(None);
            };
            let index = self.intern_axiom(live_row);
            std::sync::Arc::new(ProofNode {
                conclusion: old_proposition.clone(),
                rule: ProofRule::SemanticAxiom { index },
            })
        } else {
            let Some(live_row) = self.find_live_assumption(old_proposition)? else {
                return Ok(None);
            };
            let index = self.intern_assumption(live_row);
            std::sync::Arc::new(ProofNode {
                conclusion: old_proposition.clone(),
                rule: ProofRule::Assumption { index },
            })
        };
        let mut pairs = Vec::new();
        old_proposition.visit_value_ids(|value_id| {
            if let Some(new_value) = lookup_value_substitution(self.substitutions, value_id)
                && !pairs.contains(&(value_id, new_value))
            {
                pairs.push((value_id, new_value));
            }
        });
        if pairs.is_empty() {
            return Ok(None);
        }
        let mut equalities = Vec::new();
        for (old_value, new_value) in pairs {
            let Some(nodes) = self.collect_live_value_equality_bridge(old_value, new_value)? else {
                return Ok(None);
            };
            equalities.extend(nodes);
        }
        Ok(Some(ProofNode {
            conclusion: target_proposition.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: base_node,
                equalities,
            },
        }))
    }

    fn graft_polarity_transport(
        &mut self,
        conclusion: &Proposition,
        premise: &std::sync::Arc<terminal_psi::ProofNode>,
        equalities: &[std::sync::Arc<terminal_psi::ProofNode>],
    ) -> Checked<Option<terminal_psi::ProofNode>> {
        use semantic_vocabulary::ScalarTerm;
        use terminal_psi::{ProofNode, ProofRule};
        let Some(remapped_premise_conclusion) =
            remap_proposition_with_subst(&premise.conclusion, self.substitutions)
        else {
            return Ok(None);
        };
        let maybe_direct_premise = self.graft_arc(premise)?;
        let premise_unwrapped = maybe_direct_premise.is_none();
        let mut live_premise = maybe_direct_premise;
        let start_boolean =
            GraftContext::extract_boolean_equality(remapped_premise_conclusion.as_ref());
        let mut unwrapped_subject_value: Option<ValueId> = start_boolean.and_then(|(term, _)| {
            if let ScalarTerm::Value { id, .. } = term {
                Some(*id)
            } else {
                None
            }
        });

        if premise_unwrapped && let Some((start_term, mut polarity)) = start_boolean {
            let mut current = start_term.clone();
            let mut matched_live: Option<(Proposition, u32)> = None;
            for _ in 0..16 {
                let mut stepped = false;
                for eq_node in equalities {
                    let Some(remapped_eq) =
                        remap_proposition_with_subst(&eq_node.conclusion, self.substitutions)
                    else {
                        continue;
                    };
                    let Proposition::Equal(left, right) = remapped_eq.as_ref() else {
                        continue;
                    };
                    let rhs = if *left == current {
                        right
                    } else if *right == current {
                        left
                    } else {
                        continue;
                    };
                    let mut graph_err: Option<Refusal> = None;
                    let unwrapped = GraftContext::unwrap_boolean_rhs(rhs, polarity, |value_id| {
                        let local = equalities
                            .iter()
                            .filter_map(|node| {
                                remap_proposition_with_subst(&node.conclusion, self.substitutions)
                            })
                            .chain(self.old_axioms.iter().filter_map(|prop| {
                                remap_proposition_with_subst(prop, self.substitutions)
                            }))
                            .find_map(|proposition| {
                                let (term, boolean_value) =
                                    GraftContext::extract_boolean_equality(proposition.as_ref())?;
                                matches!(term, ScalarTerm::Value { id, .. } if *id == value_id)
                                    .then_some((boolean_value, ()))
                            });
                        if local.is_some() {
                            return local;
                        }
                        match self.find_live_const_axiom(value_id) {
                            Ok(Some((boolean_value, _))) => Some((boolean_value, ())),
                            Ok(None) => None,
                            Err(err) => {
                                graph_err = Some(err);
                                None
                            }
                        }
                    });
                    if let Some(err) = graph_err {
                        return Err(err);
                    }
                    if let Some((inner_term, next_polarity, _)) = unwrapped {
                        current = inner_term.clone();
                        polarity = next_polarity;
                        stepped = true;
                        break;
                    }
                }
                if !stepped {
                    break;
                }
                if let Some((live_prop, live_row)) =
                    self.find_live_boolean_assumption(&current, polarity)?
                {
                    if let ScalarTerm::Value { id, .. } = current {
                        unwrapped_subject_value = Some(id);
                    }
                    matched_live = Some((live_prop, live_row));
                    break;
                }
            }
            if let Some((live_prop, live_row)) = matched_live {
                let premise_index = self.intern_assumption(live_row);
                live_premise = Some(std::sync::Arc::new(ProofNode {
                    conclusion: live_prop,
                    rule: ProofRule::Assumption {
                        index: premise_index,
                    },
                }));
            }
        }
        let Some(new_premise) = live_premise else {
            return Ok(None);
        };
        if !premise_unwrapped
            && let Some(subject) = unwrapped_subject_value
            && is_elided_boolean_hint(self.elided_booleans, subject)
            && let Some(live_def_node) = self.find_live_definition_axiom_node(subject)?
            && live_comparison_proves_goal(
                &new_premise.conclusion,
                subject,
                &live_def_node.conclusion,
                conclusion,
            )
        {
            return Ok(Some(ProofNode {
                conclusion: conclusion.clone(),
                rule: ProofRule::ValueEqualityTransport {
                    premise: new_premise,
                    equalities: vec![live_def_node],
                },
            }));
        }
        let mut live_equalities = Vec::with_capacity(equalities.len());
        let mut substituted_any_elision = false;
        let mut dropped_unexplained_equality = false;
        let mut covered_subjects: Vec<ValueId> = Vec::new();
        for eq_node in equalities {
            if let Some(grafted_eq) = self.graft_arc(eq_node)? {
                if let Some(subject) = extract_defined_value_id(&grafted_eq.conclusion) {
                    covered_subjects.push(subject);
                }
                live_equalities.push(grafted_eq);
            } else if let Some(remapped_eq) =
                remap_proposition_with_subst(&eq_node.conclusion, self.substitutions)
                && let Some(subject) = extract_defined_value_id(remapped_eq.as_ref())
                && !covered_subjects.contains(&subject)
                && (unwrapped_subject_value == Some(subject)
                    || is_elided_boolean_hint(self.elided_booleans, subject))
                && let Some(live_def_node) = self.find_live_definition_axiom_node(subject)?
            {
                covered_subjects.push(subject);
                live_equalities.push(live_def_node);
                substituted_any_elision = true;
            } else if !premise_unwrapped {
                dropped_unexplained_equality = true;
            }
        }
        if let Some(active_subject) = unwrapped_subject_value
            && !covered_subjects.contains(&active_subject)
            && is_elided_boolean_hint(self.elided_booleans, active_subject)
            && let Some(live_def_node) = self.find_live_definition_axiom_node(active_subject)?
        {
            live_equalities.push(live_def_node);
            substituted_any_elision = true;
        }
        // A live premise still needs the entire equality chain, including
        // a replacement for every definition removed by elision.
        if !premise_unwrapped
            && (!substituted_any_elision
                || dropped_unexplained_equality
                || (live_equalities.is_empty() && new_premise.conclusion != *conclusion))
        {
            return Ok(None);
        }
        if live_equalities.is_empty() {
            if new_premise.conclusion == *conclusion {
                return Ok(Some((*new_premise).clone()));
            }
            return Ok(Some(ProofNode {
                conclusion: conclusion.clone(),
                rule: ProofRule::PredicateDenotation {
                    premise: new_premise,
                },
            }));
        }
        Ok(Some(ProofNode {
            conclusion: conclusion.clone(),
            rule: ProofRule::ValueEqualityTransport {
                premise: new_premise,
                equalities: live_equalities,
            },
        }))
    }

    fn remap_old_assumption(&mut self, old_index: usize) -> Checked<Option<usize>> {
        if old_index < self.old_assumptions.len() {
            let Some(remapped) =
                remap_proposition_with_subst(&self.old_assumptions[old_index], self.substitutions)
            else {
                return Ok(None);
            };
            let Some(live_row) = self.find_live_assumption(remapped.as_ref())? else {
                return Ok(None);
            };
            Ok(Some(self.intern_assumption(live_row)))
        } else {
            let offset = old_index - self.old_assumptions.len();
            if offset >= GRAFT_SENTINEL_THRESHOLD {
                return Ok(None);
            }
            self.has_bound_assumptions = true;
            Ok(Some(usize::MAX - offset))
        }
    }

    fn remap_old_axiom(&mut self, old_index: usize) -> Checked<Option<usize>> {
        if old_index < self.old_axioms.len() {
            let Some(remapped) =
                remap_proposition_with_subst(&self.old_axioms[old_index], self.substitutions)
            else {
                return Ok(None);
            };
            let Some(live_row) = self.find_live_axiom(remapped.as_ref())? else {
                return Ok(None);
            };
            Ok(Some(self.intern_axiom(live_row)))
        } else {
            let offset = old_index - self.old_axioms.len();
            if offset >= GRAFT_SENTINEL_THRESHOLD {
                return Ok(None);
            }
            self.has_observation_axioms = true;
            Ok(Some(usize::MAX - offset))
        }
    }

    fn graft_arc(
        &mut self,
        node: &std::sync::Arc<terminal_psi::ProofNode>,
    ) -> Checked<Option<std::sync::Arc<terminal_psi::ProofNode>>> {
        let key = std::sync::Arc::as_ptr(node) as usize;
        if let Some(cached) = self.memo.get(&key) {
            return Ok(Some(std::sync::Arc::clone(cached)));
        }
        let Some(inner) = self.graft_node(node)? else {
            return Ok(None);
        };
        let rewritten = std::sync::Arc::new(inner);
        self.memo.insert(key, std::sync::Arc::clone(&rewritten));
        Ok(Some(rewritten))
    }

    fn graft_vec(
        &mut self,
        nodes: &[std::sync::Arc<terminal_psi::ProofNode>],
    ) -> Checked<Option<Vec<std::sync::Arc<terminal_psi::ProofNode>>>> {
        let mut out = Vec::with_capacity(nodes.len());
        for sub_node in nodes {
            let Some(grafted) = self.graft_arc(sub_node)? else {
                return Ok(None);
            };
            out.push(grafted);
        }
        Ok(Some(out))
    }

    fn graft_node(
        &mut self,
        node: &terminal_psi::ProofNode,
    ) -> Checked<Option<terminal_psi::ProofNode>> {
        use terminal_psi::{ProofNode, ProofRule};
        let Some(target_conclusion) =
            remap_proposition_with_subst(&node.conclusion, self.substitutions)
        else {
            return Ok(None);
        };
        if let Some(live_row) = self.find_live_assumption(target_conclusion.as_ref())? {
            let index = self.intern_assumption(live_row);
            return Ok(Some(ProofNode {
                conclusion: target_conclusion.into_owned(),
                rule: ProofRule::Assumption { index },
            }));
        }
        if let Some(live_row) = self.find_live_axiom(target_conclusion.as_ref())? {
            let index = self.intern_axiom(live_row);
            return Ok(Some(ProofNode {
                conclusion: target_conclusion.into_owned(),
                rule: ProofRule::SemanticAxiom { index },
            }));
        }
        macro_rules! try_opt {
            ($expr:expr) => {{
                let Some(value) = $expr? else {
                    return Ok(None);
                };
                value
            }};
        }
        let rule = match &node.rule {
            ProofRule::IntegerFloatExact => ProofRule::IntegerFloatExact,
            ProofRule::StructuralCaseExhaustion => ProofRule::StructuralCaseExhaustion,
            ProofRule::Primitive(judgment) => ProofRule::Primitive(*judgment),
            ProofRule::Assumption { index } => match self.remap_old_assumption(*index)? {
                Some(new_index) => ProofRule::Assumption { index: new_index },
                None => {
                    if let Some(polarity_leaf) =
                        self.synthesize_boolean_polarity_leaf(target_conclusion.as_ref())?
                    {
                        return Ok(Some(polarity_leaf));
                    }
                    return self.synthesize_value_equality_leaf(
                        &node.conclusion,
                        target_conclusion.as_ref(),
                        false,
                    );
                }
            },
            ProofRule::SemanticAxiom { index } => match self.remap_old_axiom(*index)? {
                Some(new_index) => ProofRule::SemanticAxiom { index: new_index },
                None => {
                    return self.synthesize_value_equality_leaf(
                        &node.conclusion,
                        target_conclusion.as_ref(),
                        true,
                    );
                }
            },
            ProofRule::FloatIntegerConversion { premise, computed } => {
                ProofRule::FloatIntegerConversion {
                    premise: try_opt!(self.graft_arc(premise)),
                    computed: match computed {
                        Some(computed_node) => Some(try_opt!(self.graft_arc(computed_node))),
                        None => None,
                    },
                }
            }
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            } => {
                let direct_premise = self.graft_arc(premise)?;
                let direct = if let Some(gp) = direct_premise {
                    self.graft_vec(equalities)?
                        .map(|ge| ProofRule::ValueEqualityTransport {
                            premise: gp,
                            equalities: ge,
                        })
                } else {
                    None
                };
                match direct {
                    Some(rule) => rule,
                    None => {
                        return self.graft_polarity_transport(
                            target_conclusion.as_ref(),
                            premise,
                            equalities,
                        );
                    }
                }
            }
            ProofRule::PredicateDenotation { premise } => ProofRule::PredicateDenotation {
                premise: try_opt!(self.graft_arc(premise)),
            },
            ProofRule::ConjunctionIntroduction(nodes) => {
                ProofRule::ConjunctionIntroduction(try_opt!(self.graft_vec(nodes)))
            }
            ProofRule::ConjunctionElimination {
                conjunction,
                conjunct,
            } => ProofRule::ConjunctionElimination {
                conjunction: try_opt!(self.graft_arc(conjunction)),
                conjunct: *conjunct,
            },
            ProofRule::DisjunctionIntroduction { disjunct, index } => {
                ProofRule::DisjunctionIntroduction {
                    disjunct: try_opt!(self.graft_arc(disjunct)),
                    index: *index,
                }
            }
            ProofRule::DisjunctionElimination {
                disjunction,
                branches,
            } => ProofRule::DisjunctionElimination {
                disjunction: try_opt!(self.graft_arc(disjunction)),
                branches: try_opt!(self.graft_vec(branches)),
            },
            ProofRule::ImplicationIntroduction { body } => ProofRule::ImplicationIntroduction {
                body: try_opt!(self.graft_arc(body)),
            },
            ProofRule::ImplicationElimination {
                implication,
                premise,
            } => ProofRule::ImplicationElimination {
                implication: try_opt!(self.graft_arc(implication)),
                premise: try_opt!(self.graft_arc(premise)),
            },
            ProofRule::EqualityTransitivity {
                left_equals_middle,
                middle_equals_right,
            } => ProofRule::EqualityTransitivity {
                left_equals_middle: try_opt!(self.graft_arc(left_equals_middle)),
                middle_equals_right: try_opt!(self.graft_arc(middle_equals_right)),
            },
            ProofRule::EqualitySymmetry { equality } => ProofRule::EqualitySymmetry {
                equality: try_opt!(self.graft_arc(equality)),
            },
            ProofRule::IntegerOrderWeakening { relation } => ProofRule::IntegerOrderWeakening {
                relation: try_opt!(self.graft_arc(relation)),
            },
            ProofRule::IntegerOrderDiscreteness { relation } => {
                ProofRule::IntegerOrderDiscreteness {
                    relation: try_opt!(self.graft_arc(relation)),
                }
            }
            ProofRule::IntegerMathOrderTranslation { relation, addend } => {
                ProofRule::IntegerMathOrderTranslation {
                    relation: try_opt!(self.graft_arc(relation)),
                    addend: remap_math_term_with_subst(addend, self.substitutions),
                }
            }
            ProofRule::IntegerMultiplyOrder {
                nonnegative,
                relation,
            } => ProofRule::IntegerMultiplyOrder {
                nonnegative: try_opt!(self.graft_arc(nonnegative)),
                relation: try_opt!(self.graft_arc(relation)),
            },
            ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
                ProofRule::IntegerOrderAntisymmetry {
                    forward: try_opt!(self.graft_arc(forward)),
                    backward: try_opt!(self.graft_arc(backward)),
                }
            }
            ProofRule::IntegerSubtractOrder {
                difference,
                positive,
            } => ProofRule::IntegerSubtractOrder {
                difference: try_opt!(self.graft_arc(difference)),
                positive: try_opt!(self.graft_arc(positive)),
            },
            ProofRule::IntegerAddOrder { sum, positive } => ProofRule::IntegerAddOrder {
                sum: try_opt!(self.graft_arc(sum)),
                positive: try_opt!(self.graft_arc(positive)),
            },
            ProofRule::IntegerSubtractAntitone {
                smaller,
                larger,
                order,
            } => ProofRule::IntegerSubtractAntitone {
                smaller: try_opt!(self.graft_arc(smaller)),
                larger: try_opt!(self.graft_arc(larger)),
                order: try_opt!(self.graft_arc(order)),
            },
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle,
                middle_less_or_equal_right,
            } => ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: try_opt!(self.graft_arc(left_less_or_equal_middle)),
                middle_less_or_equal_right: try_opt!(self.graft_arc(middle_less_or_equal_right)),
            },
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle,
                middle_to_right,
            } => ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: try_opt!(self.graft_arc(left_to_middle)),
                middle_to_right: try_opt!(self.graft_arc(middle_to_right)),
            },
            ProofRule::IntegerOrderSubstitution {
                relation,
                equality,
                endpoint,
            } => ProofRule::IntegerOrderSubstitution {
                relation: try_opt!(self.graft_arc(relation)),
                equality: try_opt!(self.graft_arc(equality)),
                endpoint: *endpoint,
            },
            ProofRule::IntegerAffineBound {
                root_bound,
                witness,
            } => {
                let mut updated_witness = (**witness).clone();
                if !self.substitutions.is_empty() {
                    updated_witness.root.remap_value_ids(|id| {
                        lookup_value_substitution(self.substitutions, id).unwrap_or(id)
                    });
                    updated_witness.target.remap_value_ids(|id| {
                        lookup_value_substitution(self.substitutions, id).unwrap_or(id)
                    });
                }
                for axiom_index in &mut updated_witness.definition_axioms {
                    *axiom_index = try_opt!(self.remap_old_axiom(*axiom_index));
                }
                for axiom_index in updated_witness.literal_axioms.iter_mut().flatten() {
                    *axiom_index = try_opt!(self.remap_old_axiom(*axiom_index));
                }
                ProofRule::IntegerAffineBound {
                    root_bound: try_opt!(self.graft_arc(root_bound)),
                    witness: std::sync::Arc::new(updated_witness),
                }
            }
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            } => ProofRule::IntegerExactAddDefinitionBound {
                left_bound: try_opt!(self.graft_arc(left_bound)),
                right_bound: try_opt!(self.graft_arc(right_bound)),
                definition_axiom: try_opt!(self.remap_old_axiom(*definition_axiom)),
            },
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            } => ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound: try_opt!(self.graft_arc(left_bound)),
                right_bound: try_opt!(self.graft_arc(right_bound)),
                definition_axiom: try_opt!(self.remap_old_axiom(*definition_axiom)),
            },
            ProofRule::IntegerCastBound {
                root_bound,
                witness,
            } => {
                let mut updated_witness = (**witness).clone();
                if !self.substitutions.is_empty() {
                    updated_witness.root.remap_value_ids(|id| {
                        lookup_value_substitution(self.substitutions, id).unwrap_or(id)
                    });
                    updated_witness.target.remap_value_ids(|id| {
                        lookup_value_substitution(self.substitutions, id).unwrap_or(id)
                    });
                }
                for axiom_index in &mut updated_witness.definition_axioms {
                    *axiom_index = try_opt!(self.remap_old_axiom(*axiom_index));
                }
                ProofRule::IntegerCastBound {
                    root_bound: try_opt!(self.graft_arc(root_bound)),
                    witness: std::sync::Arc::new(updated_witness),
                }
            }
            ProofRule::IntegerPowerOfTwoOrder { order } => ProofRule::IntegerPowerOfTwoOrder {
                order: try_opt!(self.graft_arc(order)),
            },
            ProofRule::IeeeFloatOrderChain(nodes) => {
                ProofRule::IeeeFloatOrderChain(try_opt!(self.graft_vec(nodes)))
            }
            ProofRule::FloatMeaningNormalization(nodes) => {
                ProofRule::FloatMeaningNormalization(try_opt!(self.graft_vec(nodes)))
            }
            ProofRule::IntegerMathRemainderZero(nodes) => {
                ProofRule::IntegerMathRemainderZero(try_opt!(self.graft_vec(nodes)))
            }
            ProofRule::IntegerCorrelatedForbiddenRoots { .. } => return Ok(None),
        };
        Ok(Some(ProofNode {
            conclusion: target_conclusion.into_owned(),
            rule,
        }))
    }
}

/// Rewrites a Pass 1 proof certificate directly against `SharedKnowledgeIndex`
/// without materializing cones, `full_borrowed`, or `HypothesisRows` hash tables.
#[allow(clippy::too_many_arguments)]
pub(super) fn graft_live_subproofs_directly_with_hints(
    shared: &super::knowledge_index::SharedKnowledgeIndex,
    graph: &Graph,
    tables: &MachineTables,
    point: ProgramPoint,
    old_assumptions: &[Proposition],
    old_axioms: &[Proposition],
    proof_evidence: &ProofEvidenceEnvelope,
    target_goal: &Proposition,
    needs_rows: bool,
    opt_hints: Option<&PassOneOptHints>,
) -> Checked<Option<GraftedProof>> {
    let raw_substitutions = opt_hints.map_or(&[][..], |hints| &hints.value_substitutions);
    let elided_booleans = opt_hints.map_or(&[][..], |hints| &hints.elided_booleans);
    let substitutions = if raw_substitutions.is_empty() {
        Vec::new()
    } else {
        filter_type_checked_substitutions(raw_substitutions, &tables.values)
    };
    let goal_changed = *target_goal != proof_evidence.proof.conclusion;
    if goal_changed {
        let Some(remapped_goal) =
            remap_proposition_with_subst(&proof_evidence.proof.conclusion, &substitutions)
        else {
            return Ok(None);
        };
        if remapped_goal.as_ref() != target_goal {
            return Ok(None);
        }
    }
    let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
    let run_pass = |active_substitutions: &[(ValueId, ValueId)],
                    bridge_goal_to_target: bool|
     -> Checked<Option<GraftedProof>> {
        let mut ctx = DirectGraftContext {
            shared,
            graph,
            tables,
            point,
            used_block,
            used_pos,
            used_dom,
            old_assumptions,
            old_axioms,
            substitutions: active_substitutions,
            elided_booleans,
            used_assumptions: Vec::new(),
            used_axioms: Vec::new(),
            has_bound_assumptions: false,
            has_observation_axioms: false,
            memo: PtrMap::default(),
        };
        let Some(mut rewritten_root) = ctx.graft_node(&proof_evidence.proof)? else {
            return Ok(None);
        };
        if bridge_goal_to_target && rewritten_root.conclusion != *target_goal {
            let mut pairs = Vec::new();
            rewritten_root.conclusion.visit_value_ids(|value_id| {
                if let Some(new_value) = lookup_value_substitution(&substitutions, value_id)
                    && !pairs.contains(&(value_id, new_value))
                {
                    pairs.push((value_id, new_value));
                }
            });
            if pairs.is_empty() {
                return Ok(None);
            }
            let mut equalities = Vec::new();
            for (old_value, new_value) in pairs {
                let Some(nodes) = ctx.collect_live_value_equality_bridge(old_value, new_value)?
                else {
                    return Ok(None);
                };
                equalities.extend(nodes);
            }
            rewritten_root = terminal_psi::ProofNode {
                conclusion: target_goal.clone(),
                rule: terminal_psi::ProofRule::ValueEqualityTransport {
                    premise: std::sync::Arc::new(rewritten_root),
                    equalities,
                },
            };
        }
        if rewritten_root.conclusion != *target_goal {
            return Ok(None);
        }
        if ctx.has_bound_assumptions || ctx.has_observation_axioms {
            let mut remapped = RemappedProofNodes::default();
            resolve_graft_sentinels(
                &mut rewritten_root,
                ctx.used_assumptions.len(),
                ctx.used_axioms.len(),
                &mut remapped,
            );
        }
        let mut assumptions: Vec<Proposition> = ctx
            .used_assumptions
            .iter()
            .map(|&row_idx| shared.row_proposition(tables, row_idx).clone())
            .collect();
        let mut assumption_rows: Vec<KnowledgeId> = if needs_rows {
            ctx.used_assumptions
                .iter()
                .map(|&row_idx| shared.row_knowledge_id(row_idx))
                .collect()
        } else {
            Vec::new()
        };
        let mut axioms: Vec<Proposition> = ctx
            .used_axioms
            .iter()
            .map(|&row_idx| shared.row_proposition(tables, row_idx).clone())
            .collect();
        let mut axiom_rows: Vec<KnowledgeId> = if needs_rows {
            ctx.used_axioms
                .iter()
                .map(|&row_idx| shared.row_knowledge_id(row_idx))
                .collect()
        } else {
            Vec::new()
        };
        let mut grafted_envelope = ProofEvidenceEnvelope {
            identity: proof_evidence.identity,
            proof_system_marker: proof_evidence.proof_system_marker,
            proof: rewritten_root,
        };
        if let Some((kept_assumptions, kept_axioms)) =
            compact_premises(&mut grafted_envelope, &mut assumptions, &mut axioms)
            && needs_rows
        {
            retain_sorted_indices(&mut assumption_rows, &kept_assumptions);
            retain_sorted_indices(&mut axiom_rows, &kept_axioms);
        }
        Ok(Some(GraftedProof {
            assumptions,
            assumption_rows,
            axioms,
            axiom_rows,
            proof_evidence: grafted_envelope,
        }))
    };
    if let Some(found) = run_pass(&substitutions, false)? {
        return Ok(Some(found));
    }
    if !substitutions.is_empty() {
        return run_pass(&[], goal_changed);
    }
    Ok(None)
}

/// Keep the actual program-point dependencies beside the kernel's accepted
/// proof evidence so a later consumer can reconstruct the same judgment.
///
/// The kernel still checks a compacted copy with unreferenced premises pruned,
/// while the returned `Evidence` keeps the caller's original premise ordinals
/// so `reverify` can replay the saved proof evidence against the same view.
pub(crate) fn verify(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    hypotheses: Hypotheses,
    proof_evidence: ProofEvidenceEnvelope,
) -> Checked<Evidence> {
    verify_with(
        context,
        id,
        obligation,
        goal,
        hypotheses,
        proof_evidence,
        std::convert::identity,
        std::convert::identity,
    )
}

pub(super) fn verify_indexed(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    hypotheses: Hypotheses<&Proposition, &Proposition>,
    proof_evidence: ProofEvidenceEnvelope,
) -> Checked<Evidence> {
    verify_with(
        context,
        id,
        obligation,
        goal,
        hypotheses,
        proof_evidence,
        |kept| kept.into_iter().cloned().collect(),
        |kept| kept.into_iter().cloned().collect(),
    )
}

/// Like [`verify_indexed`], and also returns the kernel-checked compacted
/// assumptions, axioms, and remapped proof envelope for certificate recording.
pub(super) fn verify_indexed_with_premises(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    hypotheses: Hypotheses<&Proposition, &Proposition>,
    proof_evidence: ProofEvidenceEnvelope,
) -> Checked<(
    Evidence,
    Vec<Proposition>,
    Vec<Proposition>,
    ProofEvidenceEnvelope,
)> {
    verify_with_premises(
        context,
        id,
        obligation,
        goal,
        hypotheses,
        proof_evidence,
        |kept| kept.into_iter().cloned().collect(),
        |kept| kept.into_iter().cloned().collect(),
    )
}

// Materialize borrowed assumptions/axioms only after the proof selects its premises.
#[allow(clippy::too_many_arguments)]
fn verify_with<Assumption, Axiom>(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    hypotheses: Hypotheses<Assumption, Axiom>,
    proof_evidence: ProofEvidenceEnvelope,
    materialize_assumptions: impl FnOnce(Vec<Assumption>) -> Vec<Proposition>,
    materialize_axioms: impl FnOnce(Vec<Axiom>) -> Vec<Proposition>,
) -> Checked<Evidence> {
    verify_with_premises(
        context,
        id,
        obligation,
        goal,
        hypotheses,
        proof_evidence,
        materialize_assumptions,
        materialize_axioms,
    )
    .map(|(evidence, _, _, _)| evidence)
}

#[allow(clippy::too_many_arguments)]
fn verify_with_premises<Assumption, Axiom>(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    mut hypotheses: Hypotheses<Assumption, Axiom>,
    proof_evidence: ProofEvidenceEnvelope,
    materialize_assumptions: impl FnOnce(Vec<Assumption>) -> Vec<Proposition>,
    materialize_axioms: impl FnOnce(Vec<Axiom>) -> Vec<Proposition>,
) -> Checked<(
    Evidence,
    Vec<Proposition>,
    Vec<Proposition>,
    ProofEvidenceEnvelope,
)> {
    let old_ambient = hypotheses.assumptions.len();
    let old_graph_axioms = hypotheses.axioms.len();
    let compacted =
        compact_proof_evidence_if_smaller(old_ambient, old_graph_axioms, &proof_evidence).map(
            |(kept_assumptions, kept_axioms, compacted_proof_evidence)| {
                retain_sorted_indices(&mut hypotheses.assumptions, &kept_assumptions);
                retain_sorted_indices(&mut hypotheses.axioms, &kept_axioms);
                compacted_proof_evidence
            },
        );
    let assumptions = materialize_assumptions(hypotheses.assumptions);
    let axioms = materialize_axioms(hypotheses.axioms);
    let checked_proof = compacted.as_ref().unwrap_or(&proof_evidence);
    let fact = verify_proof_evidence(
        context,
        id,
        obligation,
        &goal,
        &assumptions,
        &formed_observation_axioms(&goal, axioms.as_slice()),
        checked_proof,
    )?;
    let recorded_proof = compacted.unwrap_or_else(|| proof_evidence.clone());
    let evidence = Evidence {
        goal,
        assumptions: std::sync::Arc::from(hypotheses.assumption_rows),
        axioms: std::sync::Arc::from(hypotheses.axiom_rows),
        proof_evidence,
        fact,
    };
    Ok((evidence, assumptions, axioms, recorded_proof))
}

/// Like [`verify`], but retains the compacted premise rows and remapped
/// proof evidence in the returned `Evidence` (together with the compacted premise
/// propositions) so reused arrival evidence only depends on the premises the
/// proof actually referenced without cloning the uncompacted hypotheses.
pub(super) fn verify_compacted(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    mut hypotheses: Hypotheses<&Proposition, &Proposition>,
    mut proof_evidence: ProofEvidenceEnvelope,
) -> Checked<(Evidence, Vec<Proposition>, Vec<Proposition>)> {
    compact_for_verification(&mut hypotheses, &mut proof_evidence);
    // Only premises cited by the remapped proof need to outlive the wave.
    let assumptions: Vec<_> = hypotheses.assumptions.iter().copied().cloned().collect();
    let axioms: Vec<_> = hypotheses.axioms.iter().copied().cloned().collect();
    let fact = verify_proof_evidence(
        context,
        id,
        obligation,
        &goal,
        &assumptions,
        &formed_observation_axioms(&goal, axioms.as_slice()),
        &proof_evidence,
    )?;
    let evidence = Evidence {
        goal,
        assumptions: std::sync::Arc::from(hypotheses.assumption_rows),
        axioms: std::sync::Arc::from(hypotheses.axiom_rows),
        proof_evidence,
        fact,
    };
    Ok((evidence, assumptions, axioms))
}

pub(super) fn verify_compacted_only(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    mut hypotheses: Hypotheses<&Proposition, &Proposition>,
    mut proof_evidence: ProofEvidenceEnvelope,
) -> Checked<(
    Vec<Proposition>,
    Vec<Proposition>,
    ProofEvidenceEnvelope,
    Box<[KnowledgeId]>,
)> {
    compact_for_verification(&mut hypotheses, &mut proof_evidence);
    let assumptions: Vec<_> = hypotheses.assumptions.iter().copied().cloned().collect();
    let axioms: Vec<_> = hypotheses.axioms.iter().copied().cloned().collect();
    let full_axioms = formed_observation_axioms(goal, axioms.as_slice());
    artifacts::compile_timings::counters::record_kernel_verification();
    #[cfg(feature = "publication-profile")]
    let _sample = crate::reports::profile::VERIFY.start(assumptions.len() + full_axioms.len());
    if let proof_admission::ProofRule::Primitive(judgment) = proof_evidence.proof.rule
        && assumptions.is_empty()
        && full_axioms.is_empty()
        && proof_evidence.proof.conclusion == *goal
    {
        let obligation_record = Obligation {
            id: obligation,
            proposition: goal.clone(),
            class: ObligationClass::Derivable,
        };
        verify_obligation(
            context,
            &obligation_record,
            &[],
            &[],
            EvidenceRoute::KernelDerived(judgment),
        )
        .map_err(|error| {
            unproved(
                id,
                obligation,
                UnprovedCause::KernelRefused,
                format!("kernel {error}"),
            )
        })?;
        let used_rows = hypotheses.assumption_rows.into_boxed_slice();
        return Ok((assumptions, axioms, proof_evidence, used_rows));
    }
    proof_admission::verify_proof_evidence_borrowed(
        context,
        goal,
        &assumptions,
        &full_axioms,
        proof_evidence.as_ref(),
    )
    .map_err(|error| {
        unproved(
            id,
            obligation,
            UnprovedCause::KernelRefused,
            format!("kernel {error}"),
        )
    })?;
    let used_rows = hypotheses.assumption_rows.into_boxed_slice();
    Ok((assumptions, axioms, proof_evidence, used_rows))
}

/// One compacted proof waiting for tier-grouped batch kernel verification.
pub(crate) struct PendingBatchProof {
    pub(crate) obligation: ObligationId,
    pub(crate) point: ProgramPoint,
    pub(crate) goal: Proposition,
    pub(crate) assumption_rows: Box<[KnowledgeId]>,
    pub(crate) axiom_rows: Box<[KnowledgeId]>,
    pub(crate) assumptions: Box<[Proposition]>,
    pub(crate) axioms: Box<[Proposition]>,
    /// Present only when observation-bound axioms were appended beyond `axioms`.
    pub(crate) extended_axioms: Option<Box<[Proposition]>>,
    pub(crate) proof_evidence: ProofEvidenceEnvelope,
    pub(crate) tier: u8,
    pub(crate) node_count: usize,
    /// Pre-encoded seal from Pass 1 that can be reused directly on `OperationSafety`
    /// acceptance without re-serializing the proof tree.
    pub(crate) existing_seal: Option<terminal_codec::ObligationEvidenceSeal>,
    /// True when this pending proof originated from a Pass 1 / stdlib certificate
    /// so any kernel mismatch falls back to full prover search instead of failing.
    pub(crate) from_certificate: bool,
    /// True when this pending proof was speculatively grafted and has a non-trivial
    /// rejection rate, so it should be batched separately in smaller chunks.
    pub(crate) speculative_graft: bool,
}

impl PendingBatchProof {
    #[inline]
    pub(crate) fn full_axioms(&self) -> &[Proposition] {
        self.extended_axioms.as_deref().unwrap_or(&self.axioms)
    }
}

/// Fused single-pass tier classifier and syntax-node counter for a compacted
/// `PendingBatchProof`, matching `proof_admission`'s `IntegerTheoryTier`
/// buckets and `closed_predicates::PredicateBudget` (`NODE_LIMIT = 4096`)
/// without per-proposition stack allocations or double tree traversals.
fn classify_and_count_batch_item(
    goal: &Proposition,
    assumptions: &[Proposition],
    full_axioms: &[Proposition],
    proof: &terminal_psi::ProofNode,
) -> (u8, usize) {
    use semantic_vocabulary::{IntegerMathTerm, ScalarTerm};
    use terminal_psi::ProofRule;

    const TIER_NONE: u8 = 0;
    const TIER_CORE: u8 = 1;
    const TIER_ORDER: u8 = 2;
    const TIER_STANDARD: u8 = 3;
    const TIER_DIV: u8 = 4;
    const TIER_BITWISE: u8 = 5;
    const TIER_DIV_BITWISE: u8 = 6;
    const TIER_IEEE_ARITH: u8 = 7;
    const TIER_IEEE_DIV_SQRT: u8 = 8;

    let mut base = TIER_NONE;
    let mut div = false;
    let mut bitwise = false;
    let mut ieee_arith = false;
    let mut nodes = 0usize;

    let mut prop_stack: Vec<&Proposition> =
        Vec::with_capacity(1 + assumptions.len() + full_axioms.len());
    let mut scalar_stack: Vec<&ScalarTerm> = Vec::new();
    let mut math_stack: Vec<&IntegerMathTerm> = Vec::new();

    prop_stack.push(goal);
    for assumption in assumptions {
        prop_stack.push(assumption);
    }
    for axiom in full_axioms {
        prop_stack.push(axiom);
    }

    fn drain_stacks<'a>(
        prop_stack: &mut Vec<&'a Proposition>,
        scalar_stack: &mut Vec<&'a ScalarTerm>,
        math_stack: &mut Vec<&'a IntegerMathTerm>,
        base: &mut u8,
        div: &mut bool,
        bitwise: &mut bool,
        ieee_arith: &mut bool,
        nodes: &mut usize,
    ) {
        while !prop_stack.is_empty() || !scalar_stack.is_empty() || !math_stack.is_empty() {
            if let Some(current) = prop_stack.pop() {
                *nodes = nodes.saturating_add(1);
                match current {
                    Proposition::Equal(left, right) => {
                        scalar_stack.push(left);
                        scalar_stack.push(right);
                    }
                    Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
                        *base = (*base).max(TIER_CORE);
                        scalar_stack.push(left);
                        scalar_stack.push(right);
                    }
                    Proposition::IntegerMathEqual(left, right)
                    | Proposition::IntegerMathLessThan(left, right)
                    | Proposition::IntegerMathLessOrEqual(left, right) => {
                        *base = (*base).max(TIER_CORE);
                        math_stack.push(left);
                        math_stack.push(right);
                    }
                    Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                        for part in parts {
                            prop_stack.push(part);
                        }
                    }
                    Proposition::Implication {
                        premise,
                        conclusion,
                    } => {
                        prop_stack.push(premise);
                        prop_stack.push(conclusion);
                    }
                    Proposition::IsMere(inner)
                    | Proposition::Squash(inner)
                    | Proposition::Boxed(inner)
                    | Proposition::Universal { body: inner, .. } => prop_stack.push(inner),
                    Proposition::StructuralCaseMembership { subject, .. } => {
                        *nodes = nodes.saturating_add(subject.path().len());
                    }
                    Proposition::IeeeFloatComparison { left, right, .. } => {
                        *ieee_arith = true;
                        *nodes = nodes.saturating_add(left.path().len() + right.path().len());
                    }
                    Proposition::ScalarIeeeFloatComparison { left, right, .. } => {
                        *ieee_arith = true;
                        scalar_stack.push(left);
                        scalar_stack.push(right);
                    }
                    Proposition::FloatIntegerConversion(conversion) => {
                        *ieee_arith = true;
                        *nodes = nodes.saturating_add(8);
                        scalar_stack.push(&conversion.source);
                        scalar_stack.push(&conversion.result);
                    }
                    Proposition::IeeeFloatIntegerExact { source, .. } => {
                        *ieee_arith = true;
                        *nodes = nodes.saturating_add(8);
                        scalar_stack.push(source);
                    }
                    Proposition::IntegerIeeeFloatExact { source, .. } => {
                        *base = (*base).max(TIER_STANDARD);
                        *nodes = nodes.saturating_add(8);
                        scalar_stack.push(source);
                    }
                    Proposition::PortWritten { port, byte } => {
                        scalar_stack.push(port);
                        scalar_stack.push(byte);
                    }
                    Proposition::ModelSpecificWritten { index, value } => {
                        scalar_stack.push(index);
                        scalar_stack.push(value);
                    }
                    Proposition::DeclarationIdentity(clause) => {
                        *nodes = nodes.saturating_add(8);
                        if clause.is_float_meaning() {
                            *ieee_arith = true;
                        } else {
                            for value in &clause.values {
                                if let semantic_vocabulary::ClauseOperand::Scalar(term) =
                                    &value.operand
                                {
                                    scalar_stack.push(term);
                                }
                            }
                        }
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::ContentConservation(_) => {
                        *nodes = nodes.saturating_add(1);
                    }
                }
            } else if let Some(term) = math_stack.pop() {
                *nodes = nodes.saturating_add(1);
                match term {
                    IntegerMathTerm::IntegerLiteral(_) | IntegerMathTerm::MathValue { .. } => {
                        *base = (*base).max(TIER_CORE);
                    }
                    IntegerMathTerm::Embed(scalar) => {
                        *base = (*base).max(TIER_CORE);
                        scalar_stack.push(scalar);
                    }
                    IntegerMathTerm::Add(left, right) | IntegerMathTerm::Subtract(left, right) => {
                        *base = (*base).max(TIER_ORDER);
                        math_stack.push(left);
                        math_stack.push(right);
                    }
                    IntegerMathTerm::Multiply(left, right)
                    | IntegerMathTerm::ShiftLeft {
                        value: left,
                        count: right,
                    } => {
                        *base = (*base).max(TIER_STANDARD);
                        math_stack.push(left);
                        math_stack.push(right);
                    }
                    IntegerMathTerm::Quotient(left, right)
                    | IntegerMathTerm::Remainder(left, right) => {
                        *div = true;
                        math_stack.push(left);
                        math_stack.push(right);
                    }
                }
            } else if let Some(term) = scalar_stack.pop() {
                *nodes = nodes.saturating_add(1);
                match term {
                    ScalarTerm::Value { scalar_type, .. }
                    | ScalarTerm::Application { scalar_type, .. } => match scalar_type {
                        ScalarType::Integer(_) => *base = (*base).max(TIER_CORE),
                        ScalarType::IeeeFloat(_) => *ieee_arith = true,
                        ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {}
                    },
                    ScalarTerm::Boolean(_) => {}
                    ScalarTerm::Integer { .. } | ScalarTerm::WideInteger { .. } => {
                        *base = (*base).max(TIER_CORE);
                    }
                    ScalarTerm::IeeeFloatLiteral(_) | ScalarTerm::IeeeFloatBits { .. } => {
                        *ieee_arith = true;
                    }
                    ScalarTerm::BooleanField { path, .. }
                    | ScalarTerm::ByteSequencePredicate { path, .. } => {
                        *nodes = nodes.saturating_add(path.len());
                    }
                    ScalarTerm::IntegerField { path, .. } | ScalarTerm::ViewExtent { path, .. } => {
                        *base = (*base).max(TIER_CORE);
                        *nodes = nodes.saturating_add(path.len());
                    }
                    ScalarTerm::IeeeFloatField { path, .. } => {
                        *ieee_arith = true;
                        *nodes = nodes.saturating_add(path.len());
                    }
                    ScalarTerm::BooleanNot { operand } => scalar_stack.push(operand),
                    ScalarTerm::IntegerBitwiseNot { operand, .. } => {
                        *bitwise = true;
                        scalar_stack.push(operand);
                    }
                    ScalarTerm::IntegerWiden { operand, .. }
                    | ScalarTerm::IntegerExactCast { operand, .. } => {
                        *base = (*base).max(TIER_CORE);
                        scalar_stack.push(operand);
                    }
                    ScalarTerm::BooleanEqual { left, right } => {
                        scalar_stack.push(left);
                        scalar_stack.push(right);
                    }
                    ScalarTerm::ExactIntegerAdd { left, right, .. }
                    | ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
                        *base = (*base).max(TIER_ORDER);
                        scalar_stack.push(left);
                        scalar_stack.push(right);
                    }
                    ScalarTerm::IntegerEqual { left, right, .. }
                    | ScalarTerm::IntegerLessThan { left, right, .. }
                    | ScalarTerm::IntegerLessOrEqual { left, right, .. }
                    | ScalarTerm::ExactIntegerMultiply { left, right, .. }
                    | ScalarTerm::SaturatingIntegerAdd { left, right, .. }
                    | ScalarTerm::SaturatingIntegerSubtract { left, right, .. }
                    | ScalarTerm::SaturatingIntegerMultiply { left, right, .. } => {
                        *base = (*base).max(TIER_STANDARD);
                        scalar_stack.push(left);
                        scalar_stack.push(right);
                    }
                    ScalarTerm::IntegerBitwiseAnd { left, right, .. }
                    | ScalarTerm::IntegerBitwiseOr { left, right, .. }
                    | ScalarTerm::IntegerBitwiseXor { left, right, .. } => {
                        *bitwise = true;
                        scalar_stack.push(left);
                        scalar_stack.push(right);
                    }
                    ScalarTerm::ExactIntegerDivide { left, right, .. }
                    | ScalarTerm::ExactIntegerRemainder { left, right, .. }
                    | ScalarTerm::WrappingIntegerAdd { left, right, .. }
                    | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
                    | ScalarTerm::WrappingIntegerMultiply { left, right, .. }
                    | ScalarTerm::WrappingIntegerDivide { left, right, .. }
                    | ScalarTerm::WrappingIntegerRemainder { left, right, .. }
                    | ScalarTerm::SaturatingIntegerDivide { left, right, .. }
                    | ScalarTerm::SaturatingIntegerRemainder { left, right, .. } => {
                        *div = true;
                        scalar_stack.push(left);
                        scalar_stack.push(right);
                    }
                    ScalarTerm::WrappingIntegerShiftLeft { value, count, .. }
                    | ScalarTerm::WrappingIntegerShiftRight { value, count, .. }
                    | ScalarTerm::ExactIntegerShiftLeft { value, count, .. }
                    | ScalarTerm::ExactIntegerShiftRight { value, count, .. } => {
                        *div = true;
                        scalar_stack.push(value);
                        scalar_stack.push(count);
                    }
                    ScalarTerm::DeclarationApplication {
                        arguments,
                        scalar_type,
                        ..
                    } => {
                        match scalar_type {
                            ScalarType::Integer(_) => *base = (*base).max(TIER_CORE),
                            ScalarType::IeeeFloat(_) => *ieee_arith = true,
                            ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {}
                        }
                        for arg in arguments {
                            scalar_stack.push(arg);
                        }
                    }
                    ScalarTerm::StructuralRead {
                        path, scalar_type, ..
                    } => {
                        match scalar_type {
                            ScalarType::Integer(_) => *base = (*base).max(TIER_CORE),
                            ScalarType::IeeeFloat(_) => *ieee_arith = true,
                            ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {}
                        }
                        *nodes = nodes.saturating_add(path.len() * 2 + 4);
                        for step in path {
                            if let semantic_vocabulary::ScalarReadProjection::Index(index) = step {
                                scalar_stack.push(index);
                            }
                        }
                    }
                }
            }
        }
    }

    drain_stacks(
        &mut prop_stack,
        &mut scalar_stack,
        &mut math_stack,
        &mut base,
        &mut div,
        &mut bitwise,
        &mut ieee_arith,
        &mut nodes,
    );

    let mut visited = PtrMap::<()>::default();
    let mut node_stack = vec![proof];
    while let Some(node) = node_stack.pop() {
        let addr = node as *const terminal_psi::ProofNode as usize;
        if visited.get(&addr).is_some() {
            continue;
        }
        visited.insert(addr, ());
        prop_stack.push(&node.conclusion);
        drain_stacks(
            &mut prop_stack,
            &mut scalar_stack,
            &mut math_stack,
            &mut base,
            &mut div,
            &mut bitwise,
            &mut ieee_arith,
            &mut nodes,
        );
        match &node.rule {
            ProofRule::Primitive(
                proof_admission::PrimitiveJudgment::ClosedIntegerRelation
                | proof_admission::PrimitiveJudgment::IntegerCarrierBound,
            ) => {
                base = base.max(TIER_ORDER);
            }
            ProofRule::IntegerFloatExact => {
                ieee_arith = true;
            }
            ProofRule::FloatIntegerConversion { premise, computed } => {
                ieee_arith = true;
                node_stack.push(premise);
                if let Some(comp) = computed {
                    node_stack.push(comp);
                }
            }
            ProofRule::IeeeFloatOrderChain(nodes) | ProofRule::FloatMeaningNormalization(nodes) => {
                ieee_arith = true;
                for sub in nodes {
                    node_stack.push(sub);
                }
            }
            ProofRule::IntegerMathRemainderZero(nodes) => {
                div = true;
                for sub in nodes {
                    node_stack.push(sub);
                }
            }
            ProofRule::IntegerOrderWeakening { relation }
            | ProofRule::IntegerOrderDiscreteness { relation } => {
                base = base.max(TIER_ORDER);
                node_stack.push(relation);
            }
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: first,
                middle_less_or_equal_right: second,
            }
            | ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: first,
                middle_to_right: second,
            }
            | ProofRule::IntegerOrderAntisymmetry {
                forward: first,
                backward: second,
            }
            | ProofRule::IntegerOrderSubstitution {
                relation: first,
                equality: second,
                ..
            } => {
                base = base.max(TIER_ORDER);
                node_stack.push(first);
                node_stack.push(second);
            }
            ProofRule::IntegerMathOrderTranslation { relation, .. } => {
                base = base.max(TIER_STANDARD);
                node_stack.push(relation);
            }
            ProofRule::IntegerPowerOfTwoOrder { order } => {
                base = base.max(TIER_STANDARD);
                node_stack.push(order);
            }
            ProofRule::IntegerMultiplyOrder {
                nonnegative: first,
                relation: second,
            }
            | ProofRule::IntegerSubtractOrder {
                difference: first,
                positive: second,
            }
            | ProofRule::IntegerAddOrder {
                sum: first,
                positive: second,
            } => {
                base = base.max(TIER_STANDARD);
                node_stack.push(first);
                node_stack.push(second);
            }
            ProofRule::IntegerSubtractAntitone {
                smaller,
                larger,
                order,
            } => {
                base = base.max(TIER_STANDARD);
                node_stack.push(smaller);
                node_stack.push(larger);
                node_stack.push(order);
            }
            ProofRule::IntegerAffineBound { root_bound, .. }
            | ProofRule::IntegerCastBound { root_bound, .. } => {
                base = base.max(TIER_STANDARD);
                node_stack.push(root_bound);
            }
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound,
                right_bound,
                ..
            }
            | ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound,
                right_bound,
                ..
            } => {
                base = base.max(TIER_STANDARD);
                node_stack.push(left_bound);
                node_stack.push(right_bound);
            }
            ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {
                base = base.max(TIER_STANDARD);
            }
            ProofRule::StructuralCaseExhaustion
            | ProofRule::Primitive(_)
            | ProofRule::Assumption { .. }
            | ProofRule::SemanticAxiom { .. } => {}
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            } => {
                node_stack.push(premise);
                for eq in equalities {
                    node_stack.push(eq);
                }
            }
            ProofRule::PredicateDenotation { premise }
            | ProofRule::ConjunctionElimination {
                conjunction: premise,
                ..
            }
            | ProofRule::DisjunctionIntroduction {
                disjunct: premise, ..
            }
            | ProofRule::ImplicationIntroduction { body: premise }
            | ProofRule::EqualitySymmetry { equality: premise } => {
                node_stack.push(premise);
            }
            ProofRule::ConjunctionIntroduction(nodes) => {
                for sub in nodes {
                    node_stack.push(sub);
                }
            }
            ProofRule::DisjunctionElimination {
                disjunction,
                branches,
            } => {
                node_stack.push(disjunction);
                for branch in branches {
                    node_stack.push(branch);
                }
            }
            ProofRule::ImplicationElimination {
                implication: first,
                premise: second,
            }
            | ProofRule::EqualityTransitivity {
                left_equals_middle: first,
                middle_equals_right: second,
            } => {
                node_stack.push(first);
                node_stack.push(second);
            }
        }
    }

    let tier = if ieee_arith && (div || bitwise) {
        TIER_IEEE_DIV_SQRT
    } else if ieee_arith {
        TIER_IEEE_ARITH
    } else if div && bitwise {
        TIER_DIV_BITWISE
    } else if bitwise {
        TIER_BITWISE
    } else if div {
        TIER_DIV
    } else {
        base
    };
    (tier, nodes)
}

pub(super) fn prepare_pending_batch_proof(
    obligation: ObligationId,
    point: ProgramPoint,
    goal: Proposition,
    mut hypotheses: Hypotheses<&Proposition, &Proposition>,
    mut proof_evidence: ProofEvidenceEnvelope,
) -> PendingBatchProof {
    compact_for_verification(&mut hypotheses, &mut proof_evidence);
    let assumptions: Box<[Proposition]> = hypotheses
        .assumptions
        .iter()
        .copied()
        .cloned()
        .collect::<Vec<_>>()
        .into_boxed_slice();
    let extra = extra_observation_axioms(&goal);
    let axioms: Box<[Proposition]> = hypotheses
        .axioms
        .iter()
        .copied()
        .cloned()
        .collect::<Vec<_>>()
        .into_boxed_slice();
    let extended_axioms: Option<Box<[Proposition]>> = if extra.is_empty() {
        None
    } else {
        let mut combined = Vec::with_capacity(axioms.len() + extra.len());
        combined.extend(axioms.iter().cloned());
        combined.extend(extra);
        Some(combined.into_boxed_slice())
    };
    let assumption_rows: Box<[KnowledgeId]> = hypotheses.assumption_rows.into_boxed_slice();
    let axiom_rows: Box<[KnowledgeId]> = hypotheses.axiom_rows.into_boxed_slice();
    let full_axioms = extended_axioms.as_deref().unwrap_or(&axioms);
    let (tier, node_count) =
        classify_and_count_batch_item(&goal, &assumptions, full_axioms, &proof_evidence.proof);
    PendingBatchProof {
        obligation,
        point,
        goal,
        assumption_rows,
        axiom_rows,
        assumptions,
        axioms,
        extended_axioms,
        proof_evidence,
        tier,
        node_count,
        existing_seal: None,
        from_certificate: false,
        speculative_graft: false,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn prepare_pending_certificate_proof(
    obligation: ObligationId,
    point: ProgramPoint,
    goal: Proposition,
    assumption_rows: Vec<KnowledgeId>,
    axiom_rows: Vec<KnowledgeId>,
    assumptions: Vec<Proposition>,
    axioms: Vec<Proposition>,
    proof_evidence: ProofEvidenceEnvelope,
    existing_seal: Option<terminal_codec::ObligationEvidenceSeal>,
    from_certificate: bool,
    speculative_graft: bool,
) -> PendingBatchProof {
    let extra = extra_observation_axioms(&goal);
    let existing_seal = if extra.is_empty() {
        existing_seal
    } else {
        None
    };
    let assumptions = assumptions.into_boxed_slice();
    let axioms = axioms.into_boxed_slice();
    let extended_axioms: Option<Box<[Proposition]>> = if extra.is_empty() {
        None
    } else {
        let mut combined = Vec::with_capacity(axioms.len() + extra.len());
        combined.extend(axioms.iter().cloned());
        combined.extend(extra);
        Some(combined.into_boxed_slice())
    };
    let full_axioms = extended_axioms.as_deref().unwrap_or(&axioms);
    let (tier, node_count) =
        classify_and_count_batch_item(&goal, &assumptions, full_axioms, &proof_evidence.proof);
    PendingBatchProof {
        obligation,
        point,
        goal,
        assumption_rows: assumption_rows.into_boxed_slice(),
        axiom_rows: axiom_rows.into_boxed_slice(),
        assumptions,
        axioms,
        extended_axioms,
        proof_evidence,
        tier,
        node_count,
        existing_seal,
        from_certificate,
        speculative_graft,
    }
}

struct ChunkProofInterner {
    nodes: Vec<std::sync::Arc<terminal_psi::ProofNode>>,
    hashes: Vec<u64>,
    slots: Vec<u32>,
}

impl ChunkProofInterner {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            hashes: Vec::new(),
            slots: Vec::new(),
        }
    }

    fn clear(&mut self) {
        self.nodes.clear();
        self.hashes.clear();
        self.slots.clear();
    }

    fn shallow_hash(node: &terminal_psi::ProofNode) -> u64 {
        use std::hash::{BuildHasher as _, Hash as _, Hasher as _};
        use terminal_psi::ProofRule;
        let mut hasher = arena::BuildIndexHasher.build_hasher();
        node.conclusion.hash(&mut hasher);
        std::mem::discriminant(&node.rule).hash(&mut hasher);
        let ptr =
            |arc: &std::sync::Arc<terminal_psi::ProofNode>| std::sync::Arc::as_ptr(arc) as usize;
        match &node.rule {
            ProofRule::IntegerFloatExact | ProofRule::StructuralCaseExhaustion => {}
            ProofRule::Primitive(judgment) => {
                std::mem::discriminant(judgment).hash(&mut hasher);
            }
            ProofRule::SemanticAxiom { index } | ProofRule::Assumption { index } => {
                index.hash(&mut hasher);
            }
            ProofRule::FloatIntegerConversion { premise, computed } => {
                ptr(premise).hash(&mut hasher);
                computed.as_ref().map(ptr).hash(&mut hasher);
            }
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            } => {
                ptr(premise).hash(&mut hasher);
                equalities.len().hash(&mut hasher);
                for eq in equalities {
                    ptr(eq).hash(&mut hasher);
                }
            }
            ProofRule::PredicateDenotation { premise }
            | ProofRule::ImplicationIntroduction { body: premise }
            | ProofRule::EqualitySymmetry { equality: premise }
            | ProofRule::IntegerOrderWeakening { relation: premise }
            | ProofRule::IntegerOrderDiscreteness { relation: premise }
            | ProofRule::IntegerPowerOfTwoOrder { order: premise } => {
                ptr(premise).hash(&mut hasher);
            }
            ProofRule::ConjunctionElimination {
                conjunction,
                conjunct,
            } => {
                ptr(conjunction).hash(&mut hasher);
                conjunct.hash(&mut hasher);
            }
            ProofRule::DisjunctionIntroduction { disjunct, index } => {
                ptr(disjunct).hash(&mut hasher);
                index.hash(&mut hasher);
            }
            ProofRule::IntegerMathOrderTranslation { relation, addend } => {
                ptr(relation).hash(&mut hasher);
                addend.as_ref().hash(&mut hasher);
            }
            ProofRule::ConjunctionIntroduction(nodes)
            | ProofRule::IeeeFloatOrderChain(nodes)
            | ProofRule::FloatMeaningNormalization(nodes)
            | ProofRule::IntegerMathRemainderZero(nodes) => {
                nodes.len().hash(&mut hasher);
                for sub in nodes {
                    ptr(sub).hash(&mut hasher);
                }
            }
            ProofRule::DisjunctionElimination {
                disjunction,
                branches,
            } => {
                ptr(disjunction).hash(&mut hasher);
                branches.len().hash(&mut hasher);
                for branch in branches {
                    ptr(branch).hash(&mut hasher);
                }
            }
            ProofRule::ImplicationElimination {
                implication: first,
                premise: second,
            }
            | ProofRule::EqualityTransitivity {
                left_equals_middle: first,
                middle_equals_right: second,
            }
            | ProofRule::IntegerMultiplyOrder {
                nonnegative: first,
                relation: second,
            }
            | ProofRule::IntegerOrderAntisymmetry {
                forward: first,
                backward: second,
            }
            | ProofRule::IntegerSubtractOrder {
                difference: first,
                positive: second,
            }
            | ProofRule::IntegerAddOrder {
                sum: first,
                positive: second,
            }
            | ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: first,
                middle_less_or_equal_right: second,
            }
            | ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle: first,
                middle_to_right: second,
            } => {
                ptr(first).hash(&mut hasher);
                ptr(second).hash(&mut hasher);
            }
            ProofRule::IntegerOrderSubstitution {
                relation,
                equality,
                endpoint,
            } => {
                ptr(relation).hash(&mut hasher);
                ptr(equality).hash(&mut hasher);
                endpoint.hash(&mut hasher);
            }
            ProofRule::IntegerSubtractAntitone {
                smaller,
                larger,
                order,
            } => {
                ptr(smaller).hash(&mut hasher);
                ptr(larger).hash(&mut hasher);
                ptr(order).hash(&mut hasher);
            }
            ProofRule::IntegerAffineBound {
                root_bound,
                witness,
            } => {
                ptr(root_bound).hash(&mut hasher);
                witness.root.hash(&mut hasher);
                witness.target.hash(&mut hasher);
                witness.definition_axioms.hash(&mut hasher);
                witness.literal_axioms.hash(&mut hasher);
            }
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            }
            | ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound,
                right_bound,
                definition_axiom,
            } => {
                ptr(left_bound).hash(&mut hasher);
                ptr(right_bound).hash(&mut hasher);
                definition_axiom.hash(&mut hasher);
            }
            ProofRule::IntegerCastBound {
                root_bound,
                witness,
            } => {
                ptr(root_bound).hash(&mut hasher);
                witness.root.hash(&mut hasher);
                witness.target.hash(&mut hasher);
                witness.definition_axioms.hash(&mut hasher);
            }
            ProofRule::IntegerCorrelatedForbiddenRoots { witness } => {
                witness.definition_axiom_count.hash(&mut hasher);
                witness.lower_bound_axiom.hash(&mut hasher);
                witness.upper_bound_axiom.hash(&mut hasher);
            }
        }
        hasher.finish()
    }

    fn shallow_eq(left: &terminal_psi::ProofNode, right: &terminal_psi::ProofNode) -> bool {
        use terminal_psi::ProofRule;
        if left.conclusion != right.conclusion {
            return false;
        }
        let arc_slice_eq =
            |a: &[std::sync::Arc<terminal_psi::ProofNode>],
             b: &[std::sync::Arc<terminal_psi::ProofNode>]| {
                a.len() == b.len() && a.iter().zip(b).all(|(x, y)| std::sync::Arc::ptr_eq(x, y))
            };
        match (&left.rule, &right.rule) {
            (ProofRule::IntegerFloatExact, ProofRule::IntegerFloatExact)
            | (ProofRule::StructuralCaseExhaustion, ProofRule::StructuralCaseExhaustion) => true,
            (ProofRule::Primitive(a), ProofRule::Primitive(b)) => a == b,
            (ProofRule::SemanticAxiom { index: a }, ProofRule::SemanticAxiom { index: b })
            | (ProofRule::Assumption { index: a }, ProofRule::Assumption { index: b }) => a == b,
            (
                ProofRule::FloatIntegerConversion {
                    premise: pa,
                    computed: ca,
                },
                ProofRule::FloatIntegerConversion {
                    premise: pb,
                    computed: cb,
                },
            ) => {
                std::sync::Arc::ptr_eq(pa, pb)
                    && ((ca.is_none() && cb.is_none())
                        || ca
                            .as_ref()
                            .zip(cb.as_ref())
                            .is_some_and(|(x, y)| std::sync::Arc::ptr_eq(x, y)))
            }
            (
                ProofRule::ValueEqualityTransport {
                    premise: pa,
                    equalities: ea,
                },
                ProofRule::ValueEqualityTransport {
                    premise: pb,
                    equalities: eb,
                },
            ) => std::sync::Arc::ptr_eq(pa, pb) && arc_slice_eq(ea, eb),
            (
                ProofRule::PredicateDenotation { premise: a },
                ProofRule::PredicateDenotation { premise: b },
            )
            | (
                ProofRule::ImplicationIntroduction { body: a },
                ProofRule::ImplicationIntroduction { body: b },
            )
            | (
                ProofRule::EqualitySymmetry { equality: a },
                ProofRule::EqualitySymmetry { equality: b },
            )
            | (
                ProofRule::IntegerOrderWeakening { relation: a },
                ProofRule::IntegerOrderWeakening { relation: b },
            )
            | (
                ProofRule::IntegerOrderDiscreteness { relation: a },
                ProofRule::IntegerOrderDiscreteness { relation: b },
            )
            | (
                ProofRule::IntegerPowerOfTwoOrder { order: a },
                ProofRule::IntegerPowerOfTwoOrder { order: b },
            ) => std::sync::Arc::ptr_eq(a, b),
            (
                ProofRule::ConjunctionElimination {
                    conjunction: a,
                    conjunct: ia,
                },
                ProofRule::ConjunctionElimination {
                    conjunction: b,
                    conjunct: ib,
                },
            ) => ia == ib && std::sync::Arc::ptr_eq(a, b),
            (
                ProofRule::DisjunctionIntroduction {
                    disjunct: a,
                    index: ia,
                },
                ProofRule::DisjunctionIntroduction {
                    disjunct: b,
                    index: ib,
                },
            ) => ia == ib && std::sync::Arc::ptr_eq(a, b),
            (
                ProofRule::IntegerMathOrderTranslation {
                    relation: ra,
                    addend: aa,
                },
                ProofRule::IntegerMathOrderTranslation {
                    relation: rb,
                    addend: ab,
                },
            ) => std::sync::Arc::ptr_eq(ra, rb) && aa == ab,
            (ProofRule::ConjunctionIntroduction(a), ProofRule::ConjunctionIntroduction(b))
            | (ProofRule::IeeeFloatOrderChain(a), ProofRule::IeeeFloatOrderChain(b))
            | (ProofRule::FloatMeaningNormalization(a), ProofRule::FloatMeaningNormalization(b))
            | (ProofRule::IntegerMathRemainderZero(a), ProofRule::IntegerMathRemainderZero(b)) => {
                arc_slice_eq(a, b)
            }
            (
                ProofRule::DisjunctionElimination {
                    disjunction: da,
                    branches: ba,
                },
                ProofRule::DisjunctionElimination {
                    disjunction: db,
                    branches: bb,
                },
            ) => std::sync::Arc::ptr_eq(da, db) && arc_slice_eq(ba, bb),
            (
                ProofRule::ImplicationElimination {
                    implication: a1,
                    premise: a2,
                },
                ProofRule::ImplicationElimination {
                    implication: b1,
                    premise: b2,
                },
            )
            | (
                ProofRule::EqualityTransitivity {
                    left_equals_middle: a1,
                    middle_equals_right: a2,
                },
                ProofRule::EqualityTransitivity {
                    left_equals_middle: b1,
                    middle_equals_right: b2,
                },
            )
            | (
                ProofRule::IntegerMultiplyOrder {
                    nonnegative: a1,
                    relation: a2,
                },
                ProofRule::IntegerMultiplyOrder {
                    nonnegative: b1,
                    relation: b2,
                },
            )
            | (
                ProofRule::IntegerOrderAntisymmetry {
                    forward: a1,
                    backward: a2,
                },
                ProofRule::IntegerOrderAntisymmetry {
                    forward: b1,
                    backward: b2,
                },
            )
            | (
                ProofRule::IntegerSubtractOrder {
                    difference: a1,
                    positive: a2,
                },
                ProofRule::IntegerSubtractOrder {
                    difference: b1,
                    positive: b2,
                },
            )
            | (
                ProofRule::IntegerAddOrder {
                    sum: a1,
                    positive: a2,
                },
                ProofRule::IntegerAddOrder {
                    sum: b1,
                    positive: b2,
                },
            )
            | (
                ProofRule::IntegerLessOrEqualTransitivity {
                    left_less_or_equal_middle: a1,
                    middle_less_or_equal_right: a2,
                },
                ProofRule::IntegerLessOrEqualTransitivity {
                    left_less_or_equal_middle: b1,
                    middle_less_or_equal_right: b2,
                },
            )
            | (
                ProofRule::IntegerStrictOrderTransitivity {
                    left_to_middle: a1,
                    middle_to_right: a2,
                },
                ProofRule::IntegerStrictOrderTransitivity {
                    left_to_middle: b1,
                    middle_to_right: b2,
                },
            ) => std::sync::Arc::ptr_eq(a1, b1) && std::sync::Arc::ptr_eq(a2, b2),
            (
                ProofRule::IntegerOrderSubstitution {
                    relation: a1,
                    equality: a2,
                    endpoint: ea,
                },
                ProofRule::IntegerOrderSubstitution {
                    relation: b1,
                    equality: b2,
                    endpoint: eb,
                },
            ) => ea == eb && std::sync::Arc::ptr_eq(a1, b1) && std::sync::Arc::ptr_eq(a2, b2),
            (
                ProofRule::IntegerSubtractAntitone {
                    smaller: a1,
                    larger: a2,
                    order: a3,
                },
                ProofRule::IntegerSubtractAntitone {
                    smaller: b1,
                    larger: b2,
                    order: b3,
                },
            ) => {
                std::sync::Arc::ptr_eq(a1, b1)
                    && std::sync::Arc::ptr_eq(a2, b2)
                    && std::sync::Arc::ptr_eq(a3, b3)
            }
            (
                ProofRule::IntegerAffineBound {
                    root_bound: a,
                    witness: wa,
                },
                ProofRule::IntegerAffineBound {
                    root_bound: b,
                    witness: wb,
                },
            ) => std::sync::Arc::ptr_eq(a, b) && wa == wb,
            (
                ProofRule::IntegerExactAddDefinitionBound {
                    left_bound: a1,
                    right_bound: a2,
                    definition_axiom: da,
                },
                ProofRule::IntegerExactAddDefinitionBound {
                    left_bound: b1,
                    right_bound: b2,
                    definition_axiom: db,
                },
            )
            | (
                ProofRule::IntegerExactSubtractDefinitionBound {
                    left_bound: a1,
                    right_bound: a2,
                    definition_axiom: da,
                },
                ProofRule::IntegerExactSubtractDefinitionBound {
                    left_bound: b1,
                    right_bound: b2,
                    definition_axiom: db,
                },
            ) => da == db && std::sync::Arc::ptr_eq(a1, b1) && std::sync::Arc::ptr_eq(a2, b2),
            (
                ProofRule::IntegerCastBound {
                    root_bound: a,
                    witness: wa,
                },
                ProofRule::IntegerCastBound {
                    root_bound: b,
                    witness: wb,
                },
            ) => std::sync::Arc::ptr_eq(a, b) && wa == wb,
            (
                ProofRule::IntegerCorrelatedForbiddenRoots { witness: wa },
                ProofRule::IntegerCorrelatedForbiddenRoots { witness: wb },
            ) => wa == wb,
            (
                ProofRule::IntegerFloatExact
                | ProofRule::StructuralCaseExhaustion
                | ProofRule::Primitive(_)
                | ProofRule::SemanticAxiom { .. }
                | ProofRule::Assumption { .. }
                | ProofRule::FloatIntegerConversion { .. }
                | ProofRule::ValueEqualityTransport { .. }
                | ProofRule::PredicateDenotation { .. }
                | ProofRule::ConjunctionIntroduction(_)
                | ProofRule::ConjunctionElimination { .. }
                | ProofRule::DisjunctionIntroduction { .. }
                | ProofRule::DisjunctionElimination { .. }
                | ProofRule::ImplicationIntroduction { .. }
                | ProofRule::ImplicationElimination { .. }
                | ProofRule::EqualityTransitivity { .. }
                | ProofRule::EqualitySymmetry { .. }
                | ProofRule::IntegerOrderWeakening { .. }
                | ProofRule::IntegerOrderDiscreteness { .. }
                | ProofRule::IntegerMathOrderTranslation { .. }
                | ProofRule::IntegerMultiplyOrder { .. }
                | ProofRule::IntegerOrderAntisymmetry { .. }
                | ProofRule::IntegerSubtractOrder { .. }
                | ProofRule::IntegerAddOrder { .. }
                | ProofRule::IntegerSubtractAntitone { .. }
                | ProofRule::IntegerLessOrEqualTransitivity { .. }
                | ProofRule::IntegerStrictOrderTransitivity { .. }
                | ProofRule::IntegerOrderSubstitution { .. }
                | ProofRule::IntegerAffineBound { .. }
                | ProofRule::IntegerExactAddDefinitionBound { .. }
                | ProofRule::IntegerExactSubtractDefinitionBound { .. }
                | ProofRule::IntegerCastBound { .. }
                | ProofRule::IntegerCorrelatedForbiddenRoots { .. }
                | ProofRule::IntegerPowerOfTwoOrder { .. }
                | ProofRule::IeeeFloatOrderChain(_)
                | ProofRule::FloatMeaningNormalization(_)
                | ProofRule::IntegerMathRemainderZero(_),
                _,
            ) => false,
        }
    }

    fn intern(&mut self, node: terminal_psi::ProofNode) -> std::sync::Arc<terminal_psi::ProofNode> {
        let hash = Self::shallow_hash(&node);
        if !self.slots.is_empty() {
            let mask = self.slots.len() - 1;
            let mut probe = (hash as usize) & mask;
            loop {
                let entry = self.slots[probe];
                if entry == EMPTY_SLOT {
                    break;
                }
                let idx = entry as usize;
                if self.hashes[idx] == hash && Self::shallow_eq(&self.nodes[idx], &node) {
                    return self.nodes[idx].clone();
                }
                probe = (probe + 1) & mask;
            }
        }
        if self.slots.is_empty() || (self.nodes.len() + 1) * 10 >= self.slots.len() * 7 {
            let next_cap = if self.slots.is_empty() {
                64
            } else {
                self.slots.len() * 2
            };
            let mut next = vec![EMPTY_SLOT; next_cap];
            let mask = next_cap - 1;
            for (idx, &existing_hash) in self.hashes.iter().enumerate() {
                let mut probe = (existing_hash as usize) & mask;
                while next[probe] != EMPTY_SLOT {
                    probe = (probe + 1) & mask;
                }
                next[probe] = idx as u32;
            }
            self.slots = next;
        }
        let arc = std::sync::Arc::new(node);
        let new_idx = self.nodes.len();
        self.nodes.push(arc.clone());
        self.hashes.push(hash);
        let mask = self.slots.len() - 1;
        let mut probe = (hash as usize) & mask;
        while self.slots[probe] != EMPTY_SLOT {
            probe = (probe + 1) & mask;
        }
        self.slots[probe] = new_idx as u32;
        arc
    }
}

fn intern_shared_proof_child(
    child: &mut std::sync::Arc<terminal_psi::ProofNode>,
    seen: &mut RemappedProofNodes,
    interner: &mut ChunkProofInterner,
) {
    let child_address = std::sync::Arc::as_ptr(child) as usize;
    if let Some((_, canonical)) = seen.get(&child_address) {
        *child = canonical.clone();
        return;
    }
    let original = child.clone();
    let mut inner = (**child).clone();
    intern_proof_children(&mut inner, seen, interner);
    let canonical = interner.intern(inner);
    seen.insert(child_address, (original, canonical.clone()));
    *child = canonical;
}

fn intern_proof_children(
    node: &mut terminal_psi::ProofNode,
    seen: &mut RemappedProofNodes,
    interner: &mut ChunkProofInterner,
) {
    use terminal_psi::ProofRule;
    let mut intern = |child: &mut std::sync::Arc<terminal_psi::ProofNode>| {
        intern_shared_proof_child(child, seen, interner);
    };
    match &mut node.rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_)
        | ProofRule::Assumption { .. }
        | ProofRule::SemanticAxiom { .. }
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {}
        ProofRule::FloatIntegerConversion { premise, computed } => {
            intern(premise);
            if let Some(computed_node) = computed {
                intern(computed_node);
            }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            intern(premise);
            for equality in equalities {
                intern(equality);
            }
        }
        ProofRule::PredicateDenotation { premise }
        | ProofRule::ConjunctionElimination {
            conjunction: premise,
            ..
        }
        | ProofRule::DisjunctionIntroduction {
            disjunct: premise, ..
        }
        | ProofRule::ImplicationIntroduction { body: premise }
        | ProofRule::EqualitySymmetry { equality: premise }
        | ProofRule::IntegerOrderWeakening { relation: premise }
        | ProofRule::IntegerOrderDiscreteness { relation: premise }
        | ProofRule::IntegerMathOrderTranslation {
            relation: premise, ..
        }
        | ProofRule::IntegerPowerOfTwoOrder { order: premise }
        | ProofRule::IntegerAffineBound {
            root_bound: premise,
            ..
        }
        | ProofRule::IntegerCastBound {
            root_bound: premise,
            ..
        } => intern(premise),
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes)
        | ProofRule::IntegerMathRemainderZero(nodes) => {
            for sub_node in nodes {
                intern(sub_node);
            }
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            intern(disjunction);
            for branch in branches {
                intern(branch);
            }
        }
        ProofRule::ImplicationElimination {
            implication: first,
            premise: second,
        }
        | ProofRule::EqualityTransitivity {
            left_equals_middle: first,
            middle_equals_right: second,
        }
        | ProofRule::IntegerMultiplyOrder {
            nonnegative: first,
            relation: second,
        }
        | ProofRule::IntegerOrderAntisymmetry {
            forward: first,
            backward: second,
        }
        | ProofRule::IntegerSubtractOrder {
            difference: first,
            positive: second,
        }
        | ProofRule::IntegerAddOrder {
            sum: first,
            positive: second,
        }
        | ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: first,
            middle_less_or_equal_right: second,
        }
        | ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: first,
            middle_to_right: second,
        }
        | ProofRule::IntegerOrderSubstitution {
            relation: first,
            equality: second,
            ..
        }
        | ProofRule::IntegerExactAddDefinitionBound {
            left_bound: first,
            right_bound: second,
            ..
        }
        | ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound: first,
            right_bound: second,
            ..
        } => {
            intern(first);
            intern(second);
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            intern(smaller);
            intern(larger);
            intern(order);
        }
    }
}

fn intern_proof_node(node: &mut terminal_psi::ProofNode, interner: &mut ChunkProofInterner) {
    let mut seen = RemappedProofNodes::default();
    intern_proof_children(node, &mut seen, interner);
}

#[allow(clippy::too_many_arguments)]
fn remap_shared_proof_into_union(
    child: &mut std::sync::Arc<terminal_psi::ProofNode>,
    old_ambient: usize,
    old_axioms: usize,
    new_ambient: usize,
    assumption_map: &[usize],
    axiom_map: &[usize],
    remapped: &mut RemappedProofNodes,
    interner: Option<&mut ChunkProofInterner>,
) -> bool {
    let child_address = std::sync::Arc::as_ptr(child) as usize;
    if let Some((_, replacement)) = remapped.get(&child_address) {
        *child = replacement.clone();
        return true;
    }
    let original = child.clone();
    let mut inner = (**child).clone();
    let replacement = match interner {
        Some(chunk_interner) => {
            if !remap_proof_into_union(
                &mut inner,
                old_ambient,
                old_axioms,
                new_ambient,
                assumption_map,
                axiom_map,
                remapped,
                Some(chunk_interner),
            ) {
                return false;
            }
            chunk_interner.intern(inner)
        }
        None => {
            if !remap_proof_into_union(
                &mut inner,
                old_ambient,
                old_axioms,
                new_ambient,
                assumption_map,
                axiom_map,
                remapped,
                None,
            ) {
                return false;
            }
            std::sync::Arc::new(inner)
        }
    };
    remapped.insert(child_address, (original, replacement.clone()));
    *child = replacement;
    true
}

pub(super) fn remap_proof_into_union_fresh(
    node: &mut terminal_psi::ProofNode,
    old_ambient: usize,
    old_axioms: usize,
    new_ambient: usize,
    assumption_map: &[usize],
    axiom_map: &[usize],
) -> bool {
    let mut remapped = RemappedProofNodes::default();
    remap_proof_into_union(
        node,
        old_ambient,
        old_axioms,
        new_ambient,
        assumption_map,
        axiom_map,
        &mut remapped,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn remap_proof_into_union(
    node: &mut terminal_psi::ProofNode,
    old_ambient: usize,
    old_axioms: usize,
    new_ambient: usize,
    assumption_map: &[usize],
    axiom_map: &[usize],
    remapped: &mut RemappedProofNodes,
    mut interner: Option<&mut ChunkProofInterner>,
) -> bool {
    use terminal_psi::ProofRule;
    let map_assumption = |index: &mut usize| -> bool {
        if *index < old_ambient {
            let Some(&mapped) = assumption_map.get(*index) else {
                return false;
            };
            *index = mapped;
        } else {
            *index = new_ambient + (*index - old_ambient);
        }
        true
    };
    let map_axiom = |index: &mut usize| -> bool {
        if *index < old_axioms {
            let Some(&mapped) = axiom_map.get(*index) else {
                return false;
            };
            *index = mapped;
            true
        } else {
            false
        }
    };
    let mut remap = |child: &mut std::sync::Arc<terminal_psi::ProofNode>| -> bool {
        remap_shared_proof_into_union(
            child,
            old_ambient,
            old_axioms,
            new_ambient,
            assumption_map,
            axiom_map,
            remapped,
            interner.as_deref_mut(),
        )
    };
    match &mut node.rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_) => true,
        ProofRule::IntegerCorrelatedForbiddenRoots { .. } => false,
        ProofRule::Assumption { index } => map_assumption(index),
        ProofRule::SemanticAxiom { index } => map_axiom(index),
        ProofRule::FloatIntegerConversion { premise, computed } => {
            remap(premise)
                && !computed
                    .as_mut()
                    .is_some_and(|computed_node| !remap(computed_node))
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            if !remap(premise) {
                return false;
            }
            for equality in equalities {
                if !remap(equality) {
                    return false;
                }
            }
            true
        }
        ProofRule::PredicateDenotation { premise }
        | ProofRule::ConjunctionElimination {
            conjunction: premise,
            ..
        }
        | ProofRule::DisjunctionIntroduction {
            disjunct: premise, ..
        }
        | ProofRule::ImplicationIntroduction { body: premise }
        | ProofRule::EqualitySymmetry { equality: premise }
        | ProofRule::IntegerOrderWeakening { relation: premise }
        | ProofRule::IntegerOrderDiscreteness { relation: premise }
        | ProofRule::IntegerMathOrderTranslation {
            relation: premise, ..
        }
        | ProofRule::IntegerPowerOfTwoOrder { order: premise } => remap(premise),
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes)
        | ProofRule::IntegerMathRemainderZero(nodes) => {
            for sub_node in nodes {
                if !remap(sub_node) {
                    return false;
                }
            }
            true
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            if !remap(disjunction) {
                return false;
            }
            for branch in branches {
                if !remap(branch) {
                    return false;
                }
            }
            true
        }
        ProofRule::ImplicationElimination {
            implication: first,
            premise: second,
        }
        | ProofRule::EqualityTransitivity {
            left_equals_middle: first,
            middle_equals_right: second,
        }
        | ProofRule::IntegerMultiplyOrder {
            nonnegative: first,
            relation: second,
        }
        | ProofRule::IntegerOrderAntisymmetry {
            forward: first,
            backward: second,
        }
        | ProofRule::IntegerSubtractOrder {
            difference: first,
            positive: second,
        }
        | ProofRule::IntegerAddOrder {
            sum: first,
            positive: second,
        }
        | ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: first,
            middle_less_or_equal_right: second,
        }
        | ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: first,
            middle_to_right: second,
        }
        | ProofRule::IntegerOrderSubstitution {
            relation: first,
            equality: second,
            ..
        } => remap(first) && remap(second),
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => remap(smaller) && remap(larger) && remap(order),
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => {
            let witness = std::sync::Arc::make_mut(witness);
            for axiom_index in &mut witness.definition_axioms {
                if !map_axiom(axiom_index) {
                    return false;
                }
            }
            for axiom_index in witness.literal_axioms.iter_mut().flatten() {
                if !map_axiom(axiom_index) {
                    return false;
                }
            }
            remap(root_bound)
        }
        ProofRule::IntegerExactAddDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        }
        | ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => map_axiom(definition_axiom) && remap(left_bound) && remap(right_bound),
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => {
            let witness = std::sync::Arc::make_mut(witness);
            for axiom_index in &mut witness.definition_axioms {
                if !map_axiom(axiom_index) {
                    return false;
                }
            }
            remap(root_bound)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn remap_shared_proof_ref_into_union(
    child: &std::sync::Arc<terminal_psi::ProofNode>,
    old_ambient: usize,
    old_axioms: usize,
    new_ambient: usize,
    assumption_map: &[usize],
    axiom_map: &[usize],
    remapped: &mut PtrMap<std::sync::Arc<terminal_psi::ProofNode>>,
    interner: &mut ChunkProofInterner,
) -> Option<std::sync::Arc<terminal_psi::ProofNode>> {
    let child_address = std::sync::Arc::as_ptr(child) as usize;
    if let Some(existing) = remapped.get(&child_address) {
        return Some(existing.clone());
    }
    let canonical = remap_proof_ref_into_union(
        child.as_ref(),
        old_ambient,
        old_axioms,
        new_ambient,
        assumption_map,
        axiom_map,
        remapped,
        interner,
    )?;
    remapped.insert(child_address, canonical.clone());
    Some(canonical)
}

#[allow(clippy::too_many_arguments)]
fn remap_proof_ref_into_union(
    node: &terminal_psi::ProofNode,
    old_ambient: usize,
    old_axioms: usize,
    new_ambient: usize,
    assumption_map: &[usize],
    axiom_map: &[usize],
    remapped: &mut PtrMap<std::sync::Arc<terminal_psi::ProofNode>>,
    interner: &mut ChunkProofInterner,
) -> Option<std::sync::Arc<terminal_psi::ProofNode>> {
    use terminal_psi::ProofRule;
    let map_assumption = |index: usize| -> Option<usize> {
        if index < old_ambient {
            assumption_map.get(index).copied()
        } else {
            Some(new_ambient + (index - old_ambient))
        }
    };
    let map_axiom = |index: usize| -> Option<usize> {
        if index < old_axioms {
            axiom_map.get(index).copied()
        } else {
            None
        }
    };
    let mut remap = |child: &std::sync::Arc<terminal_psi::ProofNode>| {
        remap_shared_proof_ref_into_union(
            child,
            old_ambient,
            old_axioms,
            new_ambient,
            assumption_map,
            axiom_map,
            remapped,
            interner,
        )
    };
    let rule = match &node.rule {
        ProofRule::IntegerFloatExact => ProofRule::IntegerFloatExact,
        ProofRule::StructuralCaseExhaustion => ProofRule::StructuralCaseExhaustion,
        ProofRule::Primitive(judgment) => ProofRule::Primitive(*judgment),
        ProofRule::IntegerCorrelatedForbiddenRoots { .. } => return None,
        ProofRule::Assumption { index } => ProofRule::Assumption {
            index: map_assumption(*index)?,
        },
        ProofRule::SemanticAxiom { index } => ProofRule::SemanticAxiom {
            index: map_axiom(*index)?,
        },
        ProofRule::FloatIntegerConversion { premise, computed } => {
            ProofRule::FloatIntegerConversion {
                premise: remap(premise)?,
                computed: match computed {
                    Some(computed_node) => Some(remap(computed_node)?),
                    None => None,
                },
            }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            let premise = remap(premise)?;
            let mut mapped_equalities = Vec::with_capacity(equalities.len());
            for equality in equalities {
                mapped_equalities.push(remap(equality)?);
            }
            ProofRule::ValueEqualityTransport {
                premise,
                equalities: mapped_equalities,
            }
        }
        ProofRule::PredicateDenotation { premise } => ProofRule::PredicateDenotation {
            premise: remap(premise)?,
        },
        ProofRule::ConjunctionElimination {
            conjunction,
            conjunct,
        } => ProofRule::ConjunctionElimination {
            conjunction: remap(conjunction)?,
            conjunct: *conjunct,
        },
        ProofRule::DisjunctionIntroduction { disjunct, index } => {
            ProofRule::DisjunctionIntroduction {
                disjunct: remap(disjunct)?,
                index: *index,
            }
        }
        ProofRule::ImplicationIntroduction { body } => {
            ProofRule::ImplicationIntroduction { body: remap(body)? }
        }
        ProofRule::EqualitySymmetry { equality } => ProofRule::EqualitySymmetry {
            equality: remap(equality)?,
        },
        ProofRule::IntegerOrderWeakening { relation } => ProofRule::IntegerOrderWeakening {
            relation: remap(relation)?,
        },
        ProofRule::IntegerOrderDiscreteness { relation } => ProofRule::IntegerOrderDiscreteness {
            relation: remap(relation)?,
        },
        ProofRule::IntegerMathOrderTranslation { relation, addend } => {
            ProofRule::IntegerMathOrderTranslation {
                relation: remap(relation)?,
                addend: addend.clone(),
            }
        }
        ProofRule::IntegerPowerOfTwoOrder { order } => ProofRule::IntegerPowerOfTwoOrder {
            order: remap(order)?,
        },
        ProofRule::ConjunctionIntroduction(nodes) => {
            let mut mapped = Vec::with_capacity(nodes.len());
            for sub_node in nodes {
                mapped.push(remap(sub_node)?);
            }
            ProofRule::ConjunctionIntroduction(mapped)
        }
        ProofRule::IeeeFloatOrderChain(nodes) => {
            let mut mapped = Vec::with_capacity(nodes.len());
            for sub_node in nodes {
                mapped.push(remap(sub_node)?);
            }
            ProofRule::IeeeFloatOrderChain(mapped)
        }
        ProofRule::FloatMeaningNormalization(nodes) => {
            let mut mapped = Vec::with_capacity(nodes.len());
            for sub_node in nodes {
                mapped.push(remap(sub_node)?);
            }
            ProofRule::FloatMeaningNormalization(mapped)
        }
        ProofRule::IntegerMathRemainderZero(nodes) => {
            let mut mapped = Vec::with_capacity(nodes.len());
            for sub_node in nodes {
                mapped.push(remap(sub_node)?);
            }
            ProofRule::IntegerMathRemainderZero(mapped)
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            let disjunction = remap(disjunction)?;
            let mut mapped_branches = Vec::with_capacity(branches.len());
            for branch in branches {
                mapped_branches.push(remap(branch)?);
            }
            ProofRule::DisjunctionElimination {
                disjunction,
                branches: mapped_branches,
            }
        }
        ProofRule::ImplicationElimination {
            implication,
            premise,
        } => ProofRule::ImplicationElimination {
            implication: remap(implication)?,
            premise: remap(premise)?,
        },
        ProofRule::EqualityTransitivity {
            left_equals_middle,
            middle_equals_right,
        } => ProofRule::EqualityTransitivity {
            left_equals_middle: remap(left_equals_middle)?,
            middle_equals_right: remap(middle_equals_right)?,
        },
        ProofRule::IntegerMultiplyOrder {
            nonnegative,
            relation,
        } => ProofRule::IntegerMultiplyOrder {
            nonnegative: remap(nonnegative)?,
            relation: remap(relation)?,
        },
        ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
            ProofRule::IntegerOrderAntisymmetry {
                forward: remap(forward)?,
                backward: remap(backward)?,
            }
        }
        ProofRule::IntegerSubtractOrder {
            difference,
            positive,
        } => ProofRule::IntegerSubtractOrder {
            difference: remap(difference)?,
            positive: remap(positive)?,
        },
        ProofRule::IntegerAddOrder { sum, positive } => ProofRule::IntegerAddOrder {
            sum: remap(sum)?,
            positive: remap(positive)?,
        },
        ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle,
            middle_less_or_equal_right,
        } => ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: remap(left_less_or_equal_middle)?,
            middle_less_or_equal_right: remap(middle_less_or_equal_right)?,
        },
        ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle,
            middle_to_right,
        } => ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: remap(left_to_middle)?,
            middle_to_right: remap(middle_to_right)?,
        },
        ProofRule::IntegerOrderSubstitution {
            relation,
            equality,
            endpoint,
        } => ProofRule::IntegerOrderSubstitution {
            relation: remap(relation)?,
            equality: remap(equality)?,
            endpoint: *endpoint,
        },
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => ProofRule::IntegerSubtractAntitone {
            smaller: remap(smaller)?,
            larger: remap(larger)?,
            order: remap(order)?,
        },
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => {
            let mut cloned_witness = (**witness).clone();
            for axiom_index in &mut cloned_witness.definition_axioms {
                *axiom_index = map_axiom(*axiom_index)?;
            }
            for axiom_index in cloned_witness.literal_axioms.iter_mut().flatten() {
                *axiom_index = map_axiom(*axiom_index)?;
            }
            ProofRule::IntegerAffineBound {
                root_bound: remap(root_bound)?,
                witness: std::sync::Arc::new(cloned_witness),
            }
        }
        ProofRule::IntegerExactAddDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => ProofRule::IntegerExactAddDefinitionBound {
            left_bound: remap(left_bound)?,
            right_bound: remap(right_bound)?,
            definition_axiom: map_axiom(*definition_axiom)?,
        },
        ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound: remap(left_bound)?,
            right_bound: remap(right_bound)?,
            definition_axiom: map_axiom(*definition_axiom)?,
        },
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => {
            let mut cloned_witness = (**witness).clone();
            for axiom_index in &mut cloned_witness.definition_axioms {
                *axiom_index = map_axiom(*axiom_index)?;
            }
            ProofRule::IntegerCastBound {
                root_bound: remap(root_bound)?,
                witness: std::sync::Arc::new(cloned_witness),
            }
        }
    };
    Some(interner.intern(terminal_psi::ProofNode {
        conclusion: node.conclusion.clone(),
        rule,
    }))
}

// Pending items are borrowed. Only large proofs need an owned root while
// interning their children. Keep the post-interning count for chunk limits.
struct InternedItem {
    index: usize,
    evidence: ProofEvidenceEnvelope,
    node_count: usize,
}

fn batch_evidence<'a>(
    items: &'a [InternedItem],
    index: usize,
    item: &'a PendingBatchProof,
) -> (&'a ProofEvidenceEnvelope, usize) {
    match items.binary_search_by_key(&index, |entry| entry.index) {
        Ok(position) => (&items[position].evidence, items[position].node_count),
        Err(_) => (&item.proof_evidence, item.node_count),
    }
}

/// Verifies a batch of compacted proofs in `pending` by grouping compatible
/// proofs into deduplicated `ConjunctionIntroduction` chunks with bottom-up
/// `Arc<ProofNode>` DAG hash-consing so the proof kernel initializes its
/// `CheckedIntegerPrefix` once per chunk and hits its node-pointer memo table
/// across obligations. Any chunk that fails falls back to individual
/// verification so exact per-obligation verdicts are preserved.
pub(crate) fn verify_pending_batch(
    context: &PropositionContext,
    id: MachineId,
    pending: &[PendingBatchProof],
    scratch: &mut BatchVerifyScratch,
) -> Vec<Checked<proof_admission::AcceptedFactRoute>> {
    scratch.clear_for_batch();
    let mut interned = Vec::new();
    for (index, item) in pending.iter().enumerate() {
        if item.node_count > 128 {
            scratch.chunk_interner.clear();
            let mut evidence = item.proof_evidence.clone();
            intern_proof_node(&mut evidence.proof, &mut scratch.chunk_interner);
            let (_, node_count) = classify_and_count_batch_item(
                &item.goal,
                &item.assumptions,
                item.full_axioms(),
                &evidence.proof,
            );
            interned.push(InternedItem {
                index,
                evidence,
                node_count,
            });
        }
    }
    scratch.chunk_interner.clear();
    if let [item] = pending {
        return vec![verify_single_pending_item(
            context,
            id,
            item,
            batch_evidence(&interned, 0, item).0,
        )];
    }
    let mut results: Vec<Option<Checked<proof_admission::AcceptedFactRoute>>> =
        (0..pending.len()).map(|_| None).collect();
    let mut buckets = std::mem::take(&mut scratch.buckets);
    // The kernel derives the required arithmetic fragment from the conjunction.
    // Keep IEEE initialization separate and size each chunk for its heaviest tier.
    for (index, item) in pending.iter().enumerate() {
        let tier = if matches!(
            item.proof_evidence.proof.rule,
            proof_admission::ProofRule::Primitive(_)
        ) && item.assumptions.is_empty()
            && item.full_axioms().is_empty()
            && item.proof_evidence.proof.conclusion == item.goal
        {
            0
        } else {
            usize::from(item.tier)
        };
        buckets[tier].push(index);
    }
    for tiers in [0..7, 7..9] {
        let Some(target) = tiers.clone().rev().find(|&tier| !buckets[tier].is_empty()) else {
            continue;
        };
        let (lower, upper) = buckets.split_at_mut(target);
        for bucket in &mut lower[tiers.start..] {
            upper[0].append(bucket);
        }
    }
    for (bucket_idx, bucket) in buckets.iter().enumerate() {
        if bucket.is_empty() {
            continue;
        }
        verify_machine_bucket_into(
            context,
            id,
            bucket_idx,
            bucket,
            |index| &pending[index],
            &interned,
            &mut results,
            scratch,
        );
    }
    scratch.buckets = buckets;
    scratch.trim_after_machine();
    results
        .into_iter()
        .map(|slot| slot.expect("every pending proof must receive a verdict"))
        .collect()
}

pub(crate) struct BatchVerifyScratch {
    buckets: [Vec<usize>; 9],
    union_assumptions: Vec<Proposition>,
    union_assumption_hashes: Vec<u64>,
    union_assumption_slots: Vec<u32>,
    union_assumption_epochs: Vec<u32>,
    union_assumption_epoch: u32,
    union_axioms: Vec<Proposition>,
    union_axiom_hashes: Vec<u64>,
    union_axiom_slots: Vec<u32>,
    union_axiom_epochs: Vec<u32>,
    union_axiom_epoch: u32,
    assumption_map_data: Vec<usize>,
    assumption_map_offsets: Vec<usize>,
    axiom_map_data: Vec<usize>,
    axiom_map_offsets: Vec<usize>,
    chunk_interner: ChunkProofInterner,
    unique_items: Vec<usize>,
    unique_hashes: Vec<u64>,
    unique_slots: Vec<u32>,
    unique_slot_epochs: Vec<u32>,
    unique_slot_epoch: u32,
    duplicates: Vec<(usize, usize)>,
    seen_leaf_proofs: PtrMap<()>,
    remapped_refs: PtrMap<std::sync::Arc<terminal_psi::ProofNode>>,
}

impl Default for BatchVerifyScratch {
    fn default() -> Self {
        Self {
            buckets: Default::default(),
            union_assumptions: Vec::new(),
            union_assumption_hashes: Vec::new(),
            union_assumption_slots: Vec::new(),
            union_assumption_epochs: Vec::new(),
            union_assumption_epoch: 0,
            union_axioms: Vec::new(),
            union_axiom_hashes: Vec::new(),
            union_axiom_slots: Vec::new(),
            union_axiom_epochs: Vec::new(),
            union_axiom_epoch: 0,
            assumption_map_data: Vec::new(),
            assumption_map_offsets: Vec::new(),
            axiom_map_data: Vec::new(),
            axiom_map_offsets: Vec::new(),
            chunk_interner: ChunkProofInterner::new(),
            unique_items: Vec::new(),
            unique_hashes: Vec::new(),
            unique_slots: Vec::new(),
            unique_slot_epochs: Vec::new(),
            unique_slot_epoch: 0,
            duplicates: Vec::new(),
            seen_leaf_proofs: PtrMap::default(),
            remapped_refs: PtrMap::default(),
        }
    }
}

impl BatchVerifyScratch {
    fn clear_for_batch(&mut self) {
        for bucket in &mut self.buckets {
            bucket.clear();
        }
        self.union_assumptions.clear();
        self.union_assumption_hashes.clear();
        self.union_assumption_slots.clear();
        self.union_axioms.clear();
        self.union_axiom_hashes.clear();
        self.union_axiom_slots.clear();
        self.assumption_map_data.clear();
        self.assumption_map_offsets.clear();
        self.axiom_map_data.clear();
        self.axiom_map_offsets.clear();
        self.chunk_interner.clear();
        self.unique_items.clear();
        self.unique_hashes.clear();
        self.unique_slots.clear();
        self.duplicates.clear();
        self.seen_leaf_proofs.clear();
        self.remapped_refs.clear();
    }

    pub(crate) fn trim_after_machine(&mut self) {
        self.clear_for_batch();
        for bucket in &mut self.buckets {
            if bucket.capacity() > 1024 {
                *bucket = Vec::new();
            }
        }
        if self.union_assumptions.capacity() > 2048 {
            self.union_assumptions = Vec::new();
            self.union_assumption_hashes = Vec::new();
            self.union_assumption_slots = Vec::new();
            self.union_assumption_epochs = Vec::new();
            self.union_assumption_epoch = 0;
        }
        if self.union_axioms.capacity() > 2048 {
            self.union_axioms = Vec::new();
            self.union_axiom_hashes = Vec::new();
            self.union_axiom_slots = Vec::new();
            self.union_axiom_epochs = Vec::new();
            self.union_axiom_epoch = 0;
        }
        if self.chunk_interner.nodes.capacity() > 4096 {
            self.chunk_interner = ChunkProofInterner::new();
        }
        if self.assumption_map_data.capacity() > 8192 {
            self.assumption_map_data = Vec::new();
            self.assumption_map_offsets = Vec::new();
            self.axiom_map_data = Vec::new();
            self.axiom_map_offsets = Vec::new();
        }
        if self.unique_items.capacity() > 2048 {
            self.unique_items = Vec::new();
            self.unique_hashes = Vec::new();
            self.unique_slots = Vec::new();
            self.unique_slot_epochs = Vec::new();
            self.unique_slot_epoch = 0;
            self.duplicates = Vec::new();
        }
    }
}

fn verify_single_pending_item(
    context: &PropositionContext,
    id: MachineId,
    item: &PendingBatchProof,
    evidence: &ProofEvidenceEnvelope,
) -> Checked<proof_admission::AcceptedFactRoute> {
    let item_full_axioms = item.full_axioms();
    artifacts::compile_timings::counters::record_kernel_verification();
    #[cfg(feature = "publication-profile")]
    let _sample =
        crate::reports::profile::VERIFY.start(item.assumptions.len() + item_full_axioms.len());
    let outcome = if let proof_admission::ProofRule::Primitive(judgment) = evidence.proof.rule
        && item.assumptions.is_empty()
        && item_full_axioms.is_empty()
        && evidence.proof.conclusion == item.goal
    {
        let obligation_record = Obligation {
            id: item.obligation,
            proposition: item.goal.clone(),
            class: ObligationClass::Derivable,
        };
        verify_obligation(
            context,
            &obligation_record,
            &[],
            &[],
            EvidenceRoute::KernelDerived(judgment),
        )
        .map(|accepted| accepted.route)
    } else {
        proof_admission::verify_proof_evidence_borrowed(
            context,
            &item.goal,
            &item.assumptions,
            item_full_axioms,
            evidence.as_ref(),
        )
    };
    outcome.map_err(|error| {
        unproved(
            id,
            item.obligation,
            UnprovedCause::KernelRefused,
            format!("kernel {error}"),
        )
    })
}

fn fan_out_batch_route(
    route: &proof_admission::AcceptedFactRoute,
    item: &PendingBatchProof,
) -> proof_admission::AcceptedFactRoute {
    match route {
        proof_admission::AcceptedFactRoute::ProofEvidenceDerived {
            proof_system_marker,
            acceptance,
            ..
        } => proof_admission::AcceptedFactRoute::ProofEvidenceDerived {
            identity: item.proof_evidence.identity,
            proof_system_marker: *proof_system_marker,
            acceptance: acceptance.clone(),
        },
        other @ (proof_admission::AcceptedFactRoute::KernelDerived(_)
        | proof_admission::AcceptedFactRoute::Admitted(_)) => other.clone(),
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_machine_bucket_into<'a>(
    context: &PropositionContext,
    id: MachineId,
    bucket_idx: usize,
    bucket: &[usize],
    item_at: impl Fn(usize) -> &'a PendingBatchProof,
    interned: &[InternedItem],
    results: &mut [Option<Checked<proof_admission::AcceptedFactRoute>>],
    scratch: &mut BatchVerifyScratch,
) {
    use std::hash::{BuildHasher as _, Hash as _, Hasher as _};
    const MAX_TRIVIAL_ITEMS: usize = 512;
    const MAX_TRIVIAL_PREMISES: usize = 1024;
    const MAX_TRIVIAL_NODES: usize = 32_768;
    const MAX_ORDER_ITEMS: usize = 512;
    const MAX_ORDER_PREMISES: usize = 1024;
    const MAX_ORDER_NODES: usize = 24_576;
    const MAX_STANDARD_ITEMS: usize = 256;
    const MAX_STANDARD_PREMISES: usize = 1024;
    const MAX_STANDARD_NODES: usize = 32_768;
    const MAX_SPECULATIVE_ITEMS: usize = 64;
    const MAX_SPECULATIVE_PREMISES: usize = 512;
    const MAX_SPECULATIVE_NODES: usize = 16_384;

    let caps_for_bucket = |bucket_idx: usize| -> (usize, usize, usize) {
        let is_speculative = bucket_idx >= 9;
        let tier = if is_speculative {
            bucket_idx - 9
        } else {
            bucket_idx
        };
        let (items, premises, nodes) = if tier <= 1 {
            (MAX_TRIVIAL_ITEMS, MAX_TRIVIAL_PREMISES, MAX_TRIVIAL_NODES)
        } else if tier == 2 {
            (MAX_ORDER_ITEMS, MAX_ORDER_PREMISES, MAX_ORDER_NODES)
        } else {
            (
                MAX_STANDARD_ITEMS,
                MAX_STANDARD_PREMISES,
                MAX_STANDARD_NODES,
            )
        };
        if is_speculative {
            (
                items.min(MAX_SPECULATIVE_ITEMS),
                premises.min(MAX_SPECULATIVE_PREMISES),
                nodes.min(MAX_SPECULATIVE_NODES),
            )
        } else {
            (items, premises, nodes)
        }
    };
    let verify_single = |item_idx: usize| -> Checked<proof_admission::AcceptedFactRoute> {
        verify_single_pending_item(
            context,
            id,
            item_at(item_idx),
            batch_evidence(interned, item_idx, item_at(item_idx)).0,
        )
    };
    let fan_out_route = fan_out_batch_route;

    #[inline]
    fn advance_epoch(epochs: &mut [u32], cur_epoch: &mut u32) {
        *cur_epoch = cur_epoch.wrapping_add(1);
        if *cur_epoch == 0 {
            epochs.fill(0);
            *cur_epoch = 1;
        }
    }

    fn intern_prop(
        prop: &Proposition,
        pool: &mut Vec<Proposition>,
        hashes: &mut Vec<u64>,
        slots: &mut Vec<u32>,
        epochs: &mut Vec<u32>,
        cur_epoch: u32,
    ) -> usize {
        let hash = arena::BuildIndexHasher.hash_one(prop);
        if !slots.is_empty() {
            let mask = slots.len() - 1;
            let mut probe = (hash as usize) & mask;
            loop {
                if epochs[probe] != cur_epoch {
                    break;
                }
                let idx = slots[probe] as usize;
                if hashes[idx] == hash && &pool[idx] == prop {
                    return idx;
                }
                probe = (probe + 1) & mask;
            }
        }
        if slots.is_empty() || (pool.len() + 1) * 10 >= slots.len() * 7 {
            let next_cap = if slots.is_empty() {
                64
            } else {
                slots.len() * 2
            };
            slots.resize(next_cap, 0);
            epochs.clear();
            epochs.resize(next_cap, 0);
            let mask = next_cap - 1;
            for (idx, &existing_hash) in hashes.iter().enumerate() {
                let mut probe = (existing_hash as usize) & mask;
                while epochs[probe] == cur_epoch {
                    probe = (probe + 1) & mask;
                }
                slots[probe] = idx as u32;
                epochs[probe] = cur_epoch;
            }
        }
        let idx = pool.len();
        let mask = slots.len() - 1;
        let mut probe = (hash as usize) & mask;
        while epochs[probe] == cur_epoch {
            probe = (probe + 1) & mask;
        }
        slots[probe] = idx as u32;
        epochs[probe] = cur_epoch;
        pool.push(prop.clone());
        hashes.push(hash);
        idx
    }

    let BatchVerifyScratch {
        buckets: _,
        union_assumptions,
        union_assumption_hashes,
        union_assumption_slots,
        union_assumption_epochs,
        union_assumption_epoch,
        union_axioms,
        union_axiom_hashes,
        union_axiom_slots,
        union_axiom_epochs,
        union_axiom_epoch,
        assumption_map_data,
        assumption_map_offsets,
        axiom_map_data,
        axiom_map_offsets,
        chunk_interner,
        unique_items,
        unique_hashes,
        unique_slots,
        unique_slot_epochs,
        unique_slot_epoch,
        duplicates,
        seen_leaf_proofs,
        remapped_refs,
    } = scratch;

    let (max_items, max_premises, max_nodes) = caps_for_bucket(bucket_idx);
    unique_items.clear();
    unique_hashes.clear();
    duplicates.clear();
    if bucket.len() == 1 {
        let item_idx = bucket[0];
        results[item_idx] = Some(verify_single(item_idx));
        return;
    }
    let initial_slots = (bucket.len() * 2).next_power_of_two().max(16);
    if unique_slots.len() < initial_slots {
        unique_slots.resize(initial_slots, 0);
        unique_slot_epochs.resize(initial_slots, 0);
    }
    advance_epoch(unique_slot_epochs, unique_slot_epoch);
    let cur_unique_epoch = *unique_slot_epoch;
    let dedup_mask = initial_slots - 1;
    for &item_idx in bucket {
        let item = item_at(item_idx);
        let item_full_axioms = item.full_axioms();
        let mut hasher = arena::BuildIndexHasher.build_hasher();
        item.goal.hash(&mut hasher);
        item.assumptions.len().hash(&mut hasher);
        item_full_axioms.len().hash(&mut hasher);
        if let Some(first_a) = item.assumptions.first() {
            first_a.hash(&mut hasher);
        }
        if let Some(first_x) = item_full_axioms.first() {
            first_x.hash(&mut hasher);
        }
        let hash = hasher.finish();
        let mut probe = (hash as usize) & dedup_mask;
        let mut found_rep: Option<usize> = None;
        loop {
            if unique_slot_epochs[probe] != cur_unique_epoch {
                break;
            }
            let unique_pos = unique_slots[probe] as usize;
            if unique_hashes[unique_pos] == hash {
                let prior_idx = unique_items[unique_pos];
                let prior = item_at(prior_idx);
                if prior.goal == item.goal
                    && prior.assumptions.as_ref() == item.assumptions.as_ref()
                    && prior.full_axioms() == item_full_axioms
                {
                    found_rep = Some(prior_idx);
                    break;
                }
            }
            probe = (probe + 1) & dedup_mask;
        }
        if let Some(rep_idx) = found_rep {
            duplicates.push((item_idx, rep_idx));
        } else {
            let unique_pos = unique_items.len();
            unique_items.push(item_idx);
            unique_hashes.push(hash);
            unique_slots[probe] = unique_pos as u32;
            unique_slot_epochs[probe] = cur_unique_epoch;
        }
    }

    let mut cursor = 0usize;
    while cursor < unique_items.len() {
        let first_item = item_at(unique_items[cursor]);
        if first_item
            .assumptions
            .len()
            .saturating_add(first_item.full_axioms().len())
            > max_premises
            || batch_evidence(interned, unique_items[cursor], first_item).1 > max_nodes
        {
            let item_idx = unique_items[cursor];
            results[item_idx] = Some(verify_single(item_idx));
            cursor += 1;
            continue;
        }
        let remaining = unique_items.len() - cursor;
        if remaining == 1 {
            let item_idx = unique_items[cursor];
            results[item_idx] = Some(verify_single(item_idx));
            break;
        }
        union_assumptions.clear();
        union_assumption_hashes.clear();
        advance_epoch(union_assumption_epochs, union_assumption_epoch);
        let cur_assumption_epoch = *union_assumption_epoch;
        union_axioms.clear();
        union_axiom_hashes.clear();
        advance_epoch(union_axiom_epochs, union_axiom_epoch);
        let cur_axiom_epoch = *union_axiom_epoch;
        assumption_map_data.clear();
        assumption_map_offsets.clear();
        assumption_map_offsets.push(0);
        axiom_map_data.clear();
        axiom_map_offsets.clear();
        axiom_map_offsets.push(0);

        let chunk_start = cursor;
        let mut chunk_nodes = 1usize;
        while cursor < unique_items.len() && cursor - chunk_start < max_items {
            let item = item_at(unique_items[cursor]);
            let (_, node_count) = batch_evidence(interned, unique_items[cursor], item);
            let item_full_axioms = item.full_axioms();
            if cursor > chunk_start
                && (union_assumptions.len() + union_axioms.len() >= max_premises
                    || chunk_nodes.saturating_add(node_count) > max_nodes)
            {
                break;
            }
            if cursor > chunk_start
                && (item
                    .assumptions
                    .len()
                    .saturating_add(item_full_axioms.len())
                    > max_premises
                    || node_count > max_nodes)
            {
                break;
            }
            for prop in item.assumptions.iter() {
                assumption_map_data.push(intern_prop(
                    prop,
                    union_assumptions,
                    union_assumption_hashes,
                    union_assumption_slots,
                    union_assumption_epochs,
                    cur_assumption_epoch,
                ));
            }
            assumption_map_offsets.push(assumption_map_data.len());
            for prop in item_full_axioms.iter() {
                axiom_map_data.push(intern_prop(
                    prop,
                    union_axioms,
                    union_axiom_hashes,
                    union_axiom_slots,
                    union_axiom_epochs,
                    cur_axiom_epoch,
                ));
            }
            axiom_map_offsets.push(axiom_map_data.len());
            chunk_nodes = chunk_nodes.saturating_add(node_count);
            cursor += 1;
            if union_assumptions.len() + union_axioms.len() >= max_premises
                || chunk_nodes >= max_nodes
            {
                break;
            }
        }
        let chunk = &unique_items[chunk_start..cursor];
        if chunk.len() == 1 {
            let first_idx = chunk[0];
            results[first_idx] = Some(verify_single(first_idx));
            continue;
        }
        let new_ambient = union_assumptions.len();
        let mut goals = Vec::with_capacity(chunk.len());
        let mut remapped_proofs = Vec::with_capacity(chunk.len());
        seen_leaf_proofs.clear();
        let mut remap_ok = true;
        chunk_interner.clear();
        fn emit_dedup_conjunct(
            goal: &Proposition,
            proof: std::sync::Arc<terminal_psi::ProofNode>,
            goals: &mut Vec<Proposition>,
            remapped_proofs: &mut Vec<std::sync::Arc<terminal_psi::ProofNode>>,
            seen_leaf_proofs: &mut PtrMap<()>,
        ) {
            if let Proposition::Conjunction(sub_goals) = goal
                && let terminal_psi::ProofRule::ConjunctionIntroduction(sub_proofs) = &proof.rule
                && proof.conclusion == *goal
                && sub_goals.len() == sub_proofs.len()
                && !sub_goals.is_empty()
                && sub_goals
                    .iter()
                    .zip(sub_proofs.iter())
                    .all(|(sub_goal, sub_proof)| sub_proof.conclusion == *sub_goal)
            {
                for (sub_goal, sub_proof) in sub_goals.iter().zip(sub_proofs.iter()) {
                    emit_dedup_conjunct(
                        sub_goal,
                        sub_proof.clone(),
                        goals,
                        remapped_proofs,
                        seen_leaf_proofs,
                    );
                }
                return;
            }
            let ptr = std::sync::Arc::as_ptr(&proof) as usize;
            if seen_leaf_proofs.get(&ptr).is_some() {
                return;
            }
            seen_leaf_proofs.insert(ptr, ());
            goals.push(goal.clone());
            remapped_proofs.push(proof);
        }
        for (local_pos, &item_idx) in chunk.iter().enumerate() {
            let item = item_at(item_idx);
            remapped_refs.clear();
            let Some(interned) = remap_proof_ref_into_union(
                &batch_evidence(interned, item_idx, item).0.proof,
                item.assumptions.len(),
                item.full_axioms().len(),
                new_ambient,
                &assumption_map_data
                    [assumption_map_offsets[local_pos]..assumption_map_offsets[local_pos + 1]],
                &axiom_map_data[axiom_map_offsets[local_pos]..axiom_map_offsets[local_pos + 1]],
                remapped_refs,
                chunk_interner,
            ) else {
                remap_ok = false;
                break;
            };
            emit_dedup_conjunct(
                &item.goal,
                interned,
                &mut goals,
                &mut remapped_proofs,
                seen_leaf_proofs,
            );
        }
        if remap_ok && !remapped_proofs.is_empty() {
            let (batch_goal, batch_proof_owned);
            let batch_proof_ref: &terminal_psi::ProofNode = if remapped_proofs.len() == 1 {
                batch_goal = goals.pop().expect("single goal");
                &remapped_proofs[0]
            } else {
                batch_goal = Proposition::Conjunction(goals);
                batch_proof_owned = terminal_psi::ProofNode {
                    conclusion: batch_goal.clone(),
                    rule: terminal_psi::ProofRule::ConjunctionIntroduction(remapped_proofs),
                };
                &batch_proof_owned
            };
            let envelope = ProofEvidenceEnvelope {
                identity: item_at(chunk[0]).proof_evidence.identity,
                proof_system_marker: ProofSystemMarker::CURRENT,
                proof: batch_proof_ref,
            };
            artifacts::compile_timings::counters::record_kernel_verification();
            #[cfg(feature = "publication-profile")]
            let _sample =
                crate::reports::profile::VERIFY.start(union_assumptions.len() + union_axioms.len());
            if let Ok(route) = proof_admission::verify_proof_evidence_borrowed(
                context,
                &batch_goal,
                union_assumptions,
                union_axioms,
                envelope,
            ) {
                for &item_idx in chunk {
                    results[item_idx] = Some(Ok(fan_out_route(&route, item_at(item_idx))));
                }
                continue;
            }
        }
        let direct_positions: Vec<usize> = (0..chunk.len())
            .filter(|&local_pos| !item_at(chunk[local_pos]).speculative_graft)
            .collect();
        let mut direct_batched_ok = false;
        if direct_positions.len() >= 2 && direct_positions.len() < chunk.len() {
            let mut direct_goals: Vec<Proposition> = Vec::with_capacity(direct_positions.len());
            let mut direct_proofs: Vec<std::sync::Arc<terminal_psi::ProofNode>> =
                Vec::with_capacity(direct_positions.len());
            seen_leaf_proofs.clear();
            let mut direct_remap_ok = true;
            for &local_pos in &direct_positions {
                let item_idx = chunk[local_pos];
                let item = item_at(item_idx);
                remapped_refs.clear();
                let Some(interned) = remap_proof_ref_into_union(
                    &batch_evidence(interned, item_idx, item).0.proof,
                    item.assumptions.len(),
                    item.full_axioms().len(),
                    new_ambient,
                    &assumption_map_data
                        [assumption_map_offsets[local_pos]..assumption_map_offsets[local_pos + 1]],
                    &axiom_map_data[axiom_map_offsets[local_pos]..axiom_map_offsets[local_pos + 1]],
                    remapped_refs,
                    chunk_interner,
                ) else {
                    direct_remap_ok = false;
                    break;
                };
                emit_dedup_conjunct(
                    &item.goal,
                    interned,
                    &mut direct_goals,
                    &mut direct_proofs,
                    seen_leaf_proofs,
                );
            }
            if direct_remap_ok && !direct_proofs.is_empty() {
                let (batch_goal, batch_proof_owned);
                let batch_proof_ref: &terminal_psi::ProofNode = if direct_proofs.len() == 1 {
                    batch_goal = direct_goals.pop().expect("single goal");
                    &direct_proofs[0]
                } else {
                    batch_goal = Proposition::Conjunction(direct_goals);
                    batch_proof_owned = terminal_psi::ProofNode {
                        conclusion: batch_goal.clone(),
                        rule: terminal_psi::ProofRule::ConjunctionIntroduction(direct_proofs),
                    };
                    &batch_proof_owned
                };
                let envelope = ProofEvidenceEnvelope {
                    identity: item_at(chunk[direct_positions[0]]).proof_evidence.identity,
                    proof_system_marker: ProofSystemMarker::CURRENT,
                    proof: batch_proof_ref,
                };
                artifacts::compile_timings::counters::record_kernel_verification();
                if let Ok(route) = proof_admission::verify_proof_evidence_borrowed(
                    context,
                    &batch_goal,
                    union_assumptions,
                    union_axioms,
                    envelope,
                ) {
                    for &local_pos in &direct_positions {
                        let item_idx = chunk[local_pos];
                        results[item_idx] = Some(Ok(fan_out_route(&route, item_at(item_idx))));
                    }
                    direct_batched_ok = true;
                }
            }
        }
        for &item_idx in chunk {
            if direct_batched_ok && results[item_idx].is_some() {
                continue;
            }
            results[item_idx] = Some(verify_single(item_idx));
        }
    }
    for &(dup_idx, rep_idx) in duplicates.iter() {
        let outcome = match results[rep_idx].as_ref() {
            Some(Ok(route)) => Ok(fan_out_route(route, item_at(dup_idx))),
            Some(Err(_)) | None => verify_single(dup_idx),
        };
        results[dup_idx] = Some(outcome);
    }
}

/// The kernel checks the exact goal and independent premises before this
/// proof evidence can justify a declaration or an executable obligation.
pub(crate) fn verify_proof_evidence(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    proof_evidence: &ProofEvidenceEnvelope,
) -> Checked<AcceptedFact> {
    artifacts::compile_timings::counters::record_kernel_verification();
    #[cfg(feature = "publication-profile")]
    let _sample = crate::reports::profile::VERIFY.start(assumptions.len() + axioms.len());
    let route = proof_admission::verify_proof_evidence_borrowed(
        context,
        goal,
        assumptions,
        axioms,
        proof_evidence.as_ref(),
    )
    .map_err(|error| {
        unproved(
            id,
            obligation,
            UnprovedCause::KernelRefused,
            format!("kernel {error}"),
        )
    })?;
    Ok(AcceptedFact {
        obligation,
        proposition: goal.clone(),
        route,
    })
}

/// Build and replay a proof evidence record for a closed contract implication. Callers
/// provide declarations, never hypotheses from source checking. This is the
/// same prover and kernel used for obligations at executable program points.
pub fn derive_contract_obligation(
    site: terminal_check_tables::RefusalSite,
    context: &PropositionContext,
    obligation: ObligationId,
    goal: &Proposition,
    declarations: &[(ValueId, ScalarType)],
    activity: &mut ProofSearchActivity,
) -> Checked<ProofEvidenceEnvelope> {
    derive_theorem_obligation(site, context, obligation, goal, declarations, &[], activity)
}

/// The same, over a theorem whose sum subjects are bound to their
/// declarations: its proof may split on their cases, and is checked with
/// those declarations.
pub(crate) fn derive_theorem_obligation(
    site: terminal_check_tables::RefusalSite,
    context: &PropositionContext,
    obligation: ObligationId,
    goal: &Proposition,
    declarations: &[(ValueId, ScalarType)],
    data_subjects: &[proof_admission::DataSubject],
    activity: &mut ProofSearchActivity,
) -> Checked<ProofEvidenceEnvelope> {
    let malformed = |detail| Refusal::at(RefusalReason::ForeignIdentity, site, detail);
    context
        .validate(goal)
        .map_err(|_| malformed("contract obligation escapes its formal namespace"))?;
    let declarations: std::borrow::Cow<'_, [(ValueId, ScalarType)]> =
        if declarations.is_sorted_by_key(|(id, _)| *id) {
            std::borrow::Cow::Borrowed(declarations)
        } else {
            let mut ordered = declarations.to_vec();
            ordered.sort_unstable_by_key(|(id, _)| *id);
            std::borrow::Cow::Owned(ordered)
        };
    let values = IdTable::from_rows(
        declarations
            .iter()
            .enumerate()
            .map(|(position, (id, scalar_type))| {
                let position =
                    u32::try_from(position).map_err(|_| "contract formal count exceeds u32")?;
                Ok((
                    *id,
                    terminal_check_tables::values::ValueRow {
                        scalar_type: *scalar_type,
                        origin: terminal_check_tables::values::ValueOrigin::MachineParameter {
                            position,
                        },
                        rigid: None,
                    },
                ))
            })
            .collect::<Result<Vec<_>, &'static str>>()
            .map_err(malformed)?,
    )
    .map_err(|_| malformed("contract formal identities are not a complete dense namespace"))?;
    let mut prover =
        prove::Prover::new(context, &[], &[], &values, activity).over_data(data_subjects);
    let proof = prover.prove(goal).map_err(|detail| {
        if !prover.steps_exhausted() && prover.floor_only() {
            let mut probe_activity = ProofSearchActivity::default();
            let mut probe_prover =
                prove::Prover::new(context, &[], &[], &values, &mut probe_activity)
                    .over_data(data_subjects);
            if let Ok(default_proof) = probe_prover.prove(goal) {
                let accepted = if data_subjects.is_empty() {
                    proof_admission::accept_proof_evidence(context, goal, &[], &[], &default_proof)
                        .is_ok()
                } else {
                    proof_admission::accept_proof_evidence_over_data(
                        context,
                        goal,
                        data_subjects,
                        &default_proof,
                    )
                    .is_ok()
                };
                if accepted {
                    return Refusal {
                        obligation: Some(obligation),
                        ..Refusal::at(
                            RefusalReason::Unproved(UnprovedCause::NoDerivation),
                            site,
                            "requires automation beyond the required automatic discharge floor; \
                             cite a lemma, branch, or strengthen premises",
                        )
                    };
                }
            }
        }
        let cause = if prover.steps_exhausted() {
            UnprovedCause::GoalStepsExhausted {
                limit: prover.step_limit(),
            }
        } else if prover.has_rules_for(goal) {
            UnprovedCause::NoDerivation
        } else {
            UnprovedCause::NoRuleForGoalForm
        };
        Refusal {
            obligation: Some(obligation),
            ..Refusal::at(RefusalReason::Unproved(cause), site, detail)
        }
    })?;
    let proof_evidence = ProofEvidenceEnvelope {
        identity: EvidenceIdentity::new(obligation.get())
            .ok_or_else(|| malformed("contract obligation identity is absent"))?,
        proof_system_marker: ProofSystemMarker::CURRENT,
        proof,
    };
    let checked = if data_subjects.is_empty() {
        verify_obligation(
            context,
            &Obligation {
                id: obligation,
                proposition: goal.clone(),
                class: ObligationClass::Derivable,
            },
            &[],
            &[],
            EvidenceRoute::ProofEvidenceDerived(proof_evidence.as_ref()),
        )
        .is_ok()
    } else {
        proof_admission::accept_proof_evidence_over_data(
            context,
            goal,
            data_subjects,
            &proof_evidence.proof,
        )
        .is_ok()
    };
    if !checked {
        return Err(Refusal::at(
            RefusalReason::Unproved(UnprovedCause::KernelRefused),
            site,
            "contract implication proof evidence was refused by the proof kernel",
        ));
    }
    Ok(proof_evidence)
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::NumericId;
    use std::sync::Arc;
    use terminal_psi::{ProofNode, ProofRule};

    #[test]
    fn polarity_transport_requires_complete_evidence_in_both_graft_paths() {
        use semantic_vocabulary::{OperationId, ScalarTerm};
        use terminal_check_tables::values::{Justification, KnowledgeRow};

        let mut input = crate::test_pipeline::lower_entry_with_core(
            "machine entry(left: u64, right: u64, operand: bool8, comparison: bool8, result: bool8) -> bool8 { result }",
        );
        let machine = input
            .module
            .machines
            .iter()
            .find(|machine| machine.parameters.len() == 5)
            .unwrap();
        let tables = input.tables.machines.get_mut(machine.id).unwrap();
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        let block = machine.blocks.first().unwrap().id;
        let point = ProgramPoint::BlockEntry(block);
        let context = PropositionContext::from_value_types(
            tables.values.iter().map(|(id, row)| (id, row.scalar_type)),
        )
        .unwrap();
        let parameter = |position: usize| machine.parameters[position].id;
        let term = |position: usize| {
            ScalarTerm::value(
                parameter(position),
                machine.parameters[position].scalar_type,
            )
        };
        let ScalarType::Integer(scalar_type) = machine.parameters[0].scalar_type else {
            panic!("expected u64")
        };
        let branch = Proposition::Equal(term(4), ScalarTerm::Boolean(true));
        let negate = |operand| ScalarTerm::BooleanNot {
            operand: Box::new(operand),
        };
        let mut check = |goal: Proposition,
                         old: &[Proposition],
                         live: &[Proposition],
                         hints: PassOneOptHints,
                         expected: bool| {
            let evidence = ProofEvidenceEnvelope {
                identity: EvidenceIdentity::new(1).unwrap(),
                proof_system_marker: ProofSystemMarker::CURRENT,
                proof: ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::ValueEqualityTransport {
                        premise: Arc::new(ProofNode {
                            conclusion: branch.clone(),
                            rule: ProofRule::Assumption { index: 0 },
                        }),
                        equalities: old
                            .iter()
                            .enumerate()
                            .map(|(index, conclusion)| {
                                Arc::new(ProofNode {
                                    conclusion: conclusion.clone(),
                                    rule: ProofRule::SemanticAxiom { index },
                                })
                            })
                            .collect(),
                    },
                },
            };
            let assumptions = std::slice::from_ref(&branch);
            proof_admission::verify_proof_evidence_borrowed(
                &context,
                &goal,
                assumptions,
                old,
                evidence.as_ref(),
            )
            .expect("valid original transport");
            tables.knowledge = Default::default();
            let mut append = |fact, justification| {
                tables.knowledge.push(KnowledgeRow {
                    proposition: tables.propositions.intern_ref(fact),
                    available_from: point,
                    justification,
                    premises: Vec::new(),
                })
            };
            let hypotheses = Hypotheses {
                assumption_rows: vec![append(&branch, Justification::BlockInvariant { block })],
                assumptions: vec![&branch],
                axiom_rows: live
                    .iter()
                    .enumerate()
                    .map(|(position, fact)| {
                        append(
                            fact,
                            Justification::OperationSemantics(
                                OperationId::new(position as u64 + 1).unwrap(),
                            ),
                        )
                    })
                    .collect(),
                axioms: live.iter().collect(),
            };
            let shared =
                super::super::knowledge_index::SharedKnowledgeIndex::new(&graph, tables).unwrap();
            let materialized = graft_live_subproofs_with_hints(
                assumptions,
                old,
                &evidence,
                &goal,
                &hypotheses,
                None,
                true,
                Some(&hints),
                Some(&tables.values),
            );
            let direct = graft_live_subproofs_directly_with_hints(
                &shared,
                &graph,
                tables,
                point,
                assumptions,
                old,
                &evidence,
                &goal,
                true,
                Some(&hints),
            )
            .unwrap();
            for (path, graft) in [("materialized", materialized), ("direct", direct)] {
                assert_eq!(graft.is_some(), expected, "{path} with {live:?}");
                if let Some(graft) = graft {
                    proof_admission::verify_proof_evidence_borrowed(
                        &context,
                        &goal,
                        &graft.assumptions,
                        &graft.axioms,
                        graft.proof_evidence.as_ref(),
                    )
                    .expect("valid graft");
                }
            }
        };
        let goal = Proposition::LessOrEqual(term(1), term(0));
        let original = [
            Proposition::Equal(term(4), negate(term(3))),
            Proposition::Equal(
                term(3),
                ScalarTerm::IntegerLessThan {
                    scalar_type,
                    left: Box::new(term(0)),
                    right: Box::new(term(1)),
                },
            ),
        ];
        for remaining in [1, 0] {
            check(
                goal.clone(),
                &original,
                &original[..remaining],
                PassOneOptHints::default(),
                false,
            );
        }
        // Substitution breaks the intermediate comparison. Only the second
        // pass can recover both original definitions from the same rows.
        check(
            goal.clone(),
            &original,
            &original,
            PassOneOptHints {
                value_substitutions: Box::from([(parameter(3), parameter(2))]),
                ..Default::default()
            },
            true,
        );
        let elision = |kind| PassOneOptHints {
            elided_booleans: Box::from([ElidedBooleanHint {
                result: parameter(4),
                kind,
            }]),
            ..Default::default()
        };
        for (left, right, expected) in [(1, 0, true), (0, 1, false)] {
            check(
                goal.clone(),
                &original,
                &[Proposition::Equal(
                    term(4),
                    ScalarTerm::IntegerLessOrEqual {
                        scalar_type,
                        left: Box::new(term(left)),
                        right: Box::new(term(right)),
                    },
                )],
                elision(ElidedBooleanKind::NegatedLessThan {
                    negated_comparison: parameter(3),
                    left: parameter(0),
                    right: parameter(1),
                }),
                expected,
            );
        }
        check(
            Proposition::Equal(term(2), ScalarTerm::Boolean(false)),
            &[Proposition::Equal(
                term(4),
                ScalarTerm::BooleanEqual {
                    left: Box::new(term(2)),
                    right: Box::new(ScalarTerm::Boolean(false)),
                },
            )],
            &[Proposition::Equal(term(4), negate(term(2)))],
            elision(ElidedBooleanKind::EqualFalseToNot {
                operand: parameter(2),
            }),
            true,
        );
    }

    #[test]
    fn verification_checks_the_cited_premise_and_preserves_original_ordinals() {
        let rows = vec![KnowledgeId::new(1).unwrap(), KnowledgeId::new(2).unwrap()];
        let check = |index| {
            verify(
                &PropositionContext::default(),
                MachineId::new(1).unwrap(),
                ObligationId::new(1).unwrap(),
                Proposition::Truth,
                Hypotheses {
                    assumption_rows: rows.clone(),
                    assumptions: vec![Proposition::Falsehood, Proposition::Truth],
                    axiom_rows: Vec::new(),
                    axioms: Vec::new(),
                },
                ProofEvidenceEnvelope {
                    identity: EvidenceIdentity::new(1).unwrap(),
                    proof_system_marker: ProofSystemMarker::CURRENT,
                    proof: ProofNode {
                        conclusion: Proposition::Truth,
                        rule: ProofRule::Assumption { index },
                    },
                },
            )
        };
        let accepted = check(1).expect("the second premise establishes the goal");
        assert_eq!(accepted.assumptions.as_ref(), rows.as_slice());
        assert!(matches!(
            accepted.proof_evidence.proof.rule,
            ProofRule::Assumption { index: 1 }
        ));
        assert!(check(0).is_err());
    }

    #[test]
    fn proof_node_index_distributes_aligned_addresses() {
        let mut index = PtrMap::default();
        for ordinal in 0..128 {
            let address = 0x1000_0000 + ordinal * 256;
            index.insert(address, ordinal);
            assert_eq!(index.get(&address), Some(&ordinal));
        }
        let mask = index.slots.len() - 1;
        let displaced_slots: usize = index
            .slots
            .iter()
            .enumerate()
            .filter_map(|(slot, &entry)| {
                if entry == EMPTY_SLOT {
                    return None;
                }
                let (address, _) = index.entries[entry as usize];
                Some(slot.wrapping_sub(PtrMap::<usize>::hash_key(address)) & mask)
            })
            .sum();
        assert!(displaced_slots < index.entries.len() * 2);
    }

    #[test]
    fn compact_for_verification_preserves_shared_conjunction_dag_and_remaps_indices() {
        let unused = Proposition::Atom(semantic_vocabulary::PropositionId::new(1).unwrap());
        let left = Proposition::Atom(semantic_vocabulary::PropositionId::new(2).unwrap());
        let right = Proposition::Atom(semantic_vocabulary::PropositionId::new(3).unwrap());
        let conj = Proposition::Conjunction(vec![left.clone(), right.clone()]);

        let shared = Arc::new(ProofNode {
            conclusion: conj.clone(),
            rule: ProofRule::Assumption { index: 1 },
        });
        let first = ProofNode {
            conclusion: left.clone(),
            rule: ProofRule::ConjunctionElimination {
                conjunction: Arc::clone(&shared),
                conjunct: 0,
            },
        };
        let second = ProofNode {
            conclusion: right.clone(),
            rule: ProofRule::ConjunctionElimination {
                conjunction: Arc::clone(&shared),
                conjunct: 1,
            },
        };
        let mut proof_evidence = ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(1).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof: ProofNode {
                conclusion: conj.clone(),
                rule: ProofRule::ConjunctionIntroduction(vec![Arc::new(first), Arc::new(second)]),
            },
        };
        let mut hypotheses = Hypotheses {
            assumption_rows: vec![KnowledgeId::new(1).unwrap(), KnowledgeId::new(2).unwrap()],
            axiom_rows: Vec::new(),
            assumptions: vec![unused, conj.clone()],
            axioms: Vec::<Proposition>::new(),
        };

        let mut borrowed = Hypotheses {
            assumption_rows: hypotheses.assumption_rows.clone(),
            axiom_rows: Vec::new(),
            assumptions: hypotheses.assumptions.iter().collect::<Vec<_>>(),
            axioms: Vec::<&Proposition>::new(),
        };
        let mut borrowed_proof = proof_evidence.clone();
        compact_for_verification(&mut borrowed, &mut borrowed_proof);
        assert_eq!(borrowed.assumptions.len(), 1);
        assert!(std::ptr::eq(
            borrowed.assumptions[0],
            &hypotheses.assumptions[1]
        ));
        let retained_rows = borrowed.assumption_rows;
        let ProofRule::ConjunctionIntroduction(original) = &proof_evidence.proof.rule else {
            panic!("expected ConjunctionIntroduction");
        };
        let unique_child = Arc::as_ptr(&original[0]);
        compact_for_verification(&mut hypotheses, &mut proof_evidence);
        assert_eq!(retained_rows, hypotheses.assumption_rows);
        assert_eq!(borrowed_proof.proof, proof_evidence.proof);

        assert_eq!(hypotheses.assumptions, vec![conj]);
        assert_eq!(
            hypotheses.assumption_rows,
            vec![KnowledgeId::new(2).unwrap()]
        );
        let ProofRule::ConjunctionIntroduction(children) = &proof_evidence.proof.rule else {
            panic!("expected ConjunctionIntroduction");
        };
        assert_eq!(Arc::as_ptr(&children[0]), unique_child);
        assert!(matches!(shared.rule, ProofRule::Assumption { index: 1 }));
        let ProofRule::ConjunctionElimination {
            conjunction: left_conj,
            ..
        } = &children[0].rule
        else {
            panic!("expected ConjunctionElimination");
        };
        let ProofRule::ConjunctionElimination {
            conjunction: right_conj,
            ..
        } = &children[1].rule
        else {
            panic!("expected ConjunctionElimination");
        };
        assert!(
            Arc::ptr_eq(left_conj, right_conj),
            "compaction must preserve shared Arc<ProofNode> conjunction DAGs"
        );
        assert!(matches!(left_conj.rule, ProofRule::Assumption { index: 0 }));
    }

    #[test]
    fn compact_premise_rows_matches_compact_premises_without_resolving_unused_rows() {
        let unused_assumption =
            Proposition::Atom(semantic_vocabulary::PropositionId::new(10).unwrap());
        let cited_assumption =
            Proposition::Atom(semantic_vocabulary::PropositionId::new(11).unwrap());
        let unused_axiom = Proposition::Atom(semantic_vocabulary::PropositionId::new(12).unwrap());
        let cited_axiom = Proposition::Atom(semantic_vocabulary::PropositionId::new(13).unwrap());
        let combined =
            Proposition::Conjunction(vec![cited_assumption.clone(), cited_axiom.clone()]);

        let proof_template = ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(7).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof: ProofNode {
                conclusion: combined,
                rule: ProofRule::ConjunctionIntroduction(vec![
                    Arc::new(ProofNode {
                        conclusion: cited_assumption.clone(),
                        rule: ProofRule::Assumption { index: 1 },
                    }),
                    Arc::new(ProofNode {
                        conclusion: cited_axiom.clone(),
                        rule: ProofRule::SemanticAxiom { index: 1 },
                    }),
                ]),
            },
        };
        let assumption_rows = vec![
            KnowledgeId::new(1).unwrap(),
            KnowledgeId::new(2).unwrap(),
            KnowledgeId::new(3).unwrap(),
        ];
        let axiom_rows = vec![KnowledgeId::new(4).unwrap(), KnowledgeId::new(5).unwrap()];

        let mut rows_first_proof = proof_template.clone();
        let (kept_assumption_rows, kept_axiom_rows) =
            compact_premise_rows(&mut rows_first_proof, &assumption_rows, &axiom_rows);

        let mut propositions_first_proof = proof_template;
        let mut assumptions = vec![
            unused_assumption.clone(),
            cited_assumption.clone(),
            unused_assumption,
        ];
        let mut axioms = vec![unused_axiom, cited_axiom.clone()];
        compact_premises(&mut propositions_first_proof, &mut assumptions, &mut axioms);

        assert_eq!(
            kept_assumption_rows.as_ref(),
            &[KnowledgeId::new(2).unwrap()]
        );
        assert_eq!(kept_axiom_rows.as_ref(), &[KnowledgeId::new(5).unwrap()]);
        assert_eq!(rows_first_proof, propositions_first_proof);
        assert_eq!(assumptions, vec![cited_assumption]);
        assert_eq!(axioms, vec![cited_axiom]);
    }

    #[test]
    fn primitive_and_mixed_integer_tiers_use_one_kernel_call() {
        use artifacts::compile_timings::counters::compile_work_counters;
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarTerm};
        // Compiler work counters are process-wide. Isolate this assertion from
        // concurrent tests, including those using nested proof workers.
        const CHILD: &str = "OMEGA_ISOLATED_KERNEL_BATCH_TEST";
        if std::env::var_os(CHILD).is_none() {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .arg("primitive_and_mixed_integer_tiers_use_one_kernel_call")
                .env(CHILD, "1")
                .status()
                .unwrap();
            assert!(status.success());
            return;
        }
        let scalar_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let number =
            |value| ScalarTerm::integer(scalar_type, IntegerValue::Unsigned(value)).unwrap();
        let expressions = [
            ScalarTerm::ExactIntegerMultiply {
                scalar_type,
                left: Box::new(number(6)),
                right: Box::new(number(2)),
            },
            ScalarTerm::IntegerBitwiseAnd {
                scalar_type,
                left: Box::new(number(6)),
                right: Box::new(number(2)),
            },
            ScalarTerm::ExactIntegerDivide {
                scalar_type,
                left: Box::new(number(6)),
                right: Box::new(number(2)),
            },
        ];
        let point = ProgramPoint::BlockEntry(semantic_vocabulary::BlockId::new(1).unwrap());
        let make = |raw, goal: Proposition, rule, assumptions: Vec<Proposition>| {
            let rows = assumptions
                .iter()
                .map(|_| KnowledgeId::new(raw).unwrap())
                .collect();
            prepare_pending_certificate_proof(
                ObligationId::new(raw).unwrap(),
                point,
                goal.clone(),
                rows,
                vec![],
                assumptions,
                vec![],
                ProofEvidenceEnvelope {
                    identity: EvidenceIdentity::new(raw).unwrap(),
                    proof_system_marker: ProofSystemMarker::CURRENT,
                    proof: ProofNode {
                        conclusion: goal,
                        rule,
                    },
                },
                None,
                false,
                false,
            )
        };
        let mut pending = vec![make(
            1,
            Proposition::Truth,
            ProofRule::Primitive(proof_admission::PrimitiveJudgment::Truth),
            vec![],
        )];
        for (index, expression) in expressions.into_iter().enumerate() {
            let goal = Proposition::Equal(expression.clone(), expression);
            pending.push(make(
                index as u64 + 2,
                goal.clone(),
                ProofRule::Assumption { index: 0 },
                vec![goal],
            ));
        }
        assert_eq!(
            pending.iter().map(|item| item.tier).collect::<Vec<_>>(),
            [0, 3, 5, 4]
        );
        let before = compile_work_counters().kernel_verifications;
        let results = verify_pending_batch(
            &PropositionContext::default(),
            MachineId::new(1).unwrap(),
            &pending,
            &mut Default::default(),
        );
        assert!(results.iter().all(Result::is_ok), "{results:?}");
        assert_eq!(compile_work_counters().kernel_verifications - before, 1);
    }

    #[test]
    fn batch_verify_scratch_reuse_across_machines_leaves_no_stale_bucket_entries() {
        let context = PropositionContext::default();
        let entry_point = ProgramPoint::BlockEntry(semantic_vocabulary::BlockId::new(1).unwrap());
        let make_assumption_item = |obligation_raw: u64,
                                    atom_raw: u64,
                                    tier: u8,
                                    valid_rule: bool| {
            let goal =
                Proposition::Atom(semantic_vocabulary::PropositionId::new(atom_raw).unwrap());
            let premise = if valid_rule {
                goal.clone()
            } else {
                Proposition::Atom(semantic_vocabulary::PropositionId::new(atom_raw + 1000).unwrap())
            };
            let mut item = prepare_pending_certificate_proof(
                ObligationId::new(obligation_raw).unwrap(),
                entry_point,
                goal.clone(),
                vec![KnowledgeId::new(1).unwrap()],
                Vec::new(),
                vec![premise],
                Vec::new(),
                ProofEvidenceEnvelope {
                    identity: EvidenceIdentity::new(obligation_raw).unwrap(),
                    proof_system_marker: ProofSystemMarker::CURRENT,
                    proof: ProofNode {
                        conclusion: goal,
                        rule: ProofRule::Assumption { index: 0 },
                    },
                },
                None,
                false,
                false,
            );
            item.tier = tier;
            item
        };

        let mut scratch = BatchVerifyScratch::default();

        // Populate all nine tiers before coalescing, including a duplicate in tier zero.
        let mut machine_one_batch: Vec<_> = (0..9)
            .map(|tier| make_assumption_item(u64::from(tier) + 1, u64::from(tier) + 10, tier, true))
            .collect();
        machine_one_batch.push(make_assumption_item(10, 10, 0, true));
        let first_verdicts = verify_pending_batch(
            &context,
            MachineId::new(1).unwrap(),
            &machine_one_batch,
            &mut scratch,
        );
        assert_eq!(first_verdicts.len(), machine_one_batch.len());
        assert!(first_verdicts.iter().all(Result::is_ok));
        assert!(
            scratch.buckets.iter().all(Vec::is_empty),
            "every tier bucket 0..9 must be empty after machine 1"
        );
        assert!(scratch.unique_items.is_empty());
        assert!(scratch.unique_hashes.is_empty());
        assert!(scratch.unique_slots.is_empty());
        assert!(scratch.duplicates.is_empty());
        assert!(scratch.union_assumptions.is_empty());
        assert!(scratch.union_assumption_hashes.is_empty());
        assert!(scratch.union_assumption_slots.is_empty());
        assert!(scratch.union_axioms.is_empty());
        assert!(scratch.union_axiom_hashes.is_empty());
        assert!(scratch.union_axiom_slots.is_empty());
        assert!(scratch.assumption_map_data.is_empty());
        assert!(scratch.assumption_map_offsets.is_empty());
        assert!(scratch.axiom_map_data.is_empty());
        assert!(scratch.axiom_map_offsets.is_empty());

        // Machine 2 reuses two of those tiers with different goals, including an invalid proof.
        // Any stale index left in buckets[0..9] from machine 1 would panic or corrupt verdicts.
        let machine_two_batch = vec![
            make_assumption_item(1, 20, 5, true),
            make_assumption_item(2, 21, 7, false),
        ];
        let second_verdicts = verify_pending_batch(
            &context,
            MachineId::new(2).unwrap(),
            &machine_two_batch,
            &mut scratch,
        );
        assert_eq!(second_verdicts.len(), 2);
        assert!(second_verdicts[0].is_ok());
        assert!(second_verdicts[1].is_err());
        assert!(
            scratch.buckets.iter().all(Vec::is_empty),
            "every tier bucket 0..9 must be empty after machine 2"
        );
        assert!(scratch.unique_items.is_empty());
        assert!(scratch.duplicates.is_empty());
        assert!(scratch.union_assumptions.is_empty());
        assert!(scratch.union_axioms.is_empty());
    }
}

#[cfg(test)]
mod leaf_compaction_tests {
    use super::*;

    #[test]
    fn compact_proof_indices_leaf_fast_path_handles_all_leaf_cases() {
        let mut prim = terminal_psi::ProofNode {
            conclusion: Proposition::Truth,
            rule: terminal_psi::ProofRule::Primitive(
                proof_admission::PrimitiveJudgment::ClosedIntegerRelation,
            ),
        };
        assert_eq!(compact_proof_indices_in_place(0, 0, &mut prim), None);
        assert_eq!(
            compact_proof_indices_in_place(3, 2, &mut prim),
            Some((Vec::new(), Vec::new()))
        );

        let mut asm = terminal_psi::ProofNode {
            conclusion: Proposition::Truth,
            rule: terminal_psi::ProofRule::Assumption { index: 2 },
        };
        assert_eq!(
            compact_proof_indices_in_place(5, 2, &mut asm),
            Some((vec![2], Vec::new()))
        );
        assert!(matches!(
            asm.rule,
            terminal_psi::ProofRule::Assumption { index: 0 }
        ));
        // Already minimal: 1 assumption, 0 axioms -> None.
        assert_eq!(compact_proof_indices_in_place(1, 0, &mut asm), None);
        // Out-of-range (scoped) assumption index shifts by old_ambient.
        let mut scoped_asm = terminal_psi::ProofNode {
            conclusion: Proposition::Truth,
            rule: terminal_psi::ProofRule::Assumption { index: 7 },
        };
        assert_eq!(
            compact_proof_indices_in_place(5, 1, &mut scoped_asm),
            Some((Vec::new(), Vec::new()))
        );
        assert!(matches!(
            scoped_asm.rule,
            terminal_psi::ProofRule::Assumption { index: 2 }
        ));

        let mut ax = terminal_psi::ProofNode {
            conclusion: Proposition::Truth,
            rule: terminal_psi::ProofRule::SemanticAxiom { index: 1 },
        };
        assert_eq!(
            compact_proof_indices_in_place(2, 4, &mut ax),
            Some((Vec::new(), vec![1]))
        );
        assert!(matches!(
            ax.rule,
            terminal_psi::ProofRule::SemanticAxiom { index: 0 }
        ));
        assert_eq!(compact_proof_indices_in_place(0, 1, &mut ax), None);
    }
}
