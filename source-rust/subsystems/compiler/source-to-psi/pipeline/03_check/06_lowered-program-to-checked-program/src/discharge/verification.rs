// Collects dominating hypotheses, compacts proof-node premise indices, verifies obligations with the kernel, and derives closed contract/theorem proofs.

use super::goals::concrete;
use super::knowledge_index::{formed_observation_axioms, unproved};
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
pub(crate) struct Hypotheses<Assumption = Proposition> {
    pub(crate) assumption_rows: Vec<KnowledgeId>, // Aligned 1:1 with assumptions; source KnowledgeIds for evidence/sealing.
    pub(crate) axiom_rows: Vec<KnowledgeId>, // Aligned 1:1 with axioms; source KnowledgeIds for evidence/sealing.
    pub(crate) assumptions: Vec<Assumption>, // Ambient assumptions passed to prover/kernel.
    pub(crate) axioms: Vec<Proposition>, // Graph semantic axioms (operation/defining-call equations); observation bounds append dynamically.
}

impl<Assumption> Hypotheses<Assumption> {
    pub(crate) fn axioms_for(
        &self,
        formed_goal: &Proposition,
    ) -> std::borrow::Cow<'_, [Proposition]> {
        formed_observation_axioms(formed_goal, self.axioms.as_slice())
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
fn collect_referenced_indices(
    node: &terminal_psi::ProofNode,
    ambient_count: usize,
    graph_axiom_count: usize,
    assumptions: &mut Vec<usize>,
    axioms: &mut Vec<usize>,
    seen: &mut PtrMap<bool>,
) -> bool {
    use terminal_psi::ProofRule;
    let node_address = node as *const terminal_psi::ProofNode as usize;
    if let Some(&ok) = seen.get(&node_address) {
        return ok;
    }
    let visit = |child: &terminal_psi::ProofNode,
                 assumptions: &mut Vec<usize>,
                 axioms: &mut Vec<usize>,
                 seen: &mut PtrMap<bool>| {
        collect_referenced_indices(
            child,
            ambient_count,
            graph_axiom_count,
            assumptions,
            axioms,
            seen,
        )
    };
    let ok = match &node.rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_) => true,
        ProofRule::Assumption { index } => {
            if *index < ambient_count {
                assumptions.push(*index);
            }
            true
        }
        ProofRule::SemanticAxiom { index } => {
            if *index < graph_axiom_count {
                axioms.push(*index);
            }
            true
        }
        ProofRule::FloatIntegerConversion { premise, computed } => {
            visit(premise, assumptions, axioms, seen)
                && !computed
                    .as_deref()
                    .is_some_and(|computed_node| !visit(computed_node, assumptions, axioms, seen))
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            visit(premise, assumptions, axioms, seen)
                && equalities
                    .iter()
                    .all(|equality| visit(equality, assumptions, axioms, seen))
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
            visit(premise, assumptions, axioms, seen)
        }
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes) => nodes
            .iter()
            .all(|sub_node| visit(sub_node, assumptions, axioms, seen)),
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            visit(disjunction, assumptions, axioms, seen)
                && branches
                    .iter()
                    .all(|branch| visit(branch, assumptions, axioms, seen))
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
        } => visit(first, assumptions, axioms, seen) && visit(second, assumptions, axioms, seen),
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            visit(smaller, assumptions, axioms, seen)
                && visit(larger, assumptions, axioms, seen)
                && visit(order, assumptions, axioms, seen)
        }
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => {
            for &axiom_index in &witness.definition_axioms {
                if axiom_index < graph_axiom_count {
                    axioms.push(axiom_index);
                }
            }
            for axiom_index in witness.literal_axioms.iter().flatten().copied() {
                if axiom_index < graph_axiom_count {
                    axioms.push(axiom_index);
                }
            }
            visit(root_bound, assumptions, axioms, seen)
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
                axioms.push(*definition_axiom);
            }
            visit(left_bound, assumptions, axioms, seen)
                && visit(right_bound, assumptions, axioms, seen)
        }
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => {
            for &axiom_index in &witness.definition_axioms {
                if axiom_index < graph_axiom_count {
                    axioms.push(axiom_index);
                }
            }
            visit(root_bound, assumptions, axioms, seen)
        }
        ProofRule::IntegerMathRemainderZero(premises) => premises
            .iter()
            .all(|premise| visit(premise, assumptions, axioms, seen)),
        ProofRule::IntegerCorrelatedForbiddenRoots { .. } => false,
    };
    seen.insert(node_address, ok);
    ok
}

type RemappedProofNodes = PtrMap<(
    std::sync::Arc<terminal_psi::ProofNode>,
    std::sync::Arc<terminal_psi::ProofNode>,
)>;

fn remap_shared_proof_node(
    child: &mut std::sync::Arc<terminal_psi::ProofNode>,
    old_ambient: usize,
    old_graph_axioms: usize,
    kept_assumptions: &[usize],
    kept_axioms: &[usize],
    remapped: &mut RemappedProofNodes,
) {
    // A unique child has no other incoming edge to remap. Its conclusion
    // can stay in place, including any large predicate it owns.
    if let Some(node) = std::sync::Arc::get_mut(child) {
        remap_proof_indices(
            node,
            old_ambient,
            old_graph_axioms,
            kept_assumptions,
            kept_axioms,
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
            kept_assumptions,
            kept_axioms,
            remapped,
        );
        let replacement = std::sync::Arc::new(inner);
        remapped.insert(child_address, (original, replacement.clone()));
        *child = replacement;
    }
}

fn remap_proof_indices(
    node: &mut terminal_psi::ProofNode,
    old_ambient: usize,
    old_graph_axioms: usize,
    kept_assumptions: &[usize],
    kept_axioms: &[usize],
    remapped: &mut RemappedProofNodes,
) {
    use terminal_psi::ProofRule;
    let map_assumption = |index: &mut usize| {
        if *index < old_ambient {
            *index = kept_assumptions
                .binary_search(index)
                .expect("collected ambient assumption index");
        } else {
            *index = kept_assumptions.len() + (*index - old_ambient);
        }
    };
    let map_axiom = |index: &mut usize| {
        if *index < old_graph_axioms {
            *index = kept_axioms
                .binary_search(index)
                .expect("collected graph axiom index");
        } else {
            *index = kept_axioms.len() + (*index - old_graph_axioms);
        }
    };
    let mut remap = |child: &mut std::sync::Arc<terminal_psi::ProofNode>| {
        remap_shared_proof_node(
            child,
            old_ambient,
            old_graph_axioms,
            kept_assumptions,
            kept_axioms,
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

fn referenced_compaction(
    old_ambient: usize,
    old_graph_axioms: usize,
    proof: &terminal_psi::ProofNode,
) -> Option<(Vec<usize>, Vec<usize>)> {
    if old_ambient == 0 && old_graph_axioms == 0 {
        return None;
    }
    let mut kept_assumptions = Vec::new();
    let mut kept_axioms = Vec::new();
    let mut seen = PtrMap::default();
    if !collect_referenced_indices(
        proof,
        old_ambient,
        old_graph_axioms,
        &mut kept_assumptions,
        &mut kept_axioms,
        &mut seen,
    ) {
        return None;
    }
    if kept_assumptions.len() > 1 {
        if !kept_assumptions.is_sorted() {
            kept_assumptions.sort_unstable();
        }
        kept_assumptions.dedup();
    }
    if kept_axioms.len() > 1 {
        if !kept_axioms.is_sorted() {
            kept_axioms.sort_unstable();
        }
        kept_axioms.dedup();
    }
    if kept_assumptions.len() == old_ambient && kept_axioms.len() == old_graph_axioms {
        return None;
    }
    Some((kept_assumptions, kept_axioms))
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
        referenced_compaction(old_ambient, old_graph_axioms, &proof_evidence.proof)
    else {
        return (
            std::borrow::Cow::Borrowed(assumption_rows),
            std::borrow::Cow::Borrowed(axiom_rows),
        );
    };
    let mut remapped = RemappedProofNodes::default();
    remap_proof_indices(
        &mut proof_evidence.proof,
        old_ambient,
        old_graph_axioms,
        &kept_assumptions,
        &kept_axioms,
        &mut remapped,
    );
    let kept_assumption_rows = kept_assumptions
        .into_iter()
        .map(|assumption_index| assumption_rows[assumption_index])
        .collect();
    let kept_axiom_rows = kept_axioms
        .into_iter()
        .map(|axiom_index| axiom_rows[axiom_index])
        .collect();
    (
        std::borrow::Cow::Owned(kept_assumption_rows),
        std::borrow::Cow::Owned(kept_axiom_rows),
    )
}

/// Keep the premises cited by this proof evidence and renumber their references.
pub(super) fn compact_premises<Assumption>(
    proof_evidence: &mut ProofEvidenceEnvelope,
    assumptions: &mut Vec<Assumption>,
    axioms: &mut Vec<Proposition>,
) -> Option<(Vec<usize>, Vec<usize>)> {
    let old_ambient = assumptions.len();
    let old_graph_axioms = axioms.len();
    let (kept_assumptions, kept_axioms) =
        referenced_compaction(old_ambient, old_graph_axioms, &proof_evidence.proof)?;
    let mut remapped = RemappedProofNodes::default();
    remap_proof_indices(
        &mut proof_evidence.proof,
        old_ambient,
        old_graph_axioms,
        &kept_assumptions,
        &kept_axioms,
        &mut remapped,
    );
    retain_sorted_indices(assumptions, &kept_assumptions);
    retain_sorted_indices(axioms, &kept_axioms);
    Some((kept_assumptions, kept_axioms))
}

fn compact_for_verification<Assumption>(
    hypotheses: &mut Hypotheses<Assumption>,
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
    live_axioms: &'a [Proposition],
    assumption_bucket: super::goals::HypothesisRows<'a, &'a Proposition>,
    axiom_bucket: super::goals::HypothesisRows<'a, Proposition>,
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
            for (axiom_position, axiom) in self.live_axioms.iter().enumerate() {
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
                        conclusion: self.live_axioms[axiom_position].clone(),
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

    /// When a Pass 1 `ValueEqualityTransport` started from a negated branch
    /// assumption `v_neg == b` that optimization unwrapped to `v_inner == b'`,
    /// unwrap `v_neg` through the transport's dead Boolean negation/equality
    /// definitions to locate the live Pass 2 assumption `v_inner == b'` and
    /// retain only the still-live transport equalities.
    fn graft_polarity_transport(
        &mut self,
        conclusion: &Proposition,
        premise: &std::sync::Arc<terminal_psi::ProofNode>,
        equalities: &[std::sync::Arc<terminal_psi::ProofNode>],
    ) -> Option<terminal_psi::ProofNode> {
        use semantic_vocabulary::ScalarTerm;
        use terminal_psi::{ProofNode, ProofRule};
        let (start_term, mut polarity) = Self::extract_boolean_equality(&premise.conclusion)?;
        let mut current = start_term.clone();
        let find_eq_const = |value_id: ValueId| -> Option<(bool, ())> {
            equalities
                .iter()
                .map(|eq_node| &eq_node.conclusion)
                .chain(self.old_axioms.iter())
                .chain(self.live_axioms.iter())
                .find_map(|proposition| {
                    let (term, boolean_value) = Self::extract_boolean_equality(proposition)?;
                    matches!(term, ScalarTerm::Value { id, .. } if *id == value_id)
                        .then_some((boolean_value, ()))
                })
        };
        let mut matched_live: Option<(Proposition, usize)> = None;
        for _ in 0..16 {
            let mut stepped = false;
            for eq_node in equalities {
                let Proposition::Equal(left, right) = &eq_node.conclusion else {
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
                matched_live = Some((live_prop, live_position));
                break;
            }
        }
        let (live_prop, live_position) = matched_live?;
        let premise_index = self.intern_assumption(live_position);
        let new_premise = std::sync::Arc::new(ProofNode {
            conclusion: live_prop,
            rule: ProofRule::Assumption {
                index: premise_index,
            },
        });
        // Keep every equality in the original transport that still grafts
        // cleanly onto live Pass 2 premises; dead BooleanNot/BooleanEqual
        // definitions that were folded away drop naturally. Never truncate
        // `used_assumptions` / `used_axioms` here because `self.memo` may
        // reference indices interned by earlier sub-calls; unused entries are
        // compacted once at the end of `graft_live_subproofs`.
        let mut live_equalities = Vec::with_capacity(equalities.len());
        for eq_node in equalities {
            if let Some(grafted_eq) = self.graft_arc(eq_node) {
                live_equalities.push(grafted_eq);
            }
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
            let live_position = self.find_live_assumption(&self.old_assumptions[old_index])?;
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
            let live_position = self.find_live_axiom(&self.old_axioms[old_index])?;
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
        // If this intermediate conclusion is already directly live at the
        // current Pass 2 program point (for example after branch polarity
        // inversion or constant/copy propagation), graft the live premise and
        // drop the obsolete Pass 1 sub-derivation.
        if let Some(live_position) = self.find_live_assumption(&node.conclusion) {
            let index = self.intern_assumption(live_position);
            return Some(ProofNode {
                conclusion: node.conclusion.clone(),
                rule: ProofRule::Assumption { index },
            });
        }
        if let Some(live_position) = self.find_live_axiom(&node.conclusion) {
            let index = self.intern_axiom(live_position);
            return Some(ProofNode {
                conclusion: node.conclusion.clone(),
                rule: ProofRule::SemanticAxiom { index },
            });
        }
        let rule = match &node.rule {
            ProofRule::IntegerFloatExact => ProofRule::IntegerFloatExact,
            ProofRule::StructuralCaseExhaustion => ProofRule::StructuralCaseExhaustion,
            ProofRule::Primitive(judgment) => ProofRule::Primitive(*judgment),
            ProofRule::Assumption { index } => match self.remap_old_assumption(*index) {
                Some(new_index) => ProofRule::Assumption { index: new_index },
                None => return self.synthesize_boolean_polarity_leaf(&node.conclusion),
            },
            ProofRule::SemanticAxiom { index } => ProofRule::SemanticAxiom {
                index: self.remap_old_axiom(*index)?,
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
                            &node.conclusion,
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
                    addend: std::sync::Arc::clone(addend),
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
            conclusion: node.conclusion.clone(),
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
pub(super) fn graft_live_subproofs(
    old_assumptions: &[Proposition],
    old_axioms: &[Proposition],
    proof_evidence: &ProofEvidenceEnvelope,
    live: &Hypotheses<&Proposition>,
    shared_knowledge: Option<&super::knowledge_index::SharedKnowledgeIndex>,
    needs_rows: bool,
) -> Option<GraftedProof> {
    let assumption_bucket = super::goals::HypothesisRows::new(
        shared_knowledge,
        &live.assumptions,
        &live.assumption_rows,
        true,
    )?;
    let axiom_bucket =
        super::goals::HypothesisRows::new(shared_knowledge, &live.axioms, &live.axiom_rows, true)?;
    let mut graft_context = GraftContext {
        old_assumptions,
        old_axioms,
        live_axioms: &live.axioms,
        assumption_bucket,
        axiom_bucket,
        used_assumptions: Vec::new(),
        used_axioms: Vec::new(),
        has_bound_assumptions: false,
        has_observation_axioms: false,
        memo: PtrMap::default(),
    };
    let mut rewritten_root = graft_context.graft_node(&proof_evidence.proof)?;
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
        .map(|&position| live.assumptions[position].clone())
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
        .map(|&position| live.axioms[position].clone())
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
    )
}

pub(super) fn verify_indexed(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    hypotheses: Hypotheses<&Proposition>,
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
    )
}

/// Like [`verify_indexed`], and also returns the kernel-checked compacted
/// assumptions, axioms, and remapped proof envelope for certificate recording.
pub(super) fn verify_indexed_with_premises(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    hypotheses: Hypotheses<&Proposition>,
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
    )
}

// Materialize borrowed assumptions only after the proof selects its premises.
fn verify_with<Assumption>(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    hypotheses: Hypotheses<Assumption>,
    proof_evidence: ProofEvidenceEnvelope,
    materialize: impl FnOnce(Vec<Assumption>) -> Vec<Proposition>,
) -> Checked<Evidence> {
    verify_with_premises(
        context,
        id,
        obligation,
        goal,
        hypotheses,
        proof_evidence,
        materialize,
    )
    .map(|(evidence, _, _, _)| evidence)
}

fn verify_with_premises<Assumption>(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    mut hypotheses: Hypotheses<Assumption>,
    proof_evidence: ProofEvidenceEnvelope,
    materialize: impl FnOnce(Vec<Assumption>) -> Vec<Proposition>,
) -> Checked<(
    Evidence,
    Vec<Proposition>,
    Vec<Proposition>,
    ProofEvidenceEnvelope,
)> {
    let old_ambient = hypotheses.assumptions.len();
    let old_graph_axioms = hypotheses.axioms.len();
    let compacted = if let Some((kept_assumptions, kept_axioms)) =
        referenced_compaction(old_ambient, old_graph_axioms, &proof_evidence.proof)
    {
        let mut compacted_proof_evidence = proof_evidence.clone();
        let mut remapped = RemappedProofNodes::default();
        remap_proof_indices(
            &mut compacted_proof_evidence.proof,
            old_ambient,
            old_graph_axioms,
            &kept_assumptions,
            &kept_axioms,
            &mut remapped,
        );
        retain_sorted_indices(&mut hypotheses.assumptions, &kept_assumptions);
        retain_sorted_indices(&mut hypotheses.axioms, &kept_axioms);
        Some(compacted_proof_evidence)
    } else {
        None
    };
    let assumptions = materialize(hypotheses.assumptions);
    let checked_proof = compacted.as_ref().unwrap_or(&proof_evidence);
    let fact = verify_proof_evidence(
        context,
        id,
        obligation,
        &goal,
        &assumptions,
        &formed_observation_axioms(&goal, hypotheses.axioms.as_slice()),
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
    Ok((evidence, assumptions, hypotheses.axioms, recorded_proof))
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
    mut hypotheses: Hypotheses<&Proposition>,
    mut proof_evidence: ProofEvidenceEnvelope,
) -> Checked<(Evidence, Vec<Proposition>, Vec<Proposition>)> {
    compact_for_verification(&mut hypotheses, &mut proof_evidence);
    // Only premises cited by the remapped proof need to outlive the wave.
    let assumptions: Vec<_> = hypotheses.assumptions.iter().copied().cloned().collect();
    let fact = verify_proof_evidence(
        context,
        id,
        obligation,
        &goal,
        &assumptions,
        &hypotheses.axioms_for(&goal),
        &proof_evidence,
    )?;
    let evidence = Evidence {
        goal,
        assumptions: std::sync::Arc::from(hypotheses.assumption_rows),
        axioms: std::sync::Arc::from(hypotheses.axiom_rows),
        proof_evidence,
        fact,
    };
    Ok((evidence, assumptions, hypotheses.axioms))
}

pub(super) fn verify_compacted_only(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    mut hypotheses: Hypotheses<&Proposition>,
    mut proof_evidence: ProofEvidenceEnvelope,
) -> Checked<(Vec<Proposition>, Vec<Proposition>, ProofEvidenceEnvelope)> {
    compact_for_verification(&mut hypotheses, &mut proof_evidence);
    let assumptions: Vec<_> = hypotheses.assumptions.iter().copied().cloned().collect();
    artifacts::compile_timings::counters::record_kernel_verification();
    #[cfg(feature = "publication-profile")]
    let _sample =
        crate::reports::profile::VERIFY.start(assumptions.len() + hypotheses.axioms.len());
    proof_admission::verify_proof_evidence_borrowed(
        context,
        goal,
        &assumptions,
        &hypotheses.axioms_for(goal),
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
    Ok((assumptions, hypotheses.axioms, proof_evidence))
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
            axioms: Vec::new(),
        };

        let mut borrowed = Hypotheses {
            assumption_rows: hypotheses.assumption_rows.clone(),
            axiom_rows: Vec::new(),
            assumptions: hypotheses.assumptions.iter().collect::<Vec<_>>(),
            axioms: Vec::new(),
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
}
