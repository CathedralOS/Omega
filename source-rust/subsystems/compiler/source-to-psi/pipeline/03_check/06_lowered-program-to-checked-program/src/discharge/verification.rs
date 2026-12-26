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
        if super::knowledge_index::definition(tables, knowledge_row, Some(&proposition), &[]).0 {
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

pub(super) fn verify_indexed_capturing_hint(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    mut hypotheses: Hypotheses<&Proposition>,
    mut proof_evidence: ProofEvidenceEnvelope,
) -> Checked<(Evidence, super::PassOneProofHint)> {
    compact_for_verification(&mut hypotheses, &mut proof_evidence);
    let assumptions: Vec<Proposition> = hypotheses.assumptions.iter().copied().cloned().collect();
    let fact = verify_proof_evidence(
        context,
        id,
        obligation,
        &goal,
        &assumptions,
        &hypotheses.axioms_for(&goal),
        &proof_evidence,
    )?;
    let hint = super::PassOneProofHint::with_proof(
        goal.clone(),
        assumptions,
        hypotheses.axioms,
        proof_evidence.clone(),
    );
    let evidence = Evidence {
        goal,
        assumptions: std::sync::Arc::from(hypotheses.assumption_rows),
        axioms: std::sync::Arc::from(hypotheses.axiom_rows),
        proof_evidence,
        fact,
    };
    Ok((evidence, hint))
}

// Materialize borrowed assumptions only after the proof selects its premises.
fn verify_with<Assumption>(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    mut hypotheses: Hypotheses<Assumption>,
    proof_evidence: ProofEvidenceEnvelope,
    materialize: impl FnOnce(Vec<Assumption>) -> Vec<Proposition>,
) -> Checked<Evidence> {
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
    let fact = verify_proof_evidence(
        context,
        id,
        obligation,
        &goal,
        &materialize(hypotheses.assumptions),
        &formed_observation_axioms(&goal, hypotheses.axioms.as_slice()),
        compacted.as_ref().unwrap_or(&proof_evidence),
    )?;
    Ok(Evidence {
        goal,
        assumptions: std::sync::Arc::from(hypotheses.assumption_rows),
        axioms: std::sync::Arc::from(hypotheses.axiom_rows),
        proof_evidence,
        fact,
    })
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
