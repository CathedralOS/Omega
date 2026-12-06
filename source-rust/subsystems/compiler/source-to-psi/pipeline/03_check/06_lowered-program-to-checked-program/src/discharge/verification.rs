//! Hypothesis collection, proof index compaction, kernel verification and closed contract proofs.

use super::goals::concrete;
use super::knowledge_index::{formed_observation_axioms, unproved};
use super::substitution::knowledge_proposition;
use super::{Evidence, refusal};
use crate::ProofSearchActivity;
use crate::control_flow::graph::Graph;
use crate::proofs::prove;
use arena::{HandleKeyMap, IdTable};
use proof_admission::{
    AcceptedFact, CertificateEnvelope, EvidenceRoute, Obligation, ObligationClass,
    ProofSystemMarker, verify_obligation,
};
use semantic_vocabulary::{
    EvidenceIdentity, MachineId, ObligationId, Proposition, PropositionContext, ScalarType, ValueId,
};
use terminal_check_tables::values::Justification;
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, Refusal, RefusalReason,
    UnprovedCause,
};

/// The knowledge available where an obligation sits, split as the kernel
/// takes it: assumptions and semantic axioms, with their rows.
#[derive(Clone)]
pub(crate) struct Hypotheses {
    pub(crate) assumption_rows: Vec<KnowledgeId>,
    pub(crate) axiom_rows: Vec<KnowledgeId>,
    pub(crate) assumptions: Vec<Proposition>,
    pub(crate) axioms: Vec<Proposition>,
}

impl Hypotheses {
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
        if super::knowledge_index::is_definition(tables, knowledge_row) {
            axiom_rows.push(row);
            axioms.push(proposition);
            continue;
        }
        match knowledge_row.justification {
            Justification::OperationSemantics(_) => {
                axiom_rows.push(row);
                axioms.push(proposition);
            }
            Justification::EntryRequirement { .. }
            | Justification::FormalType
            | Justification::TheoremGuarantee { .. }
            | Justification::CalleeGuarantee { .. }
            | Justification::CallCongruence { .. }
            | Justification::RealizationGuarantee { .. }
            | Justification::BranchCondition { .. }
            | Justification::ExcludedDispatchCase { .. }
            | Justification::DispatchBinding { .. }
            | Justification::BlockInvariant { .. }
            | Justification::Derived { .. } => {
                assumption_rows.push(row);
                assumptions.push(proposition);
            }
        }
    }
    Ok(Hypotheses {
        assumption_rows,
        axiom_rows,
        assumptions,
        axioms,
    })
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
    seen: &mut HandleKeyMap<usize, bool>,
) -> bool {
    use terminal_psi::ProofRule;
    match &node.rule {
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
            collect_referenced_indices(
                premise,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            ) && computed.as_deref().is_none_or(|c| {
                collect_referenced_indices(
                    c,
                    ambient_count,
                    graph_axiom_count,
                    assumptions,
                    axioms,
                    seen,
                )
            })
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            let mut visit_shared = |child: &std::sync::Arc<terminal_psi::ProofNode>| {
                let ptr = std::sync::Arc::as_ptr(child) as usize;
                if let Some(&ok) = seen.get(&ptr) {
                    return ok;
                }
                let ok = collect_referenced_indices(
                    child,
                    ambient_count,
                    graph_axiom_count,
                    assumptions,
                    axioms,
                    seen,
                );
                seen.insert(ptr, ok);
                ok
            };
            visit_shared(premise) && equalities.iter().all(visit_shared)
        }
        ProofRule::PredicateDenotation { premise }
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
        | ProofRule::IntegerPowerOfTwoOrder { order: premise } => collect_referenced_indices(
            premise,
            ambient_count,
            graph_axiom_count,
            assumptions,
            axioms,
            seen,
        ),
        ProofRule::ConjunctionElimination { conjunction, .. } => {
            let ptr = std::sync::Arc::as_ptr(conjunction) as usize;
            if let Some(&ok) = seen.get(&ptr) {
                return ok;
            }
            let ok = collect_referenced_indices(
                conjunction,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            );
            seen.insert(ptr, ok);
            ok
        }
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes) => nodes.iter().all(|n| {
            collect_referenced_indices(
                n,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            )
        }),
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            collect_referenced_indices(
                disjunction,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            ) && branches.iter().all(|b| {
                collect_referenced_indices(
                    b,
                    ambient_count,
                    graph_axiom_count,
                    assumptions,
                    axioms,
                    seen,
                )
            })
        }
        ProofRule::ImplicationElimination {
            implication: a,
            premise: b,
        }
        | ProofRule::EqualityTransitivity {
            left_equals_middle: a,
            middle_equals_right: b,
        }
        | ProofRule::IntegerMultiplyOrder {
            nonnegative: a,
            relation: b,
        }
        | ProofRule::IntegerOrderAntisymmetry {
            forward: a,
            backward: b,
        }
        | ProofRule::IntegerSubtractOrder {
            difference: a,
            positive: b,
        }
        | ProofRule::IntegerAddOrder {
            sum: a,
            positive: b,
        }
        | ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: a,
            middle_less_or_equal_right: b,
        }
        | ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: a,
            middle_to_right: b,
        }
        | ProofRule::IntegerOrderSubstitution {
            relation: a,
            equality: b,
            ..
        } => {
            collect_referenced_indices(
                a,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            ) && collect_referenced_indices(
                b,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            )
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            collect_referenced_indices(
                smaller,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            ) && collect_referenced_indices(
                larger,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            ) && collect_referenced_indices(
                order,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            )
        }
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => {
            for &idx in &witness.definition_axioms {
                if idx < graph_axiom_count {
                    axioms.push(idx);
                }
            }
            for idx in witness.literal_axioms.iter().flatten().copied() {
                if idx < graph_axiom_count {
                    axioms.push(idx);
                }
            }
            collect_referenced_indices(
                root_bound,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            )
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
            collect_referenced_indices(
                left_bound,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            ) && collect_referenced_indices(
                right_bound,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            )
        }
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => {
            for &idx in &witness.definition_axioms {
                if idx < graph_axiom_count {
                    axioms.push(idx);
                }
            }
            collect_referenced_indices(
                root_bound,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
                seen,
            )
        }
        ProofRule::IntegerCorrelatedForbiddenRoots { .. } => false,
    }
}

type RemappedConjunctions = HandleKeyMap<
    usize,
    (
        std::sync::Arc<terminal_psi::ProofNode>,
        std::sync::Arc<terminal_psi::ProofNode>,
    ),
>;

fn remap_proof_indices(
    node: &mut terminal_psi::ProofNode,
    old_ambient: usize,
    old_graph_axioms: usize,
    kept_assumptions: &[usize],
    kept_axioms: &[usize],
    remapped: &mut RemappedConjunctions,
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
    match &mut node.rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_)
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {}
        ProofRule::Assumption { index } => map_assumption(index),
        ProofRule::SemanticAxiom { index } => map_axiom(index),
        ProofRule::FloatIntegerConversion { premise, computed } => {
            remap_proof_indices(
                premise,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
            if let Some(c) = computed {
                remap_proof_indices(
                    c,
                    old_ambient,
                    old_graph_axioms,
                    kept_assumptions,
                    kept_axioms,
                    remapped,
                );
            }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            let mut remap_shared = |child: &mut std::sync::Arc<terminal_psi::ProofNode>| {
                let ptr = std::sync::Arc::as_ptr(child) as usize;
                if let Some((_, existing)) = remapped.get(&ptr) {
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
                    remapped.insert(ptr, (original, replacement.clone()));
                    *child = replacement;
                }
            };
            remap_shared(premise);
            for e in equalities {
                remap_shared(e);
            }
        }
        ProofRule::PredicateDenotation { premise }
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
            remap_proof_indices(
                premise,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
        }
        ProofRule::ConjunctionElimination { conjunction, .. } => {
            // Preserve shared `Arc<ProofNode>` DAGs across every projection of
            // one conjunction rather than cloning each reference via `make_mut`.
            // Keep the original `Arc` alive in `remapped` until traversal ends
            // so freed addresses cannot collide with later allocations.
            let ptr = std::sync::Arc::as_ptr(conjunction) as usize;
            if let Some((_, existing)) = remapped.get(&ptr) {
                *conjunction = existing.clone();
            } else {
                let original = std::sync::Arc::clone(conjunction);
                let mut inner = (**conjunction).clone();
                remap_proof_indices(
                    &mut inner,
                    old_ambient,
                    old_graph_axioms,
                    kept_assumptions,
                    kept_axioms,
                    remapped,
                );
                let replacement = std::sync::Arc::new(inner);
                remapped.insert(ptr, (original, replacement.clone()));
                *conjunction = replacement;
            }
        }
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes) => {
            for n in nodes {
                remap_proof_indices(
                    n,
                    old_ambient,
                    old_graph_axioms,
                    kept_assumptions,
                    kept_axioms,
                    remapped,
                );
            }
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            remap_proof_indices(
                disjunction,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
            for b in branches {
                remap_proof_indices(
                    b,
                    old_ambient,
                    old_graph_axioms,
                    kept_assumptions,
                    kept_axioms,
                    remapped,
                );
            }
        }
        ProofRule::ImplicationElimination {
            implication: a,
            premise: b,
        }
        | ProofRule::EqualityTransitivity {
            left_equals_middle: a,
            middle_equals_right: b,
        }
        | ProofRule::IntegerMultiplyOrder {
            nonnegative: a,
            relation: b,
        }
        | ProofRule::IntegerOrderAntisymmetry {
            forward: a,
            backward: b,
        }
        | ProofRule::IntegerSubtractOrder {
            difference: a,
            positive: b,
        }
        | ProofRule::IntegerAddOrder {
            sum: a,
            positive: b,
        }
        | ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: a,
            middle_less_or_equal_right: b,
        }
        | ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: a,
            middle_to_right: b,
        }
        | ProofRule::IntegerOrderSubstitution {
            relation: a,
            equality: b,
            ..
        } => {
            remap_proof_indices(
                a,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
            remap_proof_indices(
                b,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            remap_proof_indices(
                smaller,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
            remap_proof_indices(
                larger,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
            remap_proof_indices(
                order,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
        }
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => {
            for idx in &mut witness.definition_axioms {
                map_axiom(idx);
            }
            for idx in witness.literal_axioms.iter_mut().flatten() {
                map_axiom(idx);
            }
            remap_proof_indices(
                root_bound,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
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
            remap_proof_indices(
                left_bound,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
            remap_proof_indices(
                right_bound,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
        }
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => {
            for idx in &mut witness.definition_axioms {
                map_axiom(idx);
            }
            remap_proof_indices(
                root_bound,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
                remapped,
            );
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
    let mut seen = HandleKeyMap::default();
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
    kept_assumptions.sort_unstable();
    kept_assumptions.dedup();
    kept_axioms.sort_unstable();
    kept_axioms.dedup();
    if kept_assumptions.len() == old_ambient && kept_axioms.len() == old_graph_axioms {
        return None;
    }
    Some((kept_assumptions, kept_axioms))
}

/// Prune unreferenced ambient assumptions and graph axioms before passing a
/// certificate to the proof kernel, remapping the proof's indices to match.
fn compact_for_verification(hypotheses: &mut Hypotheses, certificate: &mut CertificateEnvelope) {
    let old_ambient = hypotheses.assumptions.len();
    let old_graph_axioms = hypotheses.axioms.len();
    let Some((kept_assumptions, kept_axioms)) =
        referenced_compaction(old_ambient, old_graph_axioms, &certificate.proof)
    else {
        return;
    };
    let mut remapped = RemappedConjunctions::default();
    remap_proof_indices(
        &mut certificate.proof,
        old_ambient,
        old_graph_axioms,
        &kept_assumptions,
        &kept_axioms,
        &mut remapped,
    );
    retain_sorted_indices(&mut hypotheses.assumption_rows, &kept_assumptions);
    retain_sorted_indices(&mut hypotheses.assumptions, &kept_assumptions);
    retain_sorted_indices(&mut hypotheses.axiom_rows, &kept_axioms);
    retain_sorted_indices(&mut hypotheses.axioms, &kept_axioms);
}

/// Keep the actual program-point dependencies beside the kernel's accepted
/// certificate so a later consumer can reconstruct the same judgment.
///
/// The kernel still checks a compacted copy with unreferenced premises pruned,
/// while the returned `Evidence` keeps the caller's original premise ordinals
/// so `reverify` can replay the saved certificate against the same view.
pub(crate) fn verify(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    hypotheses: Hypotheses,
    certificate: CertificateEnvelope,
) -> Checked<Evidence> {
    let old_ambient = hypotheses.assumptions.len();
    let old_graph_axioms = hypotheses.axioms.len();
    let fact = if let Some((kept_assumptions, kept_axioms)) =
        referenced_compaction(old_ambient, old_graph_axioms, &certificate.proof)
    {
        let mut compacted_certificate = certificate.clone();
        let mut remapped = RemappedConjunctions::default();
        remap_proof_indices(
            &mut compacted_certificate.proof,
            old_ambient,
            old_graph_axioms,
            &kept_assumptions,
            &kept_axioms,
            &mut remapped,
        );
        let kept_assumption_props: Vec<Proposition> = kept_assumptions
            .iter()
            .map(|&i| hypotheses.assumptions[i].clone())
            .collect();
        let kept_axiom_props: Vec<Proposition> = kept_axioms
            .iter()
            .map(|&i| hypotheses.axioms[i].clone())
            .collect();
        let axioms = formed_observation_axioms(&goal, kept_axiom_props.as_slice());
        verify_certificate(
            context,
            id,
            obligation,
            &goal,
            &kept_assumption_props,
            &axioms,
            &compacted_certificate,
        )?
    } else {
        verify_certificate(
            context,
            id,
            obligation,
            &goal,
            &hypotheses.assumptions,
            &hypotheses.axioms_for(&goal),
            &certificate,
        )?
    };
    Ok(Evidence {
        goal,
        assumptions: hypotheses.assumption_rows,
        axioms: hypotheses.axiom_rows,
        certificate,
        fact,
    })
}

/// Like [`verify`], but retains the compacted premise rows and remapped
/// certificate in the returned `Evidence` (together with the compacted premise
/// propositions) so reused arrival evidence only depends on the premises the
/// proof actually referenced without cloning the uncompacted hypotheses.
pub(super) fn verify_compacted(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    mut hypotheses: Hypotheses,
    mut certificate: CertificateEnvelope,
) -> Checked<(Evidence, Vec<Proposition>, Vec<Proposition>)> {
    compact_for_verification(&mut hypotheses, &mut certificate);
    let fact = verify_certificate(
        context,
        id,
        obligation,
        &goal,
        &hypotheses.assumptions,
        &hypotheses.axioms_for(&goal),
        &certificate,
    )?;
    let evidence = Evidence {
        goal,
        assumptions: hypotheses.assumption_rows,
        axioms: hypotheses.axiom_rows,
        certificate,
        fact,
    };
    Ok((evidence, hypotheses.assumptions, hypotheses.axioms))
}

/// The kernel checks the exact goal and independent premises before this
/// certificate can justify a declaration or an executable obligation.
pub(crate) fn verify_certificate(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    certificate: &CertificateEnvelope,
) -> Checked<AcceptedFact> {
    artifacts::compile_timings::counters::record_kernel_verification();
    verify_obligation(
        context,
        &Obligation {
            id: obligation,
            proposition: goal.clone(),
            class: ObligationClass::Derivable,
        },
        assumptions,
        axioms,
        EvidenceRoute::CertificateDerived(certificate.as_ref()),
    )
    .map_err(|error| {
        unproved(
            id,
            obligation,
            UnprovedCause::KernelRefused,
            format!("kernel {error}"),
        )
    })
}

/// Build and replay a certificate for a closed contract implication. Callers
/// provide declarations, never hypotheses from source checking. This is the
/// same prover and kernel used for obligations at executable program points.
pub fn derive_contract_obligation(
    site: terminal_check_tables::RefusalSite,
    context: &PropositionContext,
    obligation: ObligationId,
    goal: &Proposition,
    declarations: &[(ValueId, ScalarType)],
    activity: &mut ProofSearchActivity,
) -> Checked<CertificateEnvelope> {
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
) -> Checked<CertificateEnvelope> {
    let malformed = |detail| Refusal::at(RefusalReason::ForeignIdentity, site, detail);
    context
        .validate(goal)
        .map_err(|_| malformed("contract obligation escapes its formal namespace"))?;
    let mut declarations = declarations.to_vec();
    declarations.sort_unstable_by_key(|(id, _)| *id);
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
                    proof_admission::accept_certificate(context, goal, &[], &[], &default_proof)
                        .is_ok()
                } else {
                    proof_admission::accept_certificate_over_data(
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
    let certificate = CertificateEnvelope {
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
            EvidenceRoute::CertificateDerived(certificate.as_ref()),
        )
        .is_ok()
    } else {
        proof_admission::accept_certificate_over_data(
            context,
            goal,
            data_subjects,
            &certificate.proof,
        )
        .is_ok()
    };
    if !checked {
        return Err(Refusal::at(
            RefusalReason::Unproved(UnprovedCause::KernelRefused),
            site,
            "contract implication certificate was refused by the proof kernel",
        ));
    }
    Ok(certificate)
}

#[cfg(test)]
mod tests {
    use super::*;
    use arena::NumericId;
    use std::sync::Arc;
    use terminal_psi::{ProofNode, ProofRule};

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
        let mut certificate = CertificateEnvelope {
            identity: EvidenceIdentity::new(1).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof: ProofNode {
                conclusion: conj.clone(),
                rule: ProofRule::ConjunctionIntroduction(vec![first, second]),
            },
        };
        let mut hypotheses = Hypotheses {
            assumption_rows: vec![KnowledgeId::new(1).unwrap(), KnowledgeId::new(2).unwrap()],
            axiom_rows: Vec::new(),
            assumptions: vec![unused, conj.clone()],
            axioms: Vec::new(),
        };

        compact_for_verification(&mut hypotheses, &mut certificate);

        assert_eq!(hypotheses.assumptions, vec![conj]);
        assert_eq!(
            hypotheses.assumption_rows,
            vec![KnowledgeId::new(2).unwrap()]
        );
        let ProofRule::ConjunctionIntroduction(children) = &certificate.proof.rule else {
            panic!("expected ConjunctionIntroduction");
        };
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
}
