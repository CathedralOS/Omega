// Whole-module proof discharge coordinator, verdict types, and evidence sealing.
//
// Checking a lowered module runs in two phases:
// 1. `prepare_discharge_collecting` forwards binder suppliers, validates
//    boundary/provider reference outputs, operational rules, and nominal
//    cleanup, prepares `Inhabitation` and `Unreached` tables, eliminates
//    impossible undeclared crash routes, finalizes callable refinements, and
//    admits law instances and generic identity tables.
// 2. `finish_discharge` shares one set of module indices and callee summaries
//    across ranked waves. Each wave verifies reference ends, affine claims
//    and machine obligations before releasing its descriptor rows and graphs.
//    Under
//    `DischargeRetention::ReleaseProofEvidence`, each clean machine eagerly
//    seals `OperationSafety` and terminal `CollectionRequirement` obligations
//    (projecting collection proofs to their canonical terminal bound and
//    compacting unused premise rows before encoding), extracts boundary
//    `CheckedSemanticFacts`, and drops heavy proof trees and check tables so
//    peak memory stays bounded. `publish_rankings` writes settled `Preserving`
//    rank comparisons back to `TerminalModule`.

// Scope boundary: requirement machines (interface signatures with no body)
// are refused with `Unsupported` rather than accepted vacuously. Individual
// unproved obligations are recorded per-machine in `MachineDischarge::verdicts`;
// top-level `Err` is reserved for module-level structural or identity defects.

// Provenance: submodules divide the work into `preparation` (shared machine
// structures, CFGs, storage models), `machine` (per-machine checking),
// `substitution` (call/storage/entry bindings), `goals` (obligation goal
// construction and arrival caching), `knowledge_index` (dominating-fact
// indexing and variable-cone narrowing), `verification` (hypothesis collection,
// premise compaction, kernel verification), `assembly_obligations` (x86-64
// architectural proof goals), and `semantic_facts` (checked boundary facts).

mod assembly_obligations;
mod each_custody;
mod goals;
pub(crate) use goals::VerifiedGoalTable;
mod knowledge_index;
pub(crate) mod ledger;
#[cfg(test)]
mod loan_phase;
mod machine;
mod preparation;
mod semantic_facts;
mod substitution;
pub(crate) mod verification;

pub(crate) use goals::{
    ArrivalDisposition, ArrivalOutcome, ArrivalSlot, DecisionContext, ObligationTarget,
    VerifiedArrivalEvidence, contains_non_integer_declaration_identity, decide_identity,
    decide_indexed, decide_indexed_with_arrivals, resolve_certificate_rows_directly,
    split_mixed_identity_conjunction, unproved_conservation,
};
#[cfg(any(test, feature = "test-support"))]
pub(crate) use goals::{GoalBuildContext, goal};
#[cfg(any(test, feature = "test-support"))]
pub(crate) use knowledge_index::connected;
pub(crate) use knowledge_index::{
    BorrowedHypotheses, KnowledgeIndex, NarrowedKnowledge, formed_observation_axioms,
    search_proof_evidence, search_proof_evidence_speculative_status, unproved,
};
use machine::machine;
pub(crate) use preparation::{
    BranchWarningInputs, FormedMachine, InferenceAnalyses, MachineStructures, ModuleCheckContext,
    prepare_inhabitation, with_prepared_machine,
};
pub(crate) use substitution::{
    Bindings, CallClauseMode, CaseAnswer, ErasedTerms, Unbound, at_call_actuals, entry_goal,
    entry_snapshot_conjuncts, erased_actuals, is_unsupported_operation_semantics, operation_result,
    position, push_knowledge, scalar_actual, scalar_actuals, semantics_refusal, storage_conjuncts,
    substitute, substitute_goal, substitute_observed_premise, validates_scalar_result_equation,
};
pub use verification::derive_contract_obligation;
pub(crate) use verification::{
    Hypotheses, PendingBatchProof, derive_theorem_obligation, hypotheses, verify,
    verify_pending_batch, verify_proof_evidence,
};

use crate::calls::static_contracts;
use crate::control_flow::rankings;
use crate::control_flow::rankings::FiniteIntegerRanking;
use crate::effects::operational;
use crate::obligations::formation::{
    CarriedPreparedAnalyses, ContractCheckingScope, prepare_contract_checking_collecting,
};
use crate::obligations::{formation, machine_batch, machine_inputs, minted};
use crate::proofs::{equality, laws, prove};
use crate::reports::branch_warnings;
use crate::storage::{owned_cleanup, places};
use crate::{Carried, ProofSearchActivity};
use arena::IdTable;
use proof_admission::{AcceptedFact, ProofEvidenceEnvelope};
use semantic_vocabulary::{
    BlockId, EdgeId, InvocationSite, MachineId, ObligationId, PlaceId, Proposition, ValueId,
};
use substitution::knowledge_proposition;
use terminal_check_tables::edges::Callee;
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::values::Justification;
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, Refusal, RefusalReason,
};
use terminal_codec::ObligationEvidenceSeal;
use terminal_psi::{TerminalMachine, TerminalModule};

/// Results from the affine check (`verdict::check_affine`) that machine checking reads.
#[derive(Debug, Clone)]
pub(crate) struct VerifiedAffine {
    /// Borrowed names that each machine's verified ownership walk ends, grouped by edge
    /// (only machines that end borrows appear, sorted by machine).
    pub(crate) borrow_ends: std::sync::Arc<[(MachineId, std::sync::Arc<[(EdgeId, PlaceId)]>)]>,
    /// Each machine's received claims (`minted::ReceivedClaims`), sorted by machine.
    pub(crate) claims: Vec<(MachineId, minted::ReceivedClaims)>,
}

/// Per-machine Pass 1 summary snapshot compared mechanically in Pass 2 before
/// reusing an optimization-untouched machine's discharge, seals, and facts.
pub(crate) struct PassOneMachineSnapshot {
    pub(crate) obligations_len: usize,
    pub(crate) beyond: std::sync::Arc<[ValueId]>,
    pub(crate) call_witnesses: std::sync::Arc<[prove::CallResultWitness]>,
    pub(crate) borrowed_header_ends: std::sync::Arc<[(EdgeId, PlaceId)]>,
    pub(crate) callee_contracts_fingerprint: Option<u64>,
}

fn compute_callee_contracts_fingerprint(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    tables: &MachineTables,
) -> Option<u64> {
    use std::hash::{Hash, Hasher};

    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    lowered.contract.crash_routes.hash(&mut hasher);
    lowered.contract.declared_crash_routes.hash(&mut hasher);
    lowered.contract.declared_must_crash.hash(&mut hasher);
    lowered.contract.published_writes.hash(&mut hasher);
    let count = module.machines.len();
    for invocation in tables.invocations.values() {
        match invocation.callee {
            Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee_id)) => {
                let callee_slot = usize::try_from(callee_id.get() - 1).ok()?;
                let callee = module.machines.get(callee_slot)?;
                if callee.id != callee_id || callee_slot >= count {
                    return None;
                }
                1u8.hash(&mut hasher);
                callee_id.hash(&mut hasher);
                callee.contract.crash_routes.hash(&mut hasher);
                callee.contract.declared_crash_routes.hash(&mut hasher);
                callee.contract.declared_must_crash.hash(&mut hasher);
                callee.contract.published_writes.hash(&mut hasher);
            }
            Callee::Declared(semantic_vocabulary::TargetMachineCallable::Boundary(boundary_id)) => {
                2u8.hash(&mut hasher);
                boundary_id.hash(&mut hasher);
            }
            Callee::Selected { .. } => return None,
        }
    }
    Some(hasher.finish())
}

fn lookup_renamed_value(renames: &[(ValueId, ValueId)], value: ValueId) -> ValueId {
    for &(old_value, new_value) in renames {
        if value == old_value {
            return new_value;
        }
    }
    value
}

fn remap_integer_math_term(
    term: &semantic_vocabulary::IntegerMathTerm,
    renames: &[(ValueId, ValueId)],
) -> semantic_vocabulary::IntegerMathTerm {
    use semantic_vocabulary::IntegerMathTerm;
    match term {
        IntegerMathTerm::IntegerLiteral(literal) => IntegerMathTerm::IntegerLiteral(*literal),
        IntegerMathTerm::MathValue { source_type, value } => IntegerMathTerm::MathValue {
            source_type: *source_type,
            value: lookup_renamed_value(renames, *value),
        },
        IntegerMathTerm::Embed(scalar) => {
            let mut remapped = (**scalar).clone();
            remapped.remap_value_ids(|value| lookup_renamed_value(renames, value));
            IntegerMathTerm::Embed(Box::new(remapped))
        }
        IntegerMathTerm::Add(left, right) => IntegerMathTerm::Add(
            Box::new(remap_integer_math_term(left, renames)),
            Box::new(remap_integer_math_term(right, renames)),
        ),
        IntegerMathTerm::Subtract(left, right) => IntegerMathTerm::Subtract(
            Box::new(remap_integer_math_term(left, renames)),
            Box::new(remap_integer_math_term(right, renames)),
        ),
        IntegerMathTerm::Multiply(left, right) => IntegerMathTerm::Multiply(
            Box::new(remap_integer_math_term(left, renames)),
            Box::new(remap_integer_math_term(right, renames)),
        ),
        IntegerMathTerm::Quotient(left, right) => IntegerMathTerm::Quotient(
            Box::new(remap_integer_math_term(left, renames)),
            Box::new(remap_integer_math_term(right, renames)),
        ),
        IntegerMathTerm::Remainder(left, right) => IntegerMathTerm::Remainder(
            Box::new(remap_integer_math_term(left, renames)),
            Box::new(remap_integer_math_term(right, renames)),
        ),
        IntegerMathTerm::ShiftLeft { value, count } => IntegerMathTerm::ShiftLeft {
            value: Box::new(remap_integer_math_term(value, renames)),
            count: Box::new(remap_integer_math_term(count, renames)),
        },
    }
}

fn remap_proof_node_memoized(
    node: &terminal_psi::ProofNode,
    renames: &[(ValueId, ValueId)],
    depth: u16,
    memo_entries: &mut Vec<(usize, std::sync::Arc<terminal_psi::ProofNode>)>,
    memo_buckets: &mut Vec<u32>,
) -> Option<terminal_psi::ProofNode> {
    use terminal_psi::{
        CorrelatedAffineBranchWitness, IntegerAffineWitness, IntegerCastChainWitness,
        IntegerCorrelatedForbiddenRootWitness, ProofNode, ProofRule,
    };

    const EMPTY_BUCKET: u32 = u32::MAX;
    let hash_address =
        |address: usize| -> usize { (address.wrapping_mul(0x9e37_79b9_7f4a_7c15usize)) >> 32 };
    if depth == 0 {
        return None;
    }
    let next_depth = depth - 1;
    let map_arc = |child: &std::sync::Arc<ProofNode>,
                   entries: &mut Vec<(usize, std::sync::Arc<ProofNode>)>,
                   buckets: &mut Vec<u32>|
     -> Option<std::sync::Arc<ProofNode>> {
        let address = std::sync::Arc::as_ptr(child) as usize;
        if !buckets.is_empty() {
            let mask = buckets.len() - 1;
            let mut slot = hash_address(address) & mask;
            while buckets[slot] != EMPTY_BUCKET {
                let (entry_address, entry_node) = &entries[buckets[slot] as usize];
                if *entry_address == address {
                    return Some(std::sync::Arc::clone(entry_node));
                }
                slot = (slot + 1) & mask;
            }
        }
        let remapped = std::sync::Arc::new(remap_proof_node_memoized(
            child, renames, next_depth, entries, buckets,
        )?);
        let next_count = entries.len() + 1;
        if buckets.is_empty() || next_count * 10 > buckets.len() * 7 {
            let next_capacity = if buckets.is_empty() {
                16
            } else {
                buckets.len() * 2
            };
            buckets.clear();
            buckets.resize(next_capacity, EMPTY_BUCKET);
            let mask = next_capacity - 1;
            for (entry_index, (entry_address, _)) in entries.iter().enumerate() {
                let mut slot = hash_address(*entry_address) & mask;
                while buckets[slot] != EMPTY_BUCKET {
                    slot = (slot + 1) & mask;
                }
                buckets[slot] = entry_index as u32;
            }
        }
        let entry_index = entries.len() as u32;
        entries.push((address, std::sync::Arc::clone(&remapped)));
        let mask = buckets.len() - 1;
        let mut slot = hash_address(address) & mask;
        while buckets[slot] != EMPTY_BUCKET {
            slot = (slot + 1) & mask;
        }
        buckets[slot] = entry_index;
        Some(remapped)
    };
    let map_arcs = |children: &[std::sync::Arc<ProofNode>],
                    entries: &mut Vec<(usize, std::sync::Arc<ProofNode>)>,
                    buckets: &mut Vec<u32>|
     -> Option<Vec<std::sync::Arc<ProofNode>>> {
        let mut out = Vec::with_capacity(children.len());
        for child in children {
            out.push(map_arc(child, entries, buckets)?);
        }
        Some(out)
    };
    let map_scalar = |term: &semantic_vocabulary::ScalarTerm| {
        let mut cloned = term.clone();
        cloned.remap_value_ids(|value| lookup_renamed_value(renames, value));
        cloned
    };
    let rule = match &node.rule {
        ProofRule::Primitive(judgment) => ProofRule::Primitive(*judgment),
        ProofRule::SemanticAxiom { index } => ProofRule::SemanticAxiom { index: *index },
        ProofRule::Assumption { index } => ProofRule::Assumption { index: *index },
        ProofRule::IntegerFloatExact => ProofRule::IntegerFloatExact,
        ProofRule::StructuralCaseExhaustion => ProofRule::StructuralCaseExhaustion,
        ProofRule::FloatIntegerConversion { premise, computed } => {
            ProofRule::FloatIntegerConversion {
                premise: map_arc(premise, memo_entries, memo_buckets)?,
                computed: match computed {
                    Some(proof) => Some(map_arc(proof, memo_entries, memo_buckets)?),
                    None => None,
                },
            }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => ProofRule::ValueEqualityTransport {
            premise: map_arc(premise, memo_entries, memo_buckets)?,
            equalities: map_arcs(equalities, memo_entries, memo_buckets)?,
        },
        ProofRule::PredicateDenotation { premise } => ProofRule::PredicateDenotation {
            premise: map_arc(premise, memo_entries, memo_buckets)?,
        },
        ProofRule::ConjunctionIntroduction(parts) => {
            ProofRule::ConjunctionIntroduction(map_arcs(parts, memo_entries, memo_buckets)?)
        }
        ProofRule::ConjunctionElimination {
            conjunction,
            conjunct,
        } => ProofRule::ConjunctionElimination {
            conjunction: map_arc(conjunction, memo_entries, memo_buckets)?,
            conjunct: *conjunct,
        },
        ProofRule::DisjunctionIntroduction { disjunct, index } => {
            ProofRule::DisjunctionIntroduction {
                disjunct: map_arc(disjunct, memo_entries, memo_buckets)?,
                index: *index,
            }
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => ProofRule::DisjunctionElimination {
            disjunction: map_arc(disjunction, memo_entries, memo_buckets)?,
            branches: map_arcs(branches, memo_entries, memo_buckets)?,
        },
        ProofRule::ImplicationIntroduction { body } => ProofRule::ImplicationIntroduction {
            body: map_arc(body, memo_entries, memo_buckets)?,
        },
        ProofRule::ImplicationElimination {
            implication,
            premise,
        } => ProofRule::ImplicationElimination {
            implication: map_arc(implication, memo_entries, memo_buckets)?,
            premise: map_arc(premise, memo_entries, memo_buckets)?,
        },
        ProofRule::EqualityTransitivity {
            left_equals_middle,
            middle_equals_right,
        } => ProofRule::EqualityTransitivity {
            left_equals_middle: map_arc(left_equals_middle, memo_entries, memo_buckets)?,
            middle_equals_right: map_arc(middle_equals_right, memo_entries, memo_buckets)?,
        },
        ProofRule::EqualitySymmetry { equality } => ProofRule::EqualitySymmetry {
            equality: map_arc(equality, memo_entries, memo_buckets)?,
        },
        ProofRule::IntegerOrderWeakening { relation } => ProofRule::IntegerOrderWeakening {
            relation: map_arc(relation, memo_entries, memo_buckets)?,
        },
        ProofRule::IntegerOrderDiscreteness { relation } => ProofRule::IntegerOrderDiscreteness {
            relation: map_arc(relation, memo_entries, memo_buckets)?,
        },
        ProofRule::IntegerMathOrderTranslation { relation, addend } => {
            ProofRule::IntegerMathOrderTranslation {
                relation: map_arc(relation, memo_entries, memo_buckets)?,
                addend: std::sync::Arc::new(remap_integer_math_term(addend, renames)),
            }
        }
        ProofRule::IntegerMultiplyOrder {
            nonnegative,
            relation,
        } => ProofRule::IntegerMultiplyOrder {
            nonnegative: map_arc(nonnegative, memo_entries, memo_buckets)?,
            relation: map_arc(relation, memo_entries, memo_buckets)?,
        },
        ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
            ProofRule::IntegerOrderAntisymmetry {
                forward: map_arc(forward, memo_entries, memo_buckets)?,
                backward: map_arc(backward, memo_entries, memo_buckets)?,
            }
        }
        ProofRule::IntegerSubtractOrder {
            difference,
            positive,
        } => ProofRule::IntegerSubtractOrder {
            difference: map_arc(difference, memo_entries, memo_buckets)?,
            positive: map_arc(positive, memo_entries, memo_buckets)?,
        },
        ProofRule::IntegerAddOrder { sum, positive } => ProofRule::IntegerAddOrder {
            sum: map_arc(sum, memo_entries, memo_buckets)?,
            positive: map_arc(positive, memo_entries, memo_buckets)?,
        },
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => ProofRule::IntegerSubtractAntitone {
            smaller: map_arc(smaller, memo_entries, memo_buckets)?,
            larger: map_arc(larger, memo_entries, memo_buckets)?,
            order: map_arc(order, memo_entries, memo_buckets)?,
        },
        ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle,
            middle_less_or_equal_right,
        } => ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: map_arc(
                left_less_or_equal_middle,
                memo_entries,
                memo_buckets,
            )?,
            middle_less_or_equal_right: map_arc(
                middle_less_or_equal_right,
                memo_entries,
                memo_buckets,
            )?,
        },
        ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle,
            middle_to_right,
        } => ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: map_arc(left_to_middle, memo_entries, memo_buckets)?,
            middle_to_right: map_arc(middle_to_right, memo_entries, memo_buckets)?,
        },
        ProofRule::IntegerOrderSubstitution {
            relation,
            equality,
            endpoint,
        } => ProofRule::IntegerOrderSubstitution {
            relation: map_arc(relation, memo_entries, memo_buckets)?,
            equality: map_arc(equality, memo_entries, memo_buckets)?,
            endpoint: *endpoint,
        },
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => ProofRule::IntegerAffineBound {
            root_bound: map_arc(root_bound, memo_entries, memo_buckets)?,
            witness: std::sync::Arc::new(IntegerAffineWitness {
                root: map_scalar(&witness.root),
                target: map_scalar(&witness.target),
                definition_axioms: witness.definition_axioms.clone(),
                literal_axioms: witness.literal_axioms.clone(),
            }),
        },
        ProofRule::IntegerExactAddDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => ProofRule::IntegerExactAddDefinitionBound {
            left_bound: map_arc(left_bound, memo_entries, memo_buckets)?,
            right_bound: map_arc(right_bound, memo_entries, memo_buckets)?,
            definition_axiom: *definition_axiom,
        },
        ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound: map_arc(left_bound, memo_entries, memo_buckets)?,
            right_bound: map_arc(right_bound, memo_entries, memo_buckets)?,
            definition_axiom: *definition_axiom,
        },
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => ProofRule::IntegerCastBound {
            root_bound: map_arc(root_bound, memo_entries, memo_buckets)?,
            witness: std::sync::Arc::new(IntegerCastChainWitness {
                root: map_scalar(&witness.root),
                target: map_scalar(&witness.target),
                definition_axioms: witness.definition_axioms.clone(),
            }),
        },
        ProofRule::IntegerCorrelatedForbiddenRoots { witness } => {
            ProofRule::IntegerCorrelatedForbiddenRoots {
                witness: std::sync::Arc::new(IntegerCorrelatedForbiddenRootWitness {
                    dividend: CorrelatedAffineBranchWitness {
                        root: map_scalar(&witness.dividend.root),
                        target: map_scalar(&witness.dividend.target),
                        steps: witness.dividend.steps.clone(),
                    },
                    divisor: CorrelatedAffineBranchWitness {
                        root: map_scalar(&witness.divisor.root),
                        target: map_scalar(&witness.divisor.target),
                        steps: witness.divisor.steps.clone(),
                    },
                    definition_axiom_count: witness.definition_axiom_count,
                    lower_bound_axiom: witness.lower_bound_axiom,
                    upper_bound_axiom: witness.upper_bound_axiom,
                    conclusion: witness
                        .conclusion
                        .clone()
                        .remapped_value_ids(|value| lookup_renamed_value(renames, value))
                        .ok()?,
                }),
            }
        }
        ProofRule::IntegerPowerOfTwoOrder { order } => ProofRule::IntegerPowerOfTwoOrder {
            order: map_arc(order, memo_entries, memo_buckets)?,
        },
        ProofRule::IeeeFloatOrderChain(parts) => {
            ProofRule::IeeeFloatOrderChain(map_arcs(parts, memo_entries, memo_buckets)?)
        }
        ProofRule::FloatMeaningNormalization(parts) => {
            ProofRule::FloatMeaningNormalization(map_arcs(parts, memo_entries, memo_buckets)?)
        }
        ProofRule::IntegerMathRemainderZero(parts) => {
            ProofRule::IntegerMathRemainderZero(map_arcs(parts, memo_entries, memo_buckets)?)
        }
    };
    let conclusion = node
        .conclusion
        .clone()
        .remapped_value_ids(|value| lookup_renamed_value(renames, value))
        .ok()?;
    Some(ProofNode { conclusion, rule })
}

/// Rewrites and kernel-verifies Pass 1 `OperationSafety` evidence seals when
/// optimization only replaced duplicate unqualified `IntegerConstant` `ValueId`s
/// on checked arithmetic operations. Fails closed (`None`) on any unexpected
/// assumption reference, goal mismatch, or kernel verification failure so the
/// caller falls back to full Pass 2 machine discharge.
fn remap_and_verify_const_seals(
    machine_id: MachineId,
    lowered: &TerminalMachine,
    tables: &MachineTables,
    mut seals: Vec<ObligationEvidenceSeal>,
    renames: &[(ValueId, ValueId)],
) -> Option<Vec<ObligationEvidenceSeal>> {
    use semantic_vocabulary::{PropositionContext, ScalarQualificationSetId};
    use terminal_check_tables::obligations::ExecutionSite;

    if renames.is_empty() || seals.is_empty() {
        return Some(seals);
    }
    let context = PropositionContext::from_value_types_and_places(
        tables.values.iter().filter_map(|(value_id, row)| {
            row.rigid.is_none().then_some((value_id, row.scalar_type))
        }),
        lowered
            .structural_places
            .iter()
            .map(|place| (place.id, place.kind)),
    )
    .ok()?;
    let types = context
        .machine_value_types(tables.values.len())
        .unwrap_or_else(|| std::sync::Arc::new(tables.values.map(|_, row| row.scalar_type)));

    // Single linear pass over `lowered.operations()`: verify all replacement
    // targets are unqualified IntegerConstants of matching type and index
    // operations by OperationId for O(log N) goal lookups.
    let mut target_verified = vec![false; renames.len()];
    for &(old_value, new_value) in renames {
        let old_type = types.get(old_value).copied()?;
        let new_type = types.get(new_value).copied()?;
        if old_type != new_type {
            return None;
        }
    }
    let mut ops_by_id: Vec<(semantic_vocabulary::OperationId, &terminal_psi::Operation)> =
        Vec::new();
    for operation in lowered.operations() {
        ops_by_id.push((operation.id, operation));
        if matches!(
            operation.kind,
            terminal_psi::OperationKind::IntegerConstant { .. }
        ) && let Some(result) = operation.result.scalar()
            && result.qualifications == ScalarQualificationSetId::ZERO
        {
            for (rename_index, &(_, new_value)) in renames.iter().enumerate() {
                if result.id == new_value
                    && types.get(new_value).copied() == Some(result.scalar_type)
                {
                    target_verified[rename_index] = true;
                }
            }
        }
    }
    if target_verified.iter().any(|&verified| !verified) {
        return None;
    }
    if ops_by_id.len() > 1 && !ops_by_id.is_sorted_by_key(|&(id, _)| id) {
        ops_by_id.sort_unstable_by_key(|&(id, _)| id);
    }

    let mentions_old = |proposition: &Proposition| {
        proposition
            .any_value_id(|value_id| renames.iter().any(|&(old_value, _)| old_value == value_id))
    };

    let mut memo_entries: Vec<(usize, std::sync::Arc<terminal_psi::ProofNode>)> = Vec::new();
    let mut memo_buckets: Vec<u32> = Vec::new();
    for seal in &mut seals {
        let quick_goal = seal.goal().ok()?;
        let goal_hit = mentions_old(&quick_goal);
        let (assumption_hit, axiom_hit) = if seal.has_no_hypotheses() {
            (false, false)
        } else {
            let quick = seal.decode_hypotheses_and_oracle().ok()?;
            (
                quick.assumptions.iter().any(mentions_old),
                quick.axioms.iter().any(mentions_old),
            )
        };
        if assumption_hit {
            return None;
        }
        if !goal_hit && !axiom_hit {
            continue;
        }
        let mut parts = seal.decode_parts().ok()?;
        if goal_hit {
            let obligation_row = tables.obligations.get(seal.obligation)?;
            let ObligationKind::OperationSafety {
                site: ExecutionSite::Operation(operation_id),
            } = obligation_row.kind
            else {
                return None;
            };
            let op_pos = ops_by_id
                .binary_search_by_key(&operation_id, |&(id, _)| id)
                .ok()?;
            let operation = ops_by_id[op_pos].1;
            let semantics =
                terminal_semantics::proof_bearing_scalar_leaf_semantics(operation, types.as_ref())
                    .ok()??;
            if semantics.obligation() != seal.obligation {
                return None;
            }
            let expected_goal = semantics.canonical_goal().kernel_proposition().ok()?;
            parts.goal = parts
                .goal
                .remapped_value_ids(|value| lookup_renamed_value(renames, value))
                .ok()?;
            if parts.goal != expected_goal {
                return None;
            }
        }
        for axiom in &mut parts.axioms {
            if mentions_old(axiom) {
                let taken = std::mem::replace(axiom, Proposition::Truth);
                *axiom = taken
                    .remapped_value_ids(|value| lookup_renamed_value(renames, value))
                    .ok()?;
            }
        }
        memo_entries.clear();
        memo_buckets.clear();
        parts.proof_evidence.proof = remap_proof_node_memoized(
            &parts.proof_evidence.proof,
            renames,
            256,
            &mut memo_entries,
            &mut memo_buckets,
        )?;
        let mut updated = ObligationEvidenceSeal::seal(
            machine_id,
            seal.obligation,
            &parts.goal,
            &parts.assumptions,
            &parts.axioms,
            &parts.proof_evidence,
        )
        .ok()?;
        let decoded = updated.decode_hypotheses_and_oracle().ok()?;
        if decoded.identity.get() != seal.obligation.get() {
            return None;
        }
        let observed_axioms = formed_observation_axioms(&parts.goal, &decoded.axioms);
        artifacts::compile_timings::counters::record_kernel_verification();
        let _route = ObligationEvidenceSeal::verify_oracle_streams_online(
            &context,
            &parts.goal,
            &decoded.assumptions,
            &decoded.axioms,
            &observed_axioms,
            decoded.identity,
            decoded.proof_system_marker,
            decoded.bit_bytes,
            decoded.literal_bytes,
        )
        .ok()?;
        if let std::borrow::Cow::Owned(observed) = observed_axioms {
            updated = ObligationEvidenceSeal::seal(
                machine_id,
                seal.obligation,
                &parts.goal,
                &parts.assumptions,
                &observed,
                &parts.proof_evidence,
            )
            .ok()?;
        }
        *seal = updated;
    }
    Some(seals)
}

/// Compacted assumption and axiom propositions paired with their non-zero
/// lookup hashes (`assumption_count` splits assumptions from axioms).
#[derive(Clone)]
pub(super) struct HashedPremises {
    propositions: std::sync::Arc<[Proposition]>,
    hashes: std::sync::Arc<[u64]>,
    assumption_count: u32,
}

impl HashedPremises {
    pub(super) fn new(used_assumptions: Vec<Proposition>, used_axioms: Vec<Proposition>) -> Self {
        use std::hash::BuildHasher;
        let assumption_count =
            u32::try_from(used_assumptions.len()).expect("premise assumption count fits in u32");
        let mut propositions = used_assumptions;
        propositions.extend(used_axioms);
        let hasher = arena::BuildIndexHasher;
        let hashes: std::sync::Arc<[u64]> = propositions
            .iter()
            .map(|prop| hasher.hash_one(prop) | 1)
            .collect();
        Self {
            propositions: std::sync::Arc::from(propositions),
            hashes,
            assumption_count,
        }
    }

    #[inline]
    pub(super) fn assumptions(&self) -> &[Proposition] {
        &self.propositions[..self.assumption_count as usize]
    }

    #[inline]
    pub(super) fn axioms(&self) -> &[Proposition] {
        &self.propositions[self.assumption_count as usize..]
    }

    #[inline]
    pub(super) fn assumption_hashes(&self) -> &[u64] {
        &self.hashes[..self.assumption_count as usize]
    }

    #[inline]
    pub(super) fn axiom_hashes(&self) -> &[u64] {
        &self.hashes[self.assumption_count as usize..]
    }
}

/// Interned handle into [`PassOneContextPool`] / [`FrozenPassOneContextPool`].
///
/// The high bit of `values_len_and_flag` encodes whether the value-type slice
/// lives in `sparse_values` (1) or `dense_values` (0, dense `ValueId(1..=N)`).
/// Every equality check compares exact canonical slices; `hash` only narrows
/// bucket probes and never authorizes a match on its own.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PassOneContextHandle {
    values_start: u32,
    values_len_and_flag: u32,
    places_start: u32,
    places_len: u32,
    hash: u64,
}

const CONTEXT_SPARSE_FLAG: u32 = 1u32 << 31;
const CONTEXT_LEN_MASK: u32 = !CONTEXT_SPARSE_FLAG;

impl PassOneContextHandle {
    #[inline]
    fn is_sparse(self) -> bool {
        (self.values_len_and_flag & CONTEXT_SPARSE_FLAG) != 0
    }

    #[inline]
    fn values_len(self) -> usize {
        (self.values_len_and_flag & CONTEXT_LEN_MASK) as usize
    }

    #[inline]
    fn places_len(self) -> usize {
        self.places_len as usize
    }
}

/// Canonical Pass 1 proposition context captured on a worker thread before
/// being interned into [`PassOneContextPool`] on the coordinator.
pub(super) enum CapturedPassOneValues {
    Dense(Box<[semantic_vocabulary::ScalarType]>),
    Sparse(Box<[(ValueId, semantic_vocabulary::ScalarType)]>),
}

pub(super) struct CapturedPassOneContext {
    values: CapturedPassOneValues,
    places: Box<[(PlaceId, semantic_vocabulary::StructuralPlaceKind)]>,
    hash: u64,
}

impl CapturedPassOneContext {
    pub(super) fn from_machine(lowered: &TerminalMachine, tables: &MachineTables) -> Self {
        use std::hash::{BuildHasher, Hash, Hasher};

        let mut dense_ok = true;
        let mut expected_raw = 1u64;
        let mut value_count = 0usize;
        for (value_id, row) in tables.values.iter() {
            if row.rigid.is_some() {
                continue;
            }
            if value_id.get() != expected_raw {
                dense_ok = false;
            }
            expected_raw += 1;
            value_count += 1;
        }
        let values = if dense_ok {
            let mut dense = Vec::with_capacity(value_count);
            for (_, row) in tables.values.iter() {
                if row.rigid.is_none() {
                    dense.push(row.scalar_type);
                }
            }
            CapturedPassOneValues::Dense(dense.into_boxed_slice())
        } else {
            let mut sparse = Vec::with_capacity(value_count);
            for (value_id, row) in tables.values.iter() {
                if row.rigid.is_none() {
                    sparse.push((value_id, row.scalar_type));
                }
            }
            CapturedPassOneValues::Sparse(sparse.into_boxed_slice())
        };

        let mut places: Vec<(PlaceId, semantic_vocabulary::StructuralPlaceKind)> = lowered
            .structural_places
            .iter()
            .map(|place| (place.id, place.kind))
            .collect();
        if !places.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            places.sort_by_key(|&(place_id, _)| place_id);
            places.dedup_by_key(|(place_id, _)| *place_id);
        }
        let places = places.into_boxed_slice();

        let mut hasher = arena::BuildIndexHasher.build_hasher();
        match &values {
            CapturedPassOneValues::Dense(slice) => {
                0u8.hash(&mut hasher);
                slice.len().hash(&mut hasher);
                for scalar in slice.iter() {
                    scalar.hash(&mut hasher);
                }
            }
            CapturedPassOneValues::Sparse(slice) => {
                1u8.hash(&mut hasher);
                slice.len().hash(&mut hasher);
                for entry in slice.iter() {
                    entry.hash(&mut hasher);
                }
            }
        }
        places.len().hash(&mut hasher);
        for entry in places.iter() {
            entry.hash(&mut hasher);
        }
        let hash = hasher.finish();
        Self {
            values,
            places,
            hash,
        }
    }
}

/// Borrowed view of an interned Pass 1 proposition context compared by exact
/// canonical slice equality against Pass 2's live `(tables.values, lowered.structural_places)`.
#[derive(Clone, Copy)]
pub(super) enum PassOneContextValuesView<'pool> {
    Dense(&'pool [semantic_vocabulary::ScalarType]),
    Sparse(&'pool [(ValueId, semantic_vocabulary::ScalarType)]),
}

#[derive(Clone, Copy)]
pub(super) struct PassOneContextView<'pool> {
    values: PassOneContextValuesView<'pool>,
    places: &'pool [(PlaceId, semantic_vocabulary::StructuralPlaceKind)],
}

impl PassOneContextView<'_> {
    /// Returns `true` iff `lowered` and `tables` define the exact same
    /// canonical `(ValueId -> ScalarType)` and `(PlaceId -> StructuralPlaceKind)`
    /// bindings as the captured Pass 1 context. Never uses hash-only equality.
    pub(super) fn matches_live(&self, lowered: &TerminalMachine, tables: &MachineTables) -> bool {
        match self.values {
            PassOneContextValuesView::Dense(expected_scalars) => {
                let mut expected_raw = 1u64;
                let mut matched_count = 0usize;
                for (value_id, row) in tables.values.iter() {
                    if row.rigid.is_some() {
                        continue;
                    }
                    let Some(&expected_scalar) = expected_scalars.get(matched_count) else {
                        return false;
                    };
                    if value_id.get() != expected_raw || row.scalar_type != expected_scalar {
                        return false;
                    }
                    expected_raw += 1;
                    matched_count += 1;
                }
                if matched_count != expected_scalars.len() {
                    return false;
                }
            }
            PassOneContextValuesView::Sparse(expected_entries) => {
                let mut matched_count = 0usize;
                for (value_id, row) in tables.values.iter() {
                    if row.rigid.is_some() {
                        continue;
                    }
                    let Some(&(expected_id, expected_scalar)) = expected_entries.get(matched_count)
                    else {
                        return false;
                    };
                    if value_id != expected_id || row.scalar_type != expected_scalar {
                        return false;
                    }
                    matched_count += 1;
                }
                if matched_count != expected_entries.len() {
                    return false;
                }
            }
        }

        // Fast zero-alloc path when `lowered.structural_places` is already
        // strictly sorted by `PlaceId` (true for every canonical Stage 05 output).
        let live_places = lowered.structural_places.as_slice();
        if live_places.windows(2).all(|pair| pair[0].id < pair[1].id) {
            if live_places.len() != self.places.len() {
                return false;
            }
            return live_places.iter().zip(self.places.iter()).all(
                |(live, &(expected_place, expected_kind))| {
                    live.id == expected_place && live.kind == expected_kind
                },
            );
        }

        let mut normalized: Vec<(PlaceId, semantic_vocabulary::StructuralPlaceKind)> = live_places
            .iter()
            .map(|place| (place.id, place.kind))
            .collect();
        normalized.sort_by_key(|&(place_id, _)| place_id);
        normalized.dedup_by_key(|(place_id, _)| *place_id);
        normalized.as_slice() == self.places
    }
}

/// Flat interning pool deduplicating Pass 1 proposition contexts across all
/// machines by `u64` hash + exact canonical slice comparison.
#[derive(Default)]
pub(crate) struct PassOneContextPool {
    dense_values: Vec<semantic_vocabulary::ScalarType>,
    sparse_values: Vec<(ValueId, semantic_vocabulary::ScalarType)>,
    places: Vec<(PlaceId, semantic_vocabulary::StructuralPlaceKind)>,
    entries: Vec<PassOneContextHandle>,
    buckets: Vec<u32>,
}

impl PassOneContextPool {
    fn insert_bucket(buckets: &mut [u32], hash: u64, raw_entry_index: u32) {
        let mask = buckets.len() - 1;
        let mut bucket_slot = (hash as usize) & mask;
        while buckets[bucket_slot] != 0 {
            bucket_slot = (bucket_slot + 1) & mask;
        }
        buckets[bucket_slot] = raw_entry_index;
    }

    fn ensure_bucket_capacity(&mut self, next_len: usize) {
        if self.buckets.len() * 7 >= next_len * 10 {
            return;
        }
        let capacity = (next_len * 2).next_power_of_two().max(16);
        let mut buckets = vec![0u32; capacity];
        for (entry_index, handle) in self.entries.iter().enumerate() {
            Self::insert_bucket(&mut buckets, handle.hash, entry_index as u32 + 1);
        }
        self.buckets = buckets;
    }

    fn matches_handle(
        &self,
        handle: PassOneContextHandle,
        captured: &CapturedPassOneContext,
    ) -> bool {
        if handle.hash != captured.hash || handle.places_len() != captured.places.len() {
            return false;
        }
        let places_start = handle.places_start as usize;
        if &self.places[places_start..places_start + handle.places_len()]
            != captured.places.as_ref()
        {
            return false;
        }
        let values_start = handle.values_start as usize;
        let values_len = handle.values_len();
        match &captured.values {
            CapturedPassOneValues::Dense(slice) => {
                !handle.is_sparse()
                    && values_len == slice.len()
                    && &self.dense_values[values_start..values_start + values_len] == slice.as_ref()
            }
            CapturedPassOneValues::Sparse(slice) => {
                handle.is_sparse()
                    && values_len == slice.len()
                    && &self.sparse_values[values_start..values_start + values_len]
                        == slice.as_ref()
            }
        }
    }

    pub(super) fn intern(
        &mut self,
        captured: &CapturedPassOneContext,
    ) -> Option<PassOneContextHandle> {
        if let Some(mask) = self.buckets.len().checked_sub(1) {
            let mut bucket_slot = (captured.hash as usize) & mask;
            loop {
                let raw = self.buckets[bucket_slot];
                if raw == 0 {
                    break;
                }
                let existing = self.entries[raw as usize - 1];
                if self.matches_handle(existing, captured) {
                    return Some(existing);
                }
                bucket_slot = (bucket_slot + 1) & mask;
            }
        }

        let (values_start, values_len_and_flag) = match &captured.values {
            CapturedPassOneValues::Dense(slice) => {
                let start = u32::try_from(self.dense_values.len()).ok()?;
                let len = u32::try_from(slice.len()).ok()?;
                if (len & CONTEXT_SPARSE_FLAG) != 0 {
                    return None;
                }
                self.dense_values.extend_from_slice(slice);
                (start, len)
            }
            CapturedPassOneValues::Sparse(slice) => {
                let start = u32::try_from(self.sparse_values.len()).ok()?;
                let len = u32::try_from(slice.len()).ok()?;
                if (len & CONTEXT_SPARSE_FLAG) != 0 {
                    return None;
                }
                self.sparse_values.extend_from_slice(slice);
                (start, len | CONTEXT_SPARSE_FLAG)
            }
        };
        let places_start = u32::try_from(self.places.len()).ok()?;
        let places_len = u32::try_from(captured.places.len()).ok()?;
        self.places.extend_from_slice(&captured.places);

        let handle = PassOneContextHandle {
            values_start,
            values_len_and_flag,
            places_start,
            places_len,
            hash: captured.hash,
        };
        let raw_entry_index = u32::try_from(self.entries.len() + 1).ok()?;
        self.entries.push(handle);
        let previous_capacity = self.buckets.len();
        self.ensure_bucket_capacity(self.entries.len());
        if self.buckets.len() == previous_capacity {
            Self::insert_bucket(&mut self.buckets, handle.hash, raw_entry_index);
        }
        Some(handle)
    }

    #[cfg(test)]
    pub(crate) fn unique_entries(&self) -> usize {
        self.entries.len()
    }

    fn into_frozen(self) -> FrozenPassOneContextPool {
        FrozenPassOneContextPool {
            dense_values: self.dense_values.into_boxed_slice(),
            sparse_values: self.sparse_values.into_boxed_slice(),
            places: self.places.into_boxed_slice(),
        }
    }
}

/// Read-only flat pool shared across all Pass 2 worker threads via `Arc`,
/// dropping the interner's probe buckets once Pass 1 finishes.
#[derive(Default)]
pub(crate) struct FrozenPassOneContextPool {
    dense_values: Box<[semantic_vocabulary::ScalarType]>,
    sparse_values: Box<[(ValueId, semantic_vocabulary::ScalarType)]>,
    places: Box<[(PlaceId, semantic_vocabulary::StructuralPlaceKind)]>,
}

impl FrozenPassOneContextPool {
    pub(super) fn view(&self, handle: PassOneContextHandle) -> Option<PassOneContextView<'_>> {
        let places_start = handle.places_start as usize;
        let places_end = places_start.checked_add(handle.places_len())?;
        let places = self.places.get(places_start..places_end)?;
        let values_start = handle.values_start as usize;
        let values_end = values_start.checked_add(handle.values_len())?;
        let values = if handle.is_sparse() {
            PassOneContextValuesView::Sparse(self.sparse_values.get(values_start..values_end)?)
        } else {
            PassOneContextValuesView::Dense(self.dense_values.get(values_start..values_end)?)
        };
        Some(PassOneContextView { values, places })
    }
}

/// Accepted Pass 1 per-machine snapshot surviving until the optimizer reports changes.
#[derive(Default)]
pub(crate) struct PassOneSnapshotSlot {
    pub(crate) machine: Option<PassOneMachineSnapshot>,
    pub(crate) borrowed_header_ends: Option<std::sync::Arc<[(EdgeId, PlaceId)]>>,
    /// Per-machine Pass 1 seals compressed inline on the worker thread so Pass
    /// 1 never retains ~250 MiB of unpacked `ProofNode` trees across optimization.
    pub(crate) seals: Option<PassOneMachineSeals>,
    pub(crate) pass_one_context: Option<PassOneContextHandle>,
    /// Compressed cold `MachineTables` columns extracted at Pass-1 wave
    /// completion and restored in Pass 2 only for rechecked machines.
    pub(crate) cold_tables: Option<terminal_check_tables::ColdMachineTablesBlob>,
    /// Verified duplicate `IntegerConstant` value renames applied to
    /// `OperationSafety` arithmetic operands; verified online against the
    /// proof kernel before reusing Pass 1 outputs.
    pub(crate) seal_const_renames: Option<Box<[(ValueId, ValueId)]>>,
}

/// Captured in dense machine order, before optimization runs.
pub(crate) struct PassOneSnapshots {
    pub(crate) slots: Vec<PassOneSnapshotSlot>,
    pub(crate) context_pool: PassOneContextPool,
}

#[cfg(test)]
impl PassOneSnapshots {
    pub(crate) fn decode_seals(&self) -> Vec<ObligationEvidenceSeal> {
        let mut decoded = Vec::new();
        for (slot, entry) in self.slots.iter().enumerate() {
            if let Some(seals) = &entry.seals {
                decoded.extend(
                    seals
                        .decode_seals(slot)
                        .expect("captured Pass 1 seals decode cleanly"),
                );
            }
        }
        decoded
    }
}

/// Compressed per-machine Pass 1 seals held across optimization until Pass 2
/// consumes or discards them.
pub(crate) enum PassOneMachineSeals {
    Compressed { count: u32, blob: Box<[u8]> },
    Raw(Box<[ObligationEvidenceSeal]>),
}

impl PassOneMachineSeals {
    fn compress(
        slot: usize,
        seals: impl AsRef<[ObligationEvidenceSeal]> + Into<Box<[ObligationEvidenceSeal]>>,
    ) -> Self {
        if seals.as_ref().is_empty() {
            return Self::Compressed {
                count: 0,
                blob: Box::default(),
            };
        }
        match terminal_codec::proof_ledger::encode_machine_seals_blob(slot, seals.as_ref()) {
            Some((count, blob)) => Self::Compressed {
                count,
                blob: blob.into_boxed_slice(),
            },
            None => Self::Raw(seals.into()),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        match self {
            Self::Compressed { count, .. } => *count == 0,
            Self::Raw(seals) => seals.is_empty(),
        }
    }

    pub(super) fn decode_seals(&self, slot: usize) -> Option<Vec<ObligationEvidenceSeal>> {
        match self {
            Self::Compressed { count: 0, blob } if blob.is_empty() => Some(Vec::new()),
            Self::Compressed { count, blob } => {
                terminal_codec::proof_ledger::decode_machine_seals_blob(slot, *count, blob)
            }
            Self::Raw(seals) => Some(seals.to_vec()),
        }
    }

    fn rehome_on_coordinator(&mut self) {
        if let Self::Compressed { blob, .. } = self
            && !blob.is_empty()
        {
            *blob = blob.to_vec().into_boxed_slice();
        }
    }

    fn into_seals(self, slot: usize) -> Option<Vec<ObligationEvidenceSeal>> {
        match self {
            Self::Compressed { count: 0, blob } if blob.is_empty() => Some(Vec::new()),
            Self::Compressed { count, blob } => {
                terminal_codec::proof_ledger::decode_machine_seals_blob(slot, count, &blob)
            }
            Self::Raw(seals) => Some(seals.into_vec()),
        }
    }
}

/// Per-machine Pass 1 accepted outputs held for fail-closed reuse in Pass 2.
pub(crate) struct PassOneMachineEntry {
    pub(crate) snapshot: PassOneMachineSnapshot,
    // An all-Verified table needs only its checked size. Keep exceptional
    // verdicts (e.g. ranking witnesses and target conditions) verbatim.
    pub(crate) discharge: Option<MachineDischarge>,
    pub(crate) seals: PassOneMachineSeals,
    pub(crate) facts: Option<checked_program::CheckedSemanticFacts>,
}

#[derive(Default)]
pub(crate) struct PassOneReusePending {
    pub(crate) entry: Option<PassOneMachineEntry>,
    pub(crate) pass_one_seals: Option<PassOneMachineSeals>,
    pub(crate) pass_one_context: Option<PassOneContextHandle>,
    pub(crate) cold_tables: Option<terminal_check_tables::ColdMachineTablesBlob>,
    pub(crate) seal_const_renames: Option<Box<[(ValueId, ValueId)]>>,
}

pub(crate) struct PassOneReuseSlot {
    changed: bool,
    has_seal_const_renames: bool,
    borrowed_header_ends: Option<std::sync::Arc<[(EdgeId, PlaceId)]>>,
    pub(crate) pending: std::sync::Mutex<PassOneReusePending>,
}

/// Pass 1 reusable outputs + optimization change masks passed into Pass 2's
/// `finish_discharge`. Any mismatch on a machine or its transitive callees
/// fails closed to full Pass 2 proof checking.
pub(crate) struct PassOneMachineReuse {
    /// Only populated by rejudgment of the same accepted closure.
    pub(crate) edited_bodies: Option<Box<[bool]>>,
    /// Kept as `&[bool]` because `terminal_semantics` validation hooks take a slice.
    pub(crate) changed_cfg_or_non_scalar: std::sync::Arc<[bool]>,
    pub(crate) slots: std::sync::Arc<[PassOneReuseSlot]>,
    pub(crate) context_pool: std::sync::Arc<FrozenPassOneContextPool>,
}

impl PassOneMachineReuse {
    #[inline]
    pub(crate) fn machine_count(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    pub(crate) fn machine_changed(&self, slot: usize) -> Option<bool> {
        self.slots.get(slot).map(|row| row.changed)
    }

    #[inline]
    pub(crate) fn can_reuse_machine(&self, slot: usize) -> bool {
        self.changed_cfg_or_non_scalar.get(slot) == Some(&false)
            && self.slots.get(slot).is_some_and(|row| {
                !row.changed
                    && row.borrowed_header_ends.is_some()
                    && row.pending.lock().is_ok_and(|guard| guard.entry.is_some())
            })
    }

    #[inline]
    pub(crate) fn has_seal_const_renames(&self, slot: usize) -> bool {
        self.slots
            .get(slot)
            .is_some_and(|row| row.has_seal_const_renames)
    }

    /// Whether `slot` is an `affected_only` machine whose affine plan must run
    /// fresh, after which Pass 1 discharge outputs may be reused if its
    /// borrowed-header ends and direct callee contracts are unchanged.
    #[inline]
    pub(crate) fn has_post_affine_reuse_entry(&self, slot: usize) -> bool {
        self.changed_cfg_or_non_scalar.get(slot) == Some(&false)
            && self.slots.get(slot).is_some_and(|row| {
                !row.changed
                    && row.borrowed_header_ends.is_none()
                    && row.pending.lock().is_ok_and(|guard| guard.entry.is_some())
            })
    }

    pub(crate) fn take_cold_tables(
        &self,
        slot: usize,
    ) -> Option<terminal_check_tables::ColdMachineTablesBlob> {
        let reuse_slot = self.slots.get(slot)?;
        let mut pending = reuse_slot.pending.lock().ok()?;
        pending.cold_tables.take()
    }

    /// Borrowed-header reference ends proven in Pass 1 when neither this machine's
    /// non-scalar/CFG structure nor any transitive callee's CFG changed.
    #[inline]
    pub(crate) fn affine_borrow_ends(&self, slot: usize) -> Option<&[(EdgeId, PlaceId)]> {
        if self.changed_cfg_or_non_scalar.get(slot) != Some(&false) {
            return None;
        }
        self.slots
            .get(slot)
            .filter(|row| !row.changed)
            .and_then(|row| row.borrowed_header_ends.as_deref())
    }

    pub(crate) fn build(
        snapshots: PassOneSnapshots,
        discharge: Discharge,
        seals: Vec<ObligationEvidenceSeal>,
        semantic_facts: Option<checked_program::CheckedSemanticFacts>,
        changed_machines: &[bool],
        changed_cfg_or_non_scalar: Vec<bool>,
    ) -> Self {
        let count = snapshots.slots.len();
        let slot_reusable = |slot: usize| -> bool {
            changed_machines.get(slot) == Some(&false)
                && snapshots
                    .slots
                    .get(slot)
                    .is_some_and(|captured| captured.machine.is_some())
        };
        // Captured seals normally live in snapshots. Keep any eager seals flat
        // and preserve obligation order even for an interleaved input.
        let mut seals = seals;
        if !seals.is_sorted_by_key(|seal| seal.machine) {
            seals.sort_by_key(|seal| seal.machine);
        }
        let mut remaining = seals.as_slice();
        let mut facts_by_slot: Option<Vec<checked_program::CheckedSemanticFacts>> =
            semantic_facts.as_ref().map(|_| {
                (0..count)
                    .map(|_| checked_program::CheckedSemanticFacts::default())
                    .collect()
            });
        if let (Some(all_facts), Some(by_slot)) = (semantic_facts, facts_by_slot.as_mut()) {
            for fact in all_facts.facts {
                let slot = usize::try_from(fact.machine.get() - 1).unwrap_or(usize::MAX);
                if slot_reusable(slot) {
                    by_slot[slot].facts.push(fact);
                }
            }
            for unresolved in all_facts.unresolved {
                let slot = usize::try_from(unresolved.machine.get() - 1).unwrap_or(usize::MAX);
                if slot_reusable(slot) {
                    by_slot[slot].unresolved.push(unresolved);
                }
            }
            for withheld in all_facts.withheld_guarantees {
                let slot = usize::try_from(withheld.machine.get() - 1).unwrap_or(usize::MAX);
                if slot_reusable(slot) {
                    by_slot[slot].withheld_guarantees.push(withheld);
                }
            }
        }
        let first_slot = discharge.machines.first_raw().saturating_sub(1);
        let verified_counts = discharge.verified_obligation_counts;
        let discharge_rows = discharge.machines.into_values();
        let frozen_context_pool = std::sync::Arc::new(snapshots.context_pool.into_frozen());
        let build_slot =
            |(slot, captured, maybe_discharge, verified_count, slot_seals, slot_facts): (
                usize,
                PassOneSnapshotSlot,
                Option<MachineDischarge>,
                Option<u32>,
                &[ObligationEvidenceSeal],
                Option<checked_program::CheckedSemanticFacts>,
            )| {
                let machine_unchanged = changed_machines.get(slot).copied() == Some(false);
                let cold_tables = captured.cold_tables;
                let captured_seal_const_renames = captured.seal_const_renames;
                let (entry, keep_pass_one_seals, keep_pass_one_context) = if machine_unchanged
                    && let Some(snapshot) = captured.machine
                    && let Some(mut taken) = maybe_discharge
                {
                    // Pass 2 never materializes source warnings; release any deferred handle.
                    taken.branch_warnings = branch_warnings::Deferred::default();
                    let verdicts_ok = if verified_count.is_some() {
                        taken.verdicts.is_empty()
                    } else {
                        taken.verdicts.values().all(Result::is_ok)
                    };
                    let all_ok = verdicts_ok
                        && taken.uses.iter().all(|used| used.verdict.is_ok())
                        && taken.windows.iter().all(|window| window.verdict.is_ok())
                        && taken.conflicts.is_empty();
                    if all_ok {
                        let all_verified_exact = match verified_count {
                            Some(count) => {
                                usize::try_from(count).ok() == Some(snapshot.obligations_len)
                                    && taken.verdicts.is_empty()
                            }
                            None => {
                                taken.verdicts.len() == snapshot.obligations_len
                                    && taken
                                        .verdicts
                                        .values()
                                        .all(|verdict| matches!(verdict, Ok(Discharged::Verified)))
                            }
                        };
                        let reused_entry = PassOneMachineEntry {
                            discharge: if all_verified_exact
                                && taken.uses.is_empty()
                                && taken.windows.is_empty()
                                && taken.counterexamples.is_empty()
                                && taken.reused_seals.is_empty()
                            {
                                None
                            } else {
                                Some(taken)
                            },
                            snapshot,
                            seals: captured
                                .seals
                                .unwrap_or_else(|| PassOneMachineSeals::compress(slot, slot_seals)),
                            facts: slot_facts,
                        };
                        (Some(reused_entry), None, None)
                    } else {
                        let pass_one_seals = captured.seals.or_else(|| {
                            (!slot_seals.is_empty())
                                .then(|| PassOneMachineSeals::compress(slot, slot_seals))
                        });
                        (None, pass_one_seals, captured.pass_one_context)
                    }
                } else {
                    let pass_one_seals = captured.seals.or_else(|| {
                        (!slot_seals.is_empty())
                            .then(|| PassOneMachineSeals::compress(slot, slot_seals))
                    });
                    (None, pass_one_seals, captured.pass_one_context)
                };
                let seal_const_renames = if entry.is_some() {
                    captured_seal_const_renames
                } else {
                    None
                };
                PassOneReuseSlot {
                    changed: !machine_unchanged,
                    has_seal_const_renames: seal_const_renames.is_some(),
                    borrowed_header_ends: if machine_unchanged {
                        captured.borrowed_header_ends
                    } else {
                        None
                    },
                    pending: std::sync::Mutex::new(PassOneReusePending {
                        seal_const_renames,
                        entry,
                        pass_one_seals: keep_pass_one_seals,
                        pass_one_context: keep_pass_one_context,
                        cold_tables,
                    }),
                }
            };
        let verified_count_for = |slot: usize| -> Option<u32> {
            verified_counts
                .get(slot)
                .copied()
                .filter(|&count| count != Discharge::UNCOLLAPSED_VERDICTS)
        };
        let parallel = worker_budget::current_workers() > 1 && count >= 64;
        let slots: Vec<PassOneReuseSlot> = if parallel
            && first_slot == 0
            && discharge_rows.len() == count
            && seals.is_empty()
            && facts_by_slot.is_none()
        {
            use worker_budget::prelude::*;
            snapshots
                .slots
                .into_par_iter()
                .zip_eq(discharge_rows.into_par_iter())
                .enumerate()
                .map(|(slot, (captured, discharge))| {
                    build_slot((
                        slot,
                        captured,
                        Some(discharge),
                        verified_count_for(slot),
                        &[],
                        None,
                    ))
                })
                .collect()
        } else {
            let mut rows = discharge_rows.into_iter();
            let mut facts_iter = facts_by_slot.map(Vec::into_iter);
            let raw_items = snapshots
                .slots
                .into_iter()
                .enumerate()
                .map(|(slot, captured)| {
                    let (maybe_discharge, verified_count) = if slot as u64 >= first_slot {
                        let discharge_slot = usize::try_from(slot as u64 - first_slot).ok();
                        (rows.next(), discharge_slot.and_then(verified_count_for))
                    } else {
                        (None, None)
                    };
                    let length = remaining
                        .iter()
                        .take_while(|seal| seal.machine.get() == slot as u64 + 1)
                        .count();
                    let (slot_seals, rest) = remaining.split_at(length);
                    remaining = rest;
                    let slot_facts = facts_iter.as_mut().and_then(Iterator::next);
                    (
                        slot,
                        captured,
                        maybe_discharge,
                        verified_count,
                        slot_seals,
                        slot_facts,
                    )
                });
            if parallel {
                use worker_budget::prelude::*;
                raw_items
                    .collect::<Vec<_>>()
                    .into_par_iter()
                    .map(build_slot)
                    .collect()
            } else {
                raw_items.map(build_slot).collect()
            }
        };
        Self {
            edited_bodies: None,
            changed_cfg_or_non_scalar: std::sync::Arc::from(changed_cfg_or_non_scalar),
            slots: std::sync::Arc::from(slots),
            context_pool: frozen_context_pool,
        }
    }
}

pub(crate) enum PassOneDischargeReuse<'a> {
    None,
    Capture(&'a mut Option<PassOneSnapshots>),
    Reuse(&'a PassOneMachineReuse),
}

impl PassOneDischargeReuse<'_> {
    /// The verdict owner chooses whether to capture. The module size only
    /// determines how many rows the capture needs.
    fn begin_capture(&self, machine_count: usize) -> Option<PassOneSnapshots> {
        match self {
            Self::Capture(_) => Some(PassOneSnapshots {
                slots: (0..machine_count)
                    .map(|_| PassOneSnapshotSlot::default())
                    .collect(),
                context_pool: PassOneContextPool::default(),
            }),
            Self::None | Self::Reuse(_) => None,
        }
    }
}

#[cfg(test)]
#[test]
fn snapshot_slots_cover_every_machine_without_retaining_body_state() {
    let machine_count = 8_193;

    let mut output = None;
    let request = PassOneDischargeReuse::Capture(&mut output);
    let capture = request
        .begin_capture(machine_count)
        .expect("requested capture");
    assert_eq!(capture.slots.len(), machine_count);
    assert!(
        PassOneDischargeReuse::None
            .begin_capture(machine_count)
            .is_none()
    );
}

pub(crate) fn compute_affected_by_cfg_change(
    module: &TerminalModule,
    checking: &terminal_check_tables::CheckTables,
    changed_cfg_or_non_scalar: &[bool],
) -> Vec<bool> {
    let count = module.machines.len();
    // An incomplete mask cannot establish that any transitive callee is unchanged.
    if changed_cfg_or_non_scalar.len() != count || u32::try_from(count).is_err() {
        return vec![true; count];
    }
    let mut affected = changed_cfg_or_non_scalar.to_vec();
    if !affected.contains(&true) {
        return affected;
    }
    let mut edges = Vec::new();
    for (caller_id, tables) in checking.machines.iter() {
        let Ok(caller_slot) = usize::try_from(caller_id.get() - 1) else {
            return vec![true; count];
        };
        if caller_slot >= count {
            return vec![true; count];
        }
        for invocation in tables.invocations.values() {
            match invocation.callee {
                Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(
                    callee_id,
                )) => {
                    if let Ok(callee_slot) = usize::try_from(callee_id.get() - 1)
                        && callee_slot < count
                    {
                        edges.push((callee_slot as u32, caller_slot as u32));
                    } else {
                        affected[caller_slot] = true;
                    }
                }
                // A selected callable can target a changed body. A declared
                // boundary has no machine body in this graph.
                Callee::Selected { .. } => affected[caller_slot] = true,
                Callee::Declared(semantic_vocabulary::TargetMachineCallable::Boundary(_)) => {}
            }
        }
    }
    if terminal_semantics::dependents::mark_dependents(&edges, &mut affected).is_err() {
        // A partial dependency graph never licenses reuse.
        affected.fill(true);
    }
    affected
}
fn release_accepted_machine_tables(
    tables: &mut MachineTables,
    retention: DischargeRetention,
    has_branches: bool,
    preserve_lowered_tables: bool,
    compress_cold_tables: bool,
) -> Option<terminal_check_tables::ColdMachineTablesBlob> {
    if let DischargeRetention::ReleaseProofEvidence { advisories, .. } = retention
        && (!has_branches || advisories != crate::AdvisoryRequest::Deferred)
    {
        tables.knowledge = Default::default();
        tables.propositions = Default::default();
        if preserve_lowered_tables {
            return compress_cold_tables
                .then(|| tables.extract_cold_tables())
                .flatten();
        }
        tables.places = Default::default();
        tables.roots = Default::default();
        if !tables
            .invocations
            .values()
            .any(|call| matches!(call.callee, Callee::Selected { .. }))
        {
            tables.values = Default::default();
        }
        tables.edges = Default::default();
        tables.collection_contracts = Default::default();
        tables.erased_field_terms = Vec::new();
        tables.mutable_omission_constructions = Vec::new();
        tables.mutable_omission_stores = Vec::new();
        tables.omitted_field_initializations = Vec::new();
        tables.omission_scope_exits = Vec::new();
        tables.quotient_soundness = Vec::new();
        tables.applied_operations = Vec::new();
        tables.restated_ensures = Vec::new();
        tables.realized_guarantees = Vec::new();
        tables.record_index_equalities = Vec::new();
        tables.index_arguments = None;
        tables.crash_summaries = Default::default();
        tables.forwarded_suppliers = Vec::new();
    }
    None
}

/// Proof evidence the kernel accepted for one check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Evidence {
    /// Goal the kernel checked over this machine's values.
    pub goal: Proposition,
    /// Knowledge rows passed as proof evidence assumptions, by index.
    pub assumptions: std::sync::Arc<[KnowledgeId]>,
    /// Program-point semantic axioms, in proof evidence order. Verification appends
    /// intrinsic bounds of the consumer's goal after these rows.
    pub axioms: std::sync::Arc<[KnowledgeId]>,
    pub proof_evidence: ProofEvidenceEnvelope,
    /// Kernel acceptance result, including whether the math core checked the
    /// proof evidence or refused an unsupported rule family.
    pub fact: AcceptedFact,
}

/// Check against scalar applications in the selected target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetCondition {
    Predicate(terminal_psi::ScalarPredicateCondition),
    Range(terminal_semantics::TargetScalarRange),
}

/// Generic identity proof reused for a specialized record index goal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecializedIndex {
    pub generic: equality::Judgment,
    pub goal: semantic_vocabulary::ClauseIdentity,
}

/// Conjunction combining typed declaration identities with scalar or structural
/// clauses proved by proof evidence records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MixedConjunction {
    pub proof_evidence: std::sync::Arc<[Evidence]>,
    pub identities: std::sync::Arc<[equality::Judgment]>,
}

/// How the checker proved one requirement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Discharged {
    /// Dataflow across all reaching edges proved this nominal membership.
    RetainedMembership,
    /// Typed source `Identity` checked against its mathematical term.
    Identity(std::sync::Arc<equality::Judgment>),
    /// The proof evidence proves the generic equality. The checker verified that
    /// substituting this machine's static arguments yields the concrete goal.
    SpecializedIndex(std::sync::Arc<SpecializedIndex>),
    /// Conjunction of same-type integer comparisons proved by operand identity.
    Identities(std::sync::Arc<[equality::Judgment]>),
    /// Conjunction combining typed declaration identities with scalar or
    /// structural clauses proved by proof evidence records.
    MixedConjunction(std::sync::Arc<MixedConjunction>),
    /// The result conserves the declared projection of every listed owned entry claim on all normal returns.
    ConservedContent(std::sync::Arc<[semantic_vocabulary::ClaimId]>),
    /// Proof evidence accepted by the kernel.
    ProofEvidence(std::sync::Arc<Evidence>),
    /// Kernel-verified `OperationSafety` obligation already sealed in canonical
    /// `ObligationEvidenceSeal` form, avoiding duplicate wire encoding and
    /// hashing during machine seal publication.
    OperationSeal(std::sync::Arc<ObligationEvidenceSeal>),
    /// A `NormalGuarantee` of a theorem over value-indexed data. The theorem's
    /// body is an induction over erased evidence that never runs; the math
    /// signature proves the clause for all formal values and the kernel checks
    /// it (`laws::prove_family`). Callers import this clause by citing the
    /// theorem (`wiki/spec/proofs/contracts.md`, "Citation and induction": "An
    /// ordinary statement call cites a checked theorem. Establish its
    /// `requires` under exact operand substitution before importing its
    /// `ensures`").
    Law(std::sync::Arc<laws::LawJudgment>),
    /// Ground prerequisite still needed in its concrete target closure.
    TargetCondition(std::sync::Arc<TargetCondition>),
    /// A `PublishedGuarantee` whose `NormalGuarantee` on every normal return
    /// edge has a proof evidence record (listed here). Empty when the machine has no
    /// normal return, where the clause holds vacuously.
    EveryExit(std::sync::Arc<[ObligationId]>),
    /// A `DataDomain` clause that a store or zero-initialization did not prove,
    /// with the refusal reason: the write opens an invariant window
    /// (`wiki/spec/language/dependent_values.md`, "Invariant windows": "A write
    /// known to preserve the default domain keeps it established. Otherwise the
    /// write opens a window on the place, whose actual new contents remain
    /// available to ordinary flow reasoning. The domain must be proved again at
    /// the next consumption point"). This is neither a refusal nor a proof.
    /// Every consumption point reached while the window is open must prove the
    /// clause and records its verdict in `MachineDischarge::windows` under this
    /// check's ID.
    ///
    /// Zero-initializing storage (`let x: T;`) when zero fails the clause opens
    /// the same window: "Zeroing storage is permitted independently of
    /// establishing a value." and "If zero satisfies the default domain, the
    /// value is zero-constructible. Otherwise the type is gated: construction
    /// or checked qualification must establish the domain before observation."
    Window(std::sync::Arc<Refusal>),
    /// A `DataDomain` clause on a store that writes no storage the clause
    /// reads (`Storage::untouched`): the clause stays true, so the store
    /// neither opens nor closes a window (dependent_values.md: "A write known
    /// to preserve the default domain keeps it established."). Structural check
    /// with no proof evidence.
    Preserved,
    /// A valid `Loan`: no other loan in the call conflicts with it, and any
    /// reborrow asks for no more access than its parent (`places::loans`).
    /// loans.md: "Loan descent, access attenuation, temporal containment and
    /// restoration are resource judgments. Logical facts cannot create,
    /// amplify, transfer, extend, return, consume or duplicate authority."
    /// Structural check with no proof evidence; the loan ends when its call returns.
    Lent,
    /// Canonical finite integer relation and its authenticated private bindings.
    /// Each internal edge comparison has its own kernel proof evidence; no `Truth`
    /// proposition stands in for well-foundedness.
    FiniteIntegerRanking(std::sync::Arc<FiniteIntegerRanking>),
    /// Proved obligation whose heavyweight `Evidence` / proof tree was already
    /// sealed (when required) and released eagerly after machine verification.
    Verified,
}

#[cfg(any(test, feature = "test-support"))]
impl Discharged {
    pub fn proof_evidence(&self) -> Option<&Evidence> {
        match self {
            Self::ProofEvidence(evidence) => Some(evidence.as_ref()),
            Self::MixedConjunction(mixed) => mixed.proof_evidence.first(),
            Self::SpecializedIndex(_)
            | Self::Identity(_)
            | Self::Identities(_)
            | Self::Law(_)
            | Self::ConservedContent(_)
            | Self::TargetCondition(_)
            | Self::EveryExit(_)
            | Self::Window(_)
            | Self::Preserved
            | Self::Lent
            | Self::RetainedMembership
            | Self::FiniteIntegerRanking(_)
            | Self::OperationSeal(_)
            | Self::Verified => None,
        }
    }
}

/// Consumption point reached by an open invariant window, and whether the
/// clause was re-proved there. dependent_values.md: "The domain must be proved
/// again at the next consumption point" and "An unclosed window rejects with
/// both the opening write or storage cast and the failing consumption point."
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WindowUse {
    /// The `DataDomain` check left unproved by the opening write
    /// (`Discharged::Window`); identifies both the window and its proof evidence.
    pub opened_by: ObligationId,
    /// Consumption site: the operation, or the terminator's edge or block.
    pub at: Construct,
    /// Kernel verdict on the clause for the place's contents at this use.
    /// `Err(Unproved)` if a store opened the window, or `Err(Unestablished)`
    /// if zero-initialization did; either rejects the program.
    pub verdict: Checked<Evidence>,
}

/// Operation or terminator that reads storage, and whether that storage is
/// initialized there. This structural check has no obligation row, so its
/// verdicts sit beside the proof checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StorageUse {
    /// The operation, or for a terminator its edge.
    pub at: Construct,
    /// `Err(Unestablished)` if any path reaches the read with an uninitialized
    /// scalar leaf; rejects the program.
    pub verdict: Checked<()>,
}

/// Checking result for one machine.
#[derive(Debug)]
pub struct MachineDischarge {
    /// One verdict per proof check, indexed by `ObligationId`.
    pub verdicts: IdTable<ObligationId, Checked<Discharged>>,
    /// One verdict per storage read, in block and operation order (terminator last).
    pub uses: Vec<StorageUse>,
    /// One verdict per consumption point reached by an open invariant window,
    /// in block and operation order.
    pub windows: Vec<WindowUse>,
    /// Joins where some arrival could not prove the inferred predicate. Those
    /// joins drop inferred facts while keeping any declared predicate (`joins`).
    #[cfg(any(test, feature = "test-support"))]
    pub weakened_joins: Vec<BlockId>,
    /// Conflicting loans and what each conflicts with (their verdicts are `Conflict`).
    pub conflicts: Vec<places::ConflictingLoan>,
    /// Validated order counterexamples for unproved order checks, formatted
    /// with source names during diagnostic rendering.
    pub(crate) counterexamples: Vec<(ObligationId, prove::OrderCounterexample)>,
    /// Deferred warning inputs used only for accepted diagnostics; they never
    /// affect mandatory proofs or storage/loan checks.
    pub(crate) branch_warnings: branch_warnings::Deferred,
    /// Frozen prelude seals, moved into the batch when the verified prelude matches.
    pub(crate) reused_seals: Vec<ObligationEvidenceSeal>,
}

/// Authored transition arm whose condition contradicts consistent incoming
/// facts (`wiki/spec/language/state_contracts.md`, "Unreachable branches": "A
/// checked contradiction between valid premises can establish that a
/// particular arrival is impossible", and "issue an unreachable-branch warning
/// when an authored branch contradicts its machine's entry contract or
/// established source facts"). `premises` lists the facts cited by the
/// refutation in authored order (excluding the branch condition itself); it
/// need not be minimal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImpossibleArm {
    pub block: BlockId,
    pub premises: std::sync::Arc<[Justification]>,
}

#[cfg(any(test, feature = "test-support"))]
impl MachineDischarge {
    /// Uninitialized storage reads; each rejects the program, like an `Unproved` check.
    pub fn unestablished(&self) -> impl Iterator<Item = &Refusal> {
        self.uses
            .iter()
            .filter_map(|used| used.verdict.as_ref().err())
    }
}

#[derive(Debug, Default)]
pub struct Discharge {
    #[cfg(test)]
    pub(crate) in_process_certificates: usize,
    pub machines: IdTable<MachineId, MachineDischarge>, // One discharge result per machine in the module.
    /// Compact all-`Verified` obligation counts per dense machine slot
    /// (`u32::MAX` means verdicts are stored verbatim in `machines[slot].verdicts`).
    pub(crate) verified_obligation_counts: Box<[u32]>,
    pub(crate) seals: Vec<ObligationEvidenceSeal>, // Eagerly sealed operation/collection proofs when ReleaseProofEvidence::seal_operations is set.
    pub(crate) semantic_facts: Option<checked_program::CheckedSemanticFacts>, // Populated when boundary fact accounting is enabled.
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum DischargeRetention {
    RetainAll,
    ReleaseProofEvidence {
        seal_operations: bool,
        advisories: crate::AdvisoryRequest,
        fact_accounting: crate::FactAccountingMode,
    },
}

impl DischargeRetention {
    pub(crate) const fn retains_branch_warnings(self) -> bool {
        match self {
            Self::RetainAll => true,
            Self::ReleaseProofEvidence { advisories, .. } => {
                !matches!(advisories, crate::AdvisoryRequest::Discard)
            }
        }
    }
}

impl Discharge {
    pub(crate) const UNCOLLAPSED_VERDICTS: u32 = u32::MAX;

    #[inline]
    pub(crate) fn verified_obligation_count(&self, slot: usize) -> Option<u32> {
        self.verified_obligation_counts
            .get(slot)
            .copied()
            .filter(|&count| count != Self::UNCOLLAPSED_VERDICTS)
    }

    #[cfg(test)]
    pub(crate) fn all_machines_verdicts_ok(&self) -> bool {
        self.machines
            .as_slice()
            .iter()
            .enumerate()
            .all(|(slot, machine)| {
                self.verified_obligation_count(slot).is_some()
                    || machine.verdicts.values().all(Result::is_ok)
            })
    }

    /// Frees proof verdicts, storage/window checks, conflicts, and
    /// counterexamples after acceptance and seal extraction. Keeps only
    /// deferred branch-warning inputs for `AcceptedAdvisories`.
    /// Moves deferred branch-warning handles out of each machine so Pass 1
    /// advisories can materialize concurrently with optimization and Pass 2
    /// while `PassOneMachineReuse::build` consumes the remaining discharge.
    pub(crate) fn take_branch_warnings(&mut self) -> IdTable<MachineId, branch_warnings::Deferred> {
        let mut warnings = IdTable::default();
        for (_, machine) in self.machines.iter_mut() {
            warnings.push(std::mem::take(&mut machine.branch_warnings));
        }
        warnings
    }

    pub(crate) fn release_accepted_proofs(&mut self) {
        self.seals = Vec::new();
        self.verified_obligation_counts = Box::default();
        for (_, machine) in self.machines.iter_mut() {
            machine.verdicts = IdTable::default();
            machine.uses = Vec::new();
            machine.windows = Vec::new();
            #[cfg(any(test, feature = "test-support"))]
            {
                machine.weakened_joins = Vec::new();
            }
            machine.conflicts = Vec::new();
            machine.counterexamples = Vec::new();
        }
    }

    /// Returns one seal per proved `OperationSafety` check and per proved
    /// `CollectionRequirement` that owns a Terminal Psi indexing/range check
    /// (`terminal_obligation == Some(obligation)`). Publication saves these
    /// seals with their full proof evidence records in `ObligationEvidenceSeal`.
    pub fn operation_seals(
        &self,
        elaboration: &Elaboration,
    ) -> Checked<Vec<ObligationEvidenceSeal>> {
        enum SealWork<'a> {
            Ready(&'a ObligationEvidenceSeal),
            OperationSafety {
                machine: MachineId,
                tables: &'a MachineTables,
                obligation: ObligationId,
                evidence: &'a Evidence,
            },
            CollectionRequirement {
                machine: MachineId,
                tables: &'a MachineTables,
                lowered: &'a TerminalMachine,
                obligation: ObligationId,
                site: terminal_check_tables::obligations::ExecutionSite,
                evidence: &'a Evidence,
            },
        }

        let mut work = Vec::new();
        for (machine, result) in self.machines.iter() {
            let tables = terminal_check_tables::row(
                &elaboration.tables.machines,
                machine,
                machine,
                Construct::Machine,
            )?;
            let lowered = terminal_machine(&elaboration.module.machines, machine, machine)?;
            for (obligation, verdict) in result.verdicts.iter() {
                if let Ok(Discharged::OperationSeal(seal)) = verdict {
                    work.push(SealWork::Ready(seal.as_ref()));
                    continue;
                }
                let Ok(Discharged::ProofEvidence(evidence)) = verdict else {
                    continue;
                };
                let row = terminal_check_tables::row(
                    &tables.obligations,
                    obligation,
                    machine,
                    Construct::Obligation(obligation),
                )?;
                match row.kind {
                    ObligationKind::OperationSafety { .. } => {
                        work.push(SealWork::OperationSafety {
                            machine,
                            tables,
                            obligation,
                            evidence,
                        });
                    }
                    ObligationKind::CollectionRequirement { contract, .. } => {
                        let contract_row = terminal_check_tables::row(
                            &tables.collection_contracts,
                            contract,
                            machine,
                            Construct::Obligation(obligation),
                        )?;
                        if contract_row.terminal_obligation != Some(obligation) {
                            continue;
                        }
                        work.push(SealWork::CollectionRequirement {
                            machine,
                            tables,
                            lowered,
                            obligation,
                            site: contract_row.site,
                            evidence,
                        });
                    }
                    ObligationKind::Claim { .. }
                    | ObligationKind::Loan { .. }
                    | ObligationKind::RestorationWindow { .. }
                    | ObligationKind::DomainDebt { .. }
                    | ObligationKind::EstablishmentDebt { .. }
                    | ObligationKind::ExecutableMembership { .. }
                    | ObligationKind::IrrefutableCase { .. }
                    | ObligationKind::IntegerWidthPositive { .. }
                    | ObligationKind::RecordIndexCompatibility { .. }
                    | ObligationKind::TheoremRequirement { .. }
                    | ObligationKind::CallRequirement { .. }
                    | ObligationKind::AssemblyInstructionContract { .. }
                    | ObligationKind::DataDomain { .. }
                    | ObligationKind::ArrivalInvariant { .. }
                    | ObligationKind::NormalGuarantee { .. }
                    | ObligationKind::PublishedGuarantee { .. }
                    | ObligationKind::CrashCoverage { .. }
                    | ObligationKind::WellFoundedness { .. }
                    | ObligationKind::RankComparison { .. } => continue,
                }
            }
        }

        let max_collection_machine_slot = work
            .iter()
            .filter_map(|item| match item {
                SealWork::CollectionRequirement { machine, .. } => {
                    usize::try_from(machine.get() - 1).ok()
                }
                SealWork::Ready(_) | SealWork::OperationSafety { .. } => None,
            })
            .max();
        let mut collection_lookups: Vec<Option<CollectionSealLookup>> = max_collection_machine_slot
            .map_or_else(Vec::new, |max_slot| (0..=max_slot).map(|_| None).collect());
        for item in &work {
            if let SealWork::CollectionRequirement {
                machine,
                tables,
                lowered,
                ..
            } = item
            {
                let slot = usize::try_from(machine.get() - 1).expect("bounded machine id");
                if collection_lookups[slot].is_none() {
                    collection_lookups[slot] = Some(CollectionSealLookup::new(tables, lowered));
                }
            }
        }
        let type_index = (!collection_lookups.is_empty()).then(|| {
            terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                &elaboration.module.types.structural_types,
            )
        });

        let build_seal = |item: SealWork<'_>| -> Checked<ObligationEvidenceSeal> {
            let (machine, tables, obligation, evidence, sealed_goal, mut sealed_proof_evidence) =
                match item {
                    SealWork::Ready(seal) => return Ok(seal.clone()),
                    SealWork::OperationSafety {
                        machine,
                        tables,
                        obligation,
                        evidence,
                    } => (
                        machine,
                        tables,
                        obligation,
                        evidence,
                        evidence.goal.clone(),
                        evidence.proof_evidence.clone(),
                    ),
                    SealWork::CollectionRequirement {
                        machine,
                        tables,
                        lowered,
                        obligation,
                        site,
                        evidence,
                    } => {
                        let machine_slot =
                            usize::try_from(machine.get() - 1).expect("bounded machine id");
                        let collection_lookup = collection_lookups[machine_slot]
                            .as_ref()
                            .expect("collection requirement builds machine lookup");
                        let canonical = canonical_collection_bound(
                            &elaboration.module,
                            type_index
                                .as_ref()
                                .expect("collection requirement builds type index"),
                            lowered,
                            collection_lookup,
                            machine,
                            site,
                            obligation,
                        )?;
                        let proof =
                        project_proof(&evidence.proof_evidence.proof, &canonical).ok_or_else(
                            || {
                                refusal(
                                    RefusalReason::ForeignIdentity,
                                    machine,
                                    Construct::Obligation(obligation),
                                    "collection requirement proof does not cover its terminal bound",
                                )
                            },
                        )?;
                        let mut proof_evidence = evidence.proof_evidence.clone();
                        proof_evidence.proof = proof;
                        (
                            machine,
                            tables,
                            obligation,
                            evidence,
                            canonical,
                            proof_evidence,
                        )
                    }
                };
            // The published proof has its own premise ordinals. Compact rows
            // after projection and before resolving propositions so unreferenced
            // hypotheses are never materialized for the seal.
            let (assumption_rows, axiom_rows) = verification::compact_premise_rows(
                &mut sealed_proof_evidence,
                &evidence.assumptions,
                &evidence.axioms,
            );
            let resolve = |rows: &[KnowledgeId]| {
                rows.iter()
                    .map(|row| {
                        knowledge_proposition(tables, *row).ok_or_else(|| {
                            refusal(
                                RefusalReason::ForeignIdentity,
                                machine,
                                Construct::Obligation(obligation),
                                "evidence cites a knowledge row with no proposition",
                            )
                        })
                    })
                    .collect::<Checked<Vec<_>>>()
            };
            let assumptions = resolve(&assumption_rows)?;
            let axioms = resolve(&axiom_rows)?;
            let axioms = formed_observation_axioms(&sealed_goal, axioms);
            ObligationEvidenceSeal::seal(
                machine,
                obligation,
                &sealed_goal,
                &assumptions,
                &axioms,
                &sealed_proof_evidence,
            )
            .map_err(|error| Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(
                    machine,
                    Construct::Obligation(obligation),
                ),
                source_span: None,
                detail: format!("evidence encoding {error:?}").into_boxed_str(),
                obligation: None,
            })
        };

        work.into_iter().map(build_seal).collect()
    }
}

fn build_machine_seals(
    module: &TerminalModule,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    lowered: &TerminalMachine,
    machine: MachineId,
    tables: &MachineTables,
    result: &mut MachineDischarge,
) -> Checked<Vec<ObligationEvidenceSeal>> {
    enum MachineSealWork {
        Ready(ObligationEvidenceSeal),
        OperationSafety {
            obligation: ObligationId,
            evidence: Evidence,
        },
        CollectionRequirement {
            obligation: ObligationId,
            site: terminal_check_tables::obligations::ExecutionSite,
            evidence: Evidence,
        },
    }

    let mut seal_items = Vec::new();
    let mut needs_collection_lookup = false;
    for (obligation, verdict) in result.verdicts.iter_mut() {
        if matches!(verdict, Ok(Discharged::OperationSeal(_))) {
            let Ok(Discharged::OperationSeal(seal)) =
                std::mem::replace(verdict, Ok(Discharged::Verified))
            else {
                unreachable!("checked OperationSeal above");
            };
            seal_items.push(MachineSealWork::Ready(std::sync::Arc::unwrap_or_clone(
                seal,
            )));
            continue;
        }
        if !matches!(verdict, Ok(Discharged::ProofEvidence(_))) {
            continue;
        }
        let row = terminal_check_tables::row(
            &tables.obligations,
            obligation,
            machine,
            Construct::Obligation(obligation),
        )?;
        match row.kind {
            ObligationKind::OperationSafety { .. } => {
                let Ok(Discharged::ProofEvidence(evidence)) =
                    std::mem::replace(verdict, Ok(Discharged::Verified))
                else {
                    unreachable!("checked ProofEvidence above");
                };
                seal_items.push(MachineSealWork::OperationSafety {
                    obligation,
                    evidence: std::sync::Arc::unwrap_or_clone(evidence),
                });
            }
            ObligationKind::CollectionRequirement { contract, .. } => {
                let contract_row = terminal_check_tables::row(
                    &tables.collection_contracts,
                    contract,
                    machine,
                    Construct::Obligation(obligation),
                )?;
                if contract_row.terminal_obligation != Some(obligation) {
                    continue;
                }
                let Ok(Discharged::ProofEvidence(evidence)) =
                    std::mem::replace(verdict, Ok(Discharged::Verified))
                else {
                    unreachable!("checked ProofEvidence above");
                };
                needs_collection_lookup = true;
                seal_items.push(MachineSealWork::CollectionRequirement {
                    obligation,
                    site: contract_row.site,
                    evidence: std::sync::Arc::unwrap_or_clone(evidence),
                });
            }
            ObligationKind::Claim { .. }
            | ObligationKind::Loan { .. }
            | ObligationKind::RestorationWindow { .. }
            | ObligationKind::DomainDebt { .. }
            | ObligationKind::EstablishmentDebt { .. }
            | ObligationKind::ExecutableMembership { .. }
            | ObligationKind::IrrefutableCase { .. }
            | ObligationKind::IntegerWidthPositive { .. }
            | ObligationKind::RecordIndexCompatibility { .. }
            | ObligationKind::TheoremRequirement { .. }
            | ObligationKind::CallRequirement { .. }
            | ObligationKind::AssemblyInstructionContract { .. }
            | ObligationKind::DataDomain { .. }
            | ObligationKind::ArrivalInvariant { .. }
            | ObligationKind::NormalGuarantee { .. }
            | ObligationKind::PublishedGuarantee { .. }
            | ObligationKind::CrashCoverage { .. }
            | ObligationKind::WellFoundedness { .. }
            | ObligationKind::RankComparison { .. } => continue,
        }
    }

    let collection_lookup =
        needs_collection_lookup.then(|| CollectionSealLookup::new(tables, lowered));

    let build_seal = |item: MachineSealWork| -> Checked<ObligationEvidenceSeal> {
        let (obligation, assumption_ids, axiom_ids, sealed_goal, mut sealed_proof_evidence) =
            match item {
                MachineSealWork::Ready(seal) => return Ok(seal),
                MachineSealWork::OperationSafety {
                    obligation,
                    evidence,
                } => (
                    obligation,
                    evidence.assumptions,
                    evidence.axioms,
                    evidence.goal,
                    evidence.proof_evidence,
                ),
                MachineSealWork::CollectionRequirement {
                    obligation,
                    site,
                    evidence,
                } => {
                    let lookup = collection_lookup
                        .as_ref()
                        .expect("collection requirement builds machine lookup");
                    let canonical = canonical_collection_bound(
                        module, type_index, lowered, lookup, machine, site, obligation,
                    )?;
                    let proof = project_proof(&evidence.proof_evidence.proof, &canonical)
                        .ok_or_else(|| {
                            refusal(
                                RefusalReason::ForeignIdentity,
                                machine,
                                Construct::Obligation(obligation),
                                "collection requirement proof does not cover its terminal bound",
                            )
                        })?;
                    let mut proof_evidence = evidence.proof_evidence;
                    proof_evidence.proof = proof;
                    (
                        obligation,
                        evidence.assumptions,
                        evidence.axioms,
                        canonical,
                        proof_evidence,
                    )
                }
            };
        let (assumption_rows, axiom_rows) = verification::compact_premise_rows(
            &mut sealed_proof_evidence,
            &assumption_ids,
            &axiom_ids,
        );
        let resolve = |rows: &[KnowledgeId]| {
            rows.iter()
                .map(|row| {
                    knowledge_proposition(tables, *row).ok_or_else(|| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            machine,
                            Construct::Obligation(obligation),
                            "evidence cites a knowledge row with no proposition",
                        )
                    })
                })
                .collect::<Checked<Vec<_>>>()
        };
        let assumptions = resolve(&assumption_rows)?;
        let axioms = resolve(&axiom_rows)?;
        let axioms = formed_observation_axioms(&sealed_goal, axioms);
        ObligationEvidenceSeal::seal(
            machine,
            obligation,
            &sealed_goal,
            &assumptions,
            &axioms,
            &sealed_proof_evidence,
        )
        .map_err(|error| Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(
                machine,
                Construct::Obligation(obligation),
            ),
            source_span: None,
            detail: format!("evidence encoding {error:?}").into_boxed_str(),
            obligation: None,
        })
    };

    seal_items.into_iter().map(build_seal).collect()
}

fn release_machine_proof_evidence(result: &mut MachineDischarge) {
    for (_, verdict) in result.verdicts.iter_mut() {
        let replace = matches!(
            verdict,
            Ok(Discharged::ProofEvidence(_)
                | Discharged::OperationSeal(_)
                | Discharged::MixedConjunction(_)
                | Discharged::Law(_)
                | Discharged::SpecializedIndex(_)
                | Discharged::Identity(_)
                | Discharged::Identities(_)
                | Discharged::EveryExit(_)
                | Discharged::Window(_)
                | Discharged::ConservedContent(_)
                | Discharged::Preserved
                | Discharged::Lent
                | Discharged::RetainedMembership)
        );
        if replace {
            *verdict = Ok(Discharged::Verified);
        }
    }
}

/// Derive a kernel-valid proof of `target` from an accepted `node` in O(depth)
/// without repeating proof search, using direct subproof extraction or
/// conjunction elimination/introduction.
fn project_proof(
    node: &proof_admission::ProofNode,
    target: &Proposition,
) -> Option<proof_admission::ProofNode> {
    use proof_admission::{PrimitiveJudgment, ProofNode, ProofRule};
    if node.conclusion == *target {
        return Some(node.clone());
    }
    if *target == Proposition::Truth {
        return Some(ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        });
    }
    if let Proposition::Conjunction(parts) = &node.conclusion {
        if let ProofRule::ConjunctionIntroduction(subproofs) = &node.rule
            && subproofs.len() == parts.len()
        {
            for subproof in subproofs {
                if let Some(found) = project_proof(subproof, target) {
                    return Some(found);
                }
            }
        }
        for (conjunct, part) in parts.iter().enumerate() {
            let eliminated = ProofNode {
                conclusion: part.clone(),
                rule: ProofRule::ConjunctionElimination {
                    conjunction: std::sync::Arc::new(node.clone()),
                    conjunct,
                },
            };
            if let Some(found) = project_proof(&eliminated, target) {
                return Some(found);
            }
        }
    }
    if let Proposition::Conjunction(needed) = target {
        let mut proofs = Vec::with_capacity(needed.len());
        for part in needed {
            proofs.push(std::sync::Arc::new(project_proof(node, part)?));
        }
        return Some(ProofNode {
            conclusion: target.clone(),
            rule: ProofRule::ConjunctionIntroduction(proofs),
        });
    }
    None
}

/// Per-machine lookup tables built lazily when sealing `CollectionRequirement`
/// obligations so each seal resolves its operation, block, and value types in O(1).
struct CollectionSealLookup {
    scalar_types: IdTable<ValueId, semantic_vocabulary::ScalarType>, // Dense value -> ScalarType mirror of tables.values.
    operation_locations: std::sync::Arc<[Option<(usize, usize)>]>, // OperationId - 1 -> (block_index, operation_index).
    block_locations: std::sync::Arc<[Option<usize>]>,              // BlockId - 1 -> block_index.
}

impl CollectionSealLookup {
    fn new(tables: &MachineTables, lowered: &TerminalMachine) -> Self {
        let mut scalar_types = IdTable::default();
        for (_, value_row) in tables.values.iter() {
            scalar_types.push(value_row.scalar_type);
        }
        let max_block_slot = lowered
            .blocks
            .iter()
            .filter_map(|block| usize::try_from(block.id.get() - 1).ok())
            .max();
        let max_operation_slot = lowered
            .blocks
            .iter()
            .flat_map(|block| block.operations.iter())
            .filter_map(|operation| usize::try_from(operation.id.get() - 1).ok())
            .max();
        let mut block_locations = vec![None; max_block_slot.map_or(0, |slot| slot + 1)];
        let mut operation_locations = vec![None; max_operation_slot.map_or(0, |slot| slot + 1)];
        for (block_index, block) in lowered.blocks.iter().enumerate() {
            if let Ok(block_slot) = usize::try_from(block.id.get() - 1) {
                block_locations[block_slot] = Some(block_index);
            }
            for (operation_index, operation) in block.operations.iter().enumerate() {
                if let Ok(operation_slot) = usize::try_from(operation.id.get() - 1) {
                    operation_locations[operation_slot] = Some((block_index, operation_index));
                }
            }
        }
        Self {
            scalar_types,
            operation_locations: std::sync::Arc::from(operation_locations),
            block_locations: std::sync::Arc::from(block_locations),
        }
    }

    fn operation_location(
        &self,
        operation_id: semantic_vocabulary::OperationId,
    ) -> Option<(usize, usize)> {
        let operation_slot = usize::try_from(operation_id.get() - 1).ok()?;
        *self.operation_locations.get(operation_slot)?
    }

    fn block_location(&self, block_id: BlockId) -> Option<usize> {
        let block_slot = usize::try_from(block_id.get() - 1).ok()?;
        *self.block_locations.get(block_slot)?
    }
}

/// Reconstruct the canonical Terminal Psi bound goal for a published
/// `CollectionRequirement` seal.
fn canonical_collection_bound(
    module: &TerminalModule,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    lowered: &TerminalMachine,
    lookup: &CollectionSealLookup,
    machine: MachineId,
    site: terminal_check_tables::obligations::ExecutionSite,
    obligation: ObligationId,
) -> Checked<Proposition> {
    use terminal_check_tables::obligations::ExecutionSite;
    let concerns = Construct::Obligation(obligation);
    let foreign = |detail: &str| refusal(RefusalReason::ForeignIdentity, machine, concerns, detail);
    let (projections, preceding) = match site {
        ExecutionSite::Operation(operation_id) => {
            let Some((block_index, operation_index)) = lookup.operation_location(operation_id)
            else {
                return Err(foreign("collection requirement names no operation"));
            };
            let block = &lowered.blocks[block_index];
            let operation = &block.operations[operation_index];
            if let Some((owned, goal)) =
                terminal_semantics::operation_safety_goal(operation, &lookup.scalar_types)
                    .map_err(semantics_refusal(machine, operation_id))?
                && owned == obligation
            {
                return Ok(goal);
            }
            (
                operation.kind.structural_projections(),
                &block.operations[..operation_index],
            )
        }
        ExecutionSite::Block(block_id) => {
            let Some(block_index) = lookup.block_location(block_id) else {
                return Err(foreign("collection requirement names no block"));
            };
            let block = &lowered.blocks[block_index];
            (block.terminator.storage_uses(), block.operations.as_slice())
        }
    };
    let mut found = None;
    for projection in projections {
        if !projection.path.iter().any(|step| {
            step.runtime_index()
                .is_some_and(|(_, owned)| owned == obligation)
        }) {
            continue;
        }
        let Some(root) = lowered.structural_place_type(projection.root) else {
            return Err(foreign("runtime index projection lost its root type"));
        };
        terminal_semantics::visit_runtime_index_goals(
            type_index,
            |id| module.structural_type(id),
            root,
            projection.path,
            &lookup.scalar_types,
            |application| {
                module
                    .scalars
                    .scalar_applications
                    .declaration(application)
                    .and_then(|declaration| declaration.scalar_type())
            },
            |prefix| {
                terminal_semantics::preceding_collection_length(
                    preceding,
                    projection.root,
                    prefix,
                    terminal_semantics::runtime_structural_field(type_index, root, prefix)
                        .map(|field| field.id),
                )
            },
            |owned, goal| {
                if owned == obligation {
                    found = Some(goal);
                }
            },
        )
        .map_err(|_| foreign("runtime index seal lost its canonical bound"))?;
    }
    found.ok_or_else(|| foreign("collection requirement owns no terminal bound goal"))
}

/// Checks every machine's proof requirements and fills each machine's
/// `knowledge` table. Top-level errors indicate module-level problems
/// (unresolved ID, pre-populated knowledge); individual proof failures appear
/// in the machine's verdicts. Branch conditions, dispatch bindings, and value
/// relations act as ordinary premises.
pub fn discharge(
    elaboration: &mut Elaboration,
    activity: &mut ProofSearchActivity,
) -> Checked<Discharge> {
    discharge_inner(elaboration, &[], &[], activity)
}

/// Like `discharge`, but reuses proof evidence records from `carried` for machines that
/// stage 04 specialized from an already-proved generic check form. The kernel
/// verifies each carried proof evidence against the specialized goal and
/// hypotheses without re-running proof search (generics.md, "Static type
/// equality"). Any requirement without an accepted carried proof evidence falls
/// back to ordinary checking, so carrying never changes the verdict.
#[cfg(any(test, feature = "test-support"))]
pub fn discharge_carrying(
    elaboration: &mut Elaboration,
    carried: &[Carried<'_>],
    activity: &mut ProofSearchActivity,
) -> Checked<Discharge> {
    discharge_inner(elaboration, carried, &[], activity)
}

/// Read-only fields of `Elaboration` needed while checking machines and
/// holding `ModuleAnalyses<'_>` against `module` alongside `&mut CheckTables`.
#[derive(Clone, Copy)]
pub(crate) struct ElaborationView<'a> {
    pub(crate) module: &'a TerminalModule,
    pub(crate) sources: &'a terminal_check_tables::CheckingRows<
        MachineId,
        terminal_check_tables::program::MachineSources,
    >,
    pub(crate) requirements: &'a [MachineId],
    pub(crate) nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub(crate) schemas: &'a [terminal_check_tables::contracts::StaticSchemaQuestion],
}

pub(crate) struct PreparedDischarge<'l> {
    structures: Option<MachineStructures>,
    reusable_analyses: Option<CarriedPreparedAnalyses>,
    inhabitation: terminal_semantics::inhabitation::Inhabitation,
    unreached: Unreached,
    law_instances: std::sync::Arc<[MachineId]>,
    /// The Identity table of a generic check form with const record
    /// parameters, checked once; `None` for any other module.
    identities: Option<equality::IdentityTables>,
    theorems: std::sync::Arc<[(MachineId, &'l laws::LawJudgment)]>,
}

pub(crate) fn prepare_discharge<'l>(
    elaboration: &mut Elaboration,
    laws: &'l [laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    activity: &mut ProofSearchActivity,
) -> Checked<PreparedDischarge<'l>> {
    // Direct discharge bypasses the checks in examine_with_retention.
    crate::nominal_calls::validate(elaboration)?;
    prepare_discharge_collecting(
        elaboration,
        laws,
        identities,
        None,
        None,
        activity,
        &mut Vec::new(),
        &crate::reports::slow_check::SlowCheckMonitor::disabled(),
    )
}

/// Both entry points have validated the nominal call table. Cleanup only adds
/// cleanup invocations and their requirements, leaving nominal calls intact.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prepare_discharge_collecting<'l>(
    elaboration: &mut Elaboration,
    laws: &'l [laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    pass_one_reuse: Option<&PassOneMachineReuse>,
    retained_analyses: Option<(terminal_semantics::ReusableModuleAnalyses, Box<[usize]>)>,
    activity: &mut ProofSearchActivity,
    further: &mut Vec<Refusal>,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Checked<PreparedDischarge<'l>> {
    let _phase = monitor.phase("prepare_discharge");
    crate::static_contracts::forward_binder_suppliers(elaboration);
    for boundary in &elaboration.module.interfaces.boundary_machines {
        terminal_semantics::closed_conformances::validate_boundary_result_lifetimes(
            &elaboration.module,
            boundary,
        )
        .and_then(|_| {
            terminal_semantics::references::validate_declared_boundary_reference_outputs(
                &elaboration.module.types.structural_types,
                boundary,
            )
        })
        .map_err(|detail| {
            refusal(
                RefusalReason::ForeignIdentity,
                elaboration
                    .module
                    .machines
                    .first()
                    .map(|machine| machine.id)
                    .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity")),
                Construct::Machine,
                detail,
            )
        })?;
    }
    terminal_semantics::references::validate_provider_reference_outputs(&elaboration.module)
        .map_err(|detail| {
            let reason = if detail.contains("has no unique normal output effect")
                || detail.contains("exceeds its published lifetime anchors")
            {
                RefusalReason::Violation
            } else {
                RefusalReason::ForeignIdentity
            };
            refusal(
                reason,
                elaboration
                    .module
                    .machines
                    .first()
                    .map(|machine| machine.id)
                    .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity")),
                Construct::Machine,
                detail,
            )
        })?;
    let mut scope = prepare_contract_checking_collecting(
        elaboration,
        pass_one_reuse.filter(|_| activity.mode() != crate::AutomaticDischargeMode::FloorOnly),
        retained_analyses,
        activity,
        further,
        monitor,
    )?;
    let elaboration = scope.source();
    minted::width_questions_are_minted(elaboration)?;
    {
        let _sub = monitor.phase("prepare_discharge/operational");
        operational::judge(elaboration)?;
    }
    terminal_semantics::nominal_cleanup::validate_normal_returns(&elaboration.module).map_err(
        |detail| {
            let reason = if detail.contains("is not served") {
                RefusalReason::Unsupported
            } else if detail.contains("duplicate machine identities")
                || detail.contains("is absent")
                || detail.contains("invalid control graph")
                || detail.contains("lost its required public contract")
            {
                RefusalReason::ForeignIdentity
            } else {
                RefusalReason::Violation
            };
            refusal(
                reason,
                elaboration
                    .module
                    .machines
                    .first()
                    .map(|machine| machine.id)
                    .unwrap_or_else(|| MachineId::new(1).expect("one is nonzero")),
                Construct::Machine,
                detail,
            )
        },
    )?;
    let diagnostic = elaboration
        .module
        .machines
        .first()
        .map(|machine| machine.id)
        .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity"));
    let inhabitation = prepare_inhabitation(&elaboration.module, diagnostic)?;
    let unreached = Unreached::default();
    {
        let _sub = monitor.phase("prepare_discharge/crashes");
        crate::effects::crashes::specialize_crash_routes(
            &mut scope,
            &unreached,
            &inhabitation,
            activity,
        )?;
    }
    {
        let _sub = monitor.phase("prepare_discharge/finalize_refinements");
        scope.finalize_callable_refinements(activity)?;
    }
    let mut law_instances = scope
        .source()
        .static_schemas
        .iter()
        .flat_map(|schema| &schema.bindings)
        .flat_map(|binding| &binding.members)
        .flat_map(|member| member.instances.iter().map(|instance| instance.machine))
        .collect::<Vec<_>>();
    if law_instances.len() > 1 && !law_instances.is_sorted() {
        law_instances.sort_unstable();
    }
    if !law_instances.is_empty() {
        static_contracts::admit(scope.source())?;
    }
    // Each machine that is the theorem of a proved law, with that law, in
    // machine order.
    let theorems: Vec<(MachineId, &laws::LawJudgment)> = scope
        .source()
        .machines
        .iter()
        .flat_map(|(id, symbol)| {
            laws.iter()
                .filter(move |law| law.theorem == Some(*symbol))
                .map(move |law| (id, law))
        })
        .collect();
    let identities =
        identities.map(|table| equality::check_identity_table(&scope.source().module, table));
    let (structures, reusable_analyses) = scope.into_prepared_parts();
    Ok(PreparedDischarge {
        structures,
        reusable_analyses,
        inhabitation,
        unreached,
        law_instances: std::sync::Arc::from(law_instances),
        identities,
        theorems: std::sync::Arc::from(theorems),
    })
}

pub(crate) fn finish_discharge(
    view: ElaborationView<'_>,
    checking: &mut terminal_check_tables::CheckTables,
    prepared: PreparedDischarge<'_>,
    carried: &[Carried<'_>],
    retention: DischargeRetention,
    activity: &mut ProofSearchActivity,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Checked<Discharge> {
    match finish_discharge_with_reuse(
        view,
        checking,
        prepared,
        carried,
        None,
        DischargeExecutionContext {
            retention,
            pass_one_reuse: PassOneDischargeReuse::None,
            preserve_lowered_tables: false,
            proof_session: None,
            prelude_plan: None,
            activity,
            monitor,
        },
    ) {
        Ok(outcome) => outcome.discharge,
        Err(crate::verdict::affine::AffineStreamFailure::NoSharedAnalyses(error)) => Err(refusal(
            RefusalReason::ForeignIdentity,
            error.machine(),
            error
                .operation(view.module)
                .map(Construct::Operation)
                .unwrap_or(Construct::Machine),
            &error.in_module(view.module),
        )),
        Err(crate::verdict::affine::AffineStreamFailure::ReferenceEndError(error)) => Err(refusal(
            crate::verdict::affine::reference_end_refusal_reason(error.kind),
            error.machine,
            error
                .edge
                .map(Construct::Edge)
                .or_else(|| error.operation.map(Construct::Operation))
                .or_else(|| error.block.map(Construct::Block))
                .unwrap_or(Construct::Machine),
            &error.detail,
        )),
        Err(crate::verdict::affine::AffineStreamFailure::Refused(refused)) => Err(refused),
        Err(crate::verdict::affine::AffineStreamFailure::Decided(Err(refused))) => Err(refused),
        Err(crate::verdict::affine::AffineStreamFailure::Decided(Ok(_)))
        | Err(crate::verdict::affine::AffineStreamFailure::Unsupported(_)) => Err(refusal(
            RefusalReason::ForeignIdentity,
            view.module
                .machines
                .first()
                .map_or(MachineId::new(1).expect("one is nonzero"), |m| m.id),
            Construct::Machine,
            "standalone discharge cannot return an affine verdict",
        )),
    }
}

pub(crate) fn empty_branch_warnings() -> branch_warnings::Deferred {
    branch_warnings::Deferred::default()
}

pub(crate) struct StreamedAffineContext<'a> {
    pub(crate) names: &'a terminal_check_tables::CheckingRows<
        MachineId,
        terminal_check_tables::names::MachineNames,
    >,
    pub(crate) capture_prelude_affine: bool,
}

pub(crate) struct StreamedDischargeOutcome {
    pub(crate) affine_unestablished: Vec<crate::verdict::UnestablishedUse>,
    pub(crate) discharge: Checked<Discharge>,
    pub(crate) prelude_affine: Option<VerifiedAffine>,
    pub(crate) reusable_analyses: Option<terminal_semantics::ReusableModuleAnalyses>,
}

pub(crate) struct DischargeExecutionContext<'a, 'r> {
    pub(crate) retention: DischargeRetention,
    pub(crate) pass_one_reuse: PassOneDischargeReuse<'r>,
    /// Keep lowered `MachineTables` columns intact during Pass 1 (releasing only
    /// `knowledge`/`propositions`) so optimizing compilations can restore lowered
    /// tables in-place before Pass 2 without cloning every `MachineTables`.
    pub(crate) preserve_lowered_tables: bool,
    pub(crate) proof_session: Option<&'a crate::ProofSession>,
    pub(crate) prelude_plan: Option<&'a crate::publication::prelude_reuse::PreludeClosurePlan>,
    pub(crate) activity: &'a mut ProofSearchActivity,
    pub(crate) monitor: &'a crate::reports::slow_check::SlowCheckMonitor,
}

const DISCHARGE_WAVE_MACHINES: usize = 512;
const FIRST_WAVE_MACHINES_PER_WORKER: usize = 128;
const MAX_FIRST_WAVE_MACHINES: usize = 2048;

fn first_wave_machines(workers: usize) -> usize {
    workers
        .saturating_mul(FIRST_WAVE_MACHINES_PER_WORKER)
        .clamp(DISCHARGE_WAVE_MACHINES, MAX_FIRST_WAVE_MACHINES)
}

// On multi-core runs a single rank-0 monster (such as `check_instruction`) can
// run for several seconds. Scale Wave 0 with active worker count (`512..=2048`)
// so `machine_batch::build_wave_lanes` keeps all peer cores busy on solo heavy
// machines and balanced medium-weight lanes while the rank-0 monster runsâ€”
// avoiding a small 128-machine barrier that strands peer coresâ€”then amortize
// subsequent waves at 512 machines each.
fn discharge_waves_for_workers<Row>(
    ranked: &[Row],
    workers: usize,
) -> impl Iterator<Item = &[Row]> {
    let first_width = first_wave_machines(workers);
    let (first, tail) = ranked.split_at(ranked.len().min(first_width));
    let first_wave = (!first.is_empty()).then_some(first);
    first_wave
        .into_iter()
        .chain(tail.chunks(DISCHARGE_WAVE_MACHINES))
}

/// Progressive heavy-wave schedule for large modules (`total_machines > 16_384`):
/// splits the heaviest machines into `64 -> 128 -> 256 -> 512...` waves so
/// simultaneous `wave_reference_ends`, `DescriptorRowFamily`, and `ValidatedGraph`
/// footprints never spike by multi-gigabyte batches during Wave 0 while still
/// keeping all peer workers saturated on the heaviest bodies.
fn large_module_discharge_waves<Row>(ranked: &[Row]) -> Vec<&[Row]> {
    const PROGRESSIVE_PREFIX_WIDTHS: [usize; 3] = [64, 128, 256];
    let mut waves = Vec::new();
    let mut remaining = ranked;
    for width in PROGRESSIVE_PREFIX_WIDTHS {
        if remaining.is_empty() {
            return waves;
        }
        let (head, tail) = remaining.split_at(remaining.len().min(width));
        waves.push(head);
        remaining = tail;
    }
    waves.extend(remaining.chunks(DISCHARGE_WAVE_MACHINES));
    waves
}

#[test]
fn large_module_discharge_waves_partition_in_rank_order() {
    for count in [0, 1, 63, 64, 65, 192, 448, 449, 960, 1500] {
        let ranked: Vec<usize> = (0..count).collect();
        let waves = large_module_discharge_waves(&ranked);
        let flattened: Vec<usize> = waves.iter().flat_map(|wave| wave.iter().copied()).collect();
        assert_eq!(flattened, ranked);
        if count >= 448 {
            assert_eq!(waves[0].len(), 64);
            assert_eq!(waves[1].len(), 128);
            assert_eq!(waves[2].len(), 256);
            for tail_wave in &waves[3..] {
                assert!(tail_wave.len() <= DISCHARGE_WAVE_MACHINES);
            }
        }
    }
}

#[test]
fn discharge_waves_keep_rank_order_across_group_boundaries() {
    for workers in [1, 4, 8, 12, 16, 32] {
        let first_width = first_wave_machines(workers);
        for count in [
            0, 1, 127, 128, 511, 512, 513, 1024, 1535, 1536, 1537, 2048, 2561,
        ] {
            let ranked: Vec<_> = (0..count).collect();
            let mut offset = 0;
            for wave in discharge_waves_for_workers(&ranked, workers) {
                let width = if offset == 0 {
                    first_width
                } else {
                    DISCHARGE_WAVE_MACHINES
                };
                assert_eq!(wave.len(), width.min(count - offset));
                assert_eq!(wave, &ranked[offset..offset + wave.len()]);
                offset += wave.len();
            }
            assert_eq!(offset, count);
        }
    }
}

#[test]
fn pass_one_seals_zero_count_short_circuit_fails_closed_on_corrupt_blob() {
    let empty = PassOneMachineSeals::compress(0, Vec::new());
    assert!(empty.is_empty());
    assert_eq!(empty.decode_seals(0), Some(Vec::new()));
    assert_eq!(empty.into_seals(0), Some(Vec::new()));

    // A non-empty blob with count == 0 must not bypass the decoder.
    let corrupt = PassOneMachineSeals::Compressed {
        count: 0,
        blob: vec![0xffu8].into_boxed_slice(),
    };
    assert!(corrupt.decode_seals(0).is_none());
    assert!(corrupt.into_seals(0).is_none());
}

pub(crate) fn finish_discharge_with_reuse(
    view: ElaborationView<'_>,
    checking: &mut terminal_check_tables::CheckTables,
    prepared: PreparedDischarge<'_>,
    carried: &[Carried<'_>],
    streamed_affine: Option<StreamedAffineContext<'_>>,
    execution: DischargeExecutionContext<'_, '_>,
) -> Result<StreamedDischargeOutcome, crate::verdict::affine::AffineStreamFailure> {
    let DischargeExecutionContext {
        retention,
        mut pass_one_reuse,
        preserve_lowered_tables,
        prelude_plan,
        proof_session,
        activity,
        monitor,
    } = execution;
    let _phase = monitor.phase("finish_discharge");
    let PreparedDischarge {
        mut structures,
        reusable_analyses,
        inhabitation,
        unreached,
        law_instances,
        identities,
        theorems,
    } = prepared;
    let module = view.module;
    let inputs = machine_inputs::PreparedMachineInputs::new(
        module,
        view.sources,
        &checking.machines,
        view.requirements,
        carried,
    );
    // Only one machine can hold a strict majority of all obligations. Keep
    // ordinary multi-machine batches parallel only at the machine level.
    let total_machines = checking.machines.len();
    let checking_single_machine = total_machines == 1;
    let batch_obligations: usize = checking
        .machines
        .values()
        .map(|tables| tables.obligations.len())
        .sum();
    let mut seals = Vec::new();
    let mut collected_facts = matches!(
        retention,
        DischargeRetention::ReleaseProofEvidence {
            fact_accounting,
            ..
        } if fact_accounting.accounts_boundary()
    )
    .then(checked_program::CheckedSemanticFacts::default);
    let timed = crate::reports::slow_check::timed();
    let discharge_start = timed.then(std::time::Instant::now);
    let pass_hits = std::sync::atomic::AtomicUsize::new(0);
    let recheck_ns = std::sync::atomic::AtomicU64::new(0);
    // Floor conformance must check even unchanged machines without consuming their snapshots.
    let (mut captured, reuse_ref) = match &pass_one_reuse {
        PassOneDischargeReuse::None => (None, None),
        PassOneDischargeReuse::Capture(_) | PassOneDischargeReuse::Reuse(_)
            if activity.mode() == crate::AutomaticDischargeMode::FloorOnly =>
        {
            (None, None)
        }
        PassOneDischargeReuse::Capture(_) => {
            (pass_one_reuse.begin_capture(module.machines.len()), None)
        }
        PassOneDischargeReuse::Reuse(reuse) => (None, Some(*reuse)),
    };
    let capture_snapshots = captured.is_some();
    let mut batch = proof_session.and_then(|session| {
        if reuse_ref.is_some() {
            ledger::Batch::prepare_pass_two(session, module, activity)
        } else {
            ledger::Batch::prepare_pass_one(session, module, checking, activity)
        }
    });
    let affected_by_cfg_change = reuse_ref.map(|reuse| {
        compute_affected_by_cfg_change(module, checking, &reuse.changed_cfg_or_non_scalar)
    });
    // The module is frozen until ranking publication. Bind once so type indices,
    // package checks and cached callee summaries survive descriptor eviction.
    let mut wave_analyses = match reusable_analyses {
        Some(carried)
            if carried.provider_candidates_len == module.interfaces.provider_candidates.len()
                && carried.closed_conformances_len
                    == module.proofs.closed_conformance_applications.len() =>
        {
            terminal_semantics::ModuleAnalyses::from_reusable(module, carried.analyses, &[])
                .map(|analyses| analyses.with_nominal_calls(view.nominal_calls))
        }
        Some(_) | None => ContractCheckingScope::build_analyses(module, view.nominal_calls),
    }
    .map_err(crate::verdict::affine::AffineStreamFailure::NoSharedAnalyses)?;
    if let Err(detail) = wave_analyses.package_sites() {
        return Ok(StreamedDischargeOutcome {
            affine_unestablished: Vec::new(),
            discharge: Err(Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Program,
                source_span: None,
                detail: Box::from(detail),
                obligation: None,
            }),
            prelude_affine: None,
            reusable_analyses: None,
        });
    }
    struct CapturedPassOneMachine {
        slot: usize,
        snapshot: PassOneMachineSnapshot,
        borrowed_header_ends: Option<std::sync::Arc<[(EdgeId, PlaceId)]>>,
        seals: Option<PassOneMachineSeals>,
        pass_one_context: Option<CapturedPassOneContext>,
        cold_tables: Option<terminal_check_tables::ColdMachineTablesBlob>,
    }
    enum StreamedMachineOutcome {
        ReferenceError(terminal_semantics::reference_ends::Error),
        Skipped,
        AffineRefusal(MachineId, crate::verdict::affine::AffineRefusal),
        AffineOnly(Vec<crate::verdict::UnestablishedUse>),
        DischargeRefusal {
            refused: Refusal,
            unavailable: Vec<crate::verdict::UnestablishedUse>,
        },
        Checked {
            machine: MachineDischarge,
            verified_obligation_count: Option<u32>,
            seals: Box<[ObligationEvidenceSeal]>,
            facts: Option<checked_program::CheckedSemanticFacts>,
            capture: Option<CapturedPassOneMachine>,
            unavailable: Vec<crate::verdict::UnestablishedUse>,
            prelude_affine: Option<(
                MachineId,
                std::sync::Arc<[(EdgeId, PlaceId)]>,
                minted::ReceivedClaims,
            )>,
            in_process_certificates: usize,
            in_process_reused: bool,
        },
    }
    struct DirectWaveAccumulator {
        machines: Vec<Option<MachineDischarge>>,
        verified_counts: Vec<u32>,
        seals_by_slot: Vec<Box<[ObligationEvidenceSeal]>>,
        total_seals: usize,
        affine_deciding: Option<(usize, crate::verdict::affine::AffineStreamFailure)>,
        unsupported_affine: Vec<(usize, MachineId, Refusal)>,
        discharge_failure: Option<(usize, Refusal)>,
        unavailable: Vec<(usize, Vec<crate::verdict::UnestablishedUse>)>,
        facts: Vec<(usize, checked_program::CheckedSemanticFacts)>,
        prelude_affine: Vec<(
            usize,
            MachineId,
            std::sync::Arc<[(EdgeId, PlaceId)]>,
            minted::ReceivedClaims,
        )>,
        total_in_process_certificates: usize,
        total_in_process_reused: usize,
    }
    impl DirectWaveAccumulator {
        fn new(total_machines: usize) -> Self {
            Self {
                machines: (0..total_machines).map(|_| None).collect(),
                verified_counts: Vec::new(),
                seals_by_slot: Vec::new(),
                total_seals: 0,
                affine_deciding: None,
                unsupported_affine: Vec::new(),
                discharge_failure: None,
                unavailable: Vec::new(),
                facts: Vec::new(),
                prelude_affine: Vec::new(),
                total_in_process_certificates: 0,
                total_in_process_reused: 0,
            }
        }

        fn deposit(
            &mut self,
            slot_index: usize,
            outcome: StreamedMachineOutcome,
            captured: &mut Option<PassOneSnapshots>,
        ) {
            match outcome {
                StreamedMachineOutcome::ReferenceError(_) => {
                    unreachable!("reference error resolved in wave")
                }
                StreamedMachineOutcome::Skipped => {}
                StreamedMachineOutcome::AffineRefusal(machine_id, refused) => match refused {
                    crate::verdict::affine::AffineRefusal::Unsupported(refused) => {
                        self.unsupported_affine
                            .push((slot_index, machine_id, refused));
                    }
                    crate::verdict::affine::AffineRefusal::Refused(refused) => {
                        let mut replaces_best = true;
                        if let Some((best, _)) = &self.affine_deciding {
                            replaces_best = slot_index < *best;
                        }
                        if replaces_best {
                            self.affine_deciding = Some((
                                slot_index,
                                crate::verdict::affine::AffineStreamFailure::Refused(refused),
                            ));
                        }
                    }
                    crate::verdict::affine::AffineRefusal::Decided(verdict) => {
                        let mut replaces_best = true;
                        if let Some((best, _)) = &self.affine_deciding {
                            replaces_best = slot_index < *best;
                        }
                        if replaces_best {
                            self.affine_deciding = Some((
                                slot_index,
                                crate::verdict::affine::AffineStreamFailure::Decided(verdict),
                            ));
                        }
                    }
                },
                StreamedMachineOutcome::AffineOnly(unavailable) => {
                    if !unavailable.is_empty() {
                        self.unavailable.push((slot_index, unavailable));
                    }
                }
                StreamedMachineOutcome::DischargeRefusal {
                    refused,
                    unavailable,
                } => {
                    if !unavailable.is_empty() {
                        self.unavailable.push((slot_index, unavailable));
                    }
                    let mut replaces_best = true;
                    if let Some((best, _)) = &self.discharge_failure {
                        replaces_best = slot_index < *best;
                    }
                    if replaces_best {
                        self.discharge_failure = Some((slot_index, refused));
                    }
                }
                StreamedMachineOutcome::Checked {
                    machine,
                    verified_obligation_count,
                    seals: outcome_seals,
                    facts: machine_facts,
                    capture: machine_capture,
                    unavailable,
                    prelude_affine,
                    in_process_certificates,
                    in_process_reused,
                } => {
                    self.total_in_process_certificates = self
                        .total_in_process_certificates
                        .saturating_add(in_process_certificates);
                    self.total_in_process_reused += usize::from(in_process_reused);
                    if !unavailable.is_empty() {
                        self.unavailable.push((slot_index, unavailable));
                    }
                    if let Some((machine_id, ends, claims)) = prelude_affine {
                        self.prelude_affine
                            .push((slot_index, machine_id, ends, claims));
                    }
                    if let Some(mut captured_machine) = machine_capture
                        && let Some(snapshots) = captured.as_mut()
                    {
                        if let Some(seals) = captured_machine.seals.as_mut() {
                            seals.rehome_on_coordinator();
                        }
                        if let Some(cold_tables) = captured_machine.cold_tables.as_mut() {
                            cold_tables.rehome_on_coordinator();
                        }
                        if let Some(ends_arc) = captured_machine.borrowed_header_ends.as_mut()
                            && !ends_arc.is_empty()
                        {
                            let rehomed = std::sync::Arc::from(&**ends_arc);
                            captured_machine.snapshot.borrowed_header_ends =
                                std::sync::Arc::clone(&rehomed);
                            *ends_arc = rehomed;
                        }
                        let context_handle = captured_machine
                            .pass_one_context
                            .as_ref()
                            .and_then(|ctx| snapshots.context_pool.intern(ctx));
                        let slot = captured_machine.slot;
                        snapshots.slots[slot].machine = Some(captured_machine.snapshot);
                        snapshots.slots[slot].borrowed_header_ends =
                            captured_machine.borrowed_header_ends;
                        snapshots.slots[slot].seals = captured_machine.seals;
                        snapshots.slots[slot].pass_one_context = context_handle;
                        snapshots.slots[slot].cold_tables = captured_machine.cold_tables;
                    }
                    if !outcome_seals.is_empty() {
                        if self.seals_by_slot.is_empty() {
                            self.seals_by_slot =
                                (0..self.machines.len()).map(|_| Box::default()).collect();
                        }
                        self.total_seals += outcome_seals.len();
                        self.seals_by_slot[slot_index] = outcome_seals;
                    }
                    if let Some(extracted) = machine_facts {
                        self.facts.push((slot_index, extracted));
                    }
                    if let Some(count) = verified_obligation_count {
                        if self.verified_counts.is_empty() {
                            self.verified_counts =
                                vec![Discharge::UNCOLLAPSED_VERDICTS; self.machines.len()];
                        }
                        self.verified_counts[slot_index] = count;
                    }
                    self.machines[slot_index] = Some(machine);
                }
            }
        }
    }
    let first_affine_deciding = std::sync::atomic::AtomicU64::new(u64::MAX);
    let first_discharge_failure = std::sync::atomic::AtomicU64::new(u64::MAX);
    let capture_prelude = streamed_affine
        .as_ref()
        .is_some_and(|ctx| ctx.capture_prelude_affine);
    let workers = worker_budget::current_workers();
    let mut table_slots: Vec<Option<(MachineId, &mut MachineTables)>> =
        checking.machines.iter_mut().map(Some).collect();
    let mut direct_wave = DirectWaveAccumulator::new(total_machines);
    // Partition pure-reuse candidates away from active work before ranking so
    // untouched Pass-2 machines (and prelude hits) settle in one flat parallel
    // pass without wave barriers, descriptor eviction, or scratch setup. Any
    // candidate that fails its fail-closed guards re-enters `active_work`.
    let mut pure_reuse_entries: Vec<(
        usize,
        MachineId,
        &mut MachineTables,
        Option<(StreamedMachineOutcome, bool)>,
    )> = Vec::new();
    let mut active_work: Vec<(
        (std::cmp::Reverse<(usize, usize, usize, usize)>, MachineId),
        usize,
    )> = Vec::new();
    for (slot_index, entry) in table_slots.iter_mut().enumerate() {
        let (id, _) = entry.as_ref().expect("populated slot");
        let slot = usize::try_from(id.get() - 1).unwrap_or(usize::MAX);
        let reuse_candidate = prelude_plan.is_some_and(|plan| plan.hit_for_slot(slot).is_some())
            || reuse_ref.is_some_and(|reuse| {
                affected_by_cfg_change
                    .as_ref()
                    .and_then(|flags| flags.get(slot))
                    == Some(&false)
                    && reuse.can_reuse_machine(slot)
            });
        if reuse_candidate {
            let (id, tables) = entry.take().expect("populated slot");
            pure_reuse_entries.push((slot_index, id, tables, None));
        } else {
            let (id, tables) = entry.as_mut().expect("populated slot");
            if !reuse_ref.is_some_and(|reuse| reuse.has_post_affine_reuse_entry(slot))
                && let Some(blob) = reuse_ref.and_then(|reuse| reuse.take_cold_tables(slot))
            {
                tables.restore_cold_tables(&blob).map_err(|_| {
                    crate::verdict::affine::AffineStreamFailure::Refused(refusal(
                        RefusalReason::ForeignIdentity,
                        *id,
                        Construct::Machine,
                        "pass 1 compressed cold machine tables failed decoding",
                    ))
                })?;
            }
            let formed = structures
                .as_ref()
                .and_then(|rows| rows.get(*id))
                .and_then(std::sync::OnceLock::get);
            let weight = machine_batch::machine_weight(tables, formed);
            active_work.push(((weight, *id), slot_index));
        }
    }
    let mut pure_reuse_pass_hits = 0usize;
    if !pure_reuse_entries.is_empty() {
        let resolve_pure_reuse = |(_, id, tables, settled): &mut (
            usize,
            MachineId,
            &mut MachineTables,
            Option<(StreamedMachineOutcome, bool)>,
        )| {
            let id = *id;
            let machine_slot = usize::try_from(id.get() - 1).unwrap_or(usize::MAX);
            let inputs = match inputs.for_machine(id) {
                Ok(inputs) => inputs,
                Err(refused) => {
                    first_discharge_failure
                        .fetch_min(id.get(), std::sync::atomic::Ordering::Relaxed);
                    *settled = Some((
                        StreamedMachineOutcome::DischargeRefusal {
                            refused,
                            unavailable: Vec::new(),
                        },
                        false,
                    ));
                    return;
                }
            };
            if let Some(plan) = prelude_plan
                && let Some(entry) = plan.hit_for_slot(machine_slot)
            {
                if let Some(machine_proofs) = batch
                    .as_ref()
                    .and_then(|batch| batch.machines.get(machine_slot))
                {
                    machine_proofs.mark_pass_reused();
                }
                let (reused_discharge, reused_seals) = entry.discharge_and_seals();
                let _ = release_accepted_machine_tables(
                    tables,
                    retention,
                    !inputs.branches.is_empty(),
                    preserve_lowered_tables,
                    false,
                );
                *settled = Some((
                    StreamedMachineOutcome::Checked {
                        machine: reused_discharge,
                        verified_obligation_count: None,
                        seals: reused_seals.into_boxed_slice(),
                        facts: None,
                        capture: None,
                        unavailable: Vec::new(),
                        prelude_affine: None,
                        in_process_certificates: 0,
                        in_process_reused: false,
                    },
                    false,
                ));
                return;
            }
            let lowered = match terminal_machine(&module.machines, id, id) {
                Ok(lowered) => lowered,
                Err(refused) => {
                    first_discharge_failure
                        .fetch_min(id.get(), std::sync::atomic::Ordering::Relaxed);
                    *settled = Some((
                        StreamedMachineOutcome::DischargeRefusal {
                            refused,
                            unavailable: Vec::new(),
                        },
                        false,
                    ));
                    return;
                }
            };
            if !inputs.requirement
                && let Some(reuse) = reuse_ref
                && reuse.machine_changed(machine_slot) == Some(false)
                && affected_by_cfg_change
                    .as_ref()
                    .and_then(|flags| flags.get(machine_slot).copied())
                    == Some(false)
                && let Some(reuse_slot) = reuse.slots.get(machine_slot)
                && let Ok(mut pending_guard) = reuse_slot.pending.lock()
                && let Some(entry) = pending_guard.entry.as_ref()
            {
                let analyses_match = tables.obligations.len() == entry.snapshot.obligations_len
                    && unreached.formals.is_empty()
                    && unreached.results.is_empty()
                    && unreached.witnesses.is_empty()
                    && entry.snapshot.beyond.is_empty()
                    && entry.snapshot.call_witnesses.is_empty();
                if analyses_match && let Some(reused) = pending_guard.entry.take() {
                    let renames = pending_guard.seal_const_renames.take();
                    if renames.is_none() {
                        let _ = pending_guard.cold_tables.take();
                    }
                    drop(pending_guard);
                    let Some(mut decoded) = reused.seals.into_seals(machine_slot) else {
                        *settled = Some((
                            StreamedMachineOutcome::DischargeRefusal {
                                refused: refusal(
                                    RefusalReason::ForeignIdentity,
                                    id,
                                    Construct::Machine,
                                    "pass 1 compressed obligation seals failed decoding",
                                ),
                                unavailable: Vec::new(),
                            },
                            false,
                        ));
                        return;
                    };
                    if let Some(renames) = renames {
                        let Some(verified_seals) =
                            remap_and_verify_const_seals(id, lowered, tables, decoded, &renames)
                        else {
                            return;
                        };
                        decoded = verified_seals;
                        if let Ok(mut guard) = reuse_slot.pending.lock() {
                            let _ = guard.cold_tables.take();
                        }
                    }
                    if let Some(machine_proofs) = batch
                        .as_ref()
                        .and_then(|batch| batch.machines.get(machine_slot))
                    {
                        machine_proofs.mark_pass_reused();
                    }
                    let _ = release_accepted_machine_tables(
                        tables,
                        retention,
                        !inputs.branches.is_empty(),
                        preserve_lowered_tables,
                        false,
                    );
                    let collapse_verdicts = !capture_prelude
                        && matches!(retention, DischargeRetention::ReleaseProofEvidence { .. });
                    let (discharge, verified_obligation_count) = match reused.discharge {
                        Some(discharge) => (discharge, None),
                        None => {
                            let compact_count = if collapse_verdicts {
                                u32::try_from(tables.obligations.len())
                                    .ok()
                                    .filter(|&count| count != Discharge::UNCOLLAPSED_VERDICTS)
                            } else {
                                None
                            };
                            let verdicts = if compact_count.is_some() {
                                IdTable::default()
                            } else {
                                tables.obligations.map(|_, _| Ok(Discharged::Verified))
                            };
                            (
                                MachineDischarge {
                                    verdicts,
                                    uses: Vec::new(),
                                    windows: Vec::new(),
                                    #[cfg(any(test, feature = "test-support"))]
                                    weakened_joins: Vec::new(),
                                    conflicts: Vec::new(),
                                    counterexamples: Vec::new(),
                                    branch_warnings: branch_warnings::Deferred::default(),
                                    reused_seals: Vec::new(),
                                },
                                compact_count,
                            )
                        }
                    };
                    *settled = Some((
                        StreamedMachineOutcome::Checked {
                            machine: discharge,
                            verified_obligation_count,
                            seals: decoded.into_boxed_slice(),
                            facts: reused.facts,
                            capture: None,
                            unavailable: Vec::new(),
                            prelude_affine: None,
                            in_process_certificates: 0,
                            in_process_reused: false,
                        },
                        true,
                    ));
                }
            }
        };
        let mut pure_reuse_remap = Vec::new();
        let mut pure_reuse_fast = Vec::new();
        if let Some(reuse) = reuse_ref {
            for entry in pure_reuse_entries {
                let slot = usize::try_from(entry.1.get() - 1).unwrap_or(usize::MAX);
                if reuse.has_seal_const_renames(slot) {
                    pure_reuse_remap.push(entry);
                } else {
                    pure_reuse_fast.push(entry);
                }
            }
        } else {
            pure_reuse_fast = pure_reuse_entries;
        }
        if pure_reuse_fast.len() >= 64 && workers > 1 {
            use worker_budget::prelude::*;
            pure_reuse_fast.par_iter_mut().for_each(resolve_pure_reuse);
        } else {
            pure_reuse_fast.iter_mut().for_each(resolve_pure_reuse);
        }
        if pure_reuse_remap.len() >= 2 && workers > 1 {
            // Sort heaviest machines first (LPT by obligation count) and pack into
            // `lane_count` balanced per-worker lanes so Lane 0 always starts with
            // the single heaviest machine and never completes early enough to
            // retract sibling worker offers in `worker_budget::dispatch`.
            pure_reuse_remap.sort_unstable_by_key(|(_, id, tables, _)| {
                (std::cmp::Reverse(tables.obligations.len()), *id)
            });
            let lane_count = workers.min(pure_reuse_remap.len());
            let mut lane_loads = vec![0usize; lane_count];
            let mut lanes: Vec<Vec<_>> = (0..lane_count).map(|_| Vec::new()).collect();
            for entry in pure_reuse_remap.drain(..) {
                let weight = entry.2.obligations.len().max(1);
                let mut lightest_lane = 0usize;
                let mut lightest_load = lane_loads[0];
                for (lane_index, &load) in lane_loads.iter().enumerate().skip(1) {
                    if load < lightest_load {
                        lightest_load = load;
                        lightest_lane = lane_index;
                    }
                }
                lane_loads[lightest_lane] = lane_loads[lightest_lane].saturating_add(weight);
                lanes[lightest_lane].push(entry);
            }
            {
                use worker_budget::prelude::*;
                lanes.par_iter_mut().for_each(|lane| {
                    for entry in lane {
                        resolve_pure_reuse(entry);
                    }
                });
            }
            for lane in lanes {
                pure_reuse_remap.extend(lane);
            }
            pure_reuse_remap.sort_unstable_by_key(|entry| entry.0);
        } else {
            pure_reuse_remap.iter_mut().for_each(resolve_pure_reuse);
        }
        pure_reuse_entries = if pure_reuse_remap.is_empty() {
            pure_reuse_fast
        } else if pure_reuse_fast.is_empty() {
            pure_reuse_remap
        } else {
            let mut merged = Vec::with_capacity(pure_reuse_fast.len() + pure_reuse_remap.len());
            let mut fast_iter = pure_reuse_fast.into_iter().peekable();
            let mut remap_iter = pure_reuse_remap.into_iter().peekable();
            loop {
                match (fast_iter.peek(), remap_iter.peek()) {
                    (Some(fast_entry), Some(remap_entry)) => {
                        if fast_entry.0 <= remap_entry.0 {
                            merged.push(fast_iter.next().expect("peeked fast entry"));
                        } else {
                            merged.push(remap_iter.next().expect("peeked remap entry"));
                        }
                    }
                    (Some(_), None) => {
                        merged.extend(fast_iter);
                        break;
                    }
                    (None, Some(_)) => {
                        merged.extend(remap_iter);
                        break;
                    }
                    (None, None) => break,
                }
            }
            merged
        };
        for (slot_index, machine_id, tables, settled) in pure_reuse_entries {
            if let Some((outcome, counted_pass_hit)) = settled {
                if counted_pass_hit {
                    pure_reuse_pass_hits += 1;
                }
                if let Some(rows) = structures.as_mut()
                    && let Some(cell) = rows.get_mut(machine_id)
                {
                    drop(cell.take());
                }
                if let Some(batch) = batch.as_mut() {
                    batch.release_decoded_inputs(machine_id).map_err(|detail| {
                        crate::verdict::affine::AffineStreamFailure::Refused(refusal(
                            RefusalReason::ForeignIdentity,
                            machine_id,
                            Construct::Machine,
                            detail,
                        ))
                    })?;
                }
                direct_wave.deposit(slot_index, outcome, &mut captured);
            } else {
                let machine_slot = usize::try_from(machine_id.get() - 1).unwrap_or(usize::MAX);
                if let Some(blob) = reuse_ref.and_then(|reuse| reuse.take_cold_tables(machine_slot))
                {
                    tables.restore_cold_tables(&blob).map_err(|_| {
                        crate::verdict::affine::AffineStreamFailure::Refused(refusal(
                            RefusalReason::ForeignIdentity,
                            machine_id,
                            Construct::Machine,
                            "pass 1 compressed cold machine tables failed decoding",
                        ))
                    })?;
                }
                let formed = structures
                    .as_ref()
                    .and_then(|rows| rows.get(machine_id))
                    .and_then(std::sync::OnceLock::get);
                let weight = machine_batch::machine_weight(tables, formed);
                table_slots[slot_index] = Some((machine_id, tables));
                active_work.push(((weight, machine_id), slot_index));
            }
        }
    }
    if !active_work.is_empty() {
        if !active_work.is_sorted_by_key(|row| row.0) {
            active_work.sort_unstable_by_key(|row| row.0);
        }
        let formed = formation::FormedModule::new(module, view.nominal_calls, view.schemas);
        // Observe the same immutable type family used by inference above. The
        // existing module-scoped exclusion graph serves every machine; only this
        // borrowed declaration view is needed beside it for projected paths.
        let empty_contracts = terminal_semantics::inhabitation::TerminalContracts::new(
            module.types.structural_types.iter(),
        );
        let cleanup_catalog = owned_cleanup::Catalog::new(module);
        let carried_referents =
            places::CarriedReferentsTable::new(module.types.structural_types.len());
        let field_overlaps = terminal_psi::OverlappingFields::from_applications(
            &module.layouts.target_layout_applications,
        )
        .map(std::sync::Arc::new);
        let type_clauses = std::sync::Arc::new(places::ModuleTypeClauses::new(
            &module.types.structural_types,
        ));
        let seal_type_index = matches!(
            retention,
            DischargeRetention::ReleaseProofEvidence {
                seal_operations: true,
                ..
            }
        )
        .then(|| {
            terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                &module.types.structural_types,
            )
        });
        let claim_needs_walk: Option<Box<[bool]>> = streamed_affine
            .is_some()
            .then(|| crate::verdict::affine::compute_claim_needs_walk(module));
        let ref_ends_needs_mask: Option<Box<[bool]>> = streamed_affine
            .is_some()
            .then(|| crate::verdict::affine::compute_reference_ends_needs_mask(module));
        let mut lane_scratches: Vec<crate::CheckingScratch> = Vec::new();
        let mut borrowed_storage_summaries =
            terminal_semantics::descriptor_results::ModuleSummaries::borrowed_storage(
                module,
                formed.nominal_calls(),
            );
        let requires_reference_ends = |machine: MachineId| {
            let slot = usize::try_from(machine.get() - 1).unwrap_or(usize::MAX);
            ref_ends_needs_mask
                .as_deref()
                .and_then(|flags| flags.get(slot).copied())
                != Some(false)
                && !prelude_plan.is_some_and(|plan| plan.hit_for_slot(slot).is_some())
                && !reuse_ref.is_some_and(|reuse| {
                    reuse.can_reuse_machine(slot) || reuse.affine_borrow_ends(slot).is_some()
                })
        };
        let active_total = active_work.len();
        if total_machines > 16_384 {
            wave_analyses.evict_descriptor_rows();
            worker_budget::purge_phase_memory();
        }
        let wave_chunks: Vec<
            &[(
                (std::cmp::Reverse<(usize, usize, usize, usize)>, MachineId),
                usize,
            )],
        > = if total_machines > 16_384 {
            large_module_discharge_waves(&active_work)
        } else {
            discharge_waves_for_workers(&active_work, workers).collect()
        };
        let mut processed = 0;
        for (wave_index, wave_chunk) in wave_chunks.into_iter().enumerate() {
            let wave_entries: Vec<_> = wave_chunk
                .iter()
                .map(|&(_, slot)| table_slots[slot].take().expect("each slot taken once"))
                .collect();
            let wave_formed = wave_entries
                .iter()
                .map(|(machine, _)| {
                    structures
                        .as_mut()
                        .and_then(|rows| rows.get_mut(*machine))
                        .and_then(std::sync::OnceLock::take)
                })
                .collect();
            let mut wave_unverified = Vec::new();
            if streamed_affine.is_some() {
                wave_unverified.extend(wave_entries.iter().filter_map(|&(machine, _)| {
                    requires_reference_ends(machine).then_some(machine)
                }));
            }
            let reference_failure = |error: terminal_semantics::reference_ends::Error| {
                // Error path only: ensure deterministic lowest-ID reporting if a
                // lower-ID machine in another wave also fails reference-end analysis.
                let earlier_ids: Vec<_> = module
                    .machines
                    .iter()
                    .map(|machine| machine.id)
                    .filter(|&machine| machine < error.machine && requires_reference_ends(machine))
                    .collect();
                for earlier_wave in earlier_ids.chunks(DISCHARGE_WAVE_MACHINES) {
                    if let Err(earlier_error) =
                        terminal_semantics::reference_ends::candidates_for_machines_in(
                            &wave_analyses,
                            Some(earlier_wave),
                        )
                    {
                        return crate::verdict::affine::AffineStreamFailure::ReferenceEndError(
                            earlier_error,
                        );
                    }
                }
                crate::verdict::affine::AffineStreamFailure::ReferenceEndError(error)
            };
            let wave_reference_ends = if wave_unverified.is_empty() {
                None
            } else {
                let _sub = monitor.phase("check_affine/reference_graph");
                Some(
                    terminal_semantics::reference_ends::CandidateWave::new(
                        &wave_analyses,
                        wave_unverified,
                    )
                    .map_err(reference_failure)?,
                )
            };
            let mut wave_error = None;
            machine_batch::check_wave_with_scratch(
            wave_entries,
            wave_formed,
            &mut lane_scratches,
            activity,
            |id, tables, owned_formed, activity| -> Checked<StreamedMachineOutcome> {
                use std::sync::atomic::Ordering;
                // Even a canceled affine walk owes reference disposition. Candidate
                // errors take precedence, in the same order as a separate wave.
                let requested = if let Some(wave) = wave_reference_ends.as_ref() {
                    let _guard = monitor.machine("reference_ends", id, 0, 0);
                    match wave.for_machine(id) {
                        Ok(requested) => requested,
                        Err(error) => return Ok(StreamedMachineOutcome::ReferenceError(error)),
                    }
                } else {
                    None
                };
                if id.get() > first_affine_deciding.load(Ordering::Relaxed) {
                    drop(owned_formed);
                    return Ok(StreamedMachineOutcome::Skipped);
                }
                activity.scratch.begin_machine();
                let machine_slot = usize::try_from(id.get() - 1).unwrap_or(usize::MAX);
                let inputs = match inputs.for_machine(id) {
                    Ok(inputs) => inputs,
                    Err(refused) => {
                        drop(owned_formed);
                        first_discharge_failure.fetch_min(id.get(), Ordering::Relaxed);
                        return Ok(StreamedMachineOutcome::DischargeRefusal {
                            refused,
                            unavailable: Vec::new(),
                        });
                    }
                };
                // Prelude hit reuses both affine and discharge outputs directly.
                if let Some(plan) = prelude_plan
                    && let Some(entry) = plan.hit_for_slot(machine_slot)
                {
                    if let Some(machine_proofs) = batch
                        .as_ref()
                        .and_then(|batch| batch.machines.get(machine_slot))
                    {
                        machine_proofs.mark_pass_reused();
                    }
                    drop(owned_formed);
                    let (reused_discharge, reused_seals) = entry.discharge_and_seals();
                    let _ = release_accepted_machine_tables(
                        tables,
                        retention,
                        !inputs.branches.is_empty(),
                        preserve_lowered_tables,
                        false,
                    );
                    return Ok(StreamedMachineOutcome::Checked {
                        machine: reused_discharge,
                        verified_obligation_count: None,
                        seals: reused_seals.into_boxed_slice(),
                        facts: None,
                        capture: None,
                        unavailable: Vec::new(),
                        prelude_affine: None,
                        in_process_certificates: 0,
                        in_process_reused: false,
                    });
                }
                let lowered = match terminal_machine(&module.machines, id, id) {
                    Ok(lowered) => lowered,
                    Err(refused) => {
                        drop(owned_formed);
                        first_discharge_failure.fetch_min(id.get(), Ordering::Relaxed);
                        return Ok(StreamedMachineOutcome::DischargeRefusal {
                            refused,
                            unavailable: Vec::new(),
                        });
                    }
                };
                // Pass 2 untouched machines with no transitive CFG/non-scalar edits
                // reuse Pass 1 outputs without running affine or proof discharge.
                let mut full_reuse_mismatched = false;
                if !inputs.requirement
                    && let Some(reuse) = reuse_ref
                    && reuse.machine_changed(machine_slot) == Some(false)
                    && affected_by_cfg_change
                        .as_ref()
                        .and_then(|flags| flags.get(machine_slot).copied())
                        == Some(false)
                    && let Some(reuse_slot) = reuse.slots.get(machine_slot)
                    && let Ok(mut pending_guard) = reuse_slot.pending.lock()
                    && let Some(entry) = pending_guard.entry.as_ref()
                {
                    // Only the empty analysis has no caller/callee inputs to
                    // compare. Recheck if either pass carries inference data.
                    let analyses_match = tables.obligations.len() == entry.snapshot.obligations_len
                        && unreached.formals.is_empty()
                        && unreached.results.is_empty()
                        && unreached.witnesses.is_empty()
                        && entry.snapshot.beyond.is_empty()
                        && entry.snapshot.call_witnesses.is_empty();
                    if analyses_match && let Some(reused) = pending_guard.entry.take() {
                        drop(pending_guard);
                        let Some(decoded) = reused.seals.into_seals(machine_slot) else {
                            return Ok(StreamedMachineOutcome::DischargeRefusal {
                                refused: refusal(
                                    RefusalReason::ForeignIdentity,
                                    id,
                                    Construct::Machine,
                                    "pass 1 compressed obligation seals failed decoding",
                                ),
                                unavailable: Vec::new(),
                            });
                        };
                        if let Some(machine_proofs) = batch
                            .as_ref()
                            .and_then(|batch| batch.machines.get(machine_slot))
                        {
                            machine_proofs.mark_pass_reused();
                        }
                        pass_hits.fetch_add(1, Ordering::Relaxed);
                        drop(owned_formed);
                        let _ = release_accepted_machine_tables(
                            tables,
                            retention,
                            !inputs.branches.is_empty(),
                            preserve_lowered_tables,
                            false,
                        );
                        let collapse_verdicts = !capture_prelude
                            && matches!(retention, DischargeRetention::ReleaseProofEvidence { .. });
                        let (discharge, verified_obligation_count) = match reused.discharge {
                            Some(discharge) => (discharge, None),
                            None => {
                                let compact_count = if collapse_verdicts {
                                    u32::try_from(tables.obligations.len())
                                        .ok()
                                        .filter(|&count| count != Discharge::UNCOLLAPSED_VERDICTS)
                                } else {
                                    None
                                };
                                let verdicts = if compact_count.is_some() {
                                    IdTable::default()
                                } else {
                                    tables.obligations.map(|_, _| Ok(Discharged::Verified))
                                };
                                (
                                    MachineDischarge {
                                        verdicts,
                                        uses: Vec::new(),
                                        windows: Vec::new(),
                                        #[cfg(any(test, feature = "test-support"))]
                                        weakened_joins: Vec::new(),
                                        conflicts: Vec::new(),
                                        counterexamples: Vec::new(),
                                        branch_warnings: branch_warnings::Deferred::default(),
                                        reused_seals: Vec::new(),
                                    },
                                    compact_count,
                                )
                            }
                        };
                        return Ok(StreamedMachineOutcome::Checked {
                            machine: discharge,
                            verified_obligation_count,
                            seals: decoded.into_boxed_slice(),
                            facts: reused.facts,
                            capture: None,
                            unavailable: Vec::new(),
                            prelude_affine: None,
                            in_process_certificates: 0,
                            in_process_reused: false,
                        });
                    }
                    full_reuse_mismatched = true;
                }
                let beyond = unreached.values(lowered, tables);
                let call_witnesses = unreached.call_witnesses(lowered, tables);
                let pass_one_borrow_ends =
                    if streamed_affine.is_some() && !full_reuse_mismatched && !inputs.requirement {
                        reuse_ref.and_then(|reuse| reuse.affine_borrow_ends(machine_slot))
                    } else {
                        None
                    };
                let (requested_candidates, history) = requested.unzip();
                let reference_history = history.flatten();
                let mut local_affine_unavailable = Vec::new();
                let local_affine = if pass_one_borrow_ends.is_some() {
                    None
                } else if let Some(affine_ctx) = streamed_affine.as_ref() {
                    let _affine_guard = monitor.machine("check_affine", id, 0, 0);
                    static EMPTY_CANDIDATES: terminal_semantics::reference_ends::Candidates =
                        terminal_semantics::reference_ends::Candidates::new();
                    let fallback_ends;
                    let candidates = if ref_ends_needs_mask
                        .as_deref()
                        .and_then(|flags| flags.get(machine_slot).copied())
                        == Some(false)
                    {
                        Some(&EMPTY_CANDIDATES)
                    } else {
                        match requested_candidates.as_ref() {
                            Some(found) => Some(found),
                            None => {
                                match terminal_semantics::reference_ends::candidates_for_machines_in(
                                    &wave_analyses,
                                    Some(&[id]),
                                ) {
                                    Ok(table) => {
                                        fallback_ends = table;
                                        fallback_ends.get(id)
                                    }
                                    Err(error) => {
                                        drop(owned_formed);
                                        first_affine_deciding.fetch_min(id.get(), Ordering::Relaxed);
                                        return Ok(StreamedMachineOutcome::AffineRefusal(
                                            id,
                                            crate::verdict::affine::AffineRefusal::Refused(refusal(
                                                crate::verdict::affine::reference_end_refusal_reason(
                                                    error.kind,
                                                ),
                                                error.machine,
                                                Construct::Machine,
                                                &error.detail,
                                            )),
                                        ));
                                    }
                                }
                            }
                        }
                    };
                    let needs_claims = claim_needs_walk
                        .as_deref()
                        .and_then(|flags| flags.get(machine_slot).copied())
                        != Some(false);
                    match crate::verdict::affine::affine_plan(
                        &wave_analyses,
                        id,
                        candidates,
                        reference_history.as_ref(),
                        needs_claims,
                    ) {
                        Ok(mut verified_machine) => {
                            if !verified_machine.unavailable.is_empty() {
                                match crate::verdict::affine::locate_unavailable(
                                    view.sources,
                                    affine_ctx.names,
                                    &wave_analyses,
                                    id,
                                    std::mem::take(&mut verified_machine.unavailable),
                                ) {
                                    Ok(rows) => local_affine_unavailable = rows,
                                    Err(err) => {
                                        drop(owned_formed);
                                        first_affine_deciding
                                            .fetch_min(id.get(), Ordering::Relaxed);
                                        return Ok(StreamedMachineOutcome::AffineRefusal(
                                            id,
                                            crate::verdict::affine::AffineRefusal::Decided(Err(
                                                err,
                                            )),
                                        ));
                                    }
                                }
                            }
                            Some(verified_machine)
                        }
                        Err(refused) => {
                            drop(owned_formed);
                            if refused.decides() {
                                first_affine_deciding.fetch_min(id.get(), Ordering::Relaxed);
                            }
                            return Ok(StreamedMachineOutcome::AffineRefusal(id, refused));
                        }
                    }
                } else {
                    None
                };
                drop(requested_candidates);
                if id.get() > first_discharge_failure.load(Ordering::Relaxed) {
                    drop(owned_formed);
                    drop(local_affine);
                    return Ok(StreamedMachineOutcome::AffineOnly(local_affine_unavailable));
                }
                if inputs.requirement {
                    drop(owned_formed);
                    let prelude_affine = if capture_prelude {
                        local_affine
                            .map(|verified| (id, verified.borrowed_header_ends, verified.claims))
                    } else {
                        drop(local_affine);
                        None
                    };
                    return Ok(StreamedMachineOutcome::Checked {
                        machine: MachineDischarge {
                            verdicts: tables.obligations.map(|obligation, _| {
                                Err(refusal(
                                    RefusalReason::Unsupported,
                                    id,
                                    Construct::Obligation(obligation),
                                    "a requirement's guarantee is proved by each implementation, not here",
                                ))
                            }),
                            uses: Vec::new(),
                            windows: Vec::new(),
                            #[cfg(any(test, feature = "test-support"))]
                            weakened_joins: Vec::new(),
                            conflicts: Vec::new(),
                            counterexamples: Vec::new(),
                            branch_warnings: branch_warnings::Deferred::default(),
                            reused_seals: Vec::new(),
                        },
                        verified_obligation_count: None,
                        seals: Vec::new().into_boxed_slice(),
                        facts: None,
                        capture: None,
                        unavailable: local_affine_unavailable,
                        prelude_affine,
                        in_process_certificates: 0,
                        in_process_reused: false,
                    });
                }
                // Post-affine proof reuse for `affected_only` Pass-2 machines:
                // affine ownership + reference ends just ran fresh above; if
                // `borrowed_header_ends` and direct callee contracts match Pass 1
                // verbatim (and any duplicate-constant seal renames kernel-verify),
                // reuse Pass 1 discharge outputs without running proof search.
                if !inputs.requirement
                    && local_affine_unavailable.is_empty()
                    && let Some(verified) = local_affine.as_ref()
                    && verified.claims.is_ok()
                    && let Some(reuse) = reuse_ref
                    && reuse.machine_changed(machine_slot) == Some(false)
                    && let Some(reuse_slot) = reuse.slots.get(machine_slot)
                    && let Ok(mut pending_guard) = reuse_slot.pending.lock()
                    && let Some(entry) = pending_guard.entry.as_ref()
                {
                    let analyses_match = tables.obligations.len() == entry.snapshot.obligations_len
                        && unreached.formals.is_empty()
                        && unreached.results.is_empty()
                        && unreached.witnesses.is_empty()
                        && entry.snapshot.beyond.is_empty()
                        && entry.snapshot.call_witnesses.is_empty()
                        && verified.borrowed_header_ends.as_ref()
                            == entry.snapshot.borrowed_header_ends.as_ref()
                        && entry.snapshot.callee_contracts_fingerprint.is_some()
                        && entry.snapshot.callee_contracts_fingerprint
                            == compute_callee_contracts_fingerprint(module, lowered, tables);
                    if analyses_match && let Some(reused) = pending_guard.entry.take() {
                        let renames = pending_guard.seal_const_renames.take();
                        if renames.is_none() {
                            let _ = pending_guard.cold_tables.take();
                        }
                        drop(pending_guard);
                        let Some(decoded_raw) = reused.seals.into_seals(machine_slot) else {
                            drop(owned_formed);
                            drop(local_affine);
                            return Ok(StreamedMachineOutcome::DischargeRefusal {
                                refused: refusal(
                                    RefusalReason::ForeignIdentity,
                                    id,
                                    Construct::Machine,
                                    "pass 1 compressed obligation seals failed decoding",
                                ),
                                unavailable: Vec::new(),
                            });
                        };
                        let verified_seals = if let Some(renames) = renames {
                            let updated = remap_and_verify_const_seals(
                                id, lowered, tables, decoded_raw, &renames,
                            );
                            if updated.is_some()
                                && let Ok(mut guard) = reuse_slot.pending.lock()
                            {
                                let _ = guard.cold_tables.take();
                            }
                            updated
                        } else {
                            Some(decoded_raw)
                        };
                        if let Some(decoded) = verified_seals {
                            if let Some(machine_proofs) = batch
                                .as_ref()
                                .and_then(|batch| batch.machines.get(machine_slot))
                            {
                                machine_proofs.mark_pass_reused();
                            }
                            pass_hits.fetch_add(1, Ordering::Relaxed);
                            drop(owned_formed);
                            drop(local_affine);
                            let _ = release_accepted_machine_tables(
                                tables,
                                retention,
                                !inputs.branches.is_empty(),
                                preserve_lowered_tables,
                                false,
                            );
                            let collapse_verdicts = !capture_prelude
                                && matches!(
                                    retention,
                                    DischargeRetention::ReleaseProofEvidence { .. }
                                );
                            let (discharge, verified_obligation_count) = match reused.discharge {
                                Some(discharge) => (discharge, None),
                                None => {
                                    let compact_count = if collapse_verdicts {
                                        u32::try_from(tables.obligations.len())
                                            .ok()
                                            .filter(|&count| count != Discharge::UNCOLLAPSED_VERDICTS)
                                    } else {
                                        None
                                    };
                                    let verdicts = if compact_count.is_some() {
                                        IdTable::default()
                                    } else {
                                        tables.obligations.map(|_, _| Ok(Discharged::Verified))
                                    };
                                    (
                                        MachineDischarge {
                                            verdicts,
                                            uses: Vec::new(),
                                            windows: Vec::new(),
                                            #[cfg(any(test, feature = "test-support"))]
                                            weakened_joins: Vec::new(),
                                            conflicts: Vec::new(),
                                            counterexamples: Vec::new(),
                                            branch_warnings: branch_warnings::Deferred::default(),
                                            reused_seals: Vec::new(),
                                        },
                                        compact_count,
                                    )
                                }
                            };
                            return Ok(StreamedMachineOutcome::Checked {
                                machine: discharge,
                                verified_obligation_count,
                                seals: decoded.into_boxed_slice(),
                                facts: reused.facts,
                                capture: None,
                                unavailable: Vec::new(),
                                prelude_affine: None,
                                in_process_certificates: 0,
                                in_process_reused: false,
                            });
                        }
                    }
                }
                if let Some(blob) = reuse_ref.and_then(|reuse| reuse.take_cold_tables(machine_slot))
                    && tables.restore_cold_tables(&blob).is_err()
                {
                    drop(owned_formed);
                    drop(local_affine);
                    first_discharge_failure.fetch_min(id.get(), Ordering::Relaxed);
                    return Ok(StreamedMachineOutcome::DischargeRefusal {
                        refused: refusal(
                            RefusalReason::ForeignIdentity,
                            id,
                            Construct::Machine,
                            "pass 1 compressed cold machine tables failed decoding",
                        ),
                        unavailable: local_affine_unavailable,
                    });
                }
                let proved = if theorems.is_empty() {
                    &[][..]
                } else {
                    let start = theorems.partition_point(|(machine, _)| *machine < id);
                    let end =
                        start + theorems[start..].partition_point(|(machine, _)| *machine <= id);
                    &theorems[start..end]
                };
                let mut guard =
                    monitor.machine("finish_discharge", id, tables.obligations.len(), 0);
                let captured_snapshot = if capture_snapshots
                    && machine_slot < module.machines.len()
                    && local_affine_unavailable.is_empty()
                    && let Some(verified) = local_affine.as_ref()
                    && verified.claims.is_ok()
                {
                    let ends = std::sync::Arc::clone(&verified.borrowed_header_ends);
                    Some((
                        PassOneMachineSnapshot {
                            obligations_len: tables.obligations.len(),
                            beyond: std::sync::Arc::from(beyond.as_slice()),
                            call_witnesses: std::sync::Arc::from(call_witnesses.as_slice()),
                            borrowed_header_ends: std::sync::Arc::clone(&ends),
                            callee_contracts_fingerprint: compute_callee_contracts_fingerprint(
                                module, lowered, tables,
                            ),
                        },
                        Some(ends),
                    ))
                } else {
                    None
                };
                let allow_nested_parallel = checking_single_machine
                    || (tables.obligations.len() >= machine::MIN_PARALLEL_OPERATIONS
                        && tables.obligations.len() > batch_obligations / 2);
                let batch_proofs = batch
                    .as_ref()
                    .and_then(|plan| plan.machines.get(machine_slot));
                let machine_start = timed.then(std::time::Instant::now);
                let (claims_source, machine_borrow_ends) = if let Some(ends) = pass_one_borrow_ends
                {
                    (minted::MachineClaims::PassOneVerified, Some(ends))
                } else if let Some(verified) = local_affine.as_ref() {
                    let claims_source = if verified.has_claims {
                        minted::MachineClaims::Streamed(&verified.claims)
                    } else {
                        minted::MachineClaims::PassOneVerified
                    };
                    (claims_source, Some(verified.borrowed_header_ends.as_ref()))
                } else {
                    (minted::MachineClaims::Module, None)
                };
                let (pass_one_context_handle, pass_one_seals) = reuse_ref
                    .and_then(|reuse| reuse.slots.get(machine_slot))
                    .and_then(|slot| {
                        let mut pending = slot.pending.lock().ok()?;
                        Some((pending.pass_one_context.take(), pending.pass_one_seals.take()))
                    })
                    .unwrap_or((None, None));
                let pass_one_context = pass_one_context_handle
                    .and_then(|handle| reuse_ref?.context_pool.view(handle));
                let (effective_proofs, local_in_process_proofs) = if reuse_ref.is_some()
                    && !batch_proofs
                        .is_some_and(|machine_proofs| machine_proofs.has_prior_from_pass_one())
                    && let Some(seals) = pass_one_seals.filter(|seals| !seals.is_empty())
                {
                    let stdlib_prior =
                        batch_proofs.and_then(|machine_proofs| machine_proofs.stdlib_prior_clone());
                    let built = std::sync::Arc::new(
                        ledger::MachineProofs::from_pass_one_in_process_seals(
                            machine_slot,
                            seals,
                            stdlib_prior,
                        ),
                    );
                    (Some(std::sync::Arc::clone(&built)), Some(built))
                } else if let Some(machine_proofs) = batch_proofs {
                    (Some(std::sync::Arc::clone(machine_proofs)), None)
                } else {
                    (None, None)
                };
                let summaries = ModuleCheckContext {
                    analyses: &wave_analyses,
                    reference_history: reference_history.as_ref(),
                    borrowed_storage: &borrowed_storage_summaries,
                    cleanup_catalog: &cleanup_catalog,
                    carried_referents: &carried_referents,
                    field_overlaps: &field_overlaps,
                    type_clauses: &type_clauses,
                };
                let discharge_res = machine(
                    effective_proofs.clone(),
                    formed,
                    owned_formed,
                    &inhabitation,
                    id,
                    tables,
                    &beyond,
                    &call_witnesses,
                    inputs.carried.map(|position| &carried[position]),
                    inputs.branches,
                    equality::LawScope {
                        instances: &law_instances,
                        identities: identities.as_ref(),
                    },
                    proved,
                    &empty_contracts,
                    &summaries,
                    claims_source,
                    machine_borrow_ends,
                    retention,
                    allow_nested_parallel,
                    pass_one_context,
                    capture_snapshots,
                    activity,
                    &mut guard,
                );
                drop(reference_history);
                let prelude_affine = if capture_prelude && local_affine_unavailable.is_empty() {
                    local_affine
                        .map(|verified| (id, verified.borrowed_header_ends, verified.claims))
                } else {
                    drop(local_affine);
                    None
                };
                let machine::MachineCheckOutcome {
                    discharge: mut result,
                    captured_context,
                } = match discharge_res {
                    Ok(result) => result,
                    Err(refused) => {
                        first_discharge_failure.fetch_min(id.get(), Ordering::Relaxed);
                        return Ok(StreamedMachineOutcome::DischargeRefusal {
                            refused,
                            unavailable: local_affine_unavailable,
                        });
                    }
                };
                guard.record_final_counts(tables.obligations.len(), tables.knowledge.len());
                guard.set_subphase("seals", tables.knowledge.len());
                let mut machine_seals = Vec::new();
                let mut machine_facts = None;
                let mut verified_obligation_count = None;
                let mut extracted_cold_tables = None;
                if let DischargeRetention::ReleaseProofEvidence {
                    seal_operations,
                    advisories,
                    fact_accounting,
                } = retention
                {
                    let all_ok = result.verdicts.values().all(Result::is_ok)
                        && result.uses.iter().all(|used| used.verdict.is_ok())
                        && result.windows.iter().all(|window| window.verdict.is_ok())
                        && result.conflicts.is_empty();
                    if seal_operations && all_ok {
                        match build_machine_seals(
                            module,
                            seal_type_index
                                .as_ref()
                                .expect("seal type index prepared when sealing operations"),
                            lowered,
                            id,
                            tables,
                            &mut result,
                        ) {
                            Ok(built) => machine_seals = built,
                            Err(refused) => {
                                first_discharge_failure.fetch_min(id.get(), Ordering::Relaxed);
                                return Ok(StreamedMachineOutcome::DischargeRefusal {
                                    refused,
                                    unavailable: local_affine_unavailable,
                                });
                            }
                        }
                    }
                    if fact_accounting.accounts_boundary() && all_ok {
                        machine_facts = Some(semantic_facts::extract_machine_facts(
                            id,
                            lowered,
                            tables,
                            &result,
                            &machine_seals,
                        ));
                    }
                    release_machine_proof_evidence(&mut result);
                    if all_ok {
                        result.uses = Vec::new();
                        result.windows = Vec::new();
                        if !capture_prelude
                            && result
                                .verdicts
                                .values()
                                .all(|verdict| matches!(verdict, Ok(Discharged::Verified)))
                            && let Ok(count) = u32::try_from(result.verdicts.len())
                            && count != Discharge::UNCOLLAPSED_VERDICTS
                        {
                            result.verdicts = IdTable::default();
                            verified_obligation_count = Some(count);
                        }
                        if advisories == crate::AdvisoryRequest::Eager
                            && !inputs.branches.is_empty()
                            && !result.branch_warnings.is_materialized()
                        {
                            let mut advisory_activity = ProofSearchActivity::default();
                            let _ = result.branch_warnings.materialize(
                                lowered,
                                tables,
                                inputs.branches,
                                &mut advisory_activity,
                            );
                        }
                        let compress_cold =
                            preserve_lowered_tables && captured_snapshot.is_some() && !capture_prelude;
                        extracted_cold_tables = release_accepted_machine_tables(
                            tables,
                            retention,
                            !inputs.branches.is_empty(),
                            preserve_lowered_tables,
                            compress_cold,
                        );
                    }
                }
                if let Some(proofs) = batch_proofs {
                    proofs.seal_machine_output();
                }
                let in_process_certificates = local_in_process_proofs
                    .as_ref()
                    .map_or(0, |proofs| proofs.hits());
                let in_process_reused = local_in_process_proofs.as_ref().is_some_and(|proofs| {
                    !proofs.rechecked() && in_process_certificates != 0
                });
                let rechecked = match effective_proofs.as_ref() {
                    Some(machine_proofs) => machine_proofs.rechecked(),
                    None => batch.is_none(),
                };
                if let Some(started) = machine_start
                    && rechecked
                {
                    recheck_ns.fetch_add(
                        u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX),
                        Ordering::Relaxed,
                    );
                }
                let (machine_capture, out_seals) = if let Some((snapshot, ends)) = captured_snapshot
                {
                    if !capture_prelude {
                        let compressed =
                            PassOneMachineSeals::compress(machine_slot, machine_seals);
                        (
                            Some(CapturedPassOneMachine {
                                slot: machine_slot,
                                snapshot,
                                borrowed_header_ends: ends,
                                seals: Some(compressed),
                                pass_one_context: captured_context,
                                cold_tables: extracted_cold_tables,
                            }),
                            Vec::new(),
                        )
                    } else {
                        (
                            Some(CapturedPassOneMachine {
                                slot: machine_slot,
                                snapshot,
                                borrowed_header_ends: ends,
                                seals: None,
                                pass_one_context: captured_context,
                                cold_tables: None,
                            }),
                            machine_seals,
                        )
                    }
                } else {
                    (None, machine_seals)
                };
                Ok(StreamedMachineOutcome::Checked {
                    machine: result,
                    verified_obligation_count,
                    seals: out_seals.into_boxed_slice(),
                    facts: machine_facts,
                    capture: machine_capture,
                    unavailable: local_affine_unavailable,
                    prelude_affine,
                    in_process_certificates,
                    in_process_reused,
                })
            },
            |rank, outcome| {
                if let StreamedMachineOutcome::ReferenceError(error) = outcome {
                    wave_error.get_or_insert(error);
                    return;
                }
                let (_, slot_index) = wave_chunk[rank];
                direct_wave.deposit(slot_index, outcome, &mut captured);
            },
        )
        .map_err(crate::verdict::affine::AffineStreamFailure::Refused)?;
            if let Some(error) = wave_error {
                return Err(reference_failure(error));
            }
            drop(wave_reference_ends);
            if let Some(batch) = batch.as_mut() {
                for &((_, machine), _) in wave_chunk {
                    batch.release_decoded_inputs(machine).map_err(|detail| {
                        crate::verdict::affine::AffineStreamFailure::Refused(refusal(
                            RefusalReason::ForeignIdentity,
                            machine,
                            Construct::Machine,
                            detail,
                        ))
                    })?;
                }
            }
            processed += wave_chunk.len();
            if processed < active_total {
                wave_analyses.evict_descriptor_rows();
                borrowed_storage_summaries.evict_validated_graphs();
                if total_machines > 16_384 {
                    if wave_index <= 2 {
                        lane_scratches.clear();
                    }
                    if wave_index <= 2 || wave_index % 8 == 0 {
                        worker_budget::purge_phase_memory();
                    }
                }
            }
        }
        drop(lane_scratches);
        drop(borrowed_storage_summaries);
    }
    drop(table_slots);
    drop(structures);
    if total_machines > 16_384 {
        wave_analyses.evict_descriptor_rows();
    }
    let reusable_analyses = Some(wave_analyses.into_reusable());
    if total_machines > 16_384 {
        worker_budget::purge_phase_memory();
    }
    if let Some((_, failure)) = direct_wave.affine_deciding {
        return Err(failure);
    }
    if !direct_wave.unsupported_affine.is_empty() {
        direct_wave
            .unsupported_affine
            .sort_unstable_by_key(|(slot, _, _)| *slot);
        let unsupported_affine = direct_wave
            .unsupported_affine
            .into_iter()
            .map(|(_, machine_id, refused)| (machine_id, refused))
            .collect();
        return Err(crate::verdict::affine::AffineStreamFailure::Unsupported(
            unsupported_affine,
        ));
    }
    let mut affine_unestablished: Vec<crate::verdict::UnestablishedUse> = Vec::new();
    if !direct_wave.unavailable.is_empty() {
        direct_wave
            .unavailable
            .sort_unstable_by_key(|(slot, _)| *slot);
        for (_, mut rows) in direct_wave.unavailable {
            affine_unestablished.append(&mut rows);
        }
    }
    if let Some((_, refused)) = direct_wave.discharge_failure {
        return Ok(StreamedDischargeOutcome {
            affine_unestablished,
            discharge: Err(refused),
            prelude_affine: None,
            reusable_analyses: None,
        });
    }
    if let Some(collected) = &mut collected_facts
        && !direct_wave.facts.is_empty()
    {
        direct_wave.facts.sort_unstable_by_key(|(slot, _)| *slot);
        for (_, mut extracted) in direct_wave.facts {
            collected.facts.append(&mut extracted.facts);
            collected.unresolved.append(&mut extracted.unresolved);
        }
        collected.sort_by_machine();
    }
    if direct_wave.total_seals > 0 {
        seals.reserve(direct_wave.total_seals);
        for slot_seals in direct_wave.seals_by_slot {
            if !slot_seals.is_empty() {
                seals.extend(slot_seals.into_vec());
            }
        }
    }
    let mut machines: IdTable<MachineId, MachineDischarge> = IdTable::default();
    for machine in direct_wave.machines.into_iter().flatten() {
        machines.push(machine);
    }
    let verified_obligation_counts = direct_wave.verified_counts.into_boxed_slice();
    let total_in_process_certificates = direct_wave.total_in_process_certificates;
    let total_in_process_reused = direct_wave.total_in_process_reused;
    let pass = if reuse_ref.is_some() { 2 } else { 1 };
    if discharge_start.is_some()
        && let Some(batch) = &batch
    {
        batch.report_stdlib_reuse(pass);
    }
    let (batch_reused, batch_certificates) = batch.map_or((0, 0), ledger::Batch::finish);
    if let Some(started) = discharge_start {
        let total = module.machines.len();
        let reused = (batch_reused
            + pure_reuse_pass_hits
            + pass_hits.into_inner()
            + total_in_process_reused)
            .min(total);
        let rechecked = total.saturating_sub(reused);
        let certificates = batch_certificates.saturating_add(total_in_process_certificates);
        let decision = if reused == 0 { "FULL_RECHECK" } else { "REUSE" };
        eprintln!(
            "[tier6a] reused={reused} rechecked={rechecked} total={total} decision={decision} pass={pass} certificates={certificates} recheck_us={:.3} discharge_us={:.3}",
            recheck_ns.into_inner() as f64 / 1000.0,
            started.elapsed().as_secs_f64() * 1e6
        );
    }
    if let PassOneDischargeReuse::Capture(out) = &mut pass_one_reuse {
        **out = captured;
    }
    let prelude_affine = if capture_prelude && affine_unestablished.is_empty() {
        direct_wave
            .prelude_affine
            .sort_unstable_by_key(|(slot, _, _, _)| *slot);
        let mut prelude_borrow_ends = Vec::new();
        let mut prelude_claims = Vec::with_capacity(direct_wave.prelude_affine.len());
        for (_, machine_id, ends, claims) in direct_wave.prelude_affine {
            if !ends.is_empty() {
                prelude_borrow_ends.push((machine_id, ends));
            }
            prelude_claims.push((machine_id, claims));
        }
        Some(VerifiedAffine {
            borrow_ends: std::sync::Arc::from(prelude_borrow_ends),
            claims: prelude_claims,
        })
    } else {
        None
    };
    Ok(StreamedDischargeOutcome {
        affine_unestablished,
        discharge: Ok(Discharge {
            #[cfg(test)]
            in_process_certificates: total_in_process_certificates,
            machines,
            verified_obligation_counts,
            seals,
            semantic_facts: collected_facts,
        }),
        prelude_affine,
        reusable_analyses,
    })
}

pub(crate) fn publish_rankings(
    module: &mut TerminalModule,
    discharges: &IdTable<MachineId, MachineDischarge>,
) -> Checked<()> {
    for machine in &mut module.machines {
        if machine.ranked_scc.is_none() {
            continue;
        }
        let discharge =
            terminal_check_tables::row(discharges, machine.id, machine.id, Construct::Machine)?;
        rankings::publish_comparisons(machine, discharge)?;
    }
    Ok(())
}

/// `laws` are the laws the mathematical signature proved. A machine of the
/// elaboration that one of them is the theorem of takes that law as the
/// proof of the clause it states (`Discharged::Law`).
pub(crate) fn discharge_inner(
    elaboration: &mut Elaboration,
    carried: &[Carried<'_>],
    laws: &[laws::LawJudgment],
    activity: &mut ProofSearchActivity,
) -> Checked<Discharge> {
    let prepared = prepare_discharge(elaboration, laws, None, activity)?;
    let discharged = elaboration.with_provisional_provider_candidates(|elaboration| {
        finish_discharge(
            ElaborationView {
                module: &elaboration.module,
                sources: &elaboration.sources,
                requirements: &elaboration.requirements,
                nominal_calls: &elaboration.nominal_calls,
                schemas: &elaboration.static_schemas,
            },
            &mut elaboration.tables,
            prepared,
            carried,
            DischargeRetention::RetainAll,
            activity,
            &crate::reports::slow_check::SlowCheckMonitor::disabled(),
        )
    })?;
    publish_rankings(&mut elaboration.module, &discharged.machines)?;
    Ok(discharged)
}

/// Values without a defining operation in this machine that represent results
/// outside integer proof reach (`prove::reach`): formals whose inferred
/// precondition came from an unreached caller argument, and return values of
/// private helpers that return unreached values. Unproved goals depending on
/// them report `Incomplete` instead of rejecting.
///
/// Only inferred conditions propagate this across calls. Written contracts
/// stay the program's own claim: unestablished arrivals or returns fail where
/// the operation occurs, and callers needing more than the contract are rejected.
#[derive(Default)]
pub(crate) struct Unreached {
    pub(crate) formals: IdTable<MachineId, Vec<ValueId>>,
    pub(crate) results: IdTable<MachineId, bool>,
    pub(crate) witnesses: IdTable<MachineId, Vec<prove::ResultWitness>>,
}

impl Unreached {
    /// The unreached values of the machine `lowered`: its marked formals and
    /// the results of its calls of marked helpers.
    pub(crate) fn values(&self, lowered: &TerminalMachine, tables: &MachineTables) -> Vec<ValueId> {
        let mut values = self.formals.get(lowered.id).cloned().unwrap_or_default();
        if self.results.is_empty() {
            return values;
        }
        for call in tables.invocations.values() {
            if let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) =
                call.callee
                && self.results.get(callee) == Some(&true)
                && let InvocationSite::Operation(operation) = call.site
                && let Some(result) = operation_result(lowered, operation)
            {
                values.push(result);
            }
        }
        values
    }

    /// Direct scalar calls inside `lowered` whose callees have proved concrete
    /// `(arguments -> result)` witnesses.
    pub(crate) fn call_witnesses(
        &self,
        lowered: &TerminalMachine,
        tables: &MachineTables,
    ) -> Vec<prove::CallResultWitness> {
        let mut call_result_witnesses = Vec::new();
        if self.witnesses.is_empty() {
            return call_result_witnesses;
        }
        for call in tables.invocations.values() {
            if let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) =
                call.callee
                && let Some(witnesses) = self.witnesses.get(callee)
                && !witnesses.is_empty()
                && let InvocationSite::Operation(operation) = call.site
                && let Some(result) = operation_result(lowered, operation)
            {
                let actuals = crate::scalar_actuals(&call.actuals);
                call_result_witnesses.push(prove::CallResultWitness {
                    result,
                    actuals,
                    witnesses: witnesses.clone(),
                });
            }
        }
        call_result_witnesses
    }
}

pub(crate) fn refusal(
    reason: RefusalReason,
    machine: MachineId,
    concerns: Construct,
    detail: &str,
) -> Refusal {
    Refusal {
        reason,
        site: terminal_check_tables::RefusalSite::Machine(machine, concerns),
        source_span: None,
        detail: Box::from(detail),
        obligation: None,
    }
}

pub(crate) fn terminal_machine(
    machines: &[TerminalMachine],
    id: MachineId,
    from: MachineId,
) -> Checked<&TerminalMachine> {
    usize::try_from(id.get() - 1)
        .ok()
        .and_then(|position| machines.get(position))
        .filter(|machine| machine.id == id)
        .ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                from,
                Construct::Machine,
                "machine is not at its position in the module",
            )
        })
}

#[cfg(test)]
mod sf1e_context_pool_tests {
    use super::*;
    use semantic_vocabulary::{BooleanWidth, ScalarType, StructuralPlaceKind};
    use terminal_check_tables::values::{RigidType, ValueOrigin, ValueRow};

    fn test_machine_with_values(
        scalars: &[ScalarType],
        rigid_slot: Option<usize>,
        places: &[(u64, StructuralPlaceKind)],
    ) -> (TerminalMachine, MachineTables) {
        let mut lowered = crate::test_pipeline::lower_entry_with_core("machine entry() {}")
            .module
            .machines
            .into_iter()
            .next()
            .expect("entry machine");
        lowered.structural_places = places
            .iter()
            .map(
                |&(place_raw, kind)| terminal_psi::StructuralPlaceDeclaration {
                    id: PlaceId::new(place_raw).unwrap(),
                    kind,
                },
            )
            .collect();
        let mut tables = MachineTables::default();
        for (index, &scalar_type) in scalars.iter().enumerate() {
            tables.values.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter {
                    position: index as u32,
                },
                rigid: (rigid_slot == Some(index)).then_some(RigidType(0)),
            });
        }
        (lowered, tables)
    }

    #[test]
    fn context_pool_deduplicates_identical_contexts_and_rejects_mismatches() {
        let byte_bool = ScalarType::BooleanBits(BooleanWidth::BYTE);
        let wide_bool = ScalarType::BooleanBits(BooleanWidth::new(16).unwrap());
        let param_zero = StructuralPlaceKind::Parameter { position: 0 };
        let result_kind = StructuralPlaceKind::Result;
        let (machine_a, tables_a) = test_machine_with_values(
            &[byte_bool, byte_bool],
            None,
            &[(1, param_zero), (2, result_kind)],
        );
        let (machine_b, tables_b) = test_machine_with_values(
            &[byte_bool, byte_bool],
            None,
            &[(2, result_kind), (1, param_zero)],
        );
        let (machine_diff_scalar, tables_diff_scalar) = test_machine_with_values(
            &[byte_bool, wide_bool],
            None,
            &[(1, param_zero), (2, result_kind)],
        );
        let (machine_diff_place, tables_diff_place) = test_machine_with_values(
            &[byte_bool, byte_bool],
            None,
            &[(1, param_zero), (3, result_kind)],
        );
        let (machine_sparse, tables_sparse) = test_machine_with_values(
            &[byte_bool, byte_bool, byte_bool],
            Some(1),
            &[(1, param_zero)],
        );

        let mut pool = PassOneContextPool::default();
        let handle_a = pool
            .intern(&CapturedPassOneContext::from_machine(&machine_a, &tables_a))
            .expect("dense context interns");
        let handle_b = pool
            .intern(&CapturedPassOneContext::from_machine(&machine_b, &tables_b))
            .expect("normalized identical context deduplicates");
        assert_eq!(handle_a, handle_b);
        assert_eq!(pool.unique_entries(), 1);

        let handle_sparse = pool
            .intern(&CapturedPassOneContext::from_machine(
                &machine_sparse,
                &tables_sparse,
            ))
            .expect("sparse rigid context interns");
        assert_ne!(handle_a, handle_sparse);
        assert_eq!(pool.unique_entries(), 2);

        let frozen = pool.into_frozen();
        let view_a = frozen.view(handle_a).expect("dense view");
        assert!(view_a.matches_live(&machine_a, &tables_a));
        assert!(view_a.matches_live(&machine_b, &tables_b));
        assert!(!view_a.matches_live(&machine_diff_scalar, &tables_diff_scalar));
        assert!(!view_a.matches_live(&machine_diff_place, &tables_diff_place));
        assert!(!view_a.matches_live(&machine_sparse, &tables_sparse));

        let view_sparse = frozen.view(handle_sparse).expect("sparse view");
        assert!(view_sparse.matches_live(&machine_sparse, &tables_sparse));
        assert!(!view_sparse.matches_live(&machine_a, &tables_a));
    }
}
