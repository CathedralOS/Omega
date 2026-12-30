// Forms concrete proof goals for each obligation kind, dispatches identity and storage/case checks, and caches verified join arrivals.

use super::knowledge_index::{
    KnowledgeIndex, NarrowedKnowledge, SharedKnowledgeIndex, search_proof_evidence,
    search_proof_evidence_compact_fast_path_status, search_proof_evidence_full_budget,
    search_proof_evidence_full_budget_status, search_proof_evidence_speculative_status,
    search_proof_evidence_with_witnesses,
};
use super::substitution::{CollectionContractBindings, at_call_actuals, substitute_goal};
use super::verification::{
    Hypotheses, PendingBatchProof, prepare_pending_batch_proof, remap_proof_into_union_fresh,
    verify_compacted, verify_compacted_only, verify_indexed, verify_indexed_with_premises,
};
use super::{Discharged, Evidence, refusal};
use crate::ProofSearchActivity;
use crate::calls::call_contracts;
use crate::control_flow::{graph::Graph, joins, rankings};
use crate::effects::crashes;
use crate::proofs::{prove, theorems};
use crate::storage::places;
use arena::{IdTable, NumericId};
use proof_admission::{AcceptedFact, ProofEvidenceEnvelope};
use semantic_vocabulary::{
    ClauseIdentity, MachineId, ObligationId, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::{
    Checked, Construct, MachineTables, ProgramPoint, Refusal, RefusalReason, UnprovedCause,
};
use terminal_psi::{TerminalMachine, TerminalModule};
use terminal_semantics::plain_affine::IndexSelector;

/// Shared module, machine, storage, and table context for building obligation goals.
pub(crate) struct GoalBuildContext<'a, 'b> {
    pub(crate) module: &'b TerminalModule,
    pub(crate) lowered: &'b TerminalMachine,
    pub(crate) storage: &'b places::Storage<'a>,
    pub(crate) references: &'b mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    pub(crate) id: MachineId,
    pub(crate) tables: &'b MachineTables,
    pub(crate) types: &'b IdTable<ValueId, ScalarType>,
    pub(crate) ranking_bindings: &'b rankings::Bindings,
    pub(crate) join_predicates: Option<&'b joins::BlockPredicates<'b>>,
}

/// Evidence needed by the current judgment.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum EvidenceMode {
    /// Proof evidence is discarded after verification (`Discharged::Verified`).
    None,
    /// `OperationSafety` obligation sealed under `ReleaseProofEvidence { seal_operations: true, fact_accounting: Disabled }`.
    OperationSafety,
    /// Terminal `CollectionRequirement` obligation sealed under `ReleaseProofEvidence { seal_operations: true, fact_accounting: Disabled }`.
    CollectionRequirement,
    /// Must retain full `Evidence` (`RetainAll` or `AccountPublicationBoundary`).
    Retained,
}

struct VerifiedGoalEntry {
    goal: Proposition,
    premises: super::HashedPremises,
    from_pass_one: bool,
    /// When `Some`, this entry was alpha-remapped from a Pass 1 verified scalar
    /// judgment using an untrusted optimization hint; lookup MUST verify every
    /// `(old_value, new_value, expected_scalar_type)` against Pass 2's live
    /// `tables.values` (non-rigid, identical `ScalarType`) and verify every
    /// remapped premise live & dominating at `point`.
    required_type_checks: Option<Box<[(ValueId, ValueId, ScalarType)]>>,
}

#[derive(Default)]
struct VerifiedGoalShard {
    entries: arena::InlineProbeTable<VerifiedGoalEntry>,
    pass_one_hits: usize,
}

// Separate shard selection from the low bits used for table probes.
const VERIFIED_GOAL_SHARDS: usize = 8;

fn goal_shard(hash: u64) -> usize {
    (hash >> (u64::BITS - VERIFIED_GOAL_SHARDS.ilog2())) as usize
}

/// Per-machine cache of kernel-verified `(goal, used_assumptions, used_axioms)`
/// judgments sharing the machine's single immutable `PropositionContext`.
/// Used only for `EvidenceMode::None` / `ArrivalDisposition::VerifyOnly` calls
/// where every cited assumption and axiom is resolved in full against the
/// query point's live dominating rows.
pub(crate) struct VerifiedGoalTable {
    proofs: Option<std::sync::Arc<super::ledger::MachineProofs>>,
    pass_one_context_identical: bool,
    pass_one_seed: Option<super::CompressedPassOneVerifiedGoals>,
    shards: std::sync::OnceLock<Box<[std::sync::Mutex<VerifiedGoalShard>; VERIFIED_GOAL_SHARDS]>>,
}

impl Default for VerifiedGoalTable {
    fn default() -> Self {
        Self {
            proofs: None,
            pass_one_context_identical: false,
            pass_one_seed: None,
            shards: std::sync::OnceLock::new(),
        }
    }
}

impl VerifiedGoalTable {
    pub(super) fn new(
        proofs: Option<std::sync::Arc<super::ledger::MachineProofs>>,
        pass_one_context_identical: bool,
        pass_one_seed: Option<super::CompressedPassOneVerifiedGoals>,
    ) -> Self {
        Self {
            proofs,
            pass_one_context_identical,
            pass_one_seed,
            shards: std::sync::OnceLock::new(),
        }
    }

    #[inline]
    pub(crate) fn pass_one_context_identical(&self) -> bool {
        self.pass_one_context_identical
    }

    #[inline]
    pub(super) fn opt_hints(&self) -> Option<&super::verification::PassOneOptHints> {
        self.proofs
            .as_deref()
            .and_then(super::ledger::MachineProofs::opt_hints)
    }

    fn shards_for_lookup(
        &self,
    ) -> Option<&[std::sync::Mutex<VerifiedGoalShard>; VERIFIED_GOAL_SHARDS]> {
        if let Some(shards) = self.shards.get() {
            return Some(shards.as_ref());
        }
        if self.pass_one_seed.is_some() {
            return Some(self.init_shards());
        }
        None
    }

    fn init_shards(&self) -> &[std::sync::Mutex<VerifiedGoalShard>; VERIFIED_GOAL_SHARDS] {
        self.shards
            .get_or_init(|| {
                let mut unboxed_shards: [VerifiedGoalShard; VERIFIED_GOAL_SHARDS] =
                    std::array::from_fn(|_| VerifiedGoalShard::default());
                let value_substitutions = if self.pass_one_context_identical {
                    self.opt_hints()
                        .map_or(&[][..], |hints| &hints.value_substitutions)
                } else {
                    &[][..]
                };
                if let Some(seed) = self.pass_one_seed.as_ref()
                    && let Some(entries) = seed.decode()
                {
                    for (goal, assumptions, axioms) in entries {
                        let remapped_entry = if !value_substitutions.is_empty()
                            && super::knowledge_index::extra_observation_axioms(&goal).is_empty()
                            && (goal.any_value_id(|id| {
                                super::verification::lookup_value_substitution(
                                    value_substitutions,
                                    id,
                                )
                                .is_some()
                            }) || assumptions.iter().chain(&axioms).any(|prop| {
                                prop.any_value_id(|id| {
                                    super::verification::lookup_value_substitution(
                                        value_substitutions,
                                        id,
                                    )
                                    .is_some()
                                })
                            })) {
                            let mut checks = Vec::new();
                            let mapped_goal =
                                super::verification::remap_scalar_proposition_collecting_types(
                                    &goal,
                                    value_substitutions,
                                    &mut checks,
                                );
                            let mapped_assumptions = assumptions
                                .iter()
                                .map(|prop| {
                                    super::verification::remap_scalar_proposition_collecting_types(
                                        prop,
                                        value_substitutions,
                                        &mut checks,
                                    )
                                })
                                .collect::<Option<Vec<_>>>();
                            let mapped_axioms = axioms
                                .iter()
                                .map(|prop| {
                                    super::verification::remap_scalar_proposition_collecting_types(
                                        prop,
                                        value_substitutions,
                                        &mut checks,
                                    )
                                })
                                .collect::<Option<Vec<_>>>();
                            match (mapped_goal, mapped_assumptions, mapped_axioms) {
                                (Some(new_goal), Some(new_assumptions), Some(new_axioms))
                                    if !checks.is_empty()
                                        && super::knowledge_index::extra_observation_axioms(
                                            &new_goal,
                                        )
                                        .is_empty() =>
                                {
                                    Some((
                                        new_goal,
                                        super::HashedPremises::new(new_assumptions, new_axioms),
                                        checks.into_boxed_slice(),
                                    ))
                                }
                                _ => None,
                            }
                        } else {
                            None
                        };
                        let premises = super::HashedPremises::new(assumptions, axioms);
                        let goal_hash = Self::hash_prop(&goal);
                        let shard = &mut unboxed_shards[goal_shard(goal_hash)];
                        if !shard.entries.contains(goal_hash, |existing| {
                            existing.required_type_checks.is_none()
                                && existing.goal == goal
                                && existing.premises.assumptions() == premises.assumptions()
                                && existing.premises.axioms() == premises.axioms()
                        }) {
                            shard.entries.push_unchecked(
                                goal_hash,
                                VerifiedGoalEntry {
                                    goal,
                                    premises,
                                    from_pass_one: true,
                                    required_type_checks: None,
                                },
                            );
                        }
                        if let Some((new_goal, new_premises, checks)) = remapped_entry {
                            let new_hash = Self::hash_prop(&new_goal);
                            let target_shard = &mut unboxed_shards[goal_shard(new_hash)];
                            if !target_shard.entries.contains(new_hash, |existing| {
                                existing.goal == new_goal
                                    && existing.premises.assumptions() == new_premises.assumptions()
                                    && existing.premises.axioms() == new_premises.axioms()
                            }) {
                                target_shard.entries.push_unchecked(
                                    new_hash,
                                    VerifiedGoalEntry {
                                        goal: new_goal,
                                        premises: new_premises,
                                        from_pass_one: true,
                                        required_type_checks: Some(checks),
                                    },
                                );
                            }
                        }
                    }
                }
                Box::new(unboxed_shards.map(std::sync::Mutex::new))
            })
            .as_ref()
    }

    pub(super) fn snapshot_compressed(&mut self) -> Option<super::CompressedPassOneVerifiedGoals> {
        let shards = self.shards.get_mut()?;
        let shard_refs: Vec<&VerifiedGoalShard> = shards
            .iter_mut()
            .filter_map(|shard| shard.get_mut().ok().map(|inner| &*inner))
            .collect();
        let total: usize = shard_refs.iter().map(|shard| shard.entries.len()).sum();
        if total == 0 {
            return None;
        }
        let mut entries: Vec<(&Proposition, &[Proposition], &[Proposition])> =
            Vec::with_capacity(total);
        for shard in &shard_refs {
            for entry in shard.entries.as_slice() {
                if entry.required_type_checks.is_some() {
                    continue;
                }
                entries.push((
                    &entry.goal,
                    entry.premises.assumptions(),
                    entry.premises.axioms(),
                ));
            }
        }
        super::CompressedPassOneVerifiedGoals::compress(&entries)
    }

    pub(super) fn pass_one_hits(&mut self) -> usize {
        let Some(shards) = self.shards.get_mut() else {
            return 0;
        };
        shards
            .iter_mut()
            .filter_map(|shard| shard.get_mut().ok())
            .map(|shard| shard.pass_one_hits)
            .sum()
    }

    pub(crate) fn records_output(&self) -> bool {
        self.proofs().is_some_and(|ledger| ledger.records_output())
    }
    pub(super) fn proofs(&self) -> Option<&std::sync::Arc<super::ledger::MachineProofs>> {
        self.proofs.as_ref()
    }

    #[inline]
    fn hash_prop(proposition: &Proposition) -> u64 {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(proposition)
    }

    /// Direct O(|cited_premises|) dominating-row lookup without materializing a
    /// cone or full hypothesis table first, also returning the matched dominating
    /// `KnowledgeId` rows so callers can track exact wave-invalidation dependencies.
    pub(crate) fn lookup_direct_with_rows(
        &self,
        knowledge: &SharedKnowledgeIndex,
        graph: &Graph,
        tables: &MachineTables,
        point: ProgramPoint,
        goal: &Proposition,
        need_premises: bool,
    ) -> Option<(
        Vec<terminal_check_tables::KnowledgeId>,
        Option<(Vec<Proposition>, Vec<Proposition>)>,
    )> {
        if !knowledge.can_verify_hint_directly(graph) {
            return None;
        }
        let shards = self.shards_for_lookup()?;
        let goal_hash = Self::hash_prop(goal);
        let shard = &shards[goal_shard(goal_hash)];
        let Ok(mut shard_guard) = shard.lock() else {
            return None;
        };
        let mut matched_rows: Option<Vec<terminal_check_tables::KnowledgeId>> = None;
        let matched_from_pass_one: bool;
        let premises = {
            let entry = shard_guard.entries.get(goal_hash, |entry| {
                if &entry.goal != goal {
                    return false;
                }
                if let Some(checks) = entry.required_type_checks.as_deref() {
                    let types_ok = checks.iter().all(|&(old_value, new_value, expected_type)| {
                        tables.values.get(old_value).is_some_and(|row| {
                            row.rigid.is_none() && row.scalar_type == expected_type
                        }) && tables.values.get(new_value).is_some_and(|row| {
                            row.rigid.is_none() && row.scalar_type == expected_type
                        })
                    });
                    if !types_ok
                        || !super::knowledge_index::extra_observation_axioms(goal).is_empty()
                    {
                        return false;
                    }
                }
                if let Ok(Some(selected)) = knowledge.verify_hint_directly(
                    graph,
                    tables,
                    point,
                    entry.premises.assumptions(),
                    entry.premises.assumption_hashes(),
                    entry.premises.axioms(),
                    entry.premises.axiom_hashes(),
                ) {
                    matched_rows = Some(selected.assumption_rows);
                    true
                } else {
                    false
                }
            })?;
            matched_from_pass_one = entry.from_pass_one;
            need_premises.then(|| {
                (
                    entry.premises.assumptions().to_vec(),
                    entry.premises.axioms().to_vec(),
                )
            })
        };
        if matched_from_pass_one {
            shard_guard.pass_one_hits += 1;
        }
        let rows = matched_rows.unwrap_or_default();
        Some((rows, premises))
    }

    /// O(1) lookup for a premise-free verified goal (valid at any program point
    /// regardless of whether direct dominance hints are available).
    pub(crate) fn contains_empty(&self, goal: &Proposition) -> bool {
        let Some(shards) = self.shards_for_lookup() else {
            return false;
        };
        let goal_hash = Self::hash_prop(goal);
        let Ok(mut shard_guard) = shards[goal_shard(goal_hash)].lock() else {
            return false;
        };
        let matched = shard_guard
            .entries
            .get(goal_hash, |entry| {
                entry.required_type_checks.is_none()
                    && &entry.goal == goal
                    && entry.premises.assumptions().is_empty()
                    && entry.premises.axioms().is_empty()
            })
            .map(|entry| entry.from_pass_one);
        if let Some(from_pass_one) = matched {
            if from_pass_one {
                shard_guard.pass_one_hits += 1;
            }
            return true;
        }
        false
    }

    /// Direct O(|cited_premises|) dominating-row lookup without materializing a
    /// cone or full hypothesis table first.
    pub(crate) fn lookup_direct(
        &self,
        knowledge: &SharedKnowledgeIndex,
        graph: &Graph,
        tables: &MachineTables,
        point: ProgramPoint,
        goal: &Proposition,
        need_premises: bool,
    ) -> Option<Option<(Vec<Proposition>, Vec<Proposition>)>> {
        self.lookup_direct_with_rows(knowledge, graph, tables, point, goal, need_premises)
            .map(|(_, premises)| premises)
    }

    pub(crate) fn lookup<Axiom: std::borrow::Borrow<Proposition>>(
        &self,
        knowledge: &SharedKnowledgeIndex,
        goal: &Proposition,
        hypotheses: &Hypotheses<&Proposition, Axiom>,
        need_premises: bool,
    ) -> Option<Option<super::HashedPremises>> {
        self.lookup_with_optional_index(Some(knowledge), goal, hypotheses, need_premises)
    }

    fn lookup_with_optional_index<Axiom: std::borrow::Borrow<Proposition>>(
        &self,
        knowledge: Option<&SharedKnowledgeIndex>,
        goal: &Proposition,
        hypotheses: &Hypotheses<&Proposition, Axiom>,
        need_premises: bool,
    ) -> Option<Option<super::HashedPremises>> {
        let shards = self.shards_for_lookup()?;
        let goal_hash = Self::hash_prop(goal);
        let shard = &shards[goal_shard(goal_hash)];
        let Ok(mut shard_guard) = shard.lock() else {
            return None;
        };
        // All candidate proofs of this goal see the same live rows. Build at
        // most one index per role, even when earlier candidates fail to match.
        let mut assumptions = HypothesisRows::new(
            knowledge,
            &hypotheses.assumptions,
            &hypotheses.assumption_rows,
            false,
        )?;
        let mut axioms =
            HypothesisRows::new(knowledge, &hypotheses.axioms, &hypotheses.axiom_rows, false)?;
        let matched_from_pass_one: bool;
        let premises = {
            let entry = shard_guard.entries.get(goal_hash, |entry| {
                entry.required_type_checks.is_none()
                    && &entry.goal == goal
                    && assumptions
                        .resolve_hashed(
                            entry.premises.assumptions(),
                            entry.premises.assumption_hashes(),
                            false,
                        )
                        .is_some()
                    && axioms
                        .resolve_hashed(
                            entry.premises.axioms(),
                            entry.premises.axiom_hashes(),
                            false,
                        )
                        .is_some()
            })?;
            matched_from_pass_one = entry.from_pass_one;
            need_premises.then(|| entry.premises.clone())
        };
        if matched_from_pass_one {
            shard_guard.pass_one_hits += 1;
        }
        Some(premises)
    }

    pub(crate) fn insert(
        &self,
        goal: Proposition,
        used_assumptions: Vec<Proposition>,
        used_axioms: Vec<Proposition>,
    ) {
        self.insert_compacted(
            goal,
            super::HashedPremises::new(used_assumptions, used_axioms),
        );
    }

    fn insert_compacted(&self, goal: Proposition, premises: super::HashedPremises) {
        let goal_hash = Self::hash_prop(&goal);
        let shard = &self.init_shards()[goal_shard(goal_hash)];
        let Ok(mut shard_guard) = shard.lock() else {
            return;
        };
        // Several proofs of the same goal may require different dominating
        // facts. Index every alternative and compare the exact premises.
        if shard_guard.entries.contains(goal_hash, |existing| {
            existing.required_type_checks.is_none()
                && existing.goal == goal
                && existing.premises.assumptions() == premises.assumptions()
                && existing.premises.axioms() == premises.axioms()
        }) {
            return;
        }
        shard_guard.entries.push_unchecked(
            goal_hash,
            VerifiedGoalEntry {
                goal,
                premises,
                from_pass_one: false,
                required_type_checks: None,
            },
        );
    }
}

/// Shared machine facts, CFG, knowledge index, and proof-search activity for goal discharge.
pub(crate) struct DecisionContext<'a, 'b> {
    pub(crate) context: &'a PropositionContext,
    pub(crate) graph: &'a Graph,
    pub(crate) tables: &'a MachineTables,
    pub(crate) knowledge: &'b mut KnowledgeIndex,
    pub(crate) id: MachineId,
    pub(crate) activity: &'b mut ProofSearchActivity,
    pub(crate) verified_goals: Option<&'a VerifiedGoalTable>,
}

/// One obligation goal to discharge at a program point, with its unreached-value set.
pub(crate) struct ObligationTarget<'a> {
    pub(crate) obligation: ObligationId,
    pub(crate) point: ProgramPoint,
    pub(crate) goal: Proposition,
    pub(crate) unreached: &'a [ValueId],
}

/// Shared verified-arrival table slot and diagnostic policy for join-arrival discharge.
pub(crate) struct ArrivalSlot<'a> {
    pub(crate) verified_arrivals: &'a [std::sync::Mutex<Option<VerifiedArrivalEvidence>>],
    pub(crate) slot: usize,
    pub(crate) disposition: ArrivalDisposition,
    pub(crate) diagnose: bool,
    pub(crate) pass_one_arrivals: Option<&'a super::PassOneJoinWitness>,
    pub(crate) capture_certificate: Option<&'a mut Option<super::PassOneArrivalCertificate>>,
    pub(crate) capture_used_rows: Option<&'a mut Option<Box<[terminal_check_tables::KnowledgeId]>>>,
    pub(crate) defer_verify: bool,
    pub(crate) edge_not_absurd: Option<&'a mut places::InlineBitset>,
    pub(crate) disjunct_hint: Option<usize>,
}

/// Builds the concrete proof goal for one obligation in this machine.
pub(crate) fn goal(
    build_context: &mut GoalBuildContext<'_, '_>,
    obligation: ObligationId,
    kind: &ObligationKind,
) -> Checked<Proposition> {
    let goal = stated_goal(build_context, obligation, kind)?;
    concrete(
        build_context.tables,
        build_context.id,
        Construct::Obligation(obligation),
        &goal,
    )?;
    Ok(goal)
}

pub(crate) fn unproved_conservation(
    machine: MachineId,
    obligation: ObligationId,
    detail: &str,
) -> Refusal {
    refusal(
        RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
        machine,
        Construct::Obligation(obligation),
        detail,
    )
}

/// Refuses any proposition that mentions a value of a rigid type parameter.
///
/// Generic check forms give those values a stand-in type (`RigidType::DECLARED_AS`),
/// so no proof rule may inspect them. Both `goal` and `hypotheses` enforce this.
pub(super) fn concrete(
    tables: &MachineTables,
    id: MachineId,
    concerns: Construct,
    proposition: &Proposition,
) -> Checked<()> {
    let rigid = proposition.any_value_id(|value| {
        tables
            .values
            .get(value)
            .is_some_and(|row| row.rigid.is_some())
    });
    if rigid {
        return Err(refusal(
            RefusalReason::Unsupported,
            id,
            concerns,
            "a proposition names a value of a type parameter",
        ));
    }
    Ok(())
}

/// True if `clause` directly implies `target` by equality or conjunction
/// elimination (including `Truth`), matching `discharge::project_proof`.
pub(crate) fn contract_covers_goal(clause: &Proposition, target: &Proposition) -> bool {
    if clause == target || *target == Proposition::Truth {
        return true;
    }
    if let Proposition::Conjunction(parts) = clause
        && parts.iter().any(|part| contract_covers_goal(part, target))
    {
        return true;
    }
    if let Proposition::Conjunction(needed) = target {
        return needed.iter().all(|part| contract_covers_goal(clause, part));
    }
    false
}

pub(crate) fn stated_goal(
    build_context: &mut GoalBuildContext<'_, '_>,
    obligation: ObligationId,
    kind: &ObligationKind,
) -> Checked<Proposition> {
    let GoalBuildContext {
        module,
        lowered,
        storage,
        references,
        id,
        tables,
        types,
        ranking_bindings,
        join_predicates,
    } = build_context;
    let (module, lowered, storage, id, tables, types, ranking_bindings) = (
        *module,
        *lowered,
        *storage,
        *id,
        *tables,
        *types,
        *ranking_bindings,
    );
    let concerns = Construct::Obligation(obligation);
    match *kind {
        ObligationKind::IntegerWidthPositive { parameter } => {
            let integer = semantic_vocabulary::IntegerType::new(
                semantic_vocabulary::IntegerSign::Unsigned,
                64,
            )
            .expect("u64 is a supported carrier");
            Ok(Proposition::LessThan(
                ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(0))
                    .expect("zero is a u64 value"),
                ScalarTerm::value(parameter, ScalarType::Integer(integer)),
            ))
        }
        ObligationKind::RecordIndexCompatibility { index } => {
            let goal = tables
                .record_index_equalities
                .get(index as usize)
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "record index compatibility obligation lost its proposition",
                    )
                })?;
            if !matches!(
                goal,
                Proposition::Equal(..) | Proposition::DeclarationIdentity(..)
            ) {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "internal compiler error: record index compatibility check is not an equality proposition",
                ));
            }
            Ok(goal.clone())
        }
        ObligationKind::OperationSafety { site } => storage.safety_goal(site, obligation, types),
        ObligationKind::AssemblyInstructionContract { site, check } => {
            super::assembly_obligations::goal(
                lowered,
                (storage, references),
                id,
                obligation,
                site,
                check,
                tables,
            )
        }
        ObligationKind::CollectionRequirement { contract, clause } => {
            let row =
                terminal_check_tables::row(&tables.collection_contracts, contract, id, concerns)?;
            let canonical_bound =
                storage.collection_contract_canonical_goal(row, types, concerns)?;
            let raw_clause = usize::try_from(clause)
                .ok()
                .and_then(|clause| row.requires.get(clause))
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "collection operation contract has no such requires clause",
                    )
                })?;
            let mut bindings = CollectionContractBindings {
                contract: row,
                tables,
            };
            let goal = substitute_goal(raw_clause, &mut bindings)
                .map_err(|unbound| unbound.refusal(id, concerns))?;
            if row.terminal_obligation == Some(obligation) {
                let Some(bound) = canonical_bound else {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "internal compiler error: collection requirement has a proof check with no resolved bound",
                    ));
                };
                if !contract_covers_goal(&goal, &bound) {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "collection operation requires clause does not cover the terminal index/range bound",
                    ));
                }
            }
            Ok(goal)
        }
        ObligationKind::TheoremRequirement { edge, clause } => theorems::goal(
            module,
            id,
            (storage, &mut *references),
            tables,
            edge,
            clause,
        ),
        ObligationKind::CallRequirement { invocation, clause } => {
            let row = terminal_check_tables::row(
                &tables.invocations,
                invocation,
                id,
                Construct::Invocation(invocation),
            )?;
            let call = call_contracts::invocation(module, lowered, tables, invocation, row)?;
            let clause = usize::try_from(clause)
                .ok()
                .and_then(|clause| call.contract.requires.get(clause))
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "callee has no such requires clause",
                    )
                })?;
            at_call_actuals(
                (storage, references),
                tables,
                (invocation, row, &call),
                id,
                concerns,
                &crate::static_contracts::forwarded_at_site(tables, row.site, clause),
                super::substitution::CallClauseMode::Goal,
            )
        }
        ObligationKind::DataDomain { operation, clause } => {
            storage.domain_goal(references, tables, operation, clause, concerns)
        }
        ObligationKind::NormalGuarantee { exit, clause, .. } => {
            let clause = usize::try_from(clause)
                .ok()
                .and_then(|clause| lowered.contract.ensures.get(clause))
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "machine has no such ensures clause",
                    )
                })?;
            substitute_goal(
                &clause.proposition,
                &mut storage.at_return(references, tables, exit, concerns)?,
            )
            .map_err(|unbound| unbound.refusal(id, concerns))
        }
        ObligationKind::PublishedGuarantee { .. } => Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "internal compiler error: exported clause must be decided from its exits, not proved",
        )),
        ObligationKind::ArrivalInvariant { edge } => joins::arrival_goal(
            lowered,
            id,
            obligation,
            edge,
            tables,
            storage,
            &module.proofs.scalar_block_invariants,
            references,
            *join_predicates,
        ),
        ObligationKind::CrashCoverage { site, cause } => crashes::coverage_goal(
            module,
            lowered,
            (storage, references),
            tables,
            types,
            id,
            obligation,
            site,
            cause,
        ),
        ObligationKind::RankComparison { component, edge } => rankings::goal(
            lowered,
            ranking_bindings,
            obligation,
            component,
            edge,
            rankings::Comparison::Claimed,
        ),
        ObligationKind::Claim { .. }
        | ObligationKind::Loan { .. }
        | ObligationKind::RestorationWindow { .. }
        | ObligationKind::DomainDebt { .. }
        | ObligationKind::EstablishmentDebt { .. }
        | ObligationKind::ExecutableMembership { .. }
        | ObligationKind::IrrefutableCase { .. }
        | ObligationKind::WellFoundedness { .. } => Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "internal compiler error: unexpected proof requirement kind for this route",
        )),
    }
}

/// Checks a declaration identity: tries `certify` first for integer subjects,
/// or falls back to `certify` on portable value-only identities after `derive`.
pub(crate) fn decide_identity<T>(
    clause: &ClauseIdentity,
    mut certify: impl FnMut(Proposition) -> Checked<T>,
    derive: impl FnOnce() -> Checked<T>,
) -> Checked<T> {
    if clause.integer_subjects().is_some() {
        return match certify(Proposition::DeclarationIdentity(clause.clone())) {
            Err(refused) if matches!(refused.reason, RefusalReason::Unproved(_)) => derive(),
            verdict => verdict,
        };
    }
    let refused = match derive() {
        Ok(proof) => return Ok(proof),
        Err(refused) => refused,
    };
    if !matches!(
        refused.reason,
        RefusalReason::Unproved(UnprovedCause::NoDerivation | UnprovedCause::OrderCounterexample)
    ) || !clause.is_portable()
    {
        return Err(refused);
    }
    let goal = Proposition::DeclarationIdentity(clause.clone());
    // Bail out if any operand depends directly on storage.
    if !goal.visit_value_ids(|_| {}) {
        return Err(refused);
    }
    match certify(goal) {
        Err(error)
            if matches!(
                error.reason,
                RefusalReason::Unproved(
                    UnprovedCause::NoDerivation
                        | UnprovedCause::OrderCounterexample
                        | UnprovedCause::NoRuleForGoalForm
                )
            ) =>
        {
            Err(refused)
        }
        verdict => verdict,
    }
}

pub(crate) fn is_non_integer_declaration_identity(clause: &ClauseIdentity) -> bool {
    !clause.is_float_meaning() && clause.integer_subjects().is_none()
}

pub(crate) fn contains_non_integer_declaration_identity(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::DeclarationIdentity(clause) => is_non_integer_declaration_identity(clause),
        Proposition::Conjunction(parts) => {
            parts.iter().any(contains_non_integer_declaration_identity)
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
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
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

pub(crate) fn split_mixed_identity_conjunction(
    proposition: &Proposition,
) -> (Vec<&ClauseIdentity>, Vec<Proposition>) {
    fn collect<'a>(
        proposition: &'a Proposition,
        identities: &mut Vec<&'a ClauseIdentity>,
        others: &mut Vec<Proposition>,
    ) {
        match proposition {
            Proposition::Conjunction(parts) => {
                for part in parts {
                    collect(part, identities, others);
                }
            }
            Proposition::DeclarationIdentity(clause)
                if is_non_integer_declaration_identity(clause) =>
            {
                identities.push(clause);
            }
            other @ Proposition::Truth
            | other @ Proposition::Falsehood
            | other @ Proposition::Atom(_)
            | other @ Proposition::CpuSupports(_)
            | other @ Proposition::Equal(..)
            | other @ Proposition::LessThan(..)
            | other @ Proposition::LessOrEqual(..)
            | other @ Proposition::IntegerMathEqual(..)
            | other @ Proposition::IntegerMathLessThan(..)
            | other @ Proposition::IntegerMathLessOrEqual(..)
            | other @ Proposition::IeeeFloatComparison { .. }
            | other @ Proposition::ScalarIeeeFloatComparison { .. }
            | other @ Proposition::StructuralCaseMembership { .. }
            | other @ Proposition::Disjunction(_)
            | other @ Proposition::Implication { .. }
            | other @ Proposition::ContentConservation(_)
            | other @ Proposition::FloatIntegerConversion(_)
            | other @ Proposition::IeeeFloatIntegerExact { .. }
            | other @ Proposition::IntegerIeeeFloatExact { .. }
            | other @ Proposition::DeclarationIdentity(_)
            | other @ Proposition::IsMere(_)
            | other @ Proposition::Squash(_)
            | other @ Proposition::Boxed(_)
            | other @ Proposition::Universal { .. }
            | other @ Proposition::PortWritten { .. }
            | other @ Proposition::ModelSpecificWritten { .. } => others.push(other.clone()),
        }
    }
    let mut identities = Vec::new();
    let mut others = Vec::new();
    collect(proposition, &mut identities, &mut others);
    (identities, others)
}

pub(crate) struct VerifiedArrivalEvidence {
    premises: super::HashedPremises,
    proof: ArrivalProof,
}

impl VerifiedArrivalEvidence {
    fn new(
        used_assumptions: Vec<Proposition>,
        used_axioms: Vec<Proposition>,
        proof: ArrivalProof,
    ) -> Self {
        Self {
            premises: super::HashedPremises::new(used_assumptions, used_axioms),
            proof,
        }
    }

    // A probe may still be discarded by the ordered join loop. Until the
    // caller commits the result, neither cache may expose it to another goal.
    pub(crate) fn publish(
        self,
        entry: &std::sync::Mutex<Option<Self>>,
        share: Option<&VerifiedGoalTable>,
    ) {
        if let Some(goals) = share
            && let ArrivalProof::Verified(goal) = &self.proof
        {
            goals.insert_compacted(goal.clone(), self.premises.clone());
        }
        *entry.lock().expect("verified arrival") = Some(self);
    }

    pub(crate) fn verified(
        used_assumptions: Vec<Proposition>,
        used_axioms: Vec<Proposition>,
        goal: Proposition,
    ) -> Self {
        Self::new(used_assumptions, used_axioms, ArrivalProof::Verified(goal))
    }
}

enum ArrivalProof {
    Retained {
        proof_evidence: ProofEvidenceEnvelope,
        fact: AcceptedFact,
    },
    // A final pass may revisit an arrival when its premises weaken. Keep the
    // exact judgment for that lookup, but never expose it as replayable evidence.
    Verified(Proposition),
}

/// Controls how `decide_indexed_with_arrivals` returns and caches a verified
/// join arrival.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ArrivalDisposition {
    /// Move the proof into `verified_arrivals[slot]` and return only its
    /// matched premise row indices.
    CacheOnly,
    /// Return full `Evidence` and keep a copy in `verified_arrivals[slot]`
    /// for later weakening passes.
    ReturnAndCache,
    /// Return full `Evidence` without caching it back, moving out any cached
    /// hit.
    ReturnOnce,
    /// Final scalar verdict only. Retain the exact dependencies if another round is possible.
    VerifyOnly { cache: bool },
}

/// Result of proving a join arrival check.
pub(crate) enum ArrivalOutcome {
    Verified,
    Pending {
        entry: VerifiedArrivalEvidence,
        share_goal: bool,
    },
    DeferredVerify {
        pending: Box<PendingBatchProof>,
        cache: bool,
    },
    Evidence(Evidence),
    Cached {
        slot: usize,
        assumptions: Vec<terminal_check_tables::KnowledgeId>,
        axioms: Vec<terminal_check_tables::KnowledgeId>,
    },
}

const ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD: usize = 16;

/// One live premise bucket at one query point. Small queries compare rows
/// directly. Larger ones index the same rows in order, keeping the first
/// occurrence. A hash alone never establishes a proposition.
pub(super) struct HypothesisRows<'a, Available> {
    knowledge: Option<&'a SharedKnowledgeIndex>,
    propositions: &'a [Available],
    rows: &'a [terminal_check_tables::KnowledgeId],
    index: arena::InlineProbeTable<usize>,
}

impl<'a, Available: std::borrow::Borrow<Proposition>> HypothesisRows<'a, Available> {
    pub(super) fn new(
        knowledge: Option<&'a SharedKnowledgeIndex>,
        propositions: &'a [Available],
        rows: &'a [terminal_check_tables::KnowledgeId],
        index_rows: bool,
    ) -> Option<Self> {
        if propositions.len() != rows.len() {
            return None;
        }
        let mut bucket = Self {
            knowledge,
            propositions,
            rows,
            index: arena::InlineProbeTable::new(),
        };
        if index_rows {
            bucket.prepare_index();
        }
        Some(bucket)
    }

    fn prepare_index(&mut self) {
        if !self.index.is_empty() || self.rows.len() <= ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD {
            return;
        }
        let propositions = self.propositions;
        self.index = arena::InlineProbeTable::with_capacity(self.rows.len());
        for (position, available) in propositions.iter().enumerate() {
            let proposition = available.borrow();
            let hash = self.hash(position);
            self.index.insert_unique(
                hash,
                |&prior| propositions[prior].borrow() == proposition,
                position,
            );
        }
    }

    /// Even a verdict-only query resolves every premise by exact equality.
    /// Only consumers of retained evidence need the matching row ordinals.
    fn resolve_hashed(
        &mut self,
        needed: &[Proposition],
        hashes: &[u64],
        needs_rows: bool,
    ) -> Option<Vec<terminal_check_tables::KnowledgeId>> {
        if needed.len() != hashes.len() {
            return None;
        }
        if needed.len() > 6 {
            self.prepare_index();
        }
        let mut rows = if needs_rows {
            Vec::with_capacity(needed.len())
        } else {
            Vec::new()
        };
        for (proposition, &hash) in needed.iter().zip(hashes) {
            let row = self.resolve(proposition, hash)?;
            if needs_rows {
                rows.push(row);
            }
        }
        Some(rows)
    }

    fn hash(&self, position: usize) -> u64 {
        use std::hash::BuildHasher;
        let proposition = self.propositions[position].borrow();
        match self.knowledge {
            Some(knowledge) => knowledge.row_prop_hash(self.rows[position], proposition),
            None => arena::BuildIndexHasher.hash_one(proposition) | 1,
        }
    }

    pub(super) fn position(&self, needed: &Proposition, hash: u64) -> Option<usize> {
        let matches = |position: usize| self.propositions[position].borrow() == needed;
        if self.index.is_empty() {
            (0..self.rows.len()).find(|&position| self.hash(position) == hash && matches(position))
        } else {
            self.index.get(hash, |&position| matches(position)).copied()
        }
    }

    pub(super) fn resolve(
        &self,
        needed: &Proposition,
        hash: u64,
    ) -> Option<terminal_check_tables::KnowledgeId> {
        Some(self.rows[self.position(needed, hash)?])
    }
}
pub(super) fn resolve_hypothesis_rows_for_certificate(
    knowledge: Option<&SharedKnowledgeIndex>,
    needed_assumptions: &[Proposition],
    needed_axioms: &[Proposition],
    live: &Hypotheses<&Proposition, &Proposition>,
    needs_rows: bool,
) -> Option<(
    Vec<terminal_check_tables::KnowledgeId>,
    Vec<terminal_check_tables::KnowledgeId>,
)> {
    fn resolve_slice<Available: std::borrow::Borrow<Proposition>>(
        knowledge: Option<&SharedKnowledgeIndex>,
        needed: &[Proposition],
        available_propositions: &[Available],
        available_rows: &[terminal_check_tables::KnowledgeId],
        needs_rows: bool,
    ) -> Option<Vec<terminal_check_tables::KnowledgeId>> {
        if needed.is_empty() {
            return Some(Vec::new());
        }
        if available_propositions.len() != available_rows.len() {
            return None;
        }
        let mut resolved = if needs_rows {
            Vec::with_capacity(needed.len())
        } else {
            Vec::new()
        };
        if available_rows.len() <= ARRIVAL_HYPOTHESIS_INLINE_THRESHOLD {
            for wanted in needed {
                let position = available_propositions
                    .iter()
                    .position(|present| present.borrow() == wanted)?;
                if needs_rows {
                    resolved.push(available_rows[position]);
                }
            }
            return Some(resolved);
        }
        use std::hash::BuildHasher;
        let bucket = HypothesisRows::new(
            knowledge,
            available_propositions,
            available_rows,
            needed.len() > 2,
        )?;
        for wanted in needed {
            let hash = arena::BuildIndexHasher.hash_one(wanted) | 1;
            let row = bucket.resolve(wanted, hash)?;
            if needs_rows {
                resolved.push(row);
            }
        }
        Some(resolved)
    }

    let assumption_rows = resolve_slice(
        knowledge,
        needed_assumptions,
        &live.assumptions,
        &live.assumption_rows,
        needs_rows,
    )?;
    let axiom_rows = resolve_slice(
        knowledge,
        needed_axioms,
        &live.axioms,
        &live.axiom_rows,
        needs_rows,
    )?;
    Some((assumption_rows, axiom_rows))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_certificate_rows_directly(
    shared_index: &SharedKnowledgeIndex,
    graph: &Graph,
    tables: &MachineTables,
    point: ProgramPoint,
    needed_assumptions: &[Proposition],
    needed_axioms: &[Proposition],
    needs_rows: bool,
) -> Checked<
    Option<(
        Vec<terminal_check_tables::KnowledgeId>,
        Vec<terminal_check_tables::KnowledgeId>,
    )>,
> {
    if needed_assumptions.is_empty() && needed_axioms.is_empty() {
        return Ok(Some((Vec::new(), Vec::new())));
    }
    use std::hash::BuildHasher as _;
    let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
    let mut assumption_rows = if needs_rows {
        Vec::with_capacity(needed_assumptions.len())
    } else {
        Vec::new()
    };
    for wanted in needed_assumptions {
        let wanted_hash = arena::BuildIndexHasher.hash_one(wanted) | 1;
        let Some(row_id) = shared_index.find_exact_dominating_row_of_kind(
            graph,
            tables,
            point,
            used_block,
            used_pos,
            used_dom,
            wanted,
            wanted_hash,
            false,
        )?
        else {
            return Ok(None);
        };
        if needs_rows {
            assumption_rows.push(row_id);
        }
    }
    let mut axiom_rows = if needs_rows {
        Vec::with_capacity(needed_axioms.len())
    } else {
        Vec::new()
    };
    for wanted in needed_axioms {
        let wanted_hash = arena::BuildIndexHasher.hash_one(wanted) | 1;
        let Some(row_id) = shared_index.find_exact_dominating_row_of_kind(
            graph,
            tables,
            point,
            used_block,
            used_pos,
            used_dom,
            wanted,
            wanted_hash,
            true,
        )?
        else {
            return Ok(None);
        };
        if needs_rows {
            axiom_rows.push(row_id);
        }
    }
    Ok(Some((assumption_rows, axiom_rows)))
}

impl VerifiedArrivalEvidence {
    fn resolve_rows(
        &self,
        knowledge: Option<&SharedKnowledgeIndex>,
        goal: &Proposition,
        hypotheses: &Hypotheses<
            impl std::borrow::Borrow<Proposition>,
            impl std::borrow::Borrow<Proposition>,
        >,
        needs_rows: bool,
    ) -> Option<(
        Vec<terminal_check_tables::KnowledgeId>,
        Vec<terminal_check_tables::KnowledgeId>,
    )> {
        let conclusion = match &self.proof {
            ArrivalProof::Retained { fact, .. } => &fact.proposition,
            ArrivalProof::Verified(conclusion) => conclusion,
        };
        if conclusion != goal {
            return None;
        }
        let assumption_rows = HypothesisRows::new(
            knowledge,
            &hypotheses.assumptions,
            &hypotheses.assumption_rows,
            false,
        )?
        .resolve_hashed(
            self.premises.assumptions(),
            self.premises.assumption_hashes(),
            needs_rows,
        )?;
        let axiom_rows =
            HypothesisRows::new(knowledge, &hypotheses.axioms, &hypotheses.axiom_rows, false)?
                .resolve_hashed(
                    self.premises.axioms(),
                    self.premises.axiom_hashes(),
                    needs_rows,
                )?;
        Some((assumption_rows, axiom_rows))
    }

    pub(crate) fn into_evidence(
        self,
        assumptions: Vec<terminal_check_tables::KnowledgeId>,
        axioms: Vec<terminal_check_tables::KnowledgeId>,
    ) -> Option<Evidence> {
        let ArrivalProof::Retained {
            proof_evidence,
            fact,
        } = self.proof
        else {
            return None;
        };
        Some(Evidence {
            goal: fact.proposition.clone(),
            assumptions: std::sync::Arc::from(assumptions),
            axioms: std::sync::Arc::from(axioms),
            proof_evidence,
            fact,
        })
    }
}

#[allow(clippy::too_many_arguments)]
fn search_hinted_arrival(
    context: &PropositionContext,
    tables: &MachineTables,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    rows: &Hypotheses<&Proposition, &Proposition>,
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
    compact: bool,
    diagnose: bool,
) -> Option<ProofEvidenceEnvelope> {
    let axioms = rows.axioms_for(goal);
    if !axioms.extra().is_empty() {
        return None;
    }
    let mut search = |part: &Proposition| {
        let mut probe = activity.continuation();
        let assumptions = prove::PropositionSlice::Borrowed(&rows.assumptions);
        let result = if compact {
            search_proof_evidence_compact_fast_path_status(
                context,
                &tables.values,
                id,
                obligation,
                part,
                assumptions,
                axioms.slice(),
                unreached,
                &mut probe,
            )
        } else if diagnose {
            search_proof_evidence_full_budget_status(
                context,
                &tables.values,
                id,
                obligation,
                part,
                assumptions,
                axioms.slice(),
                unreached,
                &mut probe,
            )
        } else {
            search_proof_evidence_speculative_status(
                context,
                &tables.values,
                id,
                obligation,
                part,
                assumptions,
                axioms.slice(),
                unreached,
                &mut probe,
            )
        };
        activity.record_continuation_work(&mut probe);
        result.ok()
    };
    // Each child shares exactly the same premise numbering. Avoid splitting
    // an easy endpoint together with a branch-specific invariant.
    if let Proposition::Conjunction(parts) = goal
        && let Some((first, rest)) = parts.split_first()
    {
        let mut envelope = search(first)?;
        let mut children = Vec::with_capacity(parts.len());
        children.push(std::sync::Arc::new(envelope.proof));
        for part in rest {
            children.push(std::sync::Arc::new(search(part)?.proof));
        }
        envelope.proof = proof_admission::ProofNode {
            conclusion: goal.clone(),
            rule: proof_admission::ProofRule::ConjunctionIntroduction(children),
        };
        return Some(envelope);
    }
    search(goal)
}

/// A small arrival often depends only on the edge guard and operation
/// equations. Large predicates on earlier joins may share a single value
/// with it, pulling whole disjunctions into the connected component.
/// Try the same goal on a subsequence of the available assumptions first.
/// Keep the full hypotheses untouched until there is a proof to check.
fn compact_arrival_assumptions<'a, Axiom>(
    goal: &Proposition,
    hypotheses: &Hypotheses<&'a Proposition, Axiom>,
) -> Option<(
    Vec<terminal_check_tables::KnowledgeId>,
    Vec<&'a Proposition>,
)> {
    // These thresholds control search order only. Count syntax nodes with
    // a bounded walk so measuring a large premise cannot dominate the probe.
    const SMALL_NODES: usize = 256;
    const MIN_LARGE_PREMISES: usize = 3;
    let small = |predicate: &Proposition| {
        let mut remaining = SMALL_NODES;
        predicate
            .visit_value_ids_bounded(&mut remaining, |_| {})
            .is_some()
    };
    if hypotheses.assumptions.len() < 12 || !small(goal) {
        return None;
    }
    let first = hypotheses
        .assumptions
        .iter()
        .position(|premise| !small(premise))?;
    let mut rows = hypotheses.assumption_rows[..first].to_vec();
    let mut assumptions = hypotheses.assumptions[..first].to_vec();
    for (position, &premise) in hypotheses.assumptions.iter().enumerate().skip(first + 1) {
        if small(premise) {
            assumptions.push(premise);
            rows.push(hypotheses.assumption_rows[position]);
        }
    }
    (assumptions.len() + MIN_LARGE_PREMISES <= hypotheses.assumptions.len())
        .then_some((rows, assumptions))
}

pub(crate) fn decide_indexed_with_arrivals(
    decision: &mut DecisionContext<'_, '_>,
    target: ObligationTarget<'_>,
    arrival: ArrivalSlot<'_>,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
) -> Checked<ArrivalOutcome> {
    // Preserve full premise ordinals for callers retaining truth evidence.
    // Verdict-only rounds can reuse the same checked arrival as other goals.
    if target.goal == Proposition::Truth
        && !matches!(arrival.disposition, ArrivalDisposition::VerifyOnly { .. })
    {
        return decide_indexed(decision, target, &[], counterexamples)
            .map(ArrivalOutcome::Evidence);
    }
    let DecisionContext {
        context,
        graph,
        tables,
        knowledge,
        id,
        activity,
        verified_goals,
    } = decision;
    let (context, graph, tables, id, verified_goals) =
        (*context, *graph, *tables, *id, *verified_goals);
    let ObligationTarget {
        obligation,
        point,
        goal,
        unreached,
    } = target;
    let ArrivalSlot {
        verified_arrivals,
        slot,
        disposition,
        diagnose,
        pass_one_arrivals,
        mut capture_certificate,
        mut capture_used_rows,
        defer_verify,
        mut edge_not_absurd,
        disjunct_hint,
    } = arrival;
    let edge_slot = match point {
        ProgramPoint::Edge(edge) => usize::try_from(edge.get() - 1).ok(),
        ProgramPoint::BlockEntry(_)
        | ProgramPoint::AfterOperation(_)
        | ProgramPoint::BeforeCleanup { .. }
        | ProgramPoint::AfterCleanup { .. } => None,
    };
    let shared_index = knowledge.shared_handle();
    let lookup = |knowledge: &SharedKnowledgeIndex,
                  goal: &Proposition,
                  hypotheses: &Hypotheses<&Proposition, &Proposition>|
     -> Option<ArrivalOutcome> {
        let mut cell = verified_arrivals
            .get(slot)?
            .lock()
            .expect("verified arrival");
        let (assumptions, axioms) = cell.as_ref()?.resolve_rows(
            Some(knowledge),
            goal,
            hypotheses,
            !matches!(disposition, ArrivalDisposition::VerifyOnly { .. }),
        )?;
        if let ArrivalDisposition::VerifyOnly { cache } = disposition {
            if !cache {
                cell.take();
            }
            return Some(ArrivalOutcome::Verified);
        }
        let ArrivalProof::Retained {
            proof_evidence,
            fact,
        } = &cell.as_ref()?.proof
        else {
            return None;
        };
        match disposition {
            ArrivalDisposition::VerifyOnly { .. } => unreachable!(),
            ArrivalDisposition::CacheOnly => Some(ArrivalOutcome::Cached {
                slot,
                assumptions,
                axioms,
            }),
            ArrivalDisposition::ReturnOnce => {
                let entry = cell.take()?;
                Some(ArrivalOutcome::Evidence(
                    entry.into_evidence(assumptions, axioms)?,
                ))
            }
            ArrivalDisposition::ReturnAndCache => Some(ArrivalOutcome::Evidence(Evidence {
                goal: goal.clone(),
                assumptions: std::sync::Arc::from(assumptions),
                axioms: std::sync::Arc::from(axioms),
                proof_evidence: proof_evidence.clone(),
                fact: fact.clone(),
            })),
        }
    };
    let finish = |evidence: Evidence,
                  used_assumptions: Vec<Proposition>,
                  used_axioms: Vec<Proposition>|
     -> ArrivalOutcome {
        match disposition {
            ArrivalDisposition::VerifyOnly { cache } => {
                if cache && let Some(entry) = verified_arrivals.get(slot) {
                    let mut cell = entry.lock().expect("verified arrival");
                    *cell = Some(VerifiedArrivalEvidence::new(
                        used_assumptions,
                        used_axioms,
                        ArrivalProof::Verified(evidence.goal),
                    ));
                }
                ArrivalOutcome::Verified
            }
            ArrivalDisposition::CacheOnly => {
                if let Some(entry) = verified_arrivals.get(slot) {
                    let mut cell = entry.lock().expect("verified arrival");
                    let Evidence {
                        assumptions,
                        axioms,
                        proof_evidence,
                        fact,
                        ..
                    } = evidence;
                    *cell = Some(VerifiedArrivalEvidence::new(
                        used_assumptions,
                        used_axioms,
                        ArrivalProof::Retained {
                            proof_evidence,
                            fact,
                        },
                    ));
                    return ArrivalOutcome::Cached {
                        slot,
                        assumptions: assumptions.to_vec(),
                        axioms: axioms.to_vec(),
                    };
                }
                ArrivalOutcome::Evidence(evidence)
            }
            ArrivalDisposition::ReturnAndCache => {
                if let Some(entry) = verified_arrivals.get(slot) {
                    let mut cell = entry.lock().expect("verified arrival");
                    *cell = Some(VerifiedArrivalEvidence::new(
                        used_assumptions,
                        used_axioms,
                        ArrivalProof::Retained {
                            proof_evidence: evidence.proof_evidence.clone(),
                            fact: evidence.fact.clone(),
                        },
                    ));
                }
                ArrivalOutcome::Evidence(evidence)
            }
            ArrivalDisposition::ReturnOnce => ArrivalOutcome::Evidence(evidence),
        }
    };
    let mut verify_and_finish = |goal: Proposition,
                                 selected: Hypotheses<&Proposition, &Proposition>,
                                 proof: ProofEvidenceEnvelope|
     -> Checked<ArrivalOutcome> {
        let outcome = if let ArrivalDisposition::VerifyOnly { cache } = disposition {
            if defer_verify {
                return Ok(ArrivalOutcome::DeferredVerify {
                    pending: Box::new(prepare_pending_batch_proof(
                        obligation, point, goal, selected, proof,
                    )),
                    cache,
                });
            }
            let (used_assumptions, used_axioms, accepted_proof, used_rows) =
                verify_compacted_only(context, id, obligation, &goal, selected, proof)?;
            if let Some(out_rows) = capture_used_rows.as_deref_mut() {
                *out_rows = Some(used_rows.clone());
            }
            if let Some(out_cert) = capture_certificate.as_deref_mut() {
                *out_cert = Some(super::PassOneArrivalCertificate {
                    obligation,
                    edge_scalar_arguments: Box::default(),
                    has_erased_arguments: true,
                    goal: goal.clone(),
                    assumptions: std::sync::Arc::from(used_assumptions.as_slice()),
                    axioms: std::sync::Arc::from(used_axioms.as_slice()),
                    proof_evidence: accepted_proof,
                });
            }
            if let Some(verified_goals) = verified_goals {
                verified_goals.insert(goal.clone(), used_assumptions.clone(), used_axioms.clone());
            }
            if cache && let Some(entry) = verified_arrivals.get(slot) {
                let mut cell = entry.lock().expect("verified arrival");
                *cell = Some(VerifiedArrivalEvidence::new(
                    used_assumptions,
                    used_axioms,
                    ArrivalProof::Verified(goal),
                ));
            }
            ArrivalOutcome::Verified
        } else {
            let (evidence, used_assumptions, used_axioms) =
                verify_compacted(context, id, obligation, goal, selected, proof)?;
            if let Some(out_rows) = capture_used_rows.as_deref_mut() {
                *out_rows = Some(evidence.assumptions.as_ref().to_vec().into_boxed_slice());
            }
            if let Some(out_cert) = capture_certificate.as_deref_mut() {
                *out_cert = Some(super::PassOneArrivalCertificate {
                    obligation,
                    edge_scalar_arguments: Box::default(),
                    has_erased_arguments: true,
                    goal: evidence.goal.clone(),
                    assumptions: std::sync::Arc::from(used_assumptions.as_slice()),
                    axioms: std::sync::Arc::from(used_axioms.as_slice()),
                    proof_evidence: evidence.proof_evidence.clone(),
                });
            }
            finish(evidence, used_assumptions, used_axioms)
        };
        Ok(outcome)
    };
    if let ArrivalDisposition::VerifyOnly { cache } = disposition
        && let Some(verified_goals) = verified_goals
        && let Some((matched_rows, matched)) = verified_goals.lookup_direct_with_rows(
            &shared_index,
            graph,
            tables,
            point,
            &goal,
            cache,
        )
    {
        if let Some(out_rows) = capture_used_rows {
            *out_rows = Some(matched_rows.into_boxed_slice());
        }
        if let Some((used_assumptions, used_axioms)) = matched
            && cache
            && let Some(entry) = verified_arrivals.get(slot)
        {
            let mut cell = entry.lock().expect("verified arrival");
            *cell = Some(VerifiedArrivalEvidence::new(
                used_assumptions,
                used_axioms,
                ArrivalProof::Verified(goal),
            ));
        }
        return Ok(ArrivalOutcome::Verified);
    }
    let concerns = Construct::Obligation(obligation);
    let independent = if matches!(disposition, ArrivalDisposition::VerifyOnly { .. })
        && activity.mode() == crate::AutomaticDischargeMode::Default
    {
        prove::FlatFacts::premise_free_arrival(context, (&tables.values).into(), &goal)
    } else {
        None
    };
    let mut cone_assumptions_len = usize::MAX;
    let mut cone_axioms_len = usize::MAX;
    let mut cone_status = None;
    if independent.is_none() {
        if let Some(witness) = pass_one_arrivals {
            let certs = &witness.arrival_certificates;
            let opt_hints = verified_goals.and_then(VerifiedGoalTable::opt_hints);
            let exact_matched_cert = certs
                .binary_search_by_key(&obligation, |entry| entry.obligation)
                .ok()
                .and_then(|pos| certs.get(pos))
                .filter(|entry| entry.goal == goal)
                .or_else(|| witness.by_goal(&goal));
            let graft_only_cert = if exact_matched_cert.is_none()
                && let Some(hints) = opt_hints
                && !hints.value_substitutions.is_empty()
            {
                let filtered = super::verification::filter_type_checked_substitutions(
                    &hints.value_substitutions,
                    &tables.values,
                );
                if filtered.is_empty() {
                    None
                } else {
                    certs
                        .binary_search_by_key(&obligation, |entry| entry.obligation)
                        .ok()
                        .and_then(|pos| certs.get(pos))
                        .filter(|entry| {
                            super::verification::remap_proposition_with_subst(
                                &entry.goal,
                                &filtered,
                            )
                            .is_some_and(|remapped| remapped.as_ref() == &goal)
                        })
                }
            } else {
                None
            };
            let cert_goal_exact = exact_matched_cert.is_some();
            if let Some(cert) = exact_matched_cert.or(graft_only_cert) {
                let needs_rows = !matches!(disposition, ArrivalDisposition::VerifyOnly { .. });
                let accept_cert = |used_assumptions: Vec<Proposition>,
                                   used_axioms: Vec<Proposition>,
                                   assumption_rows: Vec<terminal_check_tables::KnowledgeId>,
                                   axiom_rows: Vec<terminal_check_tables::KnowledgeId>,
                                   proof_evidence: ProofEvidenceEnvelope,
                                   route: proof_admission::AcceptedFactRoute|
                 -> ArrivalOutcome {
                    if let ArrivalDisposition::VerifyOnly { cache } = disposition {
                        if let Some(verified_goals) = verified_goals {
                            verified_goals.insert(
                                goal.clone(),
                                used_assumptions.clone(),
                                used_axioms.clone(),
                            );
                        }
                        if cache && let Some(entry) = verified_arrivals.get(slot) {
                            let mut cell = entry.lock().expect("verified arrival");
                            *cell = Some(VerifiedArrivalEvidence::new(
                                used_assumptions,
                                used_axioms,
                                ArrivalProof::Verified(goal.clone()),
                            ));
                        }
                        ArrivalOutcome::Verified
                    } else {
                        let evidence = Evidence {
                            goal: goal.clone(),
                            assumptions: std::sync::Arc::from(assumption_rows),
                            axioms: std::sync::Arc::from(axiom_rows),
                            proof_evidence,
                            fact: AcceptedFact {
                                obligation,
                                proposition: goal.clone(),
                                route,
                            },
                        };
                        finish(evidence, used_assumptions, used_axioms)
                    }
                };
                let (defer_cert, defer_cache) = match disposition {
                    ArrivalDisposition::VerifyOnly { cache } if defer_verify => (true, cache),
                    ArrivalDisposition::CacheOnly
                    | ArrivalDisposition::ReturnAndCache
                    | ArrivalDisposition::ReturnOnce
                    | ArrivalDisposition::VerifyOnly { .. } => (false, false),
                };
                let try_direct =
                    |live: &Hypotheses<&Proposition, &Proposition>| -> Option<ArrivalOutcome> {
                        if !cert_goal_exact {
                            return None;
                        }
                        let (assumption_rows, axiom_rows) =
                            if cert.assumptions.is_empty() && cert.axioms.is_empty() {
                                (Vec::new(), Vec::new())
                            } else {
                                resolve_hypothesis_rows_for_certificate(
                                    Some(&shared_index),
                                    &cert.assumptions,
                                    &cert.axioms,
                                    live,
                                    needs_rows,
                                )?
                            };
                        if defer_cert {
                            return Some(ArrivalOutcome::DeferredVerify {
                                pending: Box::new(
                                    super::verification::prepare_pending_certificate_proof(
                                        obligation,
                                        point,
                                        goal.clone(),
                                        assumption_rows,
                                        axiom_rows,
                                        cert.assumptions.to_vec(),
                                        cert.axioms.to_vec(),
                                        cert.proof_evidence.clone(),
                                        None,
                                        true,
                                        false,
                                    ),
                                ),
                                cache: defer_cache,
                            });
                        }
                        let observed = super::knowledge_index::formed_observation_axioms(
                            &goal,
                            cert.axioms.as_ref(),
                        );
                        artifacts::compile_timings::counters::record_kernel_verification();
                        let route = proof_admission::verify_proof_evidence_borrowed(
                            context,
                            &goal,
                            &cert.assumptions,
                            &observed,
                            cert.proof_evidence.as_ref(),
                        )
                        .ok()?;
                        Some(accept_cert(
                            cert.assumptions.to_vec(),
                            cert.axioms.to_vec(),
                            assumption_rows,
                            axiom_rows,
                            cert.proof_evidence.clone(),
                            route,
                        ))
                    };
                let try_graft =
                    |live: &Hypotheses<&Proposition, &Proposition>| -> Option<ArrivalOutcome> {
                        let grafted = super::verification::graft_live_subproofs_with_hints(
                            &cert.assumptions,
                            &cert.axioms,
                            &cert.proof_evidence,
                            &goal,
                            live,
                            Some(&shared_index),
                            needs_rows,
                            opt_hints,
                            Some(&tables.values),
                        )?;
                        if defer_cert {
                            return Some(ArrivalOutcome::DeferredVerify {
                                pending: Box::new(
                                    super::verification::prepare_pending_certificate_proof(
                                        obligation,
                                        point,
                                        goal.clone(),
                                        grafted.assumption_rows,
                                        grafted.axiom_rows,
                                        grafted.assumptions,
                                        grafted.axioms,
                                        grafted.proof_evidence,
                                        None,
                                        true,
                                        true,
                                    ),
                                ),
                                cache: defer_cache,
                            });
                        }
                        let observed = super::knowledge_index::formed_observation_axioms(
                            &goal,
                            &grafted.axioms,
                        );
                        artifacts::compile_timings::counters::record_kernel_verification();
                        let route = proof_admission::verify_proof_evidence_borrowed(
                            context,
                            &goal,
                            &grafted.assumptions,
                            &observed,
                            grafted.proof_evidence.as_ref(),
                        )
                        .ok()?;
                        Some(accept_cert(
                            grafted.assumptions,
                            grafted.axioms,
                            grafted.assumption_rows,
                            grafted.axiom_rows,
                            grafted.proof_evidence,
                            route,
                        ))
                    };
                let mut try_full = false;
                if cert_goal_exact
                    && shared_index.can_verify_hint_directly(graph)
                    && let Some((assumption_rows, axiom_rows)) = resolve_certificate_rows_directly(
                        &shared_index,
                        graph,
                        tables,
                        point,
                        &cert.assumptions,
                        &cert.axioms,
                        needs_rows,
                    )?
                {
                    if verified_goals.is_some_and(|table| table.pass_one_context_identical())
                        && matches!(disposition, ArrivalDisposition::VerifyOnly { .. })
                        && super::knowledge_index::extra_observation_axioms(&goal).is_empty()
                    {
                        return Ok(ArrivalOutcome::Verified);
                    }
                    if defer_cert {
                        return Ok(ArrivalOutcome::DeferredVerify {
                            pending: Box::new(
                                super::verification::prepare_pending_certificate_proof(
                                    obligation,
                                    point,
                                    goal.clone(),
                                    assumption_rows,
                                    axiom_rows,
                                    cert.assumptions.to_vec(),
                                    cert.axioms.to_vec(),
                                    cert.proof_evidence.clone(),
                                    None,
                                    true,
                                    false,
                                ),
                            ),
                            cache: defer_cache,
                        });
                    }
                    let observed = super::knowledge_index::formed_observation_axioms(
                        &goal,
                        cert.axioms.as_ref(),
                    );
                    artifacts::compile_timings::counters::record_kernel_verification();
                    if let Ok(route) = proof_admission::verify_proof_evidence_borrowed(
                        context,
                        &goal,
                        &cert.assumptions,
                        &observed,
                        cert.proof_evidence.as_ref(),
                    ) {
                        return Ok(accept_cert(
                            cert.assumptions.to_vec(),
                            cert.axioms.to_vec(),
                            assumption_rows,
                            axiom_rows,
                            cert.proof_evidence.clone(),
                            route,
                        ));
                    }
                } else if shared_index.can_verify_hint_directly(graph) {
                    if let Some(grafted) =
                        super::verification::graft_live_subproofs_directly_with_hints(
                            &shared_index,
                            graph,
                            tables,
                            point,
                            &cert.assumptions,
                            &cert.axioms,
                            &cert.proof_evidence,
                            &goal,
                            needs_rows,
                            opt_hints,
                        )?
                    {
                        if defer_cert {
                            return Ok(ArrivalOutcome::DeferredVerify {
                                pending: Box::new(
                                    super::verification::prepare_pending_certificate_proof(
                                        obligation,
                                        point,
                                        goal.clone(),
                                        grafted.assumption_rows,
                                        grafted.axiom_rows,
                                        grafted.assumptions,
                                        grafted.axioms,
                                        grafted.proof_evidence,
                                        None,
                                        true,
                                        true,
                                    ),
                                ),
                                cache: defer_cache,
                            });
                        }
                        let observed = super::knowledge_index::formed_observation_axioms(
                            &goal,
                            &grafted.axioms,
                        );
                        artifacts::compile_timings::counters::record_kernel_verification();
                        if let Ok(route) = proof_admission::verify_proof_evidence_borrowed(
                            context,
                            &goal,
                            &grafted.assumptions,
                            &observed,
                            grafted.proof_evidence.as_ref(),
                        ) {
                            return Ok(accept_cert(
                                grafted.assumptions,
                                grafted.axioms,
                                grafted.assumption_rows,
                                grafted.axiom_rows,
                                grafted.proof_evidence,
                                route,
                            ));
                        }
                    }
                    if matches!(disposition, ArrivalDisposition::VerifyOnly { cache: false }) {
                        if let Some(verified_goals) = verified_goals
                            && verified_goals
                                .lookup_direct(&shared_index, graph, tables, point, &goal, false)
                                .is_some()
                        {
                            return Ok(ArrivalOutcome::Verified);
                        }
                        try_full = false;
                    }
                }
                if !(shared_index.can_verify_hint_directly(graph)
                    && matches!(disposition, ArrivalDisposition::VerifyOnly { cache: false }))
                {
                    let available =
                        knowledge.narrowed_or_full(graph, tables, id, concerns, point, &goal)?;
                    let hypotheses = match &available {
                        NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
                    };
                    if let Some(outcome) = lookup(&shared_index, &goal, hypotheses) {
                        return Ok(outcome);
                    }
                    if let ArrivalDisposition::VerifyOnly { cache } = disposition
                        && let Some(verified_goals) = verified_goals
                        && let Some(matched) =
                            verified_goals.lookup(&shared_index, &goal, hypotheses, cache)
                    {
                        if let Some(premises) = matched
                            && cache
                            && let Some(entry) = verified_arrivals.get(slot)
                        {
                            let mut cell = entry.lock().expect("verified arrival");
                            *cell = Some(VerifiedArrivalEvidence {
                                premises,
                                proof: ArrivalProof::Verified(goal),
                            });
                        }
                        return Ok(ArrivalOutcome::Verified);
                    }
                    if let Some(outcome) = try_direct(hypotheses).or_else(|| try_graft(hypotheses))
                    {
                        return Ok(outcome);
                    }
                    if matches!(available, NarrowedKnowledge::Narrowed(_)) {
                        try_full = true;
                    }
                    if try_full {
                        let full = knowledge.full_borrowed(graph, tables, id, concerns, point)?;
                        if let Some(outcome) = try_direct(&full).or_else(|| try_graft(&full)) {
                            return Ok(outcome);
                        }
                    }
                }
            }
        }
        if !matches!(&goal, Proposition::Conjunction(_))
            && shared_index.can_verify_hint_directly(graph)
            && let Some((selected, proof)) = try_direct_atomic_proof(
                context,
                &shared_index,
                graph,
                tables,
                obligation,
                point,
                &goal,
            )?
        {
            return verify_and_finish(goal, selected, proof);
        }
        if let Proposition::Disjunction(arms) = &goal
            && let Some(arm_idx) = disjunct_hint
            && let Some(arm_goal) = arms.get(arm_idx)
        {
            if shared_index.can_verify_hint_directly(graph) {
                if let Proposition::Conjunction(parts) = arm_goal
                    && parts.len() >= 2
                {
                    use std::hash::BuildHasher as _;
                    let (used_block, used_pos, used_dom) =
                        graph.locate_with_dominance_info(point)?;
                    let mut combined_assumptions = DirectRowTable::new();
                    let mut combined_axioms = DirectRowTable::new();
                    let mut direct_nodes: Vec<DirectNode> = Vec::new();
                    let mut direct_children: Vec<u32> = Vec::new();
                    let mut part_plan: Vec<DirectPart> = Vec::with_capacity(parts.len());
                    let mut hard_indices: Vec<usize> = Vec::new();
                    for (part_index, part) in parts.iter().enumerate() {
                        if let Some(prim) = try_direct_zero_premise_primitive(context, part) {
                            part_plan.push(DirectPart::ZeroPremise(prim));
                            continue;
                        }
                        let part_hash = arena::BuildIndexHasher.hash_one(part) | 1;
                        if let Some(matched) = shared_index.find_dominating_proof_for_proposition(
                            graph, tables, point, used_block, used_pos, used_dom, part, part_hash,
                        )? {
                            let row_id = shared_index.row_knowledge_id(matched.row_idx);
                            let row_prop = shared_index.row_proposition(tables, matched.row_idx);
                            let pos = if matched.is_axiom {
                                combined_axioms.intern(row_id, row_prop)
                            } else {
                                combined_assumptions.intern(row_id, row_prop)
                            };
                            part_plan.push(DirectPart::Matched {
                                pos,
                                is_axiom: matched.is_axiom,
                                kind: matched.kind,
                                path_len: matched.path_len,
                                path: matched.path,
                            });
                            continue;
                        }
                        if matches!(
                            part,
                            Proposition::Disjunction(_) | Proposition::Conjunction(_)
                        ) && let Some(node_id) = try_direct_composite_node(
                            context,
                            &shared_index,
                            graph,
                            tables,
                            point,
                            used_block,
                            used_pos,
                            used_dom,
                            part,
                            0,
                            &mut combined_assumptions,
                            &mut combined_axioms,
                            &mut direct_nodes,
                            &mut direct_children,
                        )? {
                            part_plan.push(DirectPart::Composite(node_id));
                            continue;
                        }
                        let hard_slot = hard_indices.len();
                        hard_indices.push(part_index);
                        part_plan.push(DirectPart::Hard(hard_slot));
                    }
                    if hard_indices.is_empty() {
                        let (combined_assumption_rows, combined_assumptions) =
                            combined_assumptions.into_parts();
                        let (combined_axiom_rows, combined_axioms) = combined_axioms.into_parts();
                        let mut assumption_roots: Vec<
                            Option<std::sync::Arc<proof_admission::ProofNode>>,
                        > = vec![None; combined_assumptions.len()];
                        let mut axiom_roots: Vec<
                            Option<std::sync::Arc<proof_admission::ProofNode>>,
                        > = vec![None; combined_axioms.len()];
                        let mut sub_proofs = Vec::with_capacity(parts.len());
                        for (part, step) in parts.iter().zip(&part_plan) {
                            sub_proofs.push(materialize_direct_part(
                                part,
                                step,
                                &combined_assumptions,
                                &combined_axioms,
                                &mut assumption_roots,
                                &mut axiom_roots,
                                &direct_nodes,
                                &direct_children,
                                &[],
                                None,
                            ));
                        }
                        let mut combined_proof = ProofEvidenceEnvelope {
                            identity: semantic_vocabulary::EvidenceIdentity::new(obligation.get())
                                .expect("obligation identities are nonzero"),
                            proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
                            proof: proof_admission::ProofNode {
                                conclusion: arm_goal.clone(),
                                rule: proof_admission::ProofRule::ConjunctionIntroduction(
                                    sub_proofs,
                                ),
                            },
                        };
                        let selected = Hypotheses {
                            assumption_rows: combined_assumption_rows,
                            axiom_rows: combined_axiom_rows,
                            assumptions: combined_assumptions,
                            axioms: combined_axioms,
                        };
                        combined_proof.proof = proof_admission::ProofNode {
                            conclusion: goal.clone(),
                            rule: proof_admission::ProofRule::DisjunctionIntroduction {
                                disjunct: std::sync::Arc::new(combined_proof.proof),
                                index: arm_idx,
                            },
                        };
                        return verify_and_finish(goal, selected, combined_proof);
                    } else if hard_indices.len() < parts.len() {
                        let hard_goal = if hard_indices.len() == 1 {
                            parts[hard_indices[0]].clone()
                        } else {
                            Proposition::Conjunction(
                                hard_indices.iter().map(|&idx| parts[idx].clone()).collect(),
                            )
                        };
                        let hard_cone = knowledge
                            .borrowed_cone(graph, tables, id, concerns, point, &hard_goal)?;
                        let hard_hyps = match &hard_cone {
                            NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => {
                                rows
                            }
                        };
                        let hard_full_axioms = hard_hyps.axioms_for(&hard_goal);
                        let mut probe = activity.continuation();
                        let hard_res = search_proof_evidence_compact_fast_path_status(
                            context,
                            &tables.values,
                            id,
                            obligation,
                            &hard_goal,
                            prove::PropositionSlice::Borrowed(&hard_hyps.assumptions),
                            hard_full_axioms.slice(),
                            unreached,
                            &mut probe,
                        );
                        activity.record_continuation_work(&mut probe);
                        if let Ok(mut hard_proof) = hard_res {
                            let hard_extra = hard_full_axioms.extra().to_vec();
                            let hard_full_axioms_len = hard_full_axioms.len();
                            drop(hard_full_axioms);
                            let (NarrowedKnowledge::Narrowed(hard_rows)
                            | NarrowedKnowledge::All(hard_rows)) = hard_cone;
                            let mut assumption_map =
                                Vec::with_capacity(hard_rows.assumptions.len());
                            for (&row_id, &prop) in
                                hard_rows.assumption_rows.iter().zip(&hard_rows.assumptions)
                            {
                                assumption_map.push(combined_assumptions.intern(row_id, prop));
                            }
                            let mut merged_axioms = DirectRowTable::from_vecs(
                                hard_rows.axiom_rows.clone(),
                                hard_rows.axioms.clone(),
                            );
                            let mut direct_axiom_map = Vec::with_capacity(combined_axioms.len());
                            for (&row_id, &prop) in combined_axioms.iter() {
                                direct_axiom_map.push(merged_axioms.intern(row_id, prop));
                            }
                            let (combined_assumption_rows, combined_assumptions) =
                                combined_assumptions.into_parts();
                            let (merged_axiom_rows, merged_axioms) = merged_axioms.into_parts();
                            let mut axiom_map: Vec<usize> = (0..hard_rows.axioms.len()).collect();
                            let mut extra_ok = true;
                            if !hard_extra.is_empty() {
                                let combined_extra =
                                    super::knowledge_index::extra_observation_axioms(&goal);
                                for obs_axiom in &hard_extra {
                                    if let Some(offset) = combined_extra
                                        .iter()
                                        .position(|candidate| candidate == obs_axiom)
                                    {
                                        axiom_map.push(merged_axioms.len() + offset);
                                    } else {
                                        extra_ok = false;
                                        break;
                                    }
                                }
                            }
                            if extra_ok
                                && remap_proof_into_union_fresh(
                                    &mut hard_proof.proof,
                                    hard_rows.assumptions.len(),
                                    hard_full_axioms_len,
                                    combined_assumptions.len(),
                                    &assumption_map,
                                    &axiom_map,
                                )
                            {
                                let hard_sub_proofs: Vec<
                                    std::sync::Arc<proof_admission::ProofNode>,
                                > = if hard_indices.len() == 1 {
                                    vec![std::sync::Arc::new(hard_proof.proof)]
                                } else if let proof_admission::ProofRule::ConjunctionIntroduction(
                                    nodes,
                                ) = &hard_proof.proof.rule
                                    && nodes.len() == hard_indices.len()
                                {
                                    nodes.clone()
                                } else {
                                    let hard_arc = std::sync::Arc::new(hard_proof.proof);
                                    hard_indices
                                            .iter()
                                            .enumerate()
                                            .map(|(conjunct, &part_idx)| {
                                                std::sync::Arc::new(proof_admission::ProofNode {
                                                    conclusion: parts[part_idx].clone(),
                                                    rule: proof_admission::ProofRule::ConjunctionElimination {
                                                        conjunction: hard_arc.clone(),
                                                        conjunct,
                                                    },
                                                })
                                            })
                                            .collect()
                                };
                                let mut assumption_roots: Vec<
                                    Option<std::sync::Arc<proof_admission::ProofNode>>,
                                > = vec![None; combined_assumptions.len()];
                                let mut axiom_roots: Vec<
                                    Option<std::sync::Arc<proof_admission::ProofNode>>,
                                > = vec![None; merged_axioms.len()];
                                let mut sub_proofs = Vec::with_capacity(parts.len());
                                for (part, step) in parts.iter().zip(&part_plan) {
                                    sub_proofs.push(materialize_direct_part(
                                        part,
                                        step,
                                        &combined_assumptions,
                                        &merged_axioms,
                                        &mut assumption_roots,
                                        &mut axiom_roots,
                                        &direct_nodes,
                                        &direct_children,
                                        &hard_sub_proofs,
                                        Some(&direct_axiom_map),
                                    ));
                                }
                                let mut combined_proof = ProofEvidenceEnvelope {
                                    identity: hard_proof.identity,
                                    proof_system_marker:
                                        proof_admission::ProofSystemMarker::CURRENT,
                                    proof: proof_admission::ProofNode {
                                        conclusion: arm_goal.clone(),
                                        rule: proof_admission::ProofRule::ConjunctionIntroduction(
                                            sub_proofs,
                                        ),
                                    },
                                };
                                let selected = Hypotheses {
                                    assumption_rows: combined_assumption_rows,
                                    axiom_rows: merged_axiom_rows,
                                    assumptions: combined_assumptions,
                                    axioms: merged_axioms,
                                };
                                combined_proof.proof = proof_admission::ProofNode {
                                    conclusion: goal.clone(),
                                    rule: proof_admission::ProofRule::DisjunctionIntroduction {
                                        disjunct: std::sync::Arc::new(combined_proof.proof),
                                        index: arm_idx,
                                    },
                                };
                                return verify_and_finish(goal, selected, combined_proof);
                            }
                        }
                    }
                } else if !matches!(arm_goal, Proposition::Conjunction(_))
                    && let Some((selected, mut proof)) = try_direct_atomic_proof(
                        context,
                        &shared_index,
                        graph,
                        tables,
                        obligation,
                        point,
                        arm_goal,
                    )?
                    && selected.axioms_for(arm_goal).extra().is_empty()
                {
                    proof.proof = proof_admission::ProofNode {
                        conclusion: goal.clone(),
                        rule: proof_admission::ProofRule::DisjunctionIntroduction {
                            disjunct: std::sync::Arc::new(proof.proof),
                            index: arm_idx,
                        },
                    };
                    return verify_and_finish(goal, selected, proof);
                }
            }
            for compact in [true, false] {
                let available = if compact {
                    knowledge.borrowed_cone(graph, tables, id, concerns, point, arm_goal)?
                } else {
                    knowledge.narrowed_or_full(graph, tables, id, concerns, point, arm_goal)?
                };
                let (NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows)) = available;
                if let Some(mut proof) = search_hinted_arrival(
                    context, tables, id, obligation, arm_goal, &rows, unreached, activity, compact,
                    diagnose,
                ) {
                    proof.proof = proof_admission::ProofNode {
                        conclusion: goal.clone(),
                        rule: proof_admission::ProofRule::DisjunctionIntroduction {
                            disjunct: std::sync::Arc::new(proof.proof),
                            index: arm_idx,
                        },
                    };
                    return verify_and_finish(goal, rows, proof);
                }
            }
        }
        if let Proposition::Conjunction(parts) = &goal
            && parts.len() >= 2
            && shared_index.can_verify_hint_directly(graph)
        {
            use std::hash::BuildHasher as _;
            let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
            let mut combined_assumptions = DirectRowTable::new();
            let mut combined_axioms = DirectRowTable::new();
            let mut direct_nodes: Vec<DirectNode> = Vec::new();
            let mut direct_children: Vec<u32> = Vec::new();
            let mut part_plan: Vec<DirectPart> = Vec::with_capacity(parts.len());
            let mut hard_indices: Vec<usize> = Vec::new();
            for (part_index, part) in parts.iter().enumerate() {
                if let Some(prim) = try_direct_zero_premise_primitive(context, part) {
                    part_plan.push(DirectPart::ZeroPremise(prim));
                    continue;
                }
                let part_hash = arena::BuildIndexHasher.hash_one(part) | 1;
                if let Some(matched) = shared_index.find_dominating_proof_for_proposition(
                    graph, tables, point, used_block, used_pos, used_dom, part, part_hash,
                )? {
                    let row_id = shared_index.row_knowledge_id(matched.row_idx);
                    let row_prop = shared_index.row_proposition(tables, matched.row_idx);
                    let pos = if matched.is_axiom {
                        combined_axioms.intern(row_id, row_prop)
                    } else {
                        combined_assumptions.intern(row_id, row_prop)
                    };
                    part_plan.push(DirectPart::Matched {
                        pos,
                        is_axiom: matched.is_axiom,
                        kind: matched.kind,
                        path_len: matched.path_len,
                        path: matched.path,
                    });
                    continue;
                }
                if matches!(
                    part,
                    Proposition::Disjunction(_) | Proposition::Conjunction(_)
                ) && let Some(node_id) = try_direct_composite_node(
                    context,
                    &shared_index,
                    graph,
                    tables,
                    point,
                    used_block,
                    used_pos,
                    used_dom,
                    part,
                    0,
                    &mut combined_assumptions,
                    &mut combined_axioms,
                    &mut direct_nodes,
                    &mut direct_children,
                )? {
                    part_plan.push(DirectPart::Composite(node_id));
                    continue;
                }
                let hard_slot = hard_indices.len();
                hard_indices.push(part_index);
                part_plan.push(DirectPart::Hard(hard_slot));
            }
            if hard_indices.is_empty() {
                let (combined_assumption_rows, combined_assumptions) =
                    combined_assumptions.into_parts();
                let (combined_axiom_rows, combined_axioms) = combined_axioms.into_parts();
                let mut assumption_roots: Vec<Option<std::sync::Arc<proof_admission::ProofNode>>> =
                    vec![None; combined_assumptions.len()];
                let mut axiom_roots: Vec<Option<std::sync::Arc<proof_admission::ProofNode>>> =
                    vec![None; combined_axioms.len()];
                let mut sub_proofs = Vec::with_capacity(parts.len());
                for (part, step) in parts.iter().zip(&part_plan) {
                    sub_proofs.push(materialize_direct_part(
                        part,
                        step,
                        &combined_assumptions,
                        &combined_axioms,
                        &mut assumption_roots,
                        &mut axiom_roots,
                        &direct_nodes,
                        &direct_children,
                        &[],
                        None,
                    ));
                }
                let combined_proof = ProofEvidenceEnvelope {
                    identity: semantic_vocabulary::EvidenceIdentity::new(obligation.get())
                        .expect("obligation identities are nonzero"),
                    proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
                    proof: proof_admission::ProofNode {
                        conclusion: goal.clone(),
                        rule: proof_admission::ProofRule::ConjunctionIntroduction(sub_proofs),
                    },
                };
                let selected = Hypotheses {
                    assumption_rows: combined_assumption_rows,
                    axiom_rows: combined_axiom_rows,
                    assumptions: combined_assumptions,
                    axioms: combined_axioms,
                };
                return verify_and_finish(goal, selected, combined_proof);
            }
            if hard_indices.len() < parts.len() || disjunct_hint.is_some() {
                let hard_goal = if hard_indices.len() == 1 {
                    parts[hard_indices[0]].clone()
                } else {
                    Proposition::Conjunction(
                        hard_indices.iter().map(|&idx| parts[idx].clone()).collect(),
                    )
                };
                let mut finish_hard_proof = |hard_hyps: Hypotheses<&Proposition, &Proposition>,
                                             mut hard_proof: ProofEvidenceEnvelope|
                 -> Checked<Option<ArrivalOutcome>> {
                    let mut merged_assumptions = combined_assumptions.clone();
                    let hard_full_axioms = hard_hyps.axioms_for(&hard_goal);
                    let mut merged_axioms = DirectRowTable::from_vecs(
                        hard_hyps.axiom_rows.clone(),
                        hard_hyps.axioms.clone(),
                    );
                    let mut direct_axiom_map = Vec::with_capacity(combined_axioms.len());
                    for (&row_id, &prop) in combined_axioms.iter() {
                        direct_axiom_map.push(merged_axioms.intern(row_id, prop));
                    }
                    let mut assumption_map = Vec::with_capacity(hard_hyps.assumptions.len());
                    for (&row_id, &prop) in
                        hard_hyps.assumption_rows.iter().zip(&hard_hyps.assumptions)
                    {
                        assumption_map.push(merged_assumptions.intern(row_id, prop));
                    }
                    let (merged_assumption_rows, merged_assumptions) =
                        merged_assumptions.into_parts();
                    let (merged_axiom_rows, merged_axioms) = merged_axioms.into_parts();
                    let mut axiom_map: Vec<usize> = (0..hard_hyps.axioms.len()).collect();
                    let hard_extra = hard_full_axioms.extra();
                    if !hard_extra.is_empty() {
                        let combined_extra =
                            super::knowledge_index::extra_observation_axioms(&goal);
                        for obs_axiom in hard_extra {
                            if let Some(offset) = combined_extra
                                .iter()
                                .position(|candidate| candidate == obs_axiom)
                            {
                                axiom_map.push(merged_axioms.len() + offset);
                            } else {
                                return Ok(None);
                            }
                        }
                    }
                    if !remap_proof_into_union_fresh(
                        &mut hard_proof.proof,
                        hard_hyps.assumptions.len(),
                        hard_full_axioms.len(),
                        merged_assumptions.len(),
                        &assumption_map,
                        &axiom_map,
                    ) {
                        return Ok(None);
                    }
                    let hard_sub_proofs: Vec<std::sync::Arc<proof_admission::ProofNode>> =
                        if hard_indices.len() == 1 {
                            vec![std::sync::Arc::new(hard_proof.proof)]
                        } else if let proof_admission::ProofRule::ConjunctionIntroduction(nodes) =
                            &hard_proof.proof.rule
                            && nodes.len() == hard_indices.len()
                        {
                            nodes.clone()
                        } else {
                            let hard_arc = std::sync::Arc::new(hard_proof.proof);
                            hard_indices
                                .iter()
                                .enumerate()
                                .map(|(conjunct, &part_idx)| {
                                    std::sync::Arc::new(proof_admission::ProofNode {
                                        conclusion: parts[part_idx].clone(),
                                        rule: proof_admission::ProofRule::ConjunctionElimination {
                                            conjunction: hard_arc.clone(),
                                            conjunct,
                                        },
                                    })
                                })
                                .collect()
                        };
                    let mut assumption_roots: Vec<
                        Option<std::sync::Arc<proof_admission::ProofNode>>,
                    > = vec![None; merged_assumptions.len()];
                    let mut axiom_roots: Vec<Option<std::sync::Arc<proof_admission::ProofNode>>> =
                        vec![None; merged_axioms.len()];
                    let mut sub_proofs = Vec::with_capacity(parts.len());
                    for (part, step) in parts.iter().zip(&part_plan) {
                        sub_proofs.push(materialize_direct_part(
                            part,
                            step,
                            &merged_assumptions,
                            &merged_axioms,
                            &mut assumption_roots,
                            &mut axiom_roots,
                            &direct_nodes,
                            &direct_children,
                            &hard_sub_proofs,
                            Some(&direct_axiom_map),
                        ));
                    }
                    let combined_proof = ProofEvidenceEnvelope {
                        identity: hard_proof.identity,
                        proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
                        proof: proof_admission::ProofNode {
                            conclusion: goal.clone(),
                            rule: proof_admission::ProofRule::ConjunctionIntroduction(sub_proofs),
                        },
                    };
                    let selected = Hypotheses {
                        assumption_rows: merged_assumption_rows,
                        axiom_rows: merged_axiom_rows,
                        assumptions: merged_assumptions,
                        axioms: merged_axioms,
                    };
                    verify_and_finish(goal.clone(), selected, combined_proof).map(Some)
                };
                if let Some(arm_idx) = disjunct_hint {
                    let mut unique_disj_pos: Option<usize> = None;
                    let mut multiple_disj = false;
                    for (h_pos, &p_idx) in hard_indices.iter().enumerate() {
                        if let Proposition::Disjunction(arms) = &parts[p_idx]
                            && arm_idx < arms.len()
                        {
                            if unique_disj_pos.is_some() {
                                multiple_disj = true;
                                break;
                            }
                            unique_disj_pos = Some(h_pos);
                        }
                    }
                    if !multiple_disj && let Some(disj_pos) = unique_disj_pos {
                        let shrunk_goal = if hard_indices.len() == 1 {
                            let Proposition::Disjunction(arms) = &parts[hard_indices[0]] else {
                                unreachable!();
                            };
                            arms[arm_idx].clone()
                        } else {
                            Proposition::Conjunction(
                                hard_indices
                                    .iter()
                                    .enumerate()
                                    .map(|(h_pos, &p_idx)| {
                                        if h_pos == disj_pos {
                                            let Proposition::Disjunction(arms) = &parts[p_idx]
                                            else {
                                                unreachable!();
                                            };
                                            arms[arm_idx].clone()
                                        } else {
                                            parts[p_idx].clone()
                                        }
                                    })
                                    .collect(),
                            )
                        };
                        for compact in [true, false] {
                            let available = if compact {
                                knowledge.borrowed_cone(
                                    graph,
                                    tables,
                                    id,
                                    concerns,
                                    point,
                                    &shrunk_goal,
                                )?
                            } else {
                                knowledge.narrowed_or_full(
                                    graph,
                                    tables,
                                    id,
                                    concerns,
                                    point,
                                    &shrunk_goal,
                                )?
                            };
                            let (NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows)) =
                                available;
                            let Some(mut shrunk_proof) = search_hinted_arrival(
                                context,
                                tables,
                                id,
                                obligation,
                                &shrunk_goal,
                                &rows,
                                unreached,
                                activity,
                                compact,
                                diagnose,
                            ) else {
                                continue;
                            };
                            if hard_indices.len() == 1 {
                                shrunk_proof.proof = proof_admission::ProofNode {
                                    conclusion: hard_goal.clone(),
                                    rule: proof_admission::ProofRule::DisjunctionIntroduction {
                                        disjunct: std::sync::Arc::new(shrunk_proof.proof),
                                        index: arm_idx,
                                    },
                                };
                            } else {
                                let mut sub_nodes: Vec<std::sync::Arc<proof_admission::ProofNode>> =
                                    if let proof_admission::ProofRule::ConjunctionIntroduction(
                                        nodes,
                                    ) = &shrunk_proof.proof.rule
                                        && nodes.len() == hard_indices.len()
                                    {
                                        nodes.clone()
                                    } else {
                                        let shrunk_arc = std::sync::Arc::new(shrunk_proof.proof);
                                        let Proposition::Conjunction(shrunk_parts) = &shrunk_goal
                                        else {
                                            unreachable!();
                                        };
                                        shrunk_parts
                                                .iter()
                                                .enumerate()
                                                .map(|(conjunct, part_prop)| {
                                                    std::sync::Arc::new(proof_admission::ProofNode {
                                                        conclusion: part_prop.clone(),
                                                        rule: proof_admission::ProofRule::ConjunctionElimination {
                                                            conjunction: shrunk_arc.clone(),
                                                            conjunct,
                                                        },
                                                    })
                                                })
                                                .collect()
                                    };
                                let disj_node = std::sync::Arc::new(proof_admission::ProofNode {
                                    conclusion: parts[hard_indices[disj_pos]].clone(),
                                    rule: proof_admission::ProofRule::DisjunctionIntroduction {
                                        disjunct: sub_nodes[disj_pos].clone(),
                                        index: arm_idx,
                                    },
                                });
                                sub_nodes[disj_pos] = disj_node;
                                shrunk_proof.proof = proof_admission::ProofNode {
                                    conclusion: hard_goal.clone(),
                                    rule: proof_admission::ProofRule::ConjunctionIntroduction(
                                        sub_nodes,
                                    ),
                                };
                            }
                            if let Some(outcome) = finish_hard_proof(rows, shrunk_proof)? {
                                return Ok(outcome);
                            }
                        }
                    }
                }
                let hard_cone_assumptions_len;
                let hard_cone_axioms_len;
                let mut hard_cone_status;
                let mut hard_remap_failed = false;
                {
                    let hard_cone =
                        knowledge.borrowed_cone(graph, tables, id, concerns, point, &hard_goal)?;
                    let hard_cone_hyps = match &hard_cone {
                        NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
                    };
                    hard_cone_assumptions_len = hard_cone_hyps.assumptions.len();
                    hard_cone_axioms_len = hard_cone_hyps.axioms.len();
                    let mut probe = activity.continuation();
                    let hard_result = search_proof_evidence_compact_fast_path_status(
                        context,
                        &tables.values,
                        id,
                        obligation,
                        &hard_goal,
                        prove::PropositionSlice::Borrowed(&hard_cone_hyps.assumptions),
                        hard_cone_hyps.axioms_for(&hard_goal).slice(),
                        unreached,
                        &mut probe,
                    );
                    activity.record_continuation_work(&mut probe);
                    match hard_result {
                        Ok(proof) => {
                            let (NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows)) =
                                hard_cone;
                            if let Some(outcome) = finish_hard_proof(rows, proof)? {
                                return Ok(outcome);
                            }
                            hard_remap_failed = true;
                            hard_cone_status = None;
                        }
                        Err(status) => {
                            hard_cone_status = Some(status);
                        }
                    }
                }
                if !hard_remap_failed {
                    let mut narrowed_failure_status: Option<
                        super::knowledge_index::SearchFailureStatus,
                    > = None;
                    {
                        let hard_available = knowledge
                            .narrowed_or_full(graph, tables, id, concerns, point, &hard_goal)?;
                        let hard_hyps = match &hard_available {
                            NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => {
                                rows
                            }
                        };
                        let same_as_cone = hard_hyps.assumptions.len() == hard_cone_assumptions_len
                            && hard_hyps.axioms.len() == hard_cone_axioms_len;
                        let cone_definitive = hard_cone_status.as_ref().is_some_and(|status| {
                            !status.budget_exhausted || status.found_scalar_counterexample
                        });
                        if !same_as_cone
                            && let Some((assumption_rows, assumptions)) =
                                compact_arrival_assumptions(&hard_goal, hard_hyps)
                            && assumptions.len() < hard_hyps.assumptions.len()
                        {
                            let mut probe = activity.continuation();
                            let result = search_proof_evidence_compact_fast_path_status(
                                context,
                                &tables.values,
                                id,
                                obligation,
                                &hard_goal,
                                prove::PropositionSlice::Borrowed(&assumptions),
                                hard_hyps.axioms_for(&hard_goal).slice(),
                                unreached,
                                &mut probe,
                            );
                            activity.record_continuation_work(&mut probe);
                            if let Ok(proof) = result {
                                let (NarrowedKnowledge::Narrowed(original)
                                | NarrowedKnowledge::All(original)) = hard_available;
                                if let Some(outcome) = finish_hard_proof(
                                    Hypotheses {
                                        assumption_rows,
                                        assumptions,
                                        ..original
                                    },
                                    proof,
                                )? {
                                    return Ok(outcome);
                                }
                                hard_remap_failed = true;
                            } else if let NarrowedKnowledge::Narrowed(narrowed) = hard_available {
                                let mut narrowed_activity = activity.continuation();
                                let narrowed_result = if diagnose {
                                    search_proof_evidence_full_budget_status(
                                        context,
                                        &tables.values,
                                        id,
                                        obligation,
                                        &hard_goal,
                                        prove::PropositionSlice::Borrowed(&narrowed.assumptions),
                                        narrowed.axioms_for(&hard_goal).slice(),
                                        unreached,
                                        &mut narrowed_activity,
                                    )
                                } else {
                                    search_proof_evidence_speculative_status(
                                        context,
                                        &tables.values,
                                        id,
                                        obligation,
                                        &hard_goal,
                                        prove::PropositionSlice::Borrowed(&narrowed.assumptions),
                                        narrowed.axioms_for(&hard_goal).slice(),
                                        unreached,
                                        &mut narrowed_activity,
                                    )
                                };
                                activity.record_continuation_work(&mut narrowed_activity);
                                match narrowed_result {
                                    Ok(proof) => {
                                        if let Some(outcome) = finish_hard_proof(narrowed, proof)? {
                                            return Ok(outcome);
                                        }
                                        hard_remap_failed = true;
                                    }
                                    Err(status) => {
                                        narrowed_failure_status = Some(status);
                                    }
                                }
                            } else if let NarrowedKnowledge::All(hypotheses) = hard_available
                                && !diagnose
                            {
                                let mut all_activity = activity.continuation();
                                let all_result = search_proof_evidence_speculative_status(
                                    context,
                                    &tables.values,
                                    id,
                                    obligation,
                                    &hard_goal,
                                    prove::PropositionSlice::Borrowed(&hypotheses.assumptions),
                                    hypotheses.axioms_for(&hard_goal).slice(),
                                    unreached,
                                    &mut all_activity,
                                );
                                activity.record_continuation_work(&mut all_activity);
                                match all_result {
                                    Ok(proof) => {
                                        if let Some(outcome) = finish_hard_proof(hypotheses, proof)?
                                        {
                                            return Ok(outcome);
                                        }
                                        hard_remap_failed = true;
                                    }
                                    Err(status) => {
                                        return Err(status.refusal);
                                    }
                                }
                            }
                        } else {
                            match hard_available {
                                NarrowedKnowledge::Narrowed(narrowed) => {
                                    let narrowed_result = if same_as_cone && cone_definitive {
                                        Err(hard_cone_status
                                            .take()
                                            .expect("cone status present when cone failed"))
                                    } else {
                                        let mut narrowed_activity = activity.continuation();
                                        let res = if diagnose {
                                            search_proof_evidence_full_budget_status(
                                                context,
                                                &tables.values,
                                                id,
                                                obligation,
                                                &hard_goal,
                                                prove::PropositionSlice::Borrowed(
                                                    &narrowed.assumptions,
                                                ),
                                                narrowed.axioms_for(&hard_goal).slice(),
                                                unreached,
                                                &mut narrowed_activity,
                                            )
                                        } else {
                                            search_proof_evidence_speculative_status(
                                                context,
                                                &tables.values,
                                                id,
                                                obligation,
                                                &hard_goal,
                                                prove::PropositionSlice::Borrowed(
                                                    &narrowed.assumptions,
                                                ),
                                                narrowed.axioms_for(&hard_goal).slice(),
                                                unreached,
                                                &mut narrowed_activity,
                                            )
                                        };
                                        activity.record_continuation_work(&mut narrowed_activity);
                                        res
                                    };
                                    match narrowed_result {
                                        Ok(proof) => {
                                            if let Some(outcome) =
                                                finish_hard_proof(narrowed, proof)?
                                            {
                                                return Ok(outcome);
                                            }
                                            hard_remap_failed = true;
                                        }
                                        Err(status) => {
                                            narrowed_failure_status = Some(status);
                                        }
                                    }
                                }
                                NarrowedKnowledge::All(hypotheses) => {
                                    if !diagnose {
                                        if same_as_cone && cone_definitive {
                                            return Err(hard_cone_status
                                                .take()
                                                .expect("cone status present when cone failed")
                                                .refusal);
                                        }
                                        let mut all_activity = activity.continuation();
                                        let all_result = search_proof_evidence_speculative_status(
                                            context,
                                            &tables.values,
                                            id,
                                            obligation,
                                            &hard_goal,
                                            prove::PropositionSlice::Borrowed(
                                                &hypotheses.assumptions,
                                            ),
                                            hypotheses.axioms_for(&hard_goal).slice(),
                                            unreached,
                                            &mut all_activity,
                                        );
                                        activity.record_continuation_work(&mut all_activity);
                                        match all_result {
                                            Ok(proof) => {
                                                if let Some(outcome) =
                                                    finish_hard_proof(hypotheses, proof)?
                                                {
                                                    return Ok(outcome);
                                                }
                                                hard_remap_failed = true;
                                            }
                                            Err(status) => {
                                                return Err(status.refusal);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if !hard_remap_failed && let Some(narrowed_status) = narrowed_failure_status {
                        let edge_known_not_absurd = edge_slot.is_some_and(|slot| {
                            edge_not_absurd
                                .as_deref()
                                .is_some_and(|set| set.contains(slot))
                        });
                        if edge_known_not_absurd && !diagnose {
                            return Err(narrowed_status.refusal);
                        }
                        if !edge_known_not_absurd
                            && let Some(disconnected) =
                                knowledge.disconnected_from_last_narrow(tables, graph, point)?
                        {
                            let mut disjoint_activity = activity.continuation();
                            let disjoint_absurd = search_proof_evidence_speculative_status(
                                context,
                                &tables.values,
                                id,
                                obligation,
                                &Proposition::Falsehood,
                                prove::PropositionSlice::Borrowed(&disconnected.assumptions),
                                prove::PropositionSlice::Borrowed(&disconnected.axioms),
                                unreached,
                                &mut disjoint_activity,
                            );
                            activity.record_continuation_work(&mut disjoint_activity);
                            match disjoint_absurd {
                                Ok(mut absurd) => {
                                    let both = proof_admission::ProofNode {
                                        conclusion: Proposition::Conjunction(vec![
                                            Proposition::Falsehood,
                                            goal.clone(),
                                        ]),
                                        rule: proof_admission::ProofRule::PredicateDenotation {
                                            premise: std::sync::Arc::new(absurd.proof),
                                        },
                                    };
                                    absurd.proof = proof_admission::ProofNode {
                                        conclusion: goal.clone(),
                                        rule: proof_admission::ProofRule::ConjunctionElimination {
                                            conjunction: std::sync::Arc::new(both),
                                            conjunct: 1,
                                        },
                                    };
                                    let (evidence, used_assumptions, used_axioms) =
                                        verify_compacted(
                                            context,
                                            id,
                                            obligation,
                                            goal,
                                            disconnected,
                                            absurd,
                                        )?;
                                    return Ok(finish(evidence, used_assumptions, used_axioms));
                                }
                                Err(disjoint_status) => {
                                    if (!narrowed_status.budget_exhausted
                                        || narrowed_status.found_scalar_counterexample)
                                        && (!disjoint_status.budget_exhausted
                                            || disjoint_status.found_scalar_counterexample)
                                        && let (Some(slot), Some(set)) =
                                            (edge_slot, edge_not_absurd.as_deref_mut())
                                    {
                                        set.insert(slot);
                                    }
                                    if !diagnose {
                                        return Err(narrowed_status.refusal);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Try the smaller backward cone of influence first so provable arrivals
        // avoid constructing and searching the full undirected variable component.
        {
            let cone_available =
                knowledge.borrowed_cone(graph, tables, id, concerns, point, &goal)?;
            let cone_hypotheses = match &cone_available {
                NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
            };
            if let Some(outcome) = lookup(&shared_index, &goal, cone_hypotheses) {
                return Ok(outcome);
            }
            if let ArrivalDisposition::VerifyOnly { cache } = disposition
                && let Some(verified_goals) = verified_goals
                && let Some(matched) =
                    verified_goals.lookup(&shared_index, &goal, cone_hypotheses, cache)
            {
                if let Some(premises) = matched
                    && cache
                    && let Some(entry) = verified_arrivals.get(slot)
                {
                    let mut cell = entry.lock().expect("verified arrival");
                    *cell = Some(VerifiedArrivalEvidence {
                        premises,
                        proof: ArrivalProof::Verified(goal),
                    });
                }
                return Ok(ArrivalOutcome::Verified);
            }
            cone_assumptions_len = cone_hypotheses.assumptions.len();
            cone_axioms_len = cone_hypotheses.axioms.len();
            let mut cone_probe = activity.continuation();
            let cone_result = search_proof_evidence_compact_fast_path_status(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&cone_hypotheses.assumptions),
                cone_hypotheses.axioms_for(&goal).slice(),
                unreached,
                &mut cone_probe,
            );
            activity.record_continuation_work(&mut cone_probe);
            match cone_result {
                Ok(proof) => {
                    let (NarrowedKnowledge::Narrowed(selected) | NarrowedKnowledge::All(selected)) =
                        cone_available;
                    return verify_and_finish(goal, selected, proof);
                }
                Err(status) => {
                    cone_status = Some(status);
                }
            }
        }
    }
    let available = if independent.is_some() {
        // Even a closed arrival must name a real point and cannot conceal a
        // malformed dominating row. Only the premise walk and copies disappear.
        knowledge.check_bad_rows(graph, tables, id, concerns, point)?;
        graph.locate_with_dominance_info(point)?;
        NarrowedKnowledge::All(Hypotheses {
            assumption_rows: Vec::new(),
            axiom_rows: Vec::new(),
            assumptions: Vec::new(),
            axioms: Vec::new(),
        })
    } else {
        knowledge.narrowed_or_full(graph, tables, id, concerns, point, &goal)?
    };
    {
        let hypotheses = match &available {
            NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
        };
        if let Some(outcome) = lookup(&shared_index, &goal, hypotheses) {
            return Ok(outcome);
        }
        if let ArrivalDisposition::VerifyOnly { cache } = disposition
            && let Some(verified_goals) = verified_goals
            && let Some(matched) = verified_goals.lookup(&shared_index, &goal, hypotheses, cache)
        {
            if let Some(premises) = matched
                && cache
            {
                return Ok(ArrivalOutcome::Pending {
                    entry: VerifiedArrivalEvidence {
                        premises,
                        proof: ArrivalProof::Verified(goal),
                    },
                    share_goal: false,
                });
            }
            return Ok(ArrivalOutcome::Verified);
        }
    }
    if let Some(proof) = independent {
        let NarrowedKnowledge::All(selected) = available else {
            unreachable!("premise-free arrival has an empty context")
        };
        let envelope = ProofEvidenceEnvelope {
            identity: semantic_vocabulary::EvidenceIdentity::new(obligation.get())
                .expect("obligation identities are nonzero"),
            proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
            proof,
        };
        return verify_and_finish(goal, selected, envelope);
    }
    let hypotheses = match &available {
        NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
    };
    let same_as_cone = hypotheses.assumptions.len() == cone_assumptions_len
        && hypotheses.axioms.len() == cone_axioms_len;
    let cone_definitive = cone_status
        .as_ref()
        .is_some_and(|status| !status.budget_exhausted || status.found_scalar_counterexample);
    if !same_as_cone
        && let Some((assumption_rows, assumptions)) = compact_arrival_assumptions(&goal, hypotheses)
        && assumptions.len() < hypotheses.assumptions.len()
    {
        let mut probe = activity.take_probe();
        let result = search_proof_evidence_compact_fast_path_status(
            context,
            &tables.values,
            id,
            obligation,
            &goal,
            prove::PropositionSlice::Borrowed(&assumptions),
            hypotheses.axioms_for(&goal).slice(),
            unreached,
            &mut probe,
        );
        activity.finish_probe(probe, false);
        if let Ok(proof) = result {
            let (NarrowedKnowledge::Narrowed(original) | NarrowedKnowledge::All(original)) =
                available;
            let selected = Hypotheses {
                assumption_rows,
                assumptions,
                ..original
            };
            return verify_and_finish(goal, selected, proof);
        }
    }
    match available {
        NarrowedKnowledge::Narrowed(narrowed) => {
            let narrowed_result = if same_as_cone && cone_definitive {
                Err(cone_status
                    .take()
                    .expect("cone status present when cone failed"))
            } else {
                let mut narrowed_activity = activity.take_probe();
                let res = if diagnose {
                    search_proof_evidence_full_budget_status(
                        context,
                        &tables.values,
                        id,
                        obligation,
                        &goal,
                        prove::PropositionSlice::Borrowed(&narrowed.assumptions),
                        narrowed.axioms_for(&goal).slice(),
                        unreached,
                        &mut narrowed_activity,
                    )
                } else {
                    search_proof_evidence_speculative_status(
                        context,
                        &tables.values,
                        id,
                        obligation,
                        &goal,
                        prove::PropositionSlice::Borrowed(&narrowed.assumptions),
                        narrowed.axioms_for(&goal).slice(),
                        unreached,
                        &mut narrowed_activity,
                    )
                };
                activity.finish_probe(narrowed_activity, false);
                res
            };
            let narrowed_status = match narrowed_result {
                Ok(proof_evidence) => return verify_and_finish(goal, narrowed, proof_evidence),
                Err(status) => status,
            };
            // Every row excluded by `narrowed_or_full` is variable-disjoint from
            // `goal` and `narrowed` when the machine has no incomplete rows.
            // Disjoint premises can prove `goal` only by contradicting each other
            // (`Falsehood` -> `ex_falso`), avoiding a redundant full search over
            // the same connected component on weakenable join arrivals.
            let edge_known_not_absurd = edge_slot.is_some_and(|slot| {
                edge_not_absurd
                    .as_deref()
                    .is_some_and(|set| set.contains(slot))
            });
            if edge_known_not_absurd && !diagnose {
                return Err(narrowed_status.refusal);
            }
            if !edge_known_not_absurd
                && let Some(disconnected) =
                    knowledge.disconnected_from_last_narrow(tables, graph, point)?
            {
                let mut disjoint_activity = activity.take_probe();
                let disjoint_absurd = search_proof_evidence_speculative_status(
                    context,
                    &tables.values,
                    id,
                    obligation,
                    &Proposition::Falsehood,
                    prove::PropositionSlice::Borrowed(&disconnected.assumptions),
                    prove::PropositionSlice::Borrowed(&disconnected.axioms),
                    unreached,
                    &mut disjoint_activity,
                );
                activity.finish_probe(disjoint_activity, false);
                match disjoint_absurd {
                    Ok(mut absurd) => {
                        let both = proof_admission::ProofNode {
                            conclusion: Proposition::Conjunction(vec![
                                Proposition::Falsehood,
                                goal.clone(),
                            ]),
                            rule: proof_admission::ProofRule::PredicateDenotation {
                                premise: std::sync::Arc::new(absurd.proof),
                            },
                        };
                        absurd.proof = proof_admission::ProofNode {
                            conclusion: goal.clone(),
                            rule: proof_admission::ProofRule::ConjunctionElimination {
                                conjunction: std::sync::Arc::new(both),
                                conjunct: 1,
                            },
                        };
                        let (evidence, used_assumptions, used_axioms) =
                            verify_compacted(context, id, obligation, goal, disconnected, absurd)?;
                        return Ok(finish(evidence, used_assumptions, used_axioms));
                    }
                    Err(disjoint_status) => {
                        if (!narrowed_status.budget_exhausted
                            || narrowed_status.found_scalar_counterexample)
                            && (!disjoint_status.budget_exhausted
                                || disjoint_status.found_scalar_counterexample)
                            && let (Some(slot), Some(set)) = (edge_slot, edge_not_absurd)
                        {
                            set.insert(slot);
                        }
                        if !diagnose {
                            return Err(narrowed_status.refusal);
                        }
                    }
                }
            }
            let full = knowledge.full_borrowed(graph, tables, id, concerns, point)?;
            if let Some(outcome) = lookup(&shared_index, &goal, &full) {
                return Ok(outcome);
            }
            let proof_evidence = search_proof_evidence(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&full.assumptions),
                full.axioms_for(&goal).slice(),
                unreached,
                activity,
                counterexamples,
                diagnose,
            )?;
            verify_and_finish(goal, full, proof_evidence)
        }
        NarrowedKnowledge::All(hypotheses) => {
            if !diagnose && same_as_cone && cone_definitive {
                return Err(cone_status
                    .take()
                    .expect("cone status present when cone failed")
                    .refusal);
            }
            let proof_evidence = search_proof_evidence(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&hypotheses.assumptions),
                hypotheses.axioms_for(&goal).slice(),
                unreached,
                activity,
                counterexamples,
                diagnose,
            )?;
            verify_and_finish(goal, hypotheses, proof_evidence)
        }
    }
}

pub(crate) enum BatchedObligationOutcome {
    Immediate(Discharged),
    Deferred {
        pending: Box<PendingBatchProof>,
        mode: EvidenceMode,
    },
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn strict_rank_is_refuted_by_model(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex,
    id: MachineId,
    obligation: ObligationId,
    point: ProgramPoint,
    strict_goal: &Proposition,
    equal_goal: &Proposition,
    activity: &mut ProofSearchActivity,
) -> bool {
    let concerns = Construct::Obligation(obligation);
    let Ok(full) = knowledge.full_borrowed(graph, tables, id, concerns, point) else {
        return false;
    };
    let axioms = full.axioms_for(strict_goal);
    let mut probe_activity = activity.continuation();
    let mut prover = prove::Prover::from_slice(
        context,
        prove::PropositionSlice::Borrowed(&full.assumptions),
        axioms.slice(),
        &tables.values,
        &mut probe_activity,
    );
    if prover.prove_direct_only(strict_goal) {
        prover.recycle_scratch();
        return false;
    }
    let refuted = (prover.prove_direct_only(equal_goal) && prover.has_reachable_scalar_model())
        || prover.has_speculative_scalar_counterexample(strict_goal);
    prover.recycle_scratch();
    refuted
}

pub(crate) fn decide_indexed(
    decision: &mut DecisionContext<'_, '_>,
    target: ObligationTarget<'_>,
    call_witnesses: &[prove::CallResultWitness],
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
) -> Checked<Evidence> {
    if let Discharged::ProofEvidence(evidence) = decide_indexed_discharged(
        decision,
        target,
        call_witnesses,
        counterexamples,
        EvidenceMode::Retained,
    )? {
        return Ok(std::sync::Arc::unwrap_or_clone(evidence));
    }
    unreachable!("decide_indexed with EvidenceMode::Retained always returns ProofEvidence")
}

pub(crate) fn decide_indexed_discharged(
    decision: &mut DecisionContext<'_, '_>,
    target: ObligationTarget<'_>,
    call_witnesses: &[prove::CallResultWitness],
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    seal_mode: EvidenceMode,
) -> Checked<Discharged> {
    match decide_indexed_discharged_inner(
        decision,
        target,
        call_witnesses,
        counterexamples,
        seal_mode,
        false,
    )? {
        BatchedObligationOutcome::Immediate(discharged) => Ok(discharged),
        BatchedObligationOutcome::Deferred { .. } => {
            unreachable!("defer_verify is false")
        }
    }
}

impl Hypotheses {
    /// Formation has no graph rows. Capture only the premises the proof uses,
    /// before temporary implication premises leave scope.
    pub(crate) fn formation(
        premises: &[Proposition],
        equations: &[Proposition],
        evidence: &mut ProofEvidenceEnvelope,
    ) -> Self {
        let mut assumptions = premises.iter().collect();
        let mut axioms = equations.iter().collect();
        super::verification::compact_premises(evidence, &mut assumptions, &mut axioms);
        Self {
            assumption_rows: Vec::new(),
            axiom_rows: Vec::new(),
            assumptions: assumptions.into_iter().cloned().collect(),
            axioms: axioms.into_iter().cloned().collect(),
        }
    }

    /// Shift ambient and proof-local indices into disjoint premise ranges.
    pub(crate) fn append_formation_proof(
        &mut self,
        source: Self,
        proof: &mut terminal_psi::ProofNode,
        ambient: usize,
    ) -> bool {
        let assumptions = self.assumptions.len();
        let axioms = self.axioms.len();
        self.assumptions.extend(source.assumptions);
        self.axioms.extend(source.axioms);
        super::verification::remap_proof_into_union_fresh(
            proof,
            self.assumptions.len() - assumptions,
            self.axioms.len() - axioms,
            ambient,
            &(assumptions..self.assumptions.len()).collect::<Vec<_>>(),
            &(axioms..self.axioms.len()).collect::<Vec<_>>(),
        )
    }
}

pub(crate) fn decide_indexed_discharged_batched(
    decision: &mut DecisionContext<'_, '_>,
    target: ObligationTarget<'_>,
    call_witnesses: &[prove::CallResultWitness],
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    seal_mode: EvidenceMode,
) -> Checked<BatchedObligationOutcome> {
    decide_indexed_discharged_inner(
        decision,
        target,
        call_witnesses,
        counterexamples,
        seal_mode,
        true,
    )
}

fn decide_indexed_discharged_inner(
    decision: &mut DecisionContext<'_, '_>,
    target: ObligationTarget<'_>,
    call_witnesses: &[prove::CallResultWitness],
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    seal_mode: EvidenceMode,
    defer_verify: bool,
) -> Checked<BatchedObligationOutcome> {
    let DecisionContext {
        context,
        graph,
        tables,
        knowledge,
        id,
        activity,
        verified_goals,
    } = decision;
    let (context, graph, tables, id, verified_goals) =
        (*context, *graph, *tables, *id, *verified_goals);
    let ObligationTarget {
        obligation,
        point,
        goal,
        unreached,
    } = target;
    let concerns = Construct::Obligation(obligation);
    let proofs = verified_goals.and_then(|cache| cache.proofs.as_ref());
    let defer_cert = defer_verify && !matches!(seal_mode, EvidenceMode::Retained);
    let pass_one_context_identical =
        verified_goals.is_some_and(|table| table.pass_one_context_identical());
    let candidate_seal = proofs.and_then(|proofs| proofs.candidate(id, obligation, &goal));
    if let (Some(proofs), Some(seal)) = (proofs, candidate_seal)
        && seal.has_no_hypotheses()
    {
        knowledge.check_bad_rows(graph, tables, id, concerns, point)?;
        if proofs.records_output()
            && matches!(seal_mode, EvidenceMode::None)
            && let Some(verified_goals) = verified_goals
            && (verified_goals.contains_empty(&goal)
                || verified_goals
                    .lookup_direct(
                        &knowledge.shared_handle(),
                        graph,
                        tables,
                        point,
                        &goal,
                        false,
                    )
                    .is_some())
        {
            return Ok(BatchedObligationOutcome::Immediate(Discharged::Verified));
        }
        if pass_one_context_identical
            && let Some(discharged) =
                proofs.try_reuse_pass_one_empty_candidate(id, obligation, &goal, seal, seal_mode)
        {
            if matches!(seal_mode, EvidenceMode::None)
                && let Some(verified_goals) = verified_goals
            {
                verified_goals.insert(goal, Vec::new(), Vec::new());
            }
            return Ok(BatchedObligationOutcome::Immediate(discharged));
        }
        if defer_cert {
            if let Some(pending) = proofs.prepare_candidate_for_batch(
                id, obligation, point, &goal, seal, None, None, seal_mode,
            ) {
                return Ok(BatchedObligationOutcome::Deferred {
                    pending: Box::new(pending),
                    mode: seal_mode,
                });
            }
        } else {
            let cache = verified_goals.filter(|_| matches!(seal_mode, EvidenceMode::None));
            if let Some(discharged) = proofs.verify_candidate(
                context, id, obligation, &goal, seal, None, None, seal_mode, cache, false,
            ) {
                return Ok(BatchedObligationOutcome::Immediate(discharged));
            }
        }
    }
    let shared_index = knowledge.shared_handle();
    let post_opt_seal = proofs.and_then(|proofs| proofs.candidate_post_opt(id, obligation, &goal));
    let graft_only_seal = if candidate_seal.is_none() && post_opt_seal.is_none() {
        proofs.and_then(|proofs| proofs.candidate_for_grafting(id, obligation))
    } else {
        None
    };
    if let Some(proofs) = proofs
        && (candidate_seal.is_some() || post_opt_seal.is_some() || graft_only_seal.is_some())
    {
        let mut try_full = false;
        let cache = verified_goals.filter(|_| matches!(seal_mode, EvidenceMode::None));
        let mut decoded_candidate: Option<(terminal_codec::ObligationEvidenceParts, bool)> = None;
        let mut candidate_decoded = false;
        let mut decoded_post_opt: Option<(terminal_codec::ObligationEvidenceParts, bool)> = None;
        let mut post_opt_decoded = false;
        let mut candidate_direct_missed = false;
        let mut post_opt_direct_missed = false;
        let mut direct_checked_all = false;
        let graft_seal = candidate_seal.or(graft_only_seal);
        if defer_cert && shared_index.can_verify_hint_directly(graph) {
            if matches!(seal_mode, EvidenceMode::None)
                && let Some(verified_goals) = verified_goals
                && verified_goals
                    .lookup_direct(&shared_index, graph, tables, point, &goal, false)
                    .is_some()
            {
                return Ok(BatchedObligationOutcome::Immediate(Discharged::Verified));
            }
            if let Some(seal) = candidate_seal {
                if pass_one_context_identical
                    && let Some((discharged, premises)) = proofs
                        .try_reuse_pass_one_candidate_direct(
                            id,
                            obligation,
                            point,
                            &goal,
                            seal,
                            &shared_index,
                            graph,
                            tables,
                            seal_mode,
                        )?
                {
                    if let Some((used_assumptions, used_axioms)) = premises
                        && let Some(verified_goals) = verified_goals
                    {
                        verified_goals.insert(goal, used_assumptions, used_axioms);
                    }
                    return Ok(BatchedObligationOutcome::Immediate(discharged));
                }
                if !candidate_decoded {
                    decoded_candidate = proofs.decode_matched_candidate_parts(seal);
                    candidate_decoded = true;
                }
                if let Some(pending) = proofs.prepare_decoded_candidate_for_batch_direct(
                    id,
                    obligation,
                    point,
                    &goal,
                    seal,
                    &mut decoded_candidate,
                    &shared_index,
                    graph,
                    tables,
                    seal_mode,
                )? {
                    return Ok(BatchedObligationOutcome::Deferred {
                        pending: Box::new(pending),
                        mode: seal_mode,
                    });
                }
                candidate_direct_missed = true;
            }
            if let Some(post_opt_seal) = post_opt_seal {
                if !post_opt_decoded {
                    decoded_post_opt = proofs.decode_matched_candidate_parts(post_opt_seal);
                    post_opt_decoded = true;
                }
                if let Some(pending) = proofs.prepare_decoded_candidate_for_batch_direct(
                    id,
                    obligation,
                    point,
                    &goal,
                    post_opt_seal,
                    &mut decoded_post_opt,
                    &shared_index,
                    graph,
                    tables,
                    seal_mode,
                )? {
                    return Ok(BatchedObligationOutcome::Deferred {
                        pending: Box::new(pending),
                        mode: seal_mode,
                    });
                }
                post_opt_direct_missed = true;
            }
            if !proofs.records_output() {
                if !candidate_decoded && let Some(seal) = graft_seal {
                    decoded_candidate = proofs.decode_matched_candidate_parts(seal);
                    candidate_decoded = true;
                }
                if let Some((parts, _)) = decoded_candidate.as_ref()
                    && let Some(pending) = proofs
                        .prepare_decoded_grafted_candidate_for_batch_direct(
                            obligation,
                            point,
                            &goal,
                            parts,
                            &shared_index,
                            graph,
                            tables,
                            seal_mode,
                        )?
                {
                    return Ok(BatchedObligationOutcome::Deferred {
                        pending: Box::new(pending),
                        mode: seal_mode,
                    });
                }
            }
            direct_checked_all = true;
        }
        if !direct_checked_all {
            if defer_cert && !candidate_decoded {
                decoded_candidate =
                    graft_seal.and_then(|seal| proofs.decode_matched_candidate_parts(seal));
            }
            if defer_cert && !post_opt_decoded {
                decoded_post_opt =
                    post_opt_seal.and_then(|seal| proofs.decode_matched_candidate_parts(seal));
            }
            let try_seal =
                |seal: &terminal_codec::ObligationEvidenceSeal,
                 decoded_slot: &mut Option<(terminal_codec::ObligationEvidenceParts, bool)>,
                 live: Option<&Hypotheses<&Proposition, &Proposition>>|
                 -> Option<BatchedObligationOutcome> {
                    if defer_cert {
                        proofs
                            .prepare_decoded_candidate_for_batch(
                                id,
                                obligation,
                                point,
                                &goal,
                                seal,
                                decoded_slot,
                                live,
                                Some(&shared_index),
                                seal_mode,
                            )
                            .map(|pending| BatchedObligationOutcome::Deferred {
                                pending: Box::new(pending),
                                mode: seal_mode,
                            })
                    } else {
                        proofs
                            .verify_candidate(
                                context,
                                id,
                                obligation,
                                &goal,
                                seal,
                                live,
                                Some(&shared_index),
                                seal_mode,
                                cache,
                                false,
                            )
                            .map(BatchedObligationOutcome::Immediate)
                    }
                };
            let try_graft =
                |seal: &terminal_codec::ObligationEvidenceSeal,
                 decoded_slot: &Option<(terminal_codec::ObligationEvidenceParts, bool)>,
                 live: &Hypotheses<&Proposition, &Proposition>|
                 -> Option<BatchedObligationOutcome> {
                    if defer_cert {
                        let (parts, _) = decoded_slot.as_ref()?;
                        proofs
                            .prepare_decoded_grafted_candidate_for_batch(
                                obligation,
                                point,
                                &goal,
                                parts,
                                live,
                                Some(&shared_index),
                                Some(&tables.values),
                                seal_mode,
                            )
                            .map(|pending| BatchedObligationOutcome::Deferred {
                                pending: Box::new(pending),
                                mode: seal_mode,
                            })
                    } else {
                        proofs
                            .verify_grafted_candidate(
                                context,
                                id,
                                obligation,
                                &goal,
                                seal,
                                live,
                                Some(&shared_index),
                                Some(&tables.values),
                                seal_mode,
                                cache,
                            )
                            .map(BatchedObligationOutcome::Immediate)
                    }
                };
            {
                let available =
                    knowledge.borrowed_cone(graph, tables, id, concerns, point, &goal)?;
                let initial = match &available {
                    NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
                };
                if matches!(seal_mode, EvidenceMode::None)
                    && let Some(verified_goals) = verified_goals
                    && verified_goals
                        .lookup(&shared_index, &goal, initial, false)
                        .is_some()
                {
                    return Ok(BatchedObligationOutcome::Immediate(Discharged::Verified));
                }
                if !candidate_direct_missed
                    && let Some(seal) = candidate_seal
                    && let Some(outcome) = try_seal(seal, &mut decoded_candidate, Some(initial))
                {
                    return Ok(outcome);
                }
                if !post_opt_direct_missed && let Some(post_opt_seal) = post_opt_seal {
                    let live = if post_opt_seal.has_no_hypotheses() {
                        None
                    } else {
                        Some(initial)
                    };
                    if let Some(outcome) = try_seal(post_opt_seal, &mut decoded_post_opt, live) {
                        return Ok(outcome);
                    }
                }
                if matches!(available, NarrowedKnowledge::Narrowed(_)) {
                    try_full = true;
                } else if !proofs.records_output()
                    && let Some(seal) = graft_seal
                    && let Some(outcome) = try_graft(seal, &decoded_candidate, initial)
                {
                    return Ok(outcome);
                }
            }
            if try_full {
                let full = knowledge.full_borrowed(graph, tables, id, concerns, point)?;
                if !candidate_direct_missed
                    && let Some(seal) = candidate_seal
                    && let Some(outcome) = try_seal(seal, &mut decoded_candidate, Some(&full))
                {
                    return Ok(outcome);
                }
                if !post_opt_direct_missed
                    && let Some(post_opt_seal) = post_opt_seal
                    && let Some(outcome) =
                        try_seal(post_opt_seal, &mut decoded_post_opt, Some(&full))
                {
                    return Ok(outcome);
                }
                if !proofs.records_output()
                    && let Some(seal) = graft_seal
                    && let Some(outcome) = try_graft(seal, &decoded_candidate, &full)
                {
                    return Ok(outcome);
                }
            }
        }
        proofs.search();
    }
    if matches!(seal_mode, EvidenceMode::None)
        && let Some(verified_goals) = verified_goals
        && verified_goals
            .lookup_direct(&shared_index, graph, tables, point, &goal, false)
            .is_some()
    {
        return Ok(BatchedObligationOutcome::Immediate(Discharged::Verified));
    }
    let mark_search_deferred = !shared_index.can_verify_hint_directly(graph);
    if !mark_search_deferred
        && let Some(proofs) = proofs
        && candidate_seal.is_none()
        && post_opt_seal.is_none()
        && graft_only_seal.is_none()
    {
        proofs.search();
    }
    let finish_verify = |goal: Proposition,
                         selected: Hypotheses<&Proposition, &Proposition>,
                         proof_evidence: ProofEvidenceEnvelope|
     -> Checked<BatchedObligationOutcome> {
        match seal_mode {
            EvidenceMode::None => {
                if defer_verify {
                    return Ok(BatchedObligationOutcome::Deferred {
                        pending: Box::new(prepare_pending_batch_proof(
                            obligation,
                            point,
                            goal,
                            selected,
                            proof_evidence,
                        )),
                        mode: seal_mode,
                    });
                }
                let (used_assumptions, used_axioms, accepted_proof, _used_rows) =
                    verify_compacted_only(
                        context,
                        id,
                        obligation,
                        &goal,
                        selected,
                        proof_evidence,
                    )?;
                if let Some(proofs) = proofs {
                    proofs.record(
                        id,
                        obligation,
                        &goal,
                        &used_assumptions,
                        &used_axioms,
                        &accepted_proof,
                    );
                }
                if let Some(verified_goals) = verified_goals {
                    verified_goals.insert(goal, used_assumptions, used_axioms);
                }
                Ok(BatchedObligationOutcome::Immediate(Discharged::Verified))
            }
            EvidenceMode::OperationSafety => {
                if defer_verify {
                    return Ok(BatchedObligationOutcome::Deferred {
                        pending: Box::new(prepare_pending_batch_proof(
                            obligation,
                            point,
                            goal,
                            selected,
                            proof_evidence,
                        )),
                        mode: seal_mode,
                    });
                }
                let (used_assumptions, used_axioms, accepted_proof, _used_rows) =
                    verify_compacted_only(
                        context,
                        id,
                        obligation,
                        &goal,
                        selected,
                        proof_evidence,
                    )?;
                let observed =
                    super::knowledge_index::formed_observation_axioms(&goal, &used_axioms);
                let encoding_refusal = |error| Refusal {
                    reason: RefusalReason::ForeignIdentity,
                    site: terminal_check_tables::RefusalSite::Machine(
                        id,
                        Construct::Obligation(obligation),
                    ),
                    source_span: None,
                    detail: format!("evidence encoding {error:?}").into_boxed_str(),
                    obligation: None,
                };
                let seal = match observed {
                    std::borrow::Cow::Borrowed(_) => {
                        let seal = terminal_codec::ObligationEvidenceSeal::seal(
                            id,
                            obligation,
                            &goal,
                            &used_assumptions,
                            &used_axioms,
                            &accepted_proof,
                        )
                        .map_err(encoding_refusal)?;
                        if let Some(proofs) = proofs {
                            proofs.record_seal(seal.clone());
                        }
                        seal
                    }
                    std::borrow::Cow::Owned(observed_axioms) => {
                        if let Some(proofs) = proofs {
                            proofs.record(
                                id,
                                obligation,
                                &goal,
                                &used_assumptions,
                                &used_axioms,
                                &accepted_proof,
                            );
                        }
                        terminal_codec::ObligationEvidenceSeal::seal(
                            id,
                            obligation,
                            &goal,
                            &used_assumptions,
                            &observed_axioms,
                            &accepted_proof,
                        )
                        .map_err(encoding_refusal)?
                    }
                };
                Ok(BatchedObligationOutcome::Immediate(
                    Discharged::OperationSeal(std::sync::Arc::new(seal)),
                ))
            }
            EvidenceMode::CollectionRequirement => {
                if defer_verify {
                    return Ok(BatchedObligationOutcome::Deferred {
                        pending: Box::new(prepare_pending_batch_proof(
                            obligation,
                            point,
                            goal,
                            selected,
                            proof_evidence,
                        )),
                        mode: seal_mode,
                    });
                }
                let (evidence, assumptions, axioms) =
                    verify_compacted(context, id, obligation, goal, selected, proof_evidence)?;
                if let Some(proofs) = proofs {
                    proofs.record(
                        id,
                        obligation,
                        &evidence.goal,
                        &assumptions,
                        &axioms,
                        &evidence.proof_evidence,
                    );
                }
                if let Some(verified_goals) = verified_goals {
                    verified_goals.insert(evidence.goal.clone(), assumptions, axioms);
                }
                Ok(BatchedObligationOutcome::Immediate(
                    Discharged::ProofEvidence(std::sync::Arc::new(evidence)),
                ))
            }
            EvidenceMode::Retained => {
                if let Some(proofs) = proofs
                    && proofs.records_output()
                {
                    let (evidence, assumptions, axioms, compacted_proof) =
                        verify_indexed_with_premises(
                            context,
                            id,
                            obligation,
                            goal,
                            selected,
                            proof_evidence,
                        )?;
                    proofs.record(
                        id,
                        obligation,
                        &evidence.goal,
                        &assumptions,
                        &axioms,
                        &compacted_proof,
                    );
                    Ok(BatchedObligationOutcome::Immediate(
                        Discharged::ProofEvidence(std::sync::Arc::new(evidence)),
                    ))
                } else {
                    let evidence =
                        verify_indexed(context, id, obligation, goal, selected, proof_evidence)?;
                    Ok(BatchedObligationOutcome::Immediate(
                        Discharged::ProofEvidence(std::sync::Arc::new(evidence)),
                    ))
                }
            }
        }
    };
    let concerns = Construct::Obligation(obligation);
    if !matches!(seal_mode, EvidenceMode::Retained) && shared_index.can_verify_hint_directly(graph)
    {
        if !matches!(&goal, Proposition::Conjunction(_)) {
            if let Some((selected, proof)) = try_direct_atomic_proof(
                context,
                &shared_index,
                graph,
                tables,
                obligation,
                point,
                &goal,
            )? {
                return finish_verify(goal, selected, proof);
            }
        } else if let Proposition::Conjunction(parts) = &goal
            && !parts.is_empty()
        {
            use std::hash::BuildHasher as _;
            let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
            let mut combined_assumptions = DirectRowTable::new();
            let mut combined_axioms = DirectRowTable::new();
            let mut direct_nodes: Vec<DirectNode> = Vec::new();
            let mut direct_children: Vec<u32> = Vec::new();
            let mut part_plan: Vec<DirectPart> = Vec::with_capacity(parts.len());
            let mut hard_indices: Vec<usize> = Vec::new();
            for (part_index, part) in parts.iter().enumerate() {
                if let Some(prim) = try_direct_zero_premise_primitive(context, part) {
                    part_plan.push(DirectPart::ZeroPremise(prim));
                    continue;
                }
                let part_hash = arena::BuildIndexHasher.hash_one(part) | 1;
                if let Some(matched) = shared_index.find_dominating_proof_for_proposition(
                    graph, tables, point, used_block, used_pos, used_dom, part, part_hash,
                )? {
                    let row_id = shared_index.row_knowledge_id(matched.row_idx);
                    let row_prop = shared_index.row_proposition(tables, matched.row_idx);
                    let pos = if matched.is_axiom {
                        combined_axioms.intern(row_id, row_prop)
                    } else {
                        combined_assumptions.intern(row_id, row_prop)
                    };
                    part_plan.push(DirectPart::Matched {
                        pos,
                        is_axiom: matched.is_axiom,
                        kind: matched.kind,
                        path_len: matched.path_len,
                        path: matched.path,
                    });
                    continue;
                }
                if matches!(
                    part,
                    Proposition::Disjunction(_) | Proposition::Conjunction(_)
                ) && let Some(node_id) = try_direct_composite_node(
                    context,
                    &shared_index,
                    graph,
                    tables,
                    point,
                    used_block,
                    used_pos,
                    used_dom,
                    part,
                    0,
                    &mut combined_assumptions,
                    &mut combined_axioms,
                    &mut direct_nodes,
                    &mut direct_children,
                )? {
                    part_plan.push(DirectPart::Composite(node_id));
                    continue;
                }
                let hard_slot = hard_indices.len();
                hard_indices.push(part_index);
                part_plan.push(DirectPart::Hard(hard_slot));
            }
            if hard_indices.is_empty() {
                let (combined_assumption_rows, combined_assumptions) =
                    combined_assumptions.into_parts();
                let (combined_axiom_rows, combined_axioms) = combined_axioms.into_parts();
                let mut assumption_roots: Vec<Option<std::sync::Arc<proof_admission::ProofNode>>> =
                    vec![None; combined_assumptions.len()];
                let mut axiom_roots: Vec<Option<std::sync::Arc<proof_admission::ProofNode>>> =
                    vec![None; combined_axioms.len()];
                let mut sub_proofs = Vec::with_capacity(parts.len());
                for (part, step) in parts.iter().zip(&part_plan) {
                    sub_proofs.push(materialize_direct_part(
                        part,
                        step,
                        &combined_assumptions,
                        &combined_axioms,
                        &mut assumption_roots,
                        &mut axiom_roots,
                        &direct_nodes,
                        &direct_children,
                        &[],
                        None,
                    ));
                }
                let combined_proof = ProofEvidenceEnvelope {
                    identity: semantic_vocabulary::EvidenceIdentity::new(obligation.get())
                        .expect("obligation identities are nonzero"),
                    proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
                    proof: proof_admission::ProofNode {
                        conclusion: goal.clone(),
                        rule: proof_admission::ProofRule::ConjunctionIntroduction(sub_proofs),
                    },
                };
                let selected = Hypotheses {
                    assumption_rows: combined_assumption_rows,
                    axiom_rows: combined_axiom_rows,
                    assumptions: combined_assumptions,
                    axioms: combined_axioms,
                };
                return finish_verify(goal, selected, combined_proof);
            }
            if hard_indices.len() < parts.len() {
                let hard_goal = if hard_indices.len() == 1 {
                    parts[hard_indices[0]].clone()
                } else {
                    Proposition::Conjunction(
                        hard_indices.iter().map(|&idx| parts[idx].clone()).collect(),
                    )
                };
                let hard_cone =
                    knowledge.borrowed_cone(graph, tables, id, concerns, point, &hard_goal)?;
                let hard_hyps = match &hard_cone {
                    NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
                };
                let mut probe = activity.continuation();
                let hard_result = search_proof_evidence_full_budget(
                    context,
                    &tables.values,
                    id,
                    obligation,
                    &hard_goal,
                    prove::PropositionSlice::Borrowed(&hard_hyps.assumptions),
                    hard_hyps.axioms_for(&hard_goal).slice(),
                    unreached,
                    &mut probe,
                );
                activity.record_continuation_work(&mut probe);
                if let Ok(mut hard_proof) = hard_result {
                    let (NarrowedKnowledge::Narrowed(hard_hyps)
                    | NarrowedKnowledge::All(hard_hyps)) = hard_cone;
                    let mut merged_assumptions = combined_assumptions.clone();
                    let hard_full_axioms = hard_hyps.axioms_for(&hard_goal);
                    let mut merged_axioms = DirectRowTable::from_vecs(
                        hard_hyps.axiom_rows.clone(),
                        hard_hyps.axioms.clone(),
                    );
                    let mut direct_axiom_map = Vec::with_capacity(combined_axioms.len());
                    for (&row_id, &prop) in combined_axioms.iter() {
                        direct_axiom_map.push(merged_axioms.intern(row_id, prop));
                    }
                    let mut assumption_map = Vec::with_capacity(hard_hyps.assumptions.len());
                    for (&row_id, &prop) in
                        hard_hyps.assumption_rows.iter().zip(&hard_hyps.assumptions)
                    {
                        assumption_map.push(merged_assumptions.intern(row_id, prop));
                    }
                    let (merged_assumption_rows, merged_assumptions) =
                        merged_assumptions.into_parts();
                    let (merged_axiom_rows, merged_axioms) = merged_axioms.into_parts();
                    let mut axiom_map: Vec<usize> = (0..hard_hyps.axioms.len()).collect();
                    let mut extra_ok = true;
                    let hard_extra = hard_full_axioms.extra();
                    if !hard_extra.is_empty() {
                        let combined_extra =
                            super::knowledge_index::extra_observation_axioms(&goal);
                        for obs_axiom in hard_extra {
                            if let Some(offset) = combined_extra
                                .iter()
                                .position(|candidate| candidate == obs_axiom)
                            {
                                axiom_map.push(merged_axioms.len() + offset);
                            } else {
                                extra_ok = false;
                                break;
                            }
                        }
                    }
                    if extra_ok
                        && remap_proof_into_union_fresh(
                            &mut hard_proof.proof,
                            hard_hyps.assumptions.len(),
                            hard_full_axioms.len(),
                            merged_assumptions.len(),
                            &assumption_map,
                            &axiom_map,
                        )
                    {
                        let hard_sub_proofs: Vec<std::sync::Arc<proof_admission::ProofNode>> =
                            if hard_indices.len() == 1 {
                                vec![std::sync::Arc::new(hard_proof.proof)]
                            } else if let proof_admission::ProofRule::ConjunctionIntroduction(nodes) =
                                &hard_proof.proof.rule
                                && nodes.len() == hard_indices.len()
                            {
                                nodes.clone()
                            } else {
                                let hard_arc = std::sync::Arc::new(hard_proof.proof);
                                hard_indices
                                    .iter()
                                    .enumerate()
                                    .map(|(conjunct, &part_idx)| {
                                        std::sync::Arc::new(proof_admission::ProofNode {
                                            conclusion: parts[part_idx].clone(),
                                            rule:
                                                proof_admission::ProofRule::ConjunctionElimination {
                                                    conjunction: hard_arc.clone(),
                                                    conjunct,
                                                },
                                        })
                                    })
                                    .collect()
                            };
                        let mut assumption_roots: Vec<
                            Option<std::sync::Arc<proof_admission::ProofNode>>,
                        > = vec![None; merged_assumptions.len()];
                        let mut axiom_roots: Vec<
                            Option<std::sync::Arc<proof_admission::ProofNode>>,
                        > = vec![None; merged_axioms.len()];
                        let mut sub_proofs = Vec::with_capacity(parts.len());
                        for (part, step) in parts.iter().zip(&part_plan) {
                            sub_proofs.push(materialize_direct_part(
                                part,
                                step,
                                &merged_assumptions,
                                &merged_axioms,
                                &mut assumption_roots,
                                &mut axiom_roots,
                                &direct_nodes,
                                &direct_children,
                                &hard_sub_proofs,
                                Some(&direct_axiom_map),
                            ));
                        }
                        let combined_proof = ProofEvidenceEnvelope {
                            identity: hard_proof.identity,
                            proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
                            proof: proof_admission::ProofNode {
                                conclusion: goal.clone(),
                                rule: proof_admission::ProofRule::ConjunctionIntroduction(
                                    sub_proofs,
                                ),
                            },
                        };
                        let selected = Hypotheses {
                            assumption_rows: merged_assumption_rows,
                            axiom_rows: merged_axiom_rows,
                            assumptions: merged_assumptions,
                            axioms: merged_axioms,
                        };
                        return finish_verify(goal, selected, combined_proof);
                    }
                }
            }
        }
    }
    let available = knowledge.borrowed_cone(graph, tables, id, concerns, point, &goal)?;
    if matches!(seal_mode, EvidenceMode::None)
        && let Some(verified_goals) = verified_goals
    {
        let initial = match &available {
            NarrowedKnowledge::Narrowed(rows) | NarrowedKnowledge::All(rows) => rows,
        };
        if verified_goals
            .lookup(&shared_index, &goal, initial, false)
            .is_some()
        {
            return Ok(BatchedObligationOutcome::Immediate(Discharged::Verified));
        }
    }
    if mark_search_deferred
        && let Some(proofs) = proofs
        && candidate_seal.is_none()
        && post_opt_seal.is_none()
    {
        proofs.search();
    }
    match available {
        NarrowedKnowledge::Narrowed(narrowed) => {
            let cone_assumptions_len = narrowed.assumptions.len();
            let cone_axioms_len = narrowed.axioms.len();
            let mut narrowed_activity = activity.continuation();
            let narrowed_result = search_proof_evidence_full_budget(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&narrowed.assumptions),
                narrowed.axioms_for(&goal).slice(),
                unreached,
                &mut narrowed_activity,
            );
            activity.finish_probe(narrowed_activity, false);
            if let Ok(proof_evidence) = narrowed_result {
                return finish_verify(goal, narrowed, proof_evidence);
            }
            let component =
                knowledge.narrowed_or_full(graph, tables, id, concerns, point, &goal)?;
            if let NarrowedKnowledge::Narrowed(component_rows) = component
                && (component_rows.assumptions.len() != cone_assumptions_len
                    || component_rows.axioms.len() != cone_axioms_len)
            {
                let mut component_activity = activity.continuation();
                let component_result = search_proof_evidence_full_budget(
                    context,
                    &tables.values,
                    id,
                    obligation,
                    &goal,
                    prove::PropositionSlice::Borrowed(&component_rows.assumptions),
                    component_rows.axioms_for(&goal).slice(),
                    unreached,
                    &mut component_activity,
                );
                activity.record_continuation_work(&mut component_activity);
                if let Ok(proof_evidence) = component_result {
                    return finish_verify(goal, component_rows, proof_evidence);
                }
            }
            let full = knowledge.full_borrowed(graph, tables, id, concerns, point)?;
            let proof_evidence = search_proof_evidence_with_witnesses(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&full.assumptions),
                full.axioms_for(&goal).slice(),
                unreached,
                call_witnesses,
                activity,
                counterexamples,
                true,
            )?;
            finish_verify(goal, full, proof_evidence)
        }
        NarrowedKnowledge::All(hypotheses) => {
            let proof_evidence = search_proof_evidence_with_witnesses(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                prove::PropositionSlice::Borrowed(&hypotheses.assumptions),
                hypotheses.axioms_for(&goal).slice(),
                unreached,
                call_witnesses,
                activity,
                counterexamples,
                true,
            )?;
            finish_verify(goal, hypotheses, proof_evidence)
        }
    }
}

#[derive(Clone, Copy)]
enum DirectZeroPremise {
    Truth,
    Reflexive,
    ClosedInteger,
    CarrierBound,
    ReflexiveLessOrEqual,
}

enum DirectPart {
    ZeroPremise(DirectZeroPremise),
    Matched {
        pos: usize,
        is_axiom: bool,
        kind: super::knowledge_index::DirectMatchKind,
        path_len: u8,
        path: [u16; 6],
    },
    Composite(u32),
    Hard(usize),
}

enum DirectNode {
    ZeroPremise(DirectZeroPremise),
    Matched {
        pos: usize,
        is_axiom: bool,
        kind: super::knowledge_index::DirectMatchKind,
        path_len: u8,
        path: [u16; 6],
    },
    Conjunction {
        child_start: u32,
        child_len: u32,
    },
    Disjunction {
        index: usize,
        child: u32,
    },
}

const MAX_DIRECT_COMPOSITE_DEPTH: u8 = 4;

/// Deduplicated `(KnowledgeId, &Proposition)` table for direct wide-conjunction
/// assembly. Stays inline below `INLINE_LIMIT` and promotes to an open-addressed
/// index table at `>= 16` rows so wide conjunctions deduplicate in O(1) amortized.
#[derive(Clone)]
struct DirectRowTable<'t> {
    rows: Vec<terminal_check_tables::KnowledgeId>,
    propositions: Vec<&'t Proposition>,
    slots: Vec<u32>,
}

impl<'t> DirectRowTable<'t> {
    const INLINE_LIMIT: usize = 16;
    const EMPTY_SLOT: u32 = u32::MAX;

    fn new() -> Self {
        Self {
            rows: Vec::new(),
            propositions: Vec::new(),
            slots: Vec::new(),
        }
    }

    fn from_vecs(
        rows: Vec<terminal_check_tables::KnowledgeId>,
        propositions: Vec<&'t Proposition>,
    ) -> Self {
        Self {
            rows,
            propositions,
            slots: Vec::new(),
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.rows.len()
    }

    #[inline]
    fn iter(
        &self,
    ) -> std::iter::Zip<
        std::slice::Iter<'_, terminal_check_tables::KnowledgeId>,
        std::slice::Iter<'_, &'t Proposition>,
    > {
        self.rows.iter().zip(&self.propositions)
    }

    #[inline]
    fn into_parts(
        self,
    ) -> (
        Vec<terminal_check_tables::KnowledgeId>,
        Vec<&'t Proposition>,
    ) {
        (self.rows, self.propositions)
    }

    #[inline]
    fn hash_row(row_id: terminal_check_tables::KnowledgeId) -> usize {
        let mixed = row_id.get().wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 30)).wrapping_mul(0x94d0_49bb_1331_11eb) as usize
    }

    fn rebuild_slots(&mut self) {
        let slot_capacity = ((self.rows.len() * 10) / 7 + 1).next_power_of_two().max(32);
        let mut next_slots = vec![Self::EMPTY_SLOT; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (row_index, &row_id) in self.rows.iter().enumerate() {
            let entry_slot = u32::try_from(row_index).expect("direct row table exceeded u32 limit");
            assert!(
                entry_slot != Self::EMPTY_SLOT,
                "direct row table exceeded u32 limit"
            );
            let mut probe = Self::hash_row(row_id) & slot_mask;
            loop {
                let existing = next_slots[probe];
                if existing == Self::EMPTY_SLOT {
                    next_slots[probe] = entry_slot;
                    break;
                }
                if self.rows[existing as usize] == row_id {
                    break;
                }
                probe = (probe + 1) & slot_mask;
            }
        }
        self.slots = next_slots;
    }

    fn intern(
        &mut self,
        row_id: terminal_check_tables::KnowledgeId,
        proposition: &'t Proposition,
    ) -> usize {
        if self.slots.is_empty() && self.rows.len() >= Self::INLINE_LIMIT {
            self.rebuild_slots();
        }
        if self.slots.is_empty() {
            if let Some(existing) = self.rows.iter().position(|&id| id == row_id) {
                return existing;
            }
            let next_index = self.rows.len();
            self.rows.push(row_id);
            self.propositions.push(proposition);
            if self.rows.len() >= Self::INLINE_LIMIT {
                self.rebuild_slots();
            }
            return next_index;
        }
        let slot_mask = self.slots.len() - 1;
        let mut probe = Self::hash_row(row_id) & slot_mask;
        loop {
            let entry = self.slots[probe];
            if entry == Self::EMPTY_SLOT {
                break;
            }
            let existing = entry as usize;
            if self.rows[existing] == row_id {
                return existing;
            }
            probe = (probe + 1) & slot_mask;
        }
        let next_index = self.rows.len();
        self.rows.push(row_id);
        self.propositions.push(proposition);
        if (self.rows.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots();
        } else {
            let entry_slot =
                u32::try_from(next_index).expect("direct row table exceeded u32 limit");
            assert!(
                entry_slot != Self::EMPTY_SLOT,
                "direct row table exceeded u32 limit"
            );
            self.slots[probe] = entry_slot;
        }
        next_index
    }

    fn truncate(&mut self, saved_len: usize) {
        if saved_len >= self.rows.len() {
            return;
        }
        self.rows.truncate(saved_len);
        self.propositions.truncate(saved_len);
        if !self.slots.is_empty() {
            if saved_len < Self::INLINE_LIMIT {
                self.slots.clear();
            } else {
                self.rebuild_slots();
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn try_direct_composite_node<'t>(
    context: &PropositionContext,
    shared_index: &'t SharedKnowledgeIndex,
    graph: &Graph,
    tables: &'t MachineTables,
    point: ProgramPoint,
    used_block: semantic_vocabulary::BlockId,
    used_pos: usize,
    used_dom: &terminal_semantics::control_graph::DominanceInterval,
    goal: &Proposition,
    depth: u8,
    combined_assumptions: &mut DirectRowTable<'t>,
    combined_axioms: &mut DirectRowTable<'t>,
    nodes: &mut Vec<DirectNode>,
    children: &mut Vec<u32>,
) -> Checked<Option<u32>> {
    use std::hash::BuildHasher as _;
    if let Some(prim) = try_direct_zero_premise_primitive(context, goal) {
        let id = nodes.len() as u32;
        nodes.push(DirectNode::ZeroPremise(prim));
        return Ok(Some(id));
    }
    let goal_hash = arena::BuildIndexHasher.hash_one(goal) | 1;
    if let Some(matched) = shared_index.find_dominating_proof_for_proposition(
        graph, tables, point, used_block, used_pos, used_dom, goal, goal_hash,
    )? {
        let row_id = shared_index.row_knowledge_id(matched.row_idx);
        let row_prop = shared_index.row_proposition(tables, matched.row_idx);
        let pos = if matched.is_axiom {
            combined_axioms.intern(row_id, row_prop)
        } else {
            combined_assumptions.intern(row_id, row_prop)
        };
        let id = nodes.len() as u32;
        nodes.push(DirectNode::Matched {
            pos,
            is_axiom: matched.is_axiom,
            kind: matched.kind,
            path_len: matched.path_len,
            path: matched.path,
        });
        return Ok(Some(id));
    }
    if depth >= MAX_DIRECT_COMPOSITE_DEPTH {
        return Ok(None);
    }
    match goal {
        Proposition::Conjunction(parts) if !parts.is_empty() => {
            let saved_a = combined_assumptions.len();
            let saved_x = combined_axioms.len();
            let saved_nodes = nodes.len();
            let saved_children = children.len();
            let mut local_children = Vec::with_capacity(parts.len());
            for part in parts {
                if let Some(child_id) = try_direct_composite_node(
                    context,
                    shared_index,
                    graph,
                    tables,
                    point,
                    used_block,
                    used_pos,
                    used_dom,
                    part,
                    depth + 1,
                    combined_assumptions,
                    combined_axioms,
                    nodes,
                    children,
                )? {
                    local_children.push(child_id);
                } else {
                    combined_assumptions.truncate(saved_a);
                    combined_axioms.truncate(saved_x);
                    nodes.truncate(saved_nodes);
                    children.truncate(saved_children);
                    return Ok(None);
                }
            }
            let child_start = children.len() as u32;
            let child_len = local_children.len() as u32;
            children.extend_from_slice(&local_children);
            let id = nodes.len() as u32;
            nodes.push(DirectNode::Conjunction {
                child_start,
                child_len,
            });
            Ok(Some(id))
        }
        Proposition::Disjunction(arms) if !arms.is_empty() => {
            for (arm_index, arm) in arms.iter().enumerate() {
                let saved_a = combined_assumptions.len();
                let saved_x = combined_axioms.len();
                let saved_nodes = nodes.len();
                let saved_children = children.len();
                if let Some(child_id) = try_direct_composite_node(
                    context,
                    shared_index,
                    graph,
                    tables,
                    point,
                    used_block,
                    used_pos,
                    used_dom,
                    arm,
                    depth + 1,
                    combined_assumptions,
                    combined_axioms,
                    nodes,
                    children,
                )? {
                    let id = nodes.len() as u32;
                    nodes.push(DirectNode::Disjunction {
                        index: arm_index,
                        child: child_id,
                    });
                    return Ok(Some(id));
                }
                combined_assumptions.truncate(saved_a);
                combined_axioms.truncate(saved_x);
                nodes.truncate(saved_nodes);
                children.truncate(saved_children);
            }
            Ok(None)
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
        | Proposition::ModelSpecificWritten { .. } => Ok(None),
    }
}

#[allow(clippy::too_many_arguments)]
fn materialize_direct_node(
    goal: &Proposition,
    node_id: u32,
    nodes: &[DirectNode],
    children: &[u32],
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
    assumption_roots: &mut [Option<std::sync::Arc<proof_admission::ProofNode>>],
    axiom_roots: &mut [Option<std::sync::Arc<proof_admission::ProofNode>>],
    direct_axiom_map: Option<&[usize]>,
) -> std::sync::Arc<proof_admission::ProofNode> {
    match nodes[node_id as usize] {
        DirectNode::ZeroPremise(prim) => std::sync::Arc::new(build_zero_premise_node(goal, prim)),
        DirectNode::Matched {
            pos,
            is_axiom,
            kind,
            path_len,
            path,
        } => {
            let (root_prop, root_node) = if is_axiom {
                let mapped_pos = direct_axiom_map.map_or(pos, |map| map[pos]);
                let prop = axioms[mapped_pos];
                let node = axiom_roots[mapped_pos]
                    .get_or_insert_with(|| {
                        std::sync::Arc::new(proof_admission::ProofNode {
                            conclusion: prop.clone(),
                            rule: proof_admission::ProofRule::SemanticAxiom { index: mapped_pos },
                        })
                    })
                    .clone();
                (prop, node)
            } else {
                let prop = assumptions[pos];
                let node = assumption_roots[pos]
                    .get_or_insert_with(|| {
                        std::sync::Arc::new(proof_admission::ProofNode {
                            conclusion: prop.clone(),
                            rule: proof_admission::ProofRule::Assumption { index: pos },
                        })
                    })
                    .clone();
                (prop, node)
            };
            build_matched_node(goal, root_prop, root_node, kind, path_len, &path)
        }
        DirectNode::Conjunction {
            child_start,
            child_len,
        } => {
            let Proposition::Conjunction(parts) = goal else {
                unreachable!("DirectNode::Conjunction only constructed for Conjunction");
            };
            let start = child_start as usize;
            let end = start + child_len as usize;
            let mut sub_proofs = Vec::with_capacity(parts.len());
            for (part, &child_id) in parts.iter().zip(&children[start..end]) {
                sub_proofs.push(materialize_direct_node(
                    part,
                    child_id,
                    nodes,
                    children,
                    assumptions,
                    axioms,
                    assumption_roots,
                    axiom_roots,
                    direct_axiom_map,
                ));
            }
            std::sync::Arc::new(proof_admission::ProofNode {
                conclusion: goal.clone(),
                rule: proof_admission::ProofRule::ConjunctionIntroduction(sub_proofs),
            })
        }
        DirectNode::Disjunction { index, child } => {
            let Proposition::Disjunction(arms) = goal else {
                unreachable!("DirectNode::Disjunction only constructed for Disjunction");
            };
            let disjunct = materialize_direct_node(
                &arms[index],
                child,
                nodes,
                children,
                assumptions,
                axioms,
                assumption_roots,
                axiom_roots,
                direct_axiom_map,
            );
            std::sync::Arc::new(proof_admission::ProofNode {
                conclusion: goal.clone(),
                rule: proof_admission::ProofRule::DisjunctionIntroduction { disjunct, index },
            })
        }
    }
}

fn try_direct_zero_premise_primitive(
    context: &PropositionContext,
    goal: &Proposition,
) -> Option<DirectZeroPremise> {
    match goal {
        Proposition::Truth => Some(DirectZeroPremise::Truth),
        Proposition::Equal(left, right) if left == right => proof_admission::decide_primitive(
            context,
            goal,
            proof_admission::PrimitiveJudgment::ReflexiveEquality,
        )
        .ok()
        .map(|()| DirectZeroPremise::Reflexive),
        Proposition::IntegerMathEqual(left, right) if left == right => {
            proof_admission::decide_primitive(
                context,
                goal,
                proof_admission::PrimitiveJudgment::ReflexiveEquality,
            )
            .ok()
            .map(|()| DirectZeroPremise::Reflexive)
        }
        Proposition::LessOrEqual(left, right) => {
            if matches!(
                (left, right),
                (ScalarTerm::Integer { .. }, ScalarTerm::Integer { .. })
            ) && proof_admission::decide_primitive(
                context,
                goal,
                proof_admission::PrimitiveJudgment::ClosedIntegerRelation,
            )
            .is_ok()
            {
                return Some(DirectZeroPremise::ClosedInteger);
            }
            if matches!(
                (left, right),
                (ScalarTerm::Integer { .. }, ScalarTerm::Value { .. })
                    | (ScalarTerm::Value { .. }, ScalarTerm::Integer { .. })
            ) && proof_admission::decide_primitive(
                context,
                goal,
                proof_admission::PrimitiveJudgment::IntegerCarrierBound,
            )
            .is_ok()
            {
                return Some(DirectZeroPremise::CarrierBound);
            }
            if left == right
                && left
                    .scalar_type()
                    .as_integer()
                    .is_some_and(|integer| !integer.is_address())
            {
                let equality = Proposition::Equal(left.clone(), right.clone());
                if proof_admission::decide_primitive(
                    context,
                    &equality,
                    proof_admission::PrimitiveJudgment::ReflexiveEquality,
                )
                .is_ok()
                {
                    return Some(DirectZeroPremise::ReflexiveLessOrEqual);
                }
            }
            None
        }
        Proposition::LessThan(ScalarTerm::Integer { .. }, ScalarTerm::Integer { .. }) => {
            proof_admission::decide_primitive(
                context,
                goal,
                proof_admission::PrimitiveJudgment::ClosedIntegerRelation,
            )
            .ok()
            .map(|()| DirectZeroPremise::ClosedInteger)
        }
        Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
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
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

fn build_zero_premise_node(
    part: &Proposition,
    prim: DirectZeroPremise,
) -> proof_admission::ProofNode {
    match prim {
        DirectZeroPremise::Truth => proof_admission::ProofNode {
            conclusion: Proposition::Truth,
            rule: proof_admission::ProofRule::Primitive(proof_admission::PrimitiveJudgment::Truth),
        },
        DirectZeroPremise::Reflexive => proof_admission::ProofNode {
            conclusion: part.clone(),
            rule: proof_admission::ProofRule::Primitive(
                proof_admission::PrimitiveJudgment::ReflexiveEquality,
            ),
        },
        DirectZeroPremise::ClosedInteger => proof_admission::ProofNode {
            conclusion: part.clone(),
            rule: proof_admission::ProofRule::Primitive(
                proof_admission::PrimitiveJudgment::ClosedIntegerRelation,
            ),
        },
        DirectZeroPremise::CarrierBound => proof_admission::ProofNode {
            conclusion: part.clone(),
            rule: proof_admission::ProofRule::Primitive(
                proof_admission::PrimitiveJudgment::IntegerCarrierBound,
            ),
        },
        DirectZeroPremise::ReflexiveLessOrEqual => {
            let Proposition::LessOrEqual(left, right) = part else {
                unreachable!("ReflexiveLessOrEqual only constructed for LessOrEqual");
            };
            let equality = Proposition::Equal(left.clone(), right.clone());
            proof_admission::ProofNode {
                conclusion: part.clone(),
                rule: proof_admission::ProofRule::IntegerOrderWeakening {
                    relation: std::sync::Arc::new(proof_admission::ProofNode {
                        conclusion: equality,
                        rule: proof_admission::ProofRule::Primitive(
                            proof_admission::PrimitiveJudgment::ReflexiveEquality,
                        ),
                    }),
                },
            }
        }
    }
}

fn build_matched_node(
    part: &Proposition,
    root_prop: &Proposition,
    root_node: std::sync::Arc<proof_admission::ProofNode>,
    kind: super::knowledge_index::DirectMatchKind,
    path_len: u8,
    path: &[u16; 6],
) -> std::sync::Arc<proof_admission::ProofNode> {
    let mut current_prop = root_prop;
    let mut current_node = root_node;
    for &step in &path[..usize::from(path_len)] {
        let conjunct = usize::from(step);
        let Proposition::Conjunction(children) = current_prop else {
            unreachable!("conjunction path must walk Conjunction nodes");
        };
        current_prop = &children[conjunct];
        current_node = std::sync::Arc::new(proof_admission::ProofNode {
            conclusion: current_prop.clone(),
            rule: proof_admission::ProofRule::ConjunctionElimination {
                conjunction: current_node,
                conjunct,
            },
        });
    }
    match kind {
        super::knowledge_index::DirectMatchKind::Exact => current_node,
        super::knowledge_index::DirectMatchKind::Symmetric => {
            std::sync::Arc::new(proof_admission::ProofNode {
                conclusion: part.clone(),
                rule: proof_admission::ProofRule::EqualitySymmetry {
                    equality: current_node,
                },
            })
        }
        super::knowledge_index::DirectMatchKind::Weakened => {
            std::sync::Arc::new(proof_admission::ProofNode {
                conclusion: part.clone(),
                rule: proof_admission::ProofRule::IntegerOrderWeakening {
                    relation: current_node,
                },
            })
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn materialize_direct_part(
    part: &Proposition,
    step: &DirectPart,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
    assumption_roots: &mut [Option<std::sync::Arc<proof_admission::ProofNode>>],
    axiom_roots: &mut [Option<std::sync::Arc<proof_admission::ProofNode>>],
    direct_nodes: &[DirectNode],
    direct_children: &[u32],
    hard_sub_proofs: &[std::sync::Arc<proof_admission::ProofNode>],
    direct_axiom_map: Option<&[usize]>,
) -> std::sync::Arc<proof_admission::ProofNode> {
    match *step {
        DirectPart::ZeroPremise(prim) => std::sync::Arc::new(build_zero_premise_node(part, prim)),
        DirectPart::Matched {
            pos,
            is_axiom,
            kind,
            path_len,
            path,
        } => {
            let (root_prop, root_node) = if is_axiom {
                let mapped_pos = direct_axiom_map.map_or(pos, |map| map[pos]);
                let prop = axioms[mapped_pos];
                let node = axiom_roots[mapped_pos]
                    .get_or_insert_with(|| {
                        std::sync::Arc::new(proof_admission::ProofNode {
                            conclusion: prop.clone(),
                            rule: proof_admission::ProofRule::SemanticAxiom { index: mapped_pos },
                        })
                    })
                    .clone();
                (prop, node)
            } else {
                let prop = assumptions[pos];
                let node = assumption_roots[pos]
                    .get_or_insert_with(|| {
                        std::sync::Arc::new(proof_admission::ProofNode {
                            conclusion: prop.clone(),
                            rule: proof_admission::ProofRule::Assumption { index: pos },
                        })
                    })
                    .clone();
                (prop, node)
            };
            build_matched_node(part, root_prop, root_node, kind, path_len, &path)
        }
        DirectPart::Composite(node_id) => materialize_direct_node(
            part,
            node_id,
            direct_nodes,
            direct_children,
            assumptions,
            axioms,
            assumption_roots,
            axiom_roots,
            direct_axiom_map,
        ),
        DirectPart::Hard(hard_slot) => hard_sub_proofs[hard_slot].clone(),
    }
}

fn try_direct_atomic_proof<'t>(
    context: &PropositionContext,
    shared_index: &'t SharedKnowledgeIndex,
    graph: &Graph,
    tables: &'t MachineTables,
    obligation: ObligationId,
    point: ProgramPoint,
    goal: &Proposition,
) -> Checked<
    Option<(
        Hypotheses<&'t Proposition, &'t Proposition>,
        ProofEvidenceEnvelope,
    )>,
> {
    use std::hash::BuildHasher as _;
    if let Some(prim) = try_direct_zero_premise_primitive(context, goal) {
        let _ = graph.locate_with_dominance_info(point)?;
        return Ok(Some((
            Hypotheses {
                assumption_rows: Vec::new(),
                axiom_rows: Vec::new(),
                assumptions: Vec::new(),
                axioms: Vec::new(),
            },
            ProofEvidenceEnvelope {
                identity: semantic_vocabulary::EvidenceIdentity::new(obligation.get())
                    .expect("obligation identities are nonzero"),
                proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
                proof: build_zero_premise_node(goal, prim),
            },
        )));
    }
    let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
    let goal_hash = arena::BuildIndexHasher.hash_one(goal) | 1;
    if let Some(matched) = shared_index.find_dominating_proof_for_proposition(
        graph, tables, point, used_block, used_pos, used_dom, goal, goal_hash,
    )? {
        let row_id = shared_index.row_knowledge_id(matched.row_idx);
        let row_prop = shared_index.row_proposition(tables, matched.row_idx);
        let (hyps, root_rule) = if matched.is_axiom {
            (
                Hypotheses {
                    assumption_rows: Vec::new(),
                    axiom_rows: vec![row_id],
                    assumptions: Vec::new(),
                    axioms: vec![row_prop],
                },
                proof_admission::ProofRule::SemanticAxiom { index: 0 },
            )
        } else {
            (
                Hypotheses {
                    assumption_rows: vec![row_id],
                    axiom_rows: Vec::new(),
                    assumptions: vec![row_prop],
                    axioms: Vec::new(),
                },
                proof_admission::ProofRule::Assumption { index: 0 },
            )
        };
        let proof_node = if matched.path_len == 0
            && matches!(matched.kind, super::knowledge_index::DirectMatchKind::Exact)
        {
            proof_admission::ProofNode {
                conclusion: goal.clone(),
                rule: root_rule,
            }
        } else {
            let root_arc = std::sync::Arc::new(proof_admission::ProofNode {
                conclusion: row_prop.clone(),
                rule: root_rule,
            });
            let built = build_matched_node(
                goal,
                row_prop,
                root_arc,
                matched.kind,
                matched.path_len,
                &matched.path,
            );
            std::sync::Arc::try_unwrap(built).unwrap_or_else(|shared| (*shared).clone())
        };
        return Ok(Some((
            hyps,
            ProofEvidenceEnvelope {
                identity: semantic_vocabulary::EvidenceIdentity::new(obligation.get())
                    .expect("obligation identities are nonzero"),
                proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
                proof: proof_node,
            },
        )));
    }
    if matches!(goal, Proposition::Disjunction(_)) {
        let mut combined_assumptions = DirectRowTable::new();
        let mut combined_axioms = DirectRowTable::new();
        let mut nodes = Vec::new();
        let mut children = Vec::new();
        if let Some(root_id) = try_direct_composite_node(
            context,
            shared_index,
            graph,
            tables,
            point,
            used_block,
            used_pos,
            used_dom,
            goal,
            0,
            &mut combined_assumptions,
            &mut combined_axioms,
            &mut nodes,
            &mut children,
        )? {
            let (combined_assumption_rows, combined_assumptions) =
                combined_assumptions.into_parts();
            let (combined_axiom_rows, combined_axioms) = combined_axioms.into_parts();
            let mut assumption_roots: Vec<Option<std::sync::Arc<proof_admission::ProofNode>>> =
                vec![None; combined_assumptions.len()];
            let mut axiom_roots: Vec<Option<std::sync::Arc<proof_admission::ProofNode>>> =
                vec![None; combined_axioms.len()];
            let built = materialize_direct_node(
                goal,
                root_id,
                &nodes,
                &children,
                &combined_assumptions,
                &combined_axioms,
                &mut assumption_roots,
                &mut axiom_roots,
                None,
            );
            let proof_node =
                std::sync::Arc::try_unwrap(built).unwrap_or_else(|shared| (*shared).clone());
            return Ok(Some((
                Hypotheses {
                    assumption_rows: combined_assumption_rows,
                    axiom_rows: combined_axiom_rows,
                    assumptions: combined_assumptions,
                    axioms: combined_axioms,
                },
                ProofEvidenceEnvelope {
                    identity: semantic_vocabulary::EvidenceIdentity::new(obligation.get())
                        .expect("obligation identities are nonzero"),
                    proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
                    proof: proof_node,
                },
            )));
        }
    }
    Ok(None)
}

/// Proves every case-tag flag required by a payload access (`places::CaseGoal`)
/// via the kernel without keeping a proof evidence record. `Err` signals a table defect.
pub(crate) fn decide_case_goal(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex,
    id: MachineId,
    goal: &places::CaseGoal,
    activity: &mut ProofSearchActivity,
) -> Checked<bool> {
    for name in &goal.names {
        let statement = Proposition::Equal(
            ScalarTerm::value(
                *name,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(true),
        );
        let mut decision = DecisionContext {
            context,
            graph,
            tables,
            knowledge,
            id,
            activity,
            verified_goals: None,
        };
        let proved = decide_storage_predicate(&mut decision, goal.at, goal.point, &statement)?;
        if !proved {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Verifies a storage/oracle proof against only the cited subset of borrowed
/// assumptions and axioms so large unused cones are neither cloned nor
/// re-validated by `proof_admission`.
fn accept_borrowed_storage_proof(
    context: &PropositionContext,
    statement: &Proposition,
    hypotheses: &mut Hypotheses<&Proposition, &Proposition>,
    proof: proof_admission::ProofNode,
) -> bool {
    let Some(identity) = semantic_vocabulary::EvidenceIdentity::new(1) else {
        return false;
    };
    let mut envelope = ProofEvidenceEnvelope {
        identity,
        proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
        proof,
    };
    if super::verification::compact_premises(
        &mut envelope,
        &mut hypotheses.assumptions,
        &mut hypotheses.axioms,
    )
    .is_none()
    {
        return false;
    }
    let assumptions: Vec<Proposition> = hypotheses.assumptions.iter().copied().cloned().collect();
    let axioms: Vec<Proposition> = hypotheses.axioms.iter().copied().cloned().collect();
    proof_admission::accept_proof_evidence(
        context,
        statement,
        &assumptions,
        &axioms,
        &envelope.proof,
    )
    .is_ok()
}

/// Proves a storage relation with the kernel from facts available at `point`.
pub(super) fn decide_storage_predicate(
    decision: &mut DecisionContext<'_, '_>,
    at: Construct,
    point: ProgramPoint,
    statement: &Proposition,
) -> Checked<bool> {
    let DecisionContext {
        context,
        graph,
        tables,
        knowledge,
        id,
        activity,
        verified_goals,
    } = decision;
    let (context, graph, tables, id) = (*context, *graph, *tables, *id);
    let shared_index = verified_goals.is_some().then(|| knowledge.shared_handle());
    let accepted = |mut hypotheses: Hypotheses<&Proposition, &Proposition>,
                    search_activity: &mut ProofSearchActivity| {
        if let (Some(verified_goals), Some(shared_index)) = (*verified_goals, shared_index.as_ref())
            && verified_goals
                .lookup(shared_index, statement, &hypotheses, false)
                .is_some()
        {
            return true;
        }
        // Only the proof tree is retained. Its envelope identity is local to
        // this storage query and is discarded before independent admission.
        let Some(obligation) = ObligationId::new(1) else {
            return false;
        };
        let mut probe = search_activity.continuation();
        let compact = search_proof_evidence_compact_fast_path_status(
            context,
            &tables.values,
            id,
            obligation,
            statement,
            prove::PropositionSlice::Borrowed(&hypotheses.assumptions),
            prove::PropositionSlice::Borrowed(&hypotheses.axioms),
            &[],
            &mut probe,
        );
        search_activity.record_continuation_work(&mut probe);
        if let Ok(envelope) = compact {
            return accept_borrowed_storage_proof(
                context,
                statement,
                &mut hypotheses,
                envelope.proof,
            );
        }
        let mut prover = prove::Prover::from_slice(
            context,
            prove::PropositionSlice::Borrowed(&hypotheses.assumptions),
            prove::PropositionSlice::Borrowed(&hypotheses.axioms),
            &tables.values,
            search_activity,
        );
        let proved = prover.prove(statement);
        prover.recycle_scratch();
        proved.is_ok_and(|proof| {
            accept_borrowed_storage_proof(context, statement, &mut hypotheses, proof)
        })
    };
    Ok(
        match knowledge.borrowed_cone(graph, tables, id, at, point, statement)? {
            NarrowedKnowledge::Narrowed(narrowed) => {
                let mut narrowed_activity = activity.take_probe();
                let hit = accepted(narrowed, &mut narrowed_activity);
                activity.finish_probe(narrowed_activity, false);
                hit || {
                    let full = knowledge.full_borrowed(graph, tables, id, at, point)?;
                    accepted(full, activity)
                }
            }
            NarrowedKnowledge::All(hypotheses) => accepted(hypotheses, activity),
        },
    )
}

const EMPTY_ORACLE_BUCKET: u32 = u32::MAX;

struct FlatOracleTable<Key, Value> {
    entries: Vec<(Key, Value)>, // Dense key-value store indexed by buckets.
    buckets: Vec<u32>, // Power-of-two open-addressed index table (EMPTY_ORACLE_BUCKET when vacant); resized at >70% load.
}

impl<Key, Value> Default for FlatOracleTable<Key, Value> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<Key: Eq + std::hash::Hash, Value: Copy> FlatOracleTable<Key, Value> {
    fn hash_key(key: &Key) -> usize {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    fn get(&self, key: &Key) -> Option<Value> {
        if self.buckets.is_empty() {
            return None;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_key(key) & bucket_mask;
        for _ in 0..self.buckets.len() {
            let entry_slot = self.buckets[bucket_index];
            if entry_slot == EMPTY_ORACLE_BUCKET {
                return None;
            }
            let (entry_key, entry_value) = &self.entries[entry_slot as usize];
            if entry_key == key {
                return Some(*entry_value);
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
        None
    }

    fn insert(&mut self, key: Key, value: Value) {
        let next_entry_count = self.entries.len() + 1;
        if self.buckets.is_empty() || next_entry_count * 10 > self.buckets.len() * 7 {
            let next_capacity = if self.buckets.is_empty() {
                16
            } else {
                self.buckets.len() * 2
            };
            let mut next_buckets = vec![EMPTY_ORACLE_BUCKET; next_capacity];
            let bucket_mask = next_capacity - 1;
            for (entry_index, (entry_key, _)) in self.entries.iter().enumerate() {
                let mut bucket_index = Self::hash_key(entry_key) & bucket_mask;
                while next_buckets[bucket_index] != EMPTY_ORACLE_BUCKET {
                    bucket_index = (bucket_index + 1) & bucket_mask;
                }
                next_buckets[bucket_index] =
                    u32::try_from(entry_index).expect("FlatOracleTable index overflow");
            }
            self.buckets = next_buckets;
        }
        let bucket_mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_key(&key) & bucket_mask;
        loop {
            let entry_slot = self.buckets[bucket_index];
            if entry_slot == EMPTY_ORACLE_BUCKET {
                let next_entry_slot =
                    u32::try_from(self.entries.len()).expect("FlatOracleTable entry overflow");
                self.entries.push((key, value));
                self.buckets[bucket_index] = next_entry_slot;
                return;
            }
            let (entry_key, entry_value) = &mut self.entries[entry_slot as usize];
            if *entry_key == key {
                *entry_value = value;
                return;
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
    }
}

/// Loan checking queries both pairwise index relations and fixed-array store
/// indices against the same checked facts, memoized per program point.
pub(super) struct StorageIndexOracle<'a, 'b> {
    context: &'a PropositionContext,
    graph: &'a Graph,
    tables: &'a MachineTables,
    knowledge: &'b mut KnowledgeIndex,
    machine: MachineId,
    concerns: Construct,
    activity: &'b mut ProofSearchActivity,
    verified_goals: Option<&'a VerifiedGoalTable>,
    relations: FlatOracleTable<
        (
            ProgramPoint,
            places::IndexRelation,
            IndexSelector,
            IndexSelector,
        ),
        bool,
    >,
    fixed_indices: FlatOracleTable<(ProgramPoint, ValueId), Option<u64>>,
    queried: bool,
}

impl<'a, 'b> StorageIndexOracle<'a, 'b> {
    pub(super) fn new(decision: DecisionContext<'a, 'b>, concerns: Construct) -> Self {
        Self {
            context: decision.context,
            graph: decision.graph,
            tables: decision.tables,
            knowledge: decision.knowledge,
            machine: decision.id,
            concerns,
            activity: decision.activity,
            verified_goals: decision.verified_goals,
            relations: FlatOracleTable::default(),
            fixed_indices: FlatOracleTable::default(),
            queried: false,
        }
    }

    pub(super) fn queried_any(&self) -> bool {
        self.queried
    }
}

impl places::IndexOracle for StorageIndexOracle<'_, '_> {
    fn prove_relation(
        &mut self,
        point: ProgramPoint,
        relation: places::IndexRelation,
        left: IndexSelector,
        right: IndexSelector,
    ) -> Checked<bool> {
        self.queried = true;
        let key = (point, relation, left, right);
        if let Some(recorded) = self.relations.get(&key) {
            return Ok(recorded);
        }
        let result = match index_relation(self.tables, self.graph, relation, left, right)? {
            Some(statement) => {
                let mut decision = DecisionContext {
                    context: self.context,
                    graph: self.graph,
                    tables: self.tables,
                    knowledge: self.knowledge,
                    id: self.machine,
                    activity: self.activity,
                    verified_goals: self.verified_goals,
                };
                decide_storage_predicate(&mut decision, self.concerns, point, &statement)?
            }
            None => false,
        };
        self.relations.insert(key, result);
        Ok(result)
    }

    fn prove_fixed_index(
        &mut self,
        point: ProgramPoint,
        index: ValueId,
        extent: u64,
    ) -> Checked<Option<u64>> {
        self.queried = true;
        if extent == 0 {
            return Ok(None);
        }
        let key = (point, index);
        if let Some(recorded) = self.fixed_indices.get(&key) {
            return Ok(recorded.filter(|&constant_index| constant_index < extent));
        }
        let resolved = (|| -> Checked<Option<u64>> {
            let Some(row) = self.tables.values.get(index) else {
                return Ok(None);
            };
            if row.rigid.is_some() || row.scalar_type.as_integer().is_none() {
                return Ok(None);
            }
            let probe = Proposition::Equal(
                ScalarTerm::value(index, row.scalar_type),
                ScalarTerm::value(index, row.scalar_type),
            );
            let try_resolve = |mut hypotheses: Hypotheses<&Proposition, &Proposition>,
                               search_activity: &mut ProofSearchActivity|
             -> Checked<Option<u64>> {
                let mut prover = prove::Prover::from_slice(
                    self.context,
                    prove::PropositionSlice::Borrowed(&hypotheses.assumptions),
                    prove::PropositionSlice::Borrowed(&hypotheses.axioms),
                    &self.tables.values,
                    search_activity,
                );
                let Some(candidate) = prover.proved_constant_u64(index, u64::MAX) else {
                    prover.recycle_scratch();
                    return Ok(None);
                };
                let Some(statement) = index_relation(
                    self.tables,
                    self.graph,
                    places::IndexRelation::Equal,
                    IndexSelector::Runtime(index),
                    IndexSelector::Fixed(candidate),
                )?
                else {
                    prover.recycle_scratch();
                    return Ok(None);
                };
                let proof = prover.prove(&statement);
                drop(prover);
                let accepted = proof.is_ok_and(|proof| {
                    accept_borrowed_storage_proof(self.context, &statement, &mut hypotheses, proof)
                });
                Ok(accepted.then_some(candidate))
            };
            match self.knowledge.borrowed_cone(
                self.graph,
                self.tables,
                self.machine,
                self.concerns,
                point,
                &probe,
            )? {
                NarrowedKnowledge::Narrowed(narrowed) => {
                    let mut narrowed_activity = self.activity.take_probe();
                    let found = try_resolve(narrowed, &mut narrowed_activity);
                    self.activity.finish_probe(narrowed_activity, false);
                    let found = found?;
                    if found.is_some() {
                        Ok(found)
                    } else {
                        let full = self.knowledge.full_borrowed(
                            self.graph,
                            self.tables,
                            self.machine,
                            self.concerns,
                            point,
                        )?;
                        try_resolve(full, self.activity)
                    }
                }
                NarrowedKnowledge::All(hypotheses) => try_resolve(hypotheses, self.activity),
            }
        })()?;
        self.fixed_indices.insert(key, resolved);
        Ok(resolved.filter(|&constant_index| constant_index < extent))
    }
}

/// Loan conflicts and invariant preservation compare addresses using the
/// same checked facts available at the operation.
pub(super) fn index_proof(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex,
    machine: MachineId,
    concerns: Construct,
    activity: &mut ProofSearchActivity,
) -> impl FnMut(ProgramPoint, places::IndexRelation, IndexSelector, IndexSelector) -> Checked<bool>
{
    move |point, relation, left, right| {
        let Some(statement) = index_relation(tables, graph, relation, left, right)? else {
            return Ok(false);
        };
        let mut decision = DecisionContext {
            context,
            graph,
            tables,
            knowledge,
            id: machine,
            activity,
            verified_goals: None,
        };
        decide_storage_predicate(&mut decision, concerns, point, &statement)
    }
}

/// Use a representable index literal in the other operand's carrier. An
/// earlier capture can name a runtime value only if it cannot be redefined
/// by a loop between capture and comparison.
fn index_relation(
    tables: &MachineTables,
    graph: &Graph,
    relation: places::IndexRelation,
    left: IndexSelector,
    right: IndexSelector,
) -> Checked<Option<Proposition>> {
    use places::IndexRelation;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    use terminal_check_tables::values::ValueOrigin;
    if relation != IndexRelation::Equal {
        for selector in [left, right] {
            let IndexSelector::Runtime(id) = selector else {
                continue;
            };
            let Some(row) = tables.values.get(id) else {
                return Ok(None);
            };
            let block = match row.origin {
                ValueOrigin::MachineParameter { .. } => continue,
                ValueOrigin::BlockParameter { block, .. } => block,
                ValueOrigin::Operation(operation) => {
                    graph.locate(ProgramPoint::AfterOperation(operation))?.0
                }
                ValueOrigin::MachineResult
                | ValueOrigin::StorageContent { .. }
                | ValueOrigin::StorageCase { .. } => return Ok(None),
            };
            if graph.in_cycle(block)? {
                return Ok(None);
            }
        }
    }
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a supported carrier");
    let fixed_term = |ty: IntegerType, index: u64| {
        let value = match ty.sign() {
            IntegerSign::Unsigned => IntegerValue::Unsigned(u128::from(index)),
            IntegerSign::Signed => IntegerValue::Signed(i128::from(index)),
        };
        ScalarTerm::integer(ty, value).ok()
    };
    let fixed_with = |ty, index| {
        fixed_term(ty, index).or_else(|| {
            (relation != IndexRelation::Equal)
                .then(|| fixed_term(u64_ty, index))
                .flatten()
        })
    };
    let runtime_term = |value: ValueId| {
        let row = tables.values.get(value)?;
        if row.rigid.is_some() {
            return None;
        }
        let ScalarType::Integer(ty) = row.scalar_type else {
            return None;
        };
        Some((ty, ScalarTerm::value(value, row.scalar_type)))
    };
    let terms = || {
        Some(match (left, right) {
            (IndexSelector::Fixed(left_index), IndexSelector::Fixed(right_index)) => (
                fixed_term(u64_ty, left_index)?,
                fixed_term(u64_ty, right_index)?,
            ),
            (IndexSelector::Runtime(left_value), IndexSelector::Fixed(right_index)) => {
                let (ty, left_term) = runtime_term(left_value)?;
                (left_term, fixed_with(ty, right_index)?)
            }
            (IndexSelector::Fixed(left_index), IndexSelector::Runtime(right_value)) => {
                let (ty, right_term) = runtime_term(right_value)?;
                (fixed_with(ty, left_index)?, right_term)
            }
            (IndexSelector::Runtime(left_value), IndexSelector::Runtime(right_value)) => {
                let (lty, left_term) = runtime_term(left_value)?;
                let (rty, right_term) = runtime_term(right_value)?;
                if relation == IndexRelation::Equal && lty != rty {
                    return None;
                }
                (left_term, right_term)
            }
        })
    };
    let Some((left_term, right_term)) = terms() else {
        return Ok(None);
    };
    Ok(Some(match relation {
        IndexRelation::Equal => Proposition::Equal(left_term, right_term),
        IndexRelation::Distinct => Proposition::Disjunction(vec![
            Proposition::LessThan(left_term.clone(), right_term.clone()),
            Proposition::LessThan(right_term, left_term),
        ]),
        IndexRelation::LessThan => Proposition::LessThan(left_term, right_term),
        IndexRelation::LessOrEqual => Proposition::LessOrEqual(left_term, right_term),
    }))
}

#[cfg(test)]
mod arrival_resolution_tests {
    use super::HypothesisRows;
    use arena::NumericId;
    use std::hash::BuildHasher;

    fn resolve_hypothesis_rows<Available: std::borrow::Borrow<Proposition>>(
        needed: &[Proposition],
        available: &[Available],
        rows: &[KnowledgeId],
    ) -> Option<Vec<KnowledgeId>> {
        let hashes: Vec<u64> = needed
            .iter()
            .map(|prop| arena::BuildIndexHasher.hash_one(prop) | 1)
            .collect();
        HypothesisRows::new(None, available, rows, false)?.resolve_hashed(needed, &hashes, true)
    }
    use semantic_vocabulary::{Proposition, PropositionId};
    use terminal_check_tables::KnowledgeId;

    fn atom(raw: u64) -> Proposition {
        Proposition::Atom(PropositionId::new(raw).expect("nonzero proposition id"))
    }

    fn knowledge(raw: u64) -> KnowledgeId {
        KnowledgeId::new(raw).expect("nonzero knowledge id")
    }

    #[test]
    fn compact_search_keeps_original_rows_and_skips_large_goals() {
        let large = Proposition::Disjunction((1..400).map(atom).collect());
        let first = atom(401);
        let second = atom(402);
        let mut assumptions = vec![&large; 12];
        assumptions[3] = &first;
        assumptions[10] = &second;
        let hypotheses = super::Hypotheses {
            assumptions,
            assumption_rows: (1..=12).map(knowledge).collect(),
            axioms: Vec::<&Proposition>::new(),
            axiom_rows: vec![],
        };
        assert_eq!(
            super::compact_arrival_assumptions(&second, &hypotheses),
            Some((vec![knowledge(4), knowledge(11)], vec![&first, &second]))
        );
        assert!(super::compact_arrival_assumptions(&large, &hypotheses).is_none());
    }

    #[test]
    fn verified_arrival_needs_exact_goal_and_both_premise_sets_and_cannot_supply_evidence() {
        let arrival = super::VerifiedArrivalEvidence::new(
            vec![atom(1)],
            vec![atom(2)],
            super::ArrivalProof::Verified(atom(3)),
        );
        let mut hypotheses = super::Hypotheses {
            assumptions: vec![atom(4), atom(1)],
            assumption_rows: vec![knowledge(8), knowledge(9)],
            axioms: vec![atom(2)],
            axiom_rows: vec![knowledge(10)],
        };
        let (assumptions, axioms) = arrival
            .resolve_rows(None, &atom(3), &hypotheses, true)
            .expect("exact judgment survives a premise reorder");
        assert_eq!(assumptions, vec![knowledge(9)]);
        assert_eq!(axioms, vec![knowledge(10)]);
        assert!(
            arrival
                .resolve_rows(None, &atom(4), &hypotheses, false)
                .is_none()
        );
        hypotheses.assumptions[1] = atom(2);
        assert!(
            arrival
                .resolve_rows(None, &atom(3), &hypotheses, false)
                .is_none()
        );
        hypotheses.assumptions[1] = atom(1);
        hypotheses.axioms[0] = atom(1);
        assert!(
            arrival
                .resolve_rows(None, &atom(3), &hypotheses, false)
                .is_none()
        );
        assert!(arrival.into_evidence(assumptions, axioms).is_none());
    }

    #[test]
    fn premise_lookup_refuses_misaligned_rows_and_hashes() {
        let propositions = [atom(1)];
        let rows = [knowledge(1)];
        assert!(
            HypothesisRows::new(None, &propositions, &rows, false)
                .unwrap()
                .resolve_hashed(&propositions, &[], false)
                .is_none()
        );
        assert!(resolve_hypothesis_rows(&propositions, &propositions, &[]).is_none());
        assert!(
            resolve_hypothesis_rows(&propositions, &propositions, &[rows[0], knowledge(2)])
                .is_none()
        );
    }

    #[test]
    fn resolve_hypothesis_rows_preserves_first_match_for_inline_and_indexed_paths() {
        let small_available = vec![atom(1), atom(2), atom(1)];
        let small_rows = vec![knowledge(10), knowledge(20), knowledge(30)];
        assert_eq!(
            resolve_hypothesis_rows(&[atom(2), atom(1)], &small_available, &small_rows),
            Some(vec![knowledge(20), knowledge(10)])
        );
        assert_eq!(
            resolve_hypothesis_rows(&[atom(99)], &small_available, &small_rows),
            None
        );

        let mut large_available: Vec<Proposition> = (1..=32).map(atom).collect();
        large_available.push(atom(5));
        let large_rows: Vec<KnowledgeId> = (101..=133).map(knowledge).collect();
        let needed = vec![atom(30), atom(5), atom(1), atom(17)];
        assert_eq!(
            resolve_hypothesis_rows(&needed, &large_available, &large_rows),
            Some(vec![
                knowledge(130),
                knowledge(105),
                knowledge(101),
                knowledge(117),
            ])
        );
        assert_eq!(
            resolve_hypothesis_rows(
                &[atom(1), atom(2), atom(3), atom(999)],
                &large_available,
                &large_rows,
            ),
            None
        );
    }

    #[test]
    fn verdict_only_lookup_checks_every_indexed_premise_without_retaining_rows() {
        let available: Vec<_> = (1..=32).map(atom).collect();
        let row_ids: Vec<_> = (101..=132).map(knowledge).collect();
        let mut bucket = HypothesisRows::new(None, &available, &row_ids, false).unwrap();
        let needed = &available[..8];
        let hashes: Vec<_> = needed
            .iter()
            .map(|premise| arena::BuildIndexHasher.hash_one(premise) | 1)
            .collect();
        assert_eq!(
            bucket.resolve_hashed(needed, &hashes, false),
            Some(Vec::new())
        );
        let mut wrong = needed.to_vec();
        // A matching hash cannot license a different proposition.
        wrong[7] = atom(90);
        assert!(bucket.resolve_hashed(&wrong, &hashes, false).is_none());
        assert_eq!(
            bucket.resolve_hashed(needed, &hashes, true).unwrap(),
            row_ids[..8]
        );
    }

    #[test]
    fn discarded_join_probes_never_publish_their_judgments() {
        let pending = |goal| {
            super::VerifiedArrivalEvidence::new(
                vec![atom(1)],
                vec![atom(2)],
                super::ArrivalProof::Verified(goal),
            )
        };
        let goals = super::VerifiedGoalTable::default();
        let arrival = std::sync::Mutex::new(None::<super::VerifiedArrivalEvidence>);
        let premise = atom(1);
        let mut rows = crate::Hypotheses {
            assumption_rows: vec![knowledge(1)],
            assumptions: vec![&premise],
            axiom_rows: vec![knowledge(2)],
            axioms: vec![atom(2)],
        };
        let goal = Proposition::Conjunction(vec![atom(1), atom(2)]);
        let discarded = pending(goal.clone());
        drop(discarded);
        let accepted = pending(goal.clone());
        assert!(
            goals
                .lookup_with_optional_index(None, &goal, &rows, false)
                .is_none()
        );
        assert!(arrival.lock().unwrap().is_none());
        accepted.publish(&arrival, Some(&goals));
        assert!(
            goals
                .lookup_with_optional_index(None, &goal, &rows, false)
                .is_some()
        );
        let cell = arrival.lock().unwrap();
        let published = cell.as_ref().unwrap();
        assert!(published.resolve_rows(None, &goal, &rows, false).is_some());
        rows.axioms[0] = atom(3);
        assert!(
            goals
                .lookup_with_optional_index(None, &goal, &rows, false)
                .is_none()
        );
        assert!(published.resolve_rows(None, &goal, &rows, false).is_none());
    }

    #[test]
    fn verified_goal_table_hits_only_when_all_used_premises_and_axioms_are_live() {
        use super::VerifiedGoalTable;
        use crate::Hypotheses;

        let cache = VerifiedGoalTable::default();
        let goal = atom(90);
        // All alternatives collide on the goal, but none of these premises
        // is available at the later query point.
        for missing in 100..=240 {
            cache.insert(goal.clone(), vec![atom(missing)], Vec::new());
        }
        let needed_assumptions = vec![atom(1), atom(2)];
        let needed_axioms = vec![atom(30)];
        cache.insert(
            goal.clone(),
            needed_assumptions.clone(),
            needed_axioms.clone(),
        );

        let available_assumptions = [atom(1), atom(2), atom(3)];
        let available_axioms = [atom(30), atom(31)];
        let matching = Hypotheses {
            assumption_rows: vec![knowledge(1), knowledge(2), knowledge(3)],
            assumptions: available_assumptions.iter().collect(),
            axiom_rows: vec![knowledge(4), knowledge(5)],
            axioms: available_axioms.to_vec(),
        };
        let hit = cache
            .lookup_with_optional_index(None, &goal, &matching, true)
            .flatten()
            .expect("both roles match");
        assert_eq!(hit.assumptions(), needed_assumptions);
        assert_eq!(hit.axioms(), needed_axioms);
        let second_hit = cache
            .lookup_with_optional_index(None, &goal, &matching, true)
            .flatten()
            .expect("the same judgment remains available");
        assert!(std::ptr::eq(hit.assumptions(), second_hit.assumptions()));
        assert!(std::ptr::eq(hit.axiom_hashes(), second_hit.axiom_hashes()));

        // Missing assumption must fail closed.
        let missing_assumption_props = [atom(1), atom(3)];
        let missing_assumption = Hypotheses {
            assumption_rows: vec![knowledge(1), knowledge(3)],
            assumptions: missing_assumption_props.iter().collect(),
            axiom_rows: vec![knowledge(4)],
            axioms: vec![available_axioms[0].clone()],
        };
        assert!(
            cache
                .lookup_with_optional_index(None, &goal, &missing_assumption, false)
                .is_none()
        );

        // Missing axiom must fail closed.
        let missing_axiom = Hypotheses {
            assumption_rows: vec![knowledge(1), knowledge(2)],
            assumptions: vec![&available_assumptions[0], &available_assumptions[1]],
            axiom_rows: vec![knowledge(5)],
            axioms: vec![available_axioms[1].clone()],
        };
        assert!(
            cache
                .lookup_with_optional_index(None, &goal, &missing_axiom, false)
                .is_none()
        );
    }
}

#[test]
fn cacheable_arrival_certificate_waits_for_kernel_batch() {
    for certificate_id in [1, 2] {
        check_arrival_certificate(ObligationId::new(certificate_id).unwrap());
    }
}

#[cfg(test)]
fn check_arrival_certificate(certificate_id: ObligationId) {
    use terminal_check_tables::values::{Justification, KnowledgeRow};
    let mut input =
        crate::test_pipeline::lower_entry_with_core("machine entry(value: u64) -> u64 { value }");
    let machine = input
        .module
        .machines
        .iter()
        .find(|machine| !machine.parameters.is_empty())
        .unwrap();
    let id = machine.id;
    let tables = input.tables.machines.get_mut(id).unwrap();
    let block = machine.blocks.first().unwrap().id;
    let point = ProgramPoint::BlockEntry(block);
    let goal = Proposition::Atom(semantic_vocabulary::PropositionId::new(1).unwrap());
    tables.knowledge.push(KnowledgeRow {
        proposition: tables.propositions.intern_ref(&goal),
        available_from: point,
        justification: Justification::BlockInvariant { block },
        premises: Vec::new(),
    });
    let graph = Graph::new(id, machine, tables).unwrap();
    let mut knowledge = KnowledgeIndex::new(&graph, tables).unwrap();
    let obligation = ObligationId::new(1).unwrap();
    let certificate = super::PassOneArrivalCertificate {
        obligation: certificate_id,
        edge_scalar_arguments: Box::default(),
        has_erased_arguments: true,
        goal: goal.clone(),
        assumptions: [goal.clone()].into(),
        axioms: [].into(),
        proof_evidence: ProofEvidenceEnvelope {
            identity: semantic_vocabulary::EvidenceIdentity::new(1).unwrap(),
            proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
            proof: proof_admission::ProofNode {
                conclusion: goal.clone(),
                rule: proof_admission::ProofRule::Assumption { index: 0 },
            },
        },
    };
    let context = PropositionContext::default();
    let result = decide_indexed_with_arrivals(
        &mut DecisionContext {
            context: &context,
            graph: &graph,
            tables,
            knowledge: &mut knowledge,
            id,
            activity: &mut ProofSearchActivity::default(),
            verified_goals: None,
        },
        ObligationTarget {
            obligation,
            point,
            goal,
            unreached: &[],
        },
        ArrivalSlot {
            verified_arrivals: &[],
            slot: 0,
            disposition: ArrivalDisposition::VerifyOnly { cache: true },
            diagnose: false,
            pass_one_arrivals: Some(&super::PassOneJoinWitness::new(
                [].into(),
                [certificate].into(),
            )),
            capture_certificate: None,
            capture_used_rows: None,
            defer_verify: true,
            edge_not_absurd: None,
            disjunct_hint: None,
        },
        None,
    )
    .unwrap();
    let ArrivalOutcome::DeferredVerify {
        pending,
        cache: true,
    } = result
    else {
        panic!("expected deferred cacheable certificate")
    };
    assert!(pending.from_certificate);
    assert!(
        super::verify_pending_batch(&context, id, &[*pending], &mut Default::default())[0].is_ok()
    );
}
