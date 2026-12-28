// Join-predicate inference, arrival checking, and fixed-point weakening for
// block parameters (`fact_validity.md`, `control_flow.md`).
//
// A branch fact holds only on its edge and does not survive a join unless the
// destination block carries a checked `BlockInvariant` predicate proved on
// every incoming edge under simultaneous parameter-to-argument substitution.
// The pipeline runs in three phases across this module:
// - `JoinPlan::form` scans the machine once to collect candidate join headers
//   in reverse postorder, demanded entry snapshots of structural formals (in a
//   lazy intrusive u32 list), incoming edges, and `ArrivalInvariant` obligations.
// - `inference::prepare` admits any authored `ScalarBlockInvariant` rows via
//   `arrivals::admit`, then infers candidate predicates for each join by
//   describing every arrival (`description::describe`): parameter-to-argument
//   equalities expanded through `CheckedValueEquations`, prover-derived integer
//   literal bounds (`argument_bounds`), path-only facts, preceding join
//   predicates specialized to values fixed to literals on this edge, demanded
//   storage snapshots, and top-of-block `EntryRead` bindings when arrivals
//   leave differing storage contents. An arrival whose facts denote `Falsehood`
//   contributes `Falsehood` so the join describes the remaining arrivals while
//   the unreachable edge still proves the predicate from its contradiction.
// - `checking::check` runs waves over `ArrivalInvariant` obligations (fanning
//   out large non-identity waves while keeping identity goals sequential). Any
//   failed arrival weakens only inferred clauses—first dropping nested case
//   splits (`direct_arrival_fallback`), then retaining single-arrival parameter
//   identities, then falling back to the mandatory declared predicate—and
//   re-checks affected arrivals until no predicate weakens.

// Scope boundary: nothing here inspects source names or text—values are
// compared strictly by `ValueId` / `PlaceId`. Authored invariants keep their
// exact scope from `arrivals::admit` and are never weakened on failure.
// Dispatch-arm payload parameters are bound by `DispatchBinding` rows and
// receive no `ArrivalInvariant` obligations here.

// Provenance: unit tests for predicate factoring, budget fitting, weakening
// retries, and end-to-end join checking live in `tests.rs`.

mod checking;
mod description;
mod inference;
mod scope;
#[cfg(test)]
mod tests;

use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, ObligationId, Proposition, PropositionContext, ScalarType,
    StructuralPlaceKind, ValueId,
};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, RefusalReason,
};
use terminal_psi::TerminalMachine;

pub(crate) use checking::{DeferredJoinBatch, check};
pub(crate) use description::DescriptionScratch;
pub(crate) use inference::arrival_goal;
pub(crate) use scope::BlockPredicates;
use scope::arrival;
#[cfg(test)]
use scope::connective;

use crate::graph::Graph;
use crate::{Discharged, refusal};

/// Lowering fixes the candidate headers, incoming edges and obligations.
/// Keep remapping scratch and arena-local substitution prefixes at the kernel
/// call site. Only checked evidence can survive here across arrival checks.
pub(crate) struct JoinPlan {
    // Cached fixed-point join facts; cleared by discard_checked() when a callee contract changes.
    pub(super) checked: std::sync::Mutex<Option<CheckedJoinFacts>>,
    // Per-obligation kernel-verified arrival evidence that survives discard_checked() so
    // unchanged arrivals skip re-proving after a callee contract update.
    // A worker resolves potentially large premises under its own slot's lock.
    pub(crate) verified_arrivals: Vec<std::sync::Mutex<Option<crate::VerifiedArrivalEvidence>>>,
    // Immutable topology fixed at JoinPlan::form time.
    pub(super) candidates: Vec<Candidate>, // RPO-ordered candidate join headers with parameters.
    pub(super) snapshots: Vec<(ValueId, ScalarType)>, // Flat storage for Candidate::snapshots ranges.
    pub(super) incoming: Vec<(EdgeId, usize)>, // Flat (edge, source_block_pos) storage for Candidate::edges.
    pub(super) obligations: Vec<(usize, ObligationId, EdgeId, ProgramPoint)>, // (verdict_index, obligation, edge, created_at).
}

// A copied loop head can depend on another machine's entry contract. The
// checker discards all saved join facts when it publishes a contract.
pub(super) enum SavedJoinVerdict {
    Cached {
        slot: usize,
        assumptions: Vec<KnowledgeId>,
        axioms: Vec<KnowledgeId>,
    },
    Inline(Discharged),
}

pub(super) struct CheckedJoinFacts {
    pub(super) unreached: Vec<ValueId>,
    pub(super) premises: Vec<(terminal_check_tables::values::KnowledgeRow, Proposition)>,
    pub(super) additions: Vec<(terminal_check_tables::values::KnowledgeRow, Proposition)>,
    pub(super) declared: Vec<(BlockId, Proposition)>,
    /// Blocks whose inferred join predicates were weakened to reach the cached
    /// fixed point, returned directly when `restore` succeeds.
    pub(super) weakened: Vec<BlockId>,
    /// Kernel-verified `Discharged::ProofEvidence` verdicts from the inference
    /// pass when every arrival was discharged by a bounded proof evidence record (none
    /// depended on `law_instances`). Non-trivial proof evidence records stay in
    /// `JoinPlan::verified_arrivals` rather than being duplicated here.
    pub(super) verdicts: Option<Vec<(usize, SavedJoinVerdict)>>,
}

impl CheckedJoinFacts {
    pub(super) fn restore(
        &self,
        tables: &mut MachineTables,
        unreached: &[ValueId],
        predicates: &mut BlockPredicates<'_>,
    ) -> bool {
        let Some(phase) = tables.knowledge.contract_and_join_rows() else {
            return false;
        };
        if unreached != self.unreached
            || phase.len() != self.premises.len()
            || !phase
                .iter()
                .zip(&self.premises)
                .all(|(row, (prior, proposition))| {
                    row == prior
                        && tables.propositions.get(row.proposition).as_ref() == Some(proposition)
                })
        {
            return false;
        }
        for (row, proposition) in &self.additions {
            let mut row = row.clone();
            row.proposition = tables.propositions.intern(proposition.clone());
            let justification = row.justification;
            let id = tables.knowledge.push(row);
            predicates.record_row(id, justification);
        }
        for (block, predicate) in &self.declared {
            let id = tables.propositions.intern_ref(predicate);
            predicates.record_required(*block, id);
        }
        true
    }
}

pub(super) struct Candidate {
    pub(super) position: usize, // Dense index into TerminalMachine::blocks.
    pub(super) snapshots: std::ops::Range<usize>, // Slice into JoinPlan::snapshots for this block.
    pub(super) edges: std::ops::Range<usize>, // Slice into JoinPlan::incoming (empty when skipped).
    pub(super) cyclic: bool,    // True when the block sits in a control-flow cycle.
    pub(super) recurrence: bool, // True when a backedge exists and all edges bind parameters.
    pub(super) all_arrivals_bound: bool, // True when at least one incoming edge exists and all bind parameters.
    pub(super) skip: bool, // True when a backedge or dispatch arm suppresses disjunct inference.
}

impl JoinPlan {
    pub(crate) fn form(
        lowered: &TerminalMachine,
        tables: &MachineTables,
        graph: &Graph,
    ) -> Checked<Self> {
        let id = lowered.id;
        // Only actual demanded snapshots participate. Group them once by the
        // owning block via a lazy intrusive u32 list, using the already
        // validated dense block roster rather than scanning all values again
        // for each join or allocating one Vec per block.
        const EMPTY_SNAPSHOT_NODE: u32 = u32::MAX;
        let mut snapshot_head: Vec<u32> = Vec::new();
        let mut snapshot_tail: Vec<u32> = Vec::new();
        let mut snapshot_nodes: Vec<(ValueId, ScalarType, u32)> = Vec::new();
        for (value, row) in tables.values.iter() {
            let ValueOrigin::StorageContent { place, after: None } = row.origin else {
                continue;
            };
            let Some(root) = crate::places::content_root(lowered, tables, place) else {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Value(value),
                    "a storage snapshot names no structural root",
                ));
            };
            let StructuralPlaceKind::BlockParameter {
                block,
                position: formal_position,
            } = root.kind
            else {
                continue;
            };
            let position = usize::try_from(block.get() - 1)
                .ok()
                .filter(|position| {
                    lowered
                        .blocks
                        .get(*position)
                        .is_some_and(|row| row.id == block)
                })
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        Construct::Value(value),
                        "a join snapshot names no actual block",
                    )
                })?;
            if !usize::try_from(formal_position)
                .ok()
                .and_then(|formal| lowered.blocks[position].structural_parameters.get(formal))
                .is_some_and(|formal| formal.place == root.id && formal.position == formal_position)
            {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Value(value),
                    "a join snapshot is not rooted at its exact destination formal",
                ));
            }
            if !matches!(row.scalar_type, ScalarType::Callable(_)) {
                if snapshot_head.is_empty() {
                    snapshot_head.resize(lowered.blocks.len(), EMPTY_SNAPSHOT_NODE);
                    snapshot_tail.resize(lowered.blocks.len(), EMPTY_SNAPSHOT_NODE);
                }
                let node_id =
                    u32::try_from(snapshot_nodes.len()).expect("join snapshot count fits in u32");
                assert!(
                    node_id != EMPTY_SNAPSHOT_NODE,
                    "join snapshot sentinel overflow"
                );
                snapshot_nodes.push((value, row.scalar_type, EMPTY_SNAPSHOT_NODE));
                let prev = snapshot_tail[position];
                if prev == EMPTY_SNAPSHOT_NODE {
                    snapshot_head[position] = node_id;
                } else {
                    snapshot_nodes[prev as usize].2 = node_id;
                }
                snapshot_tail[position] = node_id;
            }
        }
        let obligations: Vec<_> = tables
            .obligations
            .iter()
            .enumerate()
            .filter_map(|(index, (obligation, row))| match row.kind {
                ObligationKind::ArrivalInvariant { edge } => {
                    Some((index, obligation, edge, row.created_at))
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
                | ObligationKind::CollectionRequirement { .. }
                | ObligationKind::OperationSafety { .. }
                | ObligationKind::AssemblyInstructionContract { .. }
                | ObligationKind::DataDomain { .. }
                | ObligationKind::NormalGuarantee { .. }
                | ObligationKind::PublishedGuarantee { .. }
                | ObligationKind::CrashCoverage { .. }
                | ObligationKind::WellFoundedness { .. }
                | ObligationKind::RankComparison { .. } => None,
            })
            .collect();
        let mut candidates = Vec::new();
        let mut snapshots = Vec::with_capacity(snapshot_nodes.len());
        let mut incoming = Vec::new();
        for &block in graph.reverse_postorder()? {
            let position = usize::try_from(block.get() - 1).expect("dense block");
            let join = &lowered.blocks[position];
            if join.parameters.is_empty() && join.structural_parameters.is_empty() {
                continue;
            }
            let start = incoming.len();
            let mut skip = false;
            let mut backedge = false;
            let mut all_bind_parameters = true;
            let mut has_incoming = false;
            for (&edge, &source_block) in graph
                .incoming_edges(block)?
                .iter()
                .zip(graph.predecessors(block)?)
            {
                has_incoming = true;
                let point = ProgramPoint::Edge(edge);
                let source = usize::try_from(source_block.get() - 1).expect("dense block");
                let arguments = arrival(&lowered.blocks[source].terminator, edge);
                // Dispatch payloads use their own evidence. A recurrence predicate
                // needs ordinary argument bindings on every edge, including backedges.
                all_bind_parameters &=
                    arguments.is_some_and(|(_, values)| values.len() == join.parameters.len());
                if !skip {
                    backedge = graph.dominates(ProgramPoint::BlockEntry(block), point)?;
                    skip = backedge || arguments.is_none();
                    if !skip {
                        incoming.push((edge, source));
                    }
                }
            }
            let snap_start = snapshots.len();
            if !snapshot_head.is_empty() {
                let mut cursor = snapshot_head[position];
                while cursor != EMPTY_SNAPSHOT_NODE {
                    let (value, scalar_type, next) = snapshot_nodes[cursor as usize];
                    snapshots.push((value, scalar_type));
                    cursor = next;
                }
            }
            candidates.push(Candidate {
                position,
                snapshots: snap_start..snapshots.len(),
                edges: start..incoming.len(),
                cyclic: graph.in_cycle(block)?,
                recurrence: backedge && all_bind_parameters,
                all_arrivals_bound: has_incoming && all_bind_parameters,
                skip,
            });
        }
        let verified_arrivals = (0..obligations.len())
            .map(|_| std::sync::Mutex::new(None))
            .collect();
        Ok(Self {
            checked: Default::default(),
            verified_arrivals,
            candidates,
            snapshots,
            incoming,
            obligations,
        })
    }

    pub(crate) fn discard_checked(&self) {
        if self.checked.lock().expect("join facts").take().is_some() {
            artifacts::compile_timings::counters::record_join_plan_discard();
        }
    }

    /// Drop inference caches once final discharge has taken its verdicts so
    /// deferred diagnostics keeping `Arc<MachineStructure>` do not retain
    /// per-obligation proof evidence records.
    pub(crate) fn release_caches(&self) {
        self.checked.lock().expect("join facts").take();
        for entry in &self.verified_arrivals {
            *entry.lock().expect("verified arrival") = None;
        }
    }

    pub(crate) fn has_work(&self) -> bool {
        !self.candidates.is_empty() || !self.obligations.is_empty()
    }

    pub(crate) fn obligation_count(&self) -> usize {
        self.obligations.len()
    }
}

/// The analysis can outlive this check's locally prepared predicates.
pub(crate) struct Machine<'view, 'analysis> {
    pub(crate) formed_body_facts: bool,
    pub(crate) allow_nested_parallel: bool,
    pub(crate) plan: &'view JoinPlan,
    pub(crate) module: &'analysis terminal_psi::TerminalModule,
    pub(crate) lowered: &'analysis TerminalMachine,
    pub(crate) storage: &'view crate::places::Storage<'analysis>,
    pub(crate) id: MachineId,
    pub(crate) graph: &'view Graph,
    pub(crate) context: &'view PropositionContext,
    /// The machine's values the integer rules do not reach
    /// (`crate::Unreached`).
    pub(crate) unreached: &'view [ValueId],
    pub(crate) law_instances: crate::equality::LawScope<'view>,
    pub(crate) verified_goals: Option<&'view crate::discharge::VerifiedGoalTable>,
    pub(crate) pass_one_joins: Option<&'view crate::discharge::PassOneJoinWitness>,
    pub(crate) reused_pass_one_prepared: bool,
    pub(crate) capture_join_witness: bool,
}
