/*
What a block parameter carries across a join.

A branch fact holds only on its edge, and fact_validity.md says "A fact from
one arm does not survive the join." A use after the join therefore learns
nothing about a join parameter from the arms' facts unless the join has a
checked predicate: "Scalar block invariant arrival questions come from the
semantic predicate roster and every actual incoming edge ... Every arrival
must check before the destination predicate can justify downstream
obligations" (fact_validity.md), and "Every arrival proves the predicate
under simultaneous destination-parameter to actual-argument substitution"
(control_flow.md, "Equality relations").

Lowering mints one `ArrivalInvariant` obligation per edge into a block with
parameters. The checker infers a predicate from the facts on each arrival.
Besides the join's own parameters, inference can keep a formal whose binding
dominates the join. Authored invariant scope follows control_flow.md.

- for each parameter `p` and its argument `a` on that arrival, `p == a`,
  with `a` replaced by the exact scalar definitions available on the
  arrival edge, through the same bounded substitution that
  `ValueEqualityTransport` checks;
- for each integer parameter, the literal range the prover finds for its
  argument on that arrival (`argument_bounds`), which the unfolded
  definition alone may no longer give;
- each fact available on the arrival edge but not at the join, transported
  through those definitions into its denotation;
- each preceding join's predicate that names a value this edge fixes to a
  literal, read with that value fixed. `a && b && c` is two joins, and the
  first's result is free again at the second; on the edge where it is true
  the first's predicate is the one alternative that produced it, and that
  is what the second join can still say.

Demanded entry snapshots of structural formals also gain candidate equalities
to the contents supplied by each incoming edge. The ordinary arrival check
substitutes those snapshots again and proves every alternative before use.

A read at the top of a join, before the block writes any storage, sees what
its place held when control arrived. When the arrivals leave different
contents there, the read has no equation of its own, and each arrival states
the value the storage walk finds in the place on its edge (`EntryRead`). The
read's result is in the predicate's scope like a parameter. After
`let first = ready && bump(@mutable counter);` the arrival that skipped
`bump` states `counter == 0` and the arrival from `bump` states nothing
about it. Cleanup on an edge can write after the edge's point, so such an
edge states nothing and cannot prove another arrival's statement.

An arrival whose own facts denote `Falsehood` is impossible
(state_contracts.md, "Unreachable branches"), so its disjunct is `Falsehood`
and the predicate describes the other arrivals alone. That arrival's
obligation still proves the predicate, from the same contradiction.

An exact storage snapshot has the same scope as the formal that owns it.
A block formal's snapshot is rebound at every entry. A read with no
overlapping store sees that snapshot, so a guard over a field crosses the
same join as a guard over the formal itself.

A part that still names a value outside the scope is left out, which only
weakens the disjunct. Each arrival's obligation is then that predicate under
its parameter-to-argument substitution, proved by the one prover and decided
by the kernel. If an arrival cannot be proved, retry the direct facts of
every path without their nested case splits. A single arrival may still
retain parameter identities. Each weakening is reported in
`MachineDischarge::weakened_joins`. The declared predicate stays mandatory
and every affected arrival is checked again. A join that dominates one of its arrivals needs an induction
hypothesis. A ranked recursive head may take the input expression of a return
equality as a candidate, checked on entry and on every backedge. A dispatch arm's payload parameters are
bound by `DispatchBinding` rows, and lowering mints no arrival for them.

Nothing here reads a name or text: values are compared by identity.
*/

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

pub(crate) use checking::check;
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
    pub(super) checked: std::sync::Mutex<Option<CheckedJoinFacts>>,
    /// Per-obligation kernel-verified arrival evidence that survives
    /// `discard_checked()`. When a caller is re-checked after a callee
    /// contract change, unchanged arrivals reuse their verified proof evidence.
    pub(super) verified_arrivals: std::sync::Mutex<Vec<Option<crate::VerifiedArrivalEvidence>>>,
    pub(super) candidates: Vec<Candidate>,
    pub(super) snapshots: Vec<(ValueId, ScalarType)>,
    pub(super) incoming: Vec<(EdgeId, usize)>,
    pub(super) obligations: Vec<(usize, ObligationId, EdgeId, ProgramPoint)>,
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
    pub(super) position: usize,
    pub(super) snapshots: std::ops::Range<usize>,
    pub(super) edges: std::ops::Range<usize>,
    pub(super) cyclic: bool,
    pub(super) recurrence: bool,
    pub(super) all_arrivals_bound: bool,
    pub(super) skip: bool,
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
                _ => None,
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
        let verified_arrivals =
            std::sync::Mutex::new((0..obligations.len()).map(|_| None).collect());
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
        let mut arrivals = self.verified_arrivals.lock().expect("verified arrivals");
        for entry in arrivals.iter_mut() {
            *entry = None;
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
    pub(crate) types: &'view arena::IdTable<ValueId, ScalarType>,
    pub(crate) graph: &'view Graph,
    pub(crate) context: &'view PropositionContext,
    pub(crate) ranking_bindings: &'view crate::rankings::Bindings,
    /// The machine's values the integer rules do not reach
    /// (`crate::Unreached`).
    pub(crate) unreached: &'view [ValueId],
    pub(crate) law_instances: crate::equality::LawScope<'view>,
}
