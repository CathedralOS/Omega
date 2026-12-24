use arena::NumericId;
use std::hash::BuildHasher;
// Indexes dominating knowledge rows for fast variable-component and cone-of-influence narrowing, and runs proof evidence search.

use super::goals::concrete;
use super::refusal;
use super::substitution::knowledge_proposition;
use super::verification::Hypotheses;
use crate::ProofSearchActivity;
use crate::control_flow::graph::Graph;
use crate::proofs::{known, prove};
use proof_admission::{
    PrimitiveJudgment, ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker,
    decide_primitive,
};
use prove::PropositionSlice;
use semantic_vocabulary::{
    BlockId, EvidenceIdentity, MachineId, ObligationId, Proposition, PropositionContext,
    ScalarTerm, ValueId,
};
use terminal_check_tables::values::Justification;
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, Refusal, RefusalReason,
    UnprovedCause,
};

fn proposition_has_symbolic_application(proposition: &Proposition) -> bool {
    let mut found = false;
    proposition.visit_scalar_terms(|term| {
        if matches!(
            term,
            ScalarTerm::Application { .. } | ScalarTerm::DeclarationApplication { .. }
        ) {
            found = true;
        }
    });
    found
}

/// Whether a knowledge row defines a value the way an operation's equation
/// does. A callee guarantee `result == expression` over the call's own
/// result is such a definition: two calls with that guarantee and the same
/// arguments return equal values, and a bound on one expression is a bound
/// on every value it defines. The expression must not name the result, and a
/// guarantee that the result is another value stays an ordinary equality.
/// The optional result is the unique defined value used for cone narrowing.
/// An operation remains an axiom even if it has no unique result.
pub(super) fn definition(
    tables: &MachineTables,
    row: &terminal_check_tables::values::KnowledgeRow,
    proposition: Option<&Proposition>,
    values: &[ValueId],
) -> (bool, Option<ValueId>) {
    match row.justification {
        Justification::OperationSemantics(op) => {
            let mut defined = None;
            for &value in values {
                if matches!(
                    tables.values.get(value).map(|v| v.origin),
                    Some(terminal_check_tables::values::ValueOrigin::Operation(origin))
                        if origin == op
                ) {
                    match defined {
                        None => defined = Some(value),
                        Some(prev) if prev == value => {}
                        Some(_) => return (true, None),
                    }
                }
            }
            (true, defined)
        }
        Justification::CalleeGuarantee { .. } => match proposition {
            Some(Proposition::Equal(ScalarTerm::Value { id, .. }, definition))
                if matches!(
                    tables.values.get(*id).map(|value| value.origin),
                    Some(terminal_check_tables::values::ValueOrigin::Operation(_))
                ) && !matches!(definition, ScalarTerm::Value { .. })
                    && !definition.any_value_id(|value| value == *id) =>
            {
                (true, Some(*id))
            }
            _ => (false, None),
        },
        Justification::EntryRequirement { .. }
        | Justification::FormalType
        | Justification::TheoremGuarantee { .. }
        | Justification::CallCongruence { .. }
        | Justification::RealizationGuarantee { .. }
        | Justification::BranchCondition { .. }
        | Justification::DispatchBinding { .. }
        | Justification::ExcludedDispatchCase { .. }
        | Justification::BlockInvariant { .. }
        | Justification::Derived { .. } => (false, None),
    }
}

pub(crate) enum NarrowedKnowledge<Assumption = Proposition> {
    Narrowed(Hypotheses<Assumption>),
    All(Hypotheses<Assumption>),
}

#[derive(Clone, Copy)]
struct BlockKnowledgeRow {
    pos: usize,
    row_idx: u32,
}

#[derive(Clone, Copy)]
enum RowLocation {
    Block {
        block: semantic_vocabulary::BlockId,
        pos: usize,
    },
    EdgeDominated {
        target: semantic_vocabulary::BlockId,
    },
    ExactEdge,
    Cleanup,
}

#[derive(Clone, Copy)]
struct ValueRowRef {
    traversal_start: usize,
    pos: usize,
    row_idx: u32,
}

/// Assumptions point into the current wave's immutable knowledge index.
pub(crate) type BorrowedHypotheses<'a> = Hypotheses<&'a Proposition>;

/// Immutable per-machine knowledge index built once per wave or discharge pass
/// and shared across parallel worker threads via [`KnowledgeIndexPool`].
pub(crate) struct SharedKnowledgeIndex {
    row_ids: Vec<KnowledgeId>,
    row_facts: Vec<terminal_check_tables::FactId>,
    row_has_symbolic_app: Vec<bool>,
    row_points: Vec<ProgramPoint>,
    row_is_axiom: Vec<bool>,
    // Decoding is required for symbolic-application detection. Keep that
    // same tree for every obligation in this immutable wave.
    propositions: Vec<Option<Proposition>>,
    // Lazily cached nonzero hashes of `propositions[idx]` (0 = uncomputed).
    row_prop_hashes: Vec<std::sync::atomic::AtomicU64>,
    row_locations: Vec<RowLocation>,
    bad_rows: Vec<(KnowledgeId, ProgramPoint)>,
    block_row_offsets: Vec<u32>,
    block_rows: Vec<BlockKnowledgeRow>,
    edge_target_offsets: Vec<u32>,
    edge_target_rows: Vec<u32>,
    exact_edge_rows: Vec<(semantic_vocabulary::EdgeId, u32)>,
    cleanup_rows: Vec<u32>,
    strict_dom_block_count: Vec<usize>,
    strict_dom_edge_count: Vec<usize>,
    has_edge_or_cleanup_rows: bool,
    distinct_values: Vec<ValueId>,
    val_dense: Vec<u32>,
    val_row_ranges: Vec<(u32, u32)>,
    val_rows: Vec<ValueRowRef>,
    cone_val_row_ranges: Vec<(u32, u32)>,
    cone_val_rows: Vec<ValueRowRef>,
    row_val_ranges: Vec<(u32, u32)>,
    row_vals: Vec<u32>,
    always_kept: Vec<u32>,
    extra_rows: Vec<u32>,
    row_is_incomplete: Vec<bool>,
    has_incomplete_rows: bool,
}

// Thread-local single-slot recycled `KnowledgeIndex` pool eliminating
// per-machine `SharedKnowledgeIndex` and stamp-vector allocations.
std::thread_local! {
    static KNOWLEDGE_INDEX_POOL: std::cell::RefCell<Option<KnowledgeIndex>> =
        const { std::cell::RefCell::new(None) };
}

pub(crate) struct KnowledgeIndex {
    shared: std::sync::Arc<SharedKnowledgeIndex>,
    visited_val: Vec<u32>, // Stamp-indexed by dense value id; avoids clearing between queries.
    visited_row: Vec<u32>, // Stamp-indexed by row_idx; visit_stamp = seen, kept_stamp = visit_stamp + 1 = kept.
    val_stamp: u32,        // Monotonic stamp for visited_val; resets array on u32::MAX wrap.
    row_stamp: u32,        // Advances by 2 per query so visit_stamp and kept_stamp never collide.
    last_kept_stamp: u32, // Kept stamp from the most recent narrowed_with_adjacency call (read by disconnected_from_last_narrow).
    queue: Vec<u32>,      // Reusable BFS worklist of dense value ids.
    kept_rows: Vec<u32>,  // Reusable output buffer of dominating row indices.
    goal_vals: Vec<ValueId>, // Reusable scratch buffer for ValueIds extracted from the goal.
}

/// Pool of reusable [`KnowledgeIndex`] scratch buffers sharing one immutable
/// [`SharedKnowledgeIndex`]. Checking out a guard avoids rebuilding the index
/// on every Rayon work item while keeping per-worker scratch memory bounded to
/// the active thread count.
pub(crate) struct KnowledgeIndexPool {
    shared: std::sync::Arc<SharedKnowledgeIndex>,
    idle: std::sync::Mutex<Vec<KnowledgeIndex>>,
}

pub(crate) struct KnowledgeIndexGuard<'p> {
    pool: &'p KnowledgeIndexPool,
    index: Option<KnowledgeIndex>,
}

impl KnowledgeIndexPool {
    pub(crate) fn new(graph: &Graph, tables: &MachineTables) -> Checked<Self> {
        Ok(Self {
            shared: std::sync::Arc::new(SharedKnowledgeIndex::new(graph, tables)?),
            idle: std::sync::Mutex::new(Vec::new()),
        })
    }

    pub(crate) fn into_index(self) -> KnowledgeIndex {
        self.idle
            .into_inner()
            .expect("knowledge index pool")
            .pop()
            .unwrap_or_else(|| KnowledgeIndex::from_shared(self.shared))
    }

    pub(crate) fn checkout(&self) -> KnowledgeIndexGuard<'_> {
        KnowledgeIndexGuard {
            pool: self,
            index: Some(self.checkout_owned()),
        }
    }

    pub(crate) fn checkout_owned(&self) -> KnowledgeIndex {
        self.idle
            .lock()
            .expect("knowledge index pool")
            .pop()
            .unwrap_or_else(|| KnowledgeIndex::from_shared(std::sync::Arc::clone(&self.shared)))
    }
}

impl std::ops::Deref for KnowledgeIndexGuard<'_> {
    type Target = KnowledgeIndex;

    fn deref(&self) -> &Self::Target {
        self.index.as_ref().expect("knowledge index guard active")
    }
}

impl std::ops::DerefMut for KnowledgeIndexGuard<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.index.as_mut().expect("knowledge index guard active")
    }
}

impl Drop for KnowledgeIndexGuard<'_> {
    fn drop(&mut self) {
        if let Some(index) = self.index.take() {
            self.pool
                .idle
                .lock()
                .expect("knowledge index pool")
                .push(index);
        }
    }
}

impl SharedKnowledgeIndex {
    /// Computes and caches a nonzero hash for `row_id`'s proposition on first use.
    #[inline]
    pub(crate) fn row_prop_hash(&self, row_id: KnowledgeId, proposition: &Proposition) -> u64 {
        use std::hash::BuildHasher;
        if let Ok(idx) = usize::try_from(row_id.get() - 1)
            && self.row_ids.get(idx) == Some(&row_id)
            && let Some(slot) = self.row_prop_hashes.get(idx)
        {
            let cached = slot.load(std::sync::atomic::Ordering::Relaxed);
            if cached != 0 {
                return cached;
            }
            let hash = arena::BuildIndexHasher.hash_one(proposition) | 1;
            slot.store(hash, std::sync::atomic::Ordering::Relaxed);
            return hash;
        }
        arena::BuildIndexHasher.hash_one(proposition) | 1
    }

    pub(crate) fn new(graph: &Graph, tables: &MachineTables) -> Checked<Self> {
        Self::new_reusing(None, graph, tables, false)
    }

    pub(crate) fn new_reusing(
        mut previous: Option<Self>,
        graph: &Graph,
        tables: &MachineTables,
        reuse_same_machine_propositions: bool,
    ) -> Checked<Self> {
        #[cfg(feature = "publication-profile")]
        let _sample = crate::reports::profile::KNOWLEDGE.start(tables.knowledge.len());
        let block_count = graph.block_count();
        let row_count = tables.knowledge.len();
        let mut row_ids = Vec::with_capacity(row_count);
        let mut row_facts = Vec::with_capacity(row_count);
        let mut row_has_symbolic_app = Vec::with_capacity(row_count);
        let mut row_points = Vec::with_capacity(row_count);
        let mut row_is_axiom = Vec::with_capacity(row_count);
        let mut propositions = Vec::with_capacity(row_count);
        let mut row_prop_hashes = Vec::with_capacity(row_count);
        let mut row_locations = Vec::with_capacity(row_count);
        let mut bad_rows = Vec::new();
        let mut block_row_offsets = vec![0u32; block_count + 1];
        let mut raw_block_rows: Vec<(usize, BlockKnowledgeRow)> = Vec::with_capacity(row_count);
        let mut edge_target_offsets = vec![0u32; block_count + 1];
        let mut raw_edge_target_rows: Vec<(usize, u32)> = Vec::new();
        let mut exact_edge_rows = Vec::new();
        let mut cleanup_rows = Vec::new();
        let mut always_kept = Vec::new();
        let mut row_is_incomplete: Vec<bool> = Vec::with_capacity(row_count);
        let mut raw_row_vals: Vec<(ValueId, usize, usize, u32)> = Vec::new();
        let mut distinct_values = Vec::new();
        let mut row_def_raw: Vec<Option<ValueId>> = Vec::with_capacity(row_count);
        let mut row_seeds_constraint: Vec<bool> = Vec::with_capacity(row_count);
        let mut row_val_slices = Vec::with_capacity(row_count);
        let mut flat_raw_vals = Vec::new();
        let mut has_incomplete_rows = false;

        for (row_pos, (row, knowledge_row)) in tables.knowledge.iter().enumerate() {
            let row_idx = u32::try_from(row_pos).unwrap_or(u32::MAX);
            row_ids.push(row);
            row_facts.push(knowledge_row.proposition);
            row_points.push(knowledge_row.available_from);
            let inputs = tables
                .propositions
                .value_inputs(knowledge_row.proposition)
                .filter(|(values, _)| {
                    !values.iter().any(|value| {
                        tables
                            .values
                            .get(*value)
                            .is_some_and(|row| row.rigid.is_some())
                    })
                });
            if inputs.is_none() {
                bad_rows.push((row, knowledge_row.available_from));
            }
            let reused = if reuse_same_machine_propositions {
                previous.as_mut().and_then(|prev| {
                    if row_pos < prev.row_facts.len()
                        && prev.row_facts[row_pos] == knowledge_row.proposition
                    {
                        let prop = prev.propositions[row_pos].take();
                        let sym = prev.row_has_symbolic_app[row_pos];
                        let hash = prev.row_prop_hashes[row_pos]
                            .load(std::sync::atomic::Ordering::Relaxed);
                        Some((prop, sym, hash))
                    } else {
                        None
                    }
                })
            } else {
                None
            };
            let (proposition, has_symbolic_app, cached_hash) = match reused {
                Some((prop, sym, hash)) => (prop, sym, hash),
                None => {
                    let prop = tables.propositions.get(knowledge_row.proposition);
                    let sym = prop
                        .as_ref()
                        .is_some_and(proposition_has_symbolic_application);
                    (prop, sym, 0u64)
                }
            };
            row_has_symbolic_app.push(has_symbolic_app);
            let (is_axiom, defined) = definition(
                tables,
                knowledge_row,
                proposition.as_ref(),
                inputs.map_or(&[][..], |(values, _)| values),
            );
            row_is_axiom.push(is_axiom);
            let (location, sort_start, sort_pos) = match knowledge_row.available_from {
                ProgramPoint::BlockEntry(_) | ProgramPoint::AfterOperation(_) => {
                    let (block, pos, dom) =
                        graph.locate_with_dominance_info(knowledge_row.available_from)?;
                    let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
                    block_row_offsets[slot + 1] += 1;
                    raw_block_rows.push((slot, BlockKnowledgeRow { pos, row_idx }));
                    (
                        RowLocation::Block { block, pos },
                        dom.traversal_start(),
                        pos,
                    )
                }
                ProgramPoint::Edge(edge) => {
                    exact_edge_rows.push((edge, row_idx));
                    if let Some(target) = graph.edge_dominator(edge)? {
                        let slot = usize::try_from(target.get() - 1).unwrap_or(usize::MAX);
                        edge_target_offsets[slot + 1] += 1;
                        raw_edge_target_rows.push((slot, row_idx));
                        (RowLocation::EdgeDominated { target }, 0, 0)
                    } else {
                        (RowLocation::ExactEdge, 0, 0)
                    }
                }
                ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. } => {
                    cleanup_rows.push(row_idx);
                    (RowLocation::Cleanup, 0, 0)
                }
            };
            row_locations.push(location);
            let start = flat_raw_vals.len() as u32;
            if let Some((values, raw_complete)) = inputs {
                let complete = raw_complete && !has_symbolic_app;
                row_is_incomplete.push(!complete);
                if !complete {
                    has_incomplete_rows = true;
                }
                if !complete || values.is_empty() {
                    always_kept.push(row_idx);
                    for &val in values {
                        distinct_values.push(val);
                        flat_raw_vals.push(val);
                    }
                    row_def_raw.push(None);
                    row_seeds_constraint.push(false);
                } else {
                    for &val in values {
                        distinct_values.push(val);
                        flat_raw_vals.push(val);
                        raw_row_vals.push((val, sort_start, sort_pos, row_idx));
                    }
                    let seeds = defined.is_none()
                        && !matches!(knowledge_row.justification, Justification::FormalType);
                    row_def_raw.push(defined);
                    row_seeds_constraint.push(seeds);
                }
            } else {
                row_is_incomplete.push(true);
                has_incomplete_rows = true;
                row_def_raw.push(None);
                row_seeds_constraint.push(false);
            }
            propositions.push(proposition);
            row_prop_hashes.push(std::sync::atomic::AtomicU64::new(cached_hash));
            row_val_slices.push((start, flat_raw_vals.len() as u32));
        }

        for slot in 0..block_count {
            block_row_offsets[slot + 1] += block_row_offsets[slot];
            edge_target_offsets[slot + 1] += edge_target_offsets[slot];
        }
        let mut block_cursor = block_row_offsets[..block_count].to_vec();
        let mut block_rows = vec![BlockKnowledgeRow { pos: 0, row_idx: 0 }; raw_block_rows.len()];
        for (slot, row) in raw_block_rows {
            let pos = block_cursor[slot] as usize;
            block_cursor[slot] += 1;
            block_rows[pos] = row;
        }
        for slot in 0..block_count {
            let start = block_row_offsets[slot] as usize;
            let end = block_row_offsets[slot + 1] as usize;
            let slice = &mut block_rows[start..end];
            if slice.len() > 1 && !slice.is_sorted_by_key(|row| (row.pos, row.row_idx)) {
                slice.sort_unstable_by_key(|row| (row.pos, row.row_idx));
            }
        }
        let mut edge_target_rows = if raw_edge_target_rows.is_empty() {
            Vec::new()
        } else {
            let mut edge_cursor = edge_target_offsets[..block_count].to_vec();
            let mut flat = vec![0u32; raw_edge_target_rows.len()];
            for (slot, row_idx) in raw_edge_target_rows {
                let pos = edge_cursor[slot] as usize;
                edge_cursor[slot] += 1;
                flat[pos] = row_idx;
            }
            flat
        };
        let _ = &mut edge_target_rows;
        if exact_edge_rows.len() > 1 && !exact_edge_rows.is_sorted() {
            exact_edge_rows.sort_unstable();
        }

        let mut by_preorder = (0..block_count).collect::<Vec<_>>();
        let preorder_key = |slot: usize| {
            let block = BlockId::new(slot as u64 + 1).expect("dense block identity");
            graph
                .dominance_of(block)
                .map_or(0, |dom| dom.traversal_start())
        };
        if by_preorder.len() > 1 && !by_preorder.is_sorted_by_key(|&slot| preorder_key(slot)) {
            by_preorder.sort_unstable_by_key(|&slot| preorder_key(slot));
        }
        let mut strict_dom_block_count = vec![0usize; block_count];
        let mut strict_dom_edge_count = vec![0usize; block_count];
        for slot in by_preorder {
            let block = BlockId::new(slot as u64 + 1).expect("dense block identity");
            if let Some(parent) = graph.immediate_dominator(block)? {
                let p_slot = usize::try_from(parent.get() - 1).unwrap_or(usize::MAX);
                let p_blocks = (block_row_offsets[p_slot + 1] - block_row_offsets[p_slot]) as usize;
                let p_edges =
                    (edge_target_offsets[p_slot + 1] - edge_target_offsets[p_slot]) as usize;
                strict_dom_block_count[slot] = strict_dom_block_count[p_slot] + p_blocks;
                strict_dom_edge_count[slot] = strict_dom_edge_count[p_slot] + p_edges;
            }
        }
        let has_edge_or_cleanup_rows =
            !cleanup_rows.is_empty() || !exact_edge_rows.is_empty() || !edge_target_rows.is_empty();

        if distinct_values.len() > 1 {
            if !distinct_values.is_sorted() {
                distinct_values.sort_unstable();
            }
            distinct_values.dedup();
        }
        let max_val_slot = distinct_values
            .last()
            .and_then(|val| usize::try_from(val.get() - 1).ok())
            .unwrap_or(0);
        let mut val_dense =
            if !distinct_values.is_empty() && max_val_slot <= distinct_values.len() * 4 + 64 {
                let mut map = vec![u32::MAX; max_val_slot + 1];
                for (dense, &val) in distinct_values.iter().enumerate() {
                    map[usize::try_from(val.get() - 1).expect("bounded value id")] = dense as u32;
                }
                map
            } else {
                Vec::new()
            };
        let lookup_val = |val: ValueId| -> Option<u32> {
            if !val_dense.is_empty() {
                let slot = usize::try_from(val.get() - 1).ok()?;
                let mapped = *val_dense.get(slot)?;
                (mapped != u32::MAX).then_some(mapped)
            } else {
                distinct_values
                    .binary_search(&val)
                    .ok()
                    .map(|idx| idx as u32)
            }
        };

        let mut val_row_ranges = vec![(0u32, 0u32); distinct_values.len()];
        let mut counts = vec![0u32; distinct_values.len()];
        for &(val, _, _, _) in &raw_row_vals {
            if let Some(dense) = lookup_val(val) {
                counts[dense as usize] += 1;
            }
        }
        let mut offset = 0u32;
        for (dense, &count) in counts.iter().enumerate() {
            val_row_ranges[dense] = (offset, offset + count);
            offset += count;
        }
        let mut write_pos = val_row_ranges
            .iter()
            .map(|(start, _)| *start)
            .collect::<Vec<_>>();
        let mut val_rows = vec![
            ValueRowRef {
                traversal_start: 0,
                pos: 0,
                row_idx: 0,
            };
            offset as usize
        ];
        for (val, traversal_start, pos, row_idx) in raw_row_vals {
            if let Some(dense) = lookup_val(val) {
                let slot = write_pos[dense as usize] as usize;
                write_pos[dense as usize] += 1;
                val_rows[slot] = ValueRowRef {
                    traversal_start,
                    pos,
                    row_idx,
                };
            }
        }
        for &(start, end) in &val_row_ranges {
            let slice = &mut val_rows[start as usize..end as usize];
            if slice.len() > 1
                && !slice
                    .is_sorted_by_key(|entry| (entry.traversal_start, entry.pos, entry.row_idx))
            {
                slice.sort_unstable_by_key(|entry| {
                    (entry.traversal_start, entry.pos, entry.row_idx)
                });
            }
        }

        let mut row_val_ranges = Vec::with_capacity(row_count);
        let mut row_vals = Vec::with_capacity(flat_raw_vals.len());
        for &(raw_start, raw_end) in &row_val_slices {
            let out_start = row_vals.len() as u32;
            for &val in &flat_raw_vals[raw_start as usize..raw_end as usize] {
                if let Some(dense) = lookup_val(val) {
                    row_vals.push(dense);
                }
            }
            row_val_ranges.push((out_start, row_vals.len() as u32));
        }

        // Build directed cone-of-influence adjacency: pure single-result definitions
        // expand backward from their result, and only expand forward from operands
        // when their result reaches a non-FormalType constraint row.
        let val_count = distinct_values.len();
        let mut row_def_dense = vec![u32::MAX; row_count];
        let mut def_counts = vec![0u32; val_count];
        let mut total_defs = 0u32;
        for (row_idx, def) in row_def_raw.into_iter().enumerate() {
            if let Some(val) = def
                && let Some(dense) = lookup_val(val)
            {
                row_def_dense[row_idx] = dense;
                def_counts[dense as usize] += 1;
                total_defs += 1;
            }
        }
        let (cone_val_row_ranges, cone_val_rows) = if total_defs == 0 {
            (val_row_ranges.clone(), val_rows.clone())
        } else {
            let has_constraint_seed = row_seeds_constraint.iter().any(|&seeds| seeds);
            let def_reaches_constraint = if has_constraint_seed {
                let mut val_def_ranges = vec![(0u32, 0u32); val_count];
                let mut def_offset = 0u32;
                for (dense, &count) in def_counts.iter().enumerate() {
                    val_def_ranges[dense] = (def_offset, def_offset + count);
                    def_offset += count;
                }
                let mut def_write = val_def_ranges
                    .iter()
                    .map(|(start, _)| *start)
                    .collect::<Vec<_>>();
                let mut val_def_rows = vec![0u32; def_offset as usize];
                for (row_idx, &def_dense) in row_def_dense.iter().enumerate() {
                    if def_dense != u32::MAX {
                        let slot = def_write[def_dense as usize] as usize;
                        def_write[def_dense as usize] += 1;
                        val_def_rows[slot] = row_idx as u32;
                    }
                }
                let mut val_constrained = vec![false; val_count];
                let mut reaches = vec![false; row_count];
                let mut constraint_work = Vec::new();
                for (row_idx, &seeds) in row_seeds_constraint.iter().enumerate() {
                    if seeds {
                        let (v_start, v_end) = row_val_ranges[row_idx];
                        for &dense in &row_vals[v_start as usize..v_end as usize] {
                            if !val_constrained[dense as usize] {
                                val_constrained[dense as usize] = true;
                                constraint_work.push(dense);
                            }
                        }
                    }
                }
                while let Some(dense) = constraint_work.pop() {
                    let (d_start, d_end) = val_def_ranges[dense as usize];
                    for &row_idx in &val_def_rows[d_start as usize..d_end as usize] {
                        let idx = row_idx as usize;
                        if reaches[idx] {
                            continue;
                        }
                        reaches[idx] = true;
                        let (v_start, v_end) = row_val_ranges[idx];
                        for &operand in &row_vals[v_start as usize..v_end as usize] {
                            if !val_constrained[operand as usize] {
                                val_constrained[operand as usize] = true;
                                constraint_work.push(operand);
                            }
                        }
                    }
                }
                reaches
            } else {
                Vec::new()
            };
            let mut cone_ranges = Vec::with_capacity(val_count);
            let mut cone_rows = Vec::with_capacity(val_rows.len());
            for (dense, &(start, end)) in val_row_ranges.iter().enumerate() {
                let cone_start = cone_rows.len() as u32;
                for &entry in &val_rows[start as usize..end as usize] {
                    let idx = entry.row_idx as usize;
                    let def = row_def_dense[idx];
                    if def == u32::MAX
                        || def == dense as u32
                        || (!def_reaches_constraint.is_empty() && def_reaches_constraint[idx])
                    {
                        cone_rows.push(entry);
                    }
                }
                cone_ranges.push((cone_start, cone_rows.len() as u32));
            }
            (cone_ranges, cone_rows)
        };
        let _ = &mut val_dense;

        Ok(Self {
            row_ids,
            row_facts,
            row_has_symbolic_app,
            row_points,
            row_is_axiom,
            propositions,
            row_prop_hashes,
            row_locations,
            bad_rows,
            block_row_offsets,
            block_rows,
            edge_target_offsets,
            edge_target_rows,
            exact_edge_rows,
            cleanup_rows,
            strict_dom_block_count,
            strict_dom_edge_count,
            has_edge_or_cleanup_rows,
            distinct_values,
            val_dense,
            val_row_ranges,
            val_rows,
            cone_val_row_ranges,
            cone_val_rows,
            row_val_ranges,
            row_vals,
            always_kept,
            extra_rows: Vec::new(),
            row_is_incomplete,
            has_incomplete_rows,
        })
    }

    fn block_rows_of(&self, slot: usize) -> &[BlockKnowledgeRow] {
        let start = self.block_row_offsets[slot] as usize;
        let end = self.block_row_offsets[slot + 1] as usize;
        &self.block_rows[start..end]
    }

    fn edge_target_rows_of(&self, slot: usize) -> &[u32] {
        let start = self.edge_target_offsets[slot] as usize;
        let end = self.edge_target_offsets[slot + 1] as usize;
        &self.edge_target_rows[start..end]
    }

    fn lookup_val(&self, val: ValueId) -> Option<u32> {
        if !self.val_dense.is_empty() {
            let slot = usize::try_from(val.get() - 1).ok()?;
            let mapped = *self.val_dense.get(slot)?;
            (mapped != u32::MAX).then_some(mapped)
        } else {
            self.distinct_values
                .binary_search(&val)
                .ok()
                .map(|idx| idx as u32)
        }
    }

    fn check_bad_rows(
        &self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
    ) -> Checked<()> {
        if self.bad_rows.is_empty() {
            return Ok(());
        }
        for &(row, available_from) in &self.bad_rows {
            if !graph.dominates(available_from, point)? {
                continue;
            }
            let proposition = knowledge_proposition(tables, row).ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "knowledge row has no proposition",
                )
            })?;
            concrete(tables, id, concerns, &proposition)?;
        }
        Ok(())
    }

    fn dominates_row(
        &self,
        graph: &Graph,
        row_idx: usize,
        point: ProgramPoint,
        used_block: semantic_vocabulary::BlockId,
        used_pos: usize,
        used_dom: &terminal_semantics::control_graph::DominanceInterval,
    ) -> Checked<bool> {
        match self.row_locations[row_idx] {
            RowLocation::Block { block, pos } => {
                if block == used_block {
                    Ok(pos <= used_pos)
                } else {
                    Ok(graph.dominance_of(block)?.dominates(used_dom))
                }
            }
            // Edge rows are available at their own edge and everywhere
            // dominated by their unique entrance. Cleanup has additional
            // ordering rules on the source block.
            RowLocation::EdgeDominated { target } => match point {
                ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. } => {
                    graph.dominates(self.row_points[row_idx], point)
                }
                ProgramPoint::Edge(_)
                | ProgramPoint::BlockEntry(_)
                | ProgramPoint::AfterOperation(_) => Ok(self.row_points[row_idx] == point
                    || graph.dominance_of(target)?.dominates(used_dom)),
            },
            RowLocation::ExactEdge => Ok(self.row_points[row_idx] == point),
            RowLocation::Cleanup => graph.dominates(self.row_points[row_idx], point),
        }
    }

    fn count_dominating(
        &self,
        graph: &Graph,
        point: ProgramPoint,
        used_block: semantic_vocabulary::BlockId,
        used_pos: usize,
        used_dom: &terminal_semantics::control_graph::DominanceInterval,
    ) -> Checked<usize> {
        let used_slot = usize::try_from(used_block.get() - 1).unwrap_or(usize::MAX);
        let mut total = self.strict_dom_block_count[used_slot]
            + self
                .block_rows_of(used_slot)
                .partition_point(|row| row.pos <= used_pos);
        for &row_idx in &self.extra_rows {
            if self.dominates_row(
                graph,
                row_idx as usize,
                point,
                used_block,
                used_pos,
                used_dom,
            )? {
                total += 1;
            }
        }
        if !self.has_edge_or_cleanup_rows {
            return Ok(total);
        }
        if matches!(
            point,
            ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. }
        ) {
            let mut cursor = Some(used_block);
            while let Some(block) = cursor {
                let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
                for &row_idx in self.edge_target_rows_of(slot) {
                    if graph.dominates(self.row_points[row_idx as usize], point)? {
                        total += 1;
                    }
                }
                cursor = graph.immediate_dominator(block)?;
            }
        } else {
            // The edge's use point is the end of its source block. Count
            // inherited facts once, then add only facts local to this edge.
            total +=
                self.strict_dom_edge_count[used_slot] + self.edge_target_rows_of(used_slot).len();
            if let ProgramPoint::Edge(used_edge) = point {
                let start = self
                    .exact_edge_rows
                    .partition_point(|&(edge, _)| edge < used_edge);
                for &(edge, row_idx) in &self.exact_edge_rows[start..] {
                    if edge != used_edge {
                        break;
                    }
                    let already_counted = match self.row_locations[row_idx as usize] {
                        RowLocation::EdgeDominated { target } => {
                            graph.dominance_of(target)?.dominates(used_dom)
                        }
                        RowLocation::Block { .. }
                        | RowLocation::ExactEdge
                        | RowLocation::Cleanup => false,
                    };
                    if !already_counted {
                        total += 1;
                    }
                }
            }
        }
        for &row_idx in &self.cleanup_rows {
            if graph.dominates(self.row_points[row_idx as usize], point)? {
                total += 1;
            }
        }
        Ok(total)
    }

    fn materialize<'a, Assumption>(
        &'a self,
        rows: &[u32],
        assumption: impl Fn(&'a Proposition) -> Assumption,
    ) -> Hypotheses<Assumption> {
        let mut axiom_count = 0usize;
        for &row_idx in rows {
            if self.row_is_axiom[row_idx as usize] {
                axiom_count += 1;
            }
        }
        let assumption_count = rows.len() - axiom_count;
        let mut assumption_rows = Vec::with_capacity(assumption_count);
        let mut axiom_rows = Vec::with_capacity(axiom_count);
        let mut assumptions = Vec::with_capacity(assumption_count);
        let mut axioms = Vec::with_capacity(axiom_count);
        for &row_idx in rows {
            let idx = row_idx as usize;
            let row = self.row_ids[idx];
            let proposition = self.propositions[idx]
                .as_ref()
                .expect("validated proposition");
            if self.row_is_axiom[idx] {
                axiom_rows.push(row);
                axioms.push(proposition.clone());
            } else {
                assumption_rows.push(row);
                assumptions.push(assumption(proposition));
            }
        }
        Hypotheses {
            assumption_rows,
            axiom_rows,
            assumptions,
            axioms,
        }
    }

    fn materialize_borrowed(&self, rows: &[u32]) -> BorrowedHypotheses<'_> {
        self.materialize(rows, std::convert::identity)
    }
}

impl KnowledgeIndex {
    pub(crate) fn new(graph: &Graph, tables: &MachineTables) -> Checked<Self> {
        Ok(Self::from_shared(std::sync::Arc::new(
            SharedKnowledgeIndex::new(graph, tables)?,
        )))
    }

    /// Appends one newly added `BlockEntry` knowledge row into this uniquely-owned
    /// index without rebuilding the CSR tables. Returns `Ok(false)` when a full
    /// rebuild is required (e.g. shared `Arc`, unseen `ValueId`, or overlay cap).
    pub(crate) fn try_push_block_entry_row(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        block: BlockId,
        row: KnowledgeId,
    ) -> Checked<bool> {
        let Some(shared) = std::sync::Arc::get_mut(&mut self.shared) else {
            return Ok(false);
        };
        if shared.extra_rows.len() >= 128 || shared.row_ids.len() + 1 != tables.knowledge.len() {
            return Ok(false);
        }
        let Some(knowledge_row) = tables.knowledge.get(row) else {
            return Ok(false);
        };
        if knowledge_row.available_from != ProgramPoint::BlockEntry(block) {
            return Ok(false);
        }
        let Some((values, raw_complete)) = tables
            .propositions
            .value_inputs(knowledge_row.proposition)
            .filter(|(values, _)| {
                !values.iter().any(|value| {
                    tables
                        .values
                        .get(*value)
                        .is_some_and(|row| row.rigid.is_some())
                })
            })
        else {
            return Ok(false);
        };
        let proposition = tables.propositions.get(knowledge_row.proposition);
        let (is_axiom, defined) = definition(tables, knowledge_row, proposition.as_ref(), values);
        if is_axiom || defined.is_some() {
            return Ok(false);
        }
        let mut dense_vals = Vec::with_capacity(values.len());
        let mut pending_new_vals: Vec<(ValueId, usize)> = Vec::new();
        let dense_limit = (shared.distinct_values.len() + values.len()) * 4 + 64;
        for &val in values {
            if let Some(dense) = shared.lookup_val(val) {
                dense_vals.push(dense);
            } else if !shared.val_dense.is_empty()
                && let Ok(slot) = usize::try_from(val.get() - 1)
                && slot < dense_limit
            {
                let next_dense = if let Some(pos) =
                    pending_new_vals.iter().position(|(seen, _)| *seen == val)
                {
                    (shared.distinct_values.len() + pos) as u32
                } else {
                    let assigned = (shared.distinct_values.len() + pending_new_vals.len()) as u32;
                    pending_new_vals.push((val, slot));
                    assigned
                };
                dense_vals.push(next_dense);
            } else {
                return Ok(false);
            }
        }
        let has_symbolic_app = proposition
            .as_ref()
            .is_some_and(proposition_has_symbolic_application);
        let complete = raw_complete && !has_symbolic_app;
        let row_idx = u32::try_from(shared.row_ids.len()).unwrap_or(u32::MAX);
        if row_idx == u32::MAX {
            return Ok(false);
        }
        let (_, pos, _) = graph.locate_with_dominance_info(knowledge_row.available_from)?;
        if !pending_new_vals.is_empty() {
            let max_slot = pending_new_vals
                .iter()
                .map(|(_, slot)| *slot)
                .max()
                .unwrap_or(0);
            if max_slot >= shared.val_dense.len() {
                shared.val_dense.resize(max_slot + 1, u32::MAX);
            }
            for (val, slot) in pending_new_vals {
                let dense = shared.distinct_values.len() as u32;
                shared.distinct_values.push(val);
                shared.val_dense[slot] = dense;
                shared.val_row_ranges.push((0, 0));
                shared.cone_val_row_ranges.push((0, 0));
                self.visited_val.push(0);
            }
        }
        let val_start = shared.row_vals.len() as u32;
        shared.row_vals.extend(dense_vals);
        let val_end = shared.row_vals.len() as u32;
        shared.row_ids.push(row);
        shared.row_facts.push(knowledge_row.proposition);
        shared.row_has_symbolic_app.push(has_symbolic_app);
        shared.row_points.push(knowledge_row.available_from);
        shared.row_is_axiom.push(false);
        shared.propositions.push(proposition);
        shared
            .row_prop_hashes
            .push(std::sync::atomic::AtomicU64::new(0));
        shared.row_locations.push(RowLocation::Block { block, pos });
        shared.row_is_incomplete.push(!complete);
        shared.row_val_ranges.push((val_start, val_end));
        if !complete {
            shared.has_incomplete_rows = true;
        }
        if !complete || values.is_empty() {
            shared.always_kept.push(row_idx);
        }
        shared.extra_rows.push(row_idx);
        self.visited_row.push(0);
        Ok(true)
    }

    pub(crate) fn rebuild_reusing(
        previous: Option<Self>,
        graph: &Graph,
        tables: &MachineTables,
    ) -> Checked<Self> {
        Self::rebuild_with_mode(previous, graph, tables, true)
    }

    fn rebuild_with_mode(
        previous: Option<Self>,
        graph: &Graph,
        tables: &MachineTables,
        reuse_same_machine_propositions: bool,
    ) -> Checked<Self> {
        let (
            reused_shared,
            mut visited_val,
            mut visited_row,
            mut queue,
            mut kept_rows,
            mut goal_vals,
        ) = match previous {
            Some(index) => (
                std::sync::Arc::try_unwrap(index.shared).ok(),
                index.visited_val,
                index.visited_row,
                index.queue,
                index.kept_rows,
                index.goal_vals,
            ),
            None => (
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            ),
        };
        let shared = std::sync::Arc::new(SharedKnowledgeIndex::new_reusing(
            reused_shared,
            graph,
            tables,
            reuse_same_machine_propositions,
        )?);
        let distinct_count = shared.distinct_values.len();
        let row_count = shared.row_ids.len();
        visited_val.clear();
        visited_val.resize(distinct_count, 0);
        visited_row.clear();
        visited_row.resize(row_count, 0);
        queue.clear();
        kept_rows.clear();
        goal_vals.clear();
        Ok(Self {
            shared,
            visited_val,
            visited_row,
            val_stamp: 0,
            row_stamp: 0,
            last_kept_stamp: 0,
            queue,
            kept_rows,
            goal_vals,
        })
    }

    /// Checks out the calling thread's recycled `KnowledgeIndex` and rebuilds it
    /// in place over `(graph, tables)` without reusing cross-machine `FactId`s.
    pub(crate) fn checkout_pooled(graph: &Graph, tables: &MachineTables) -> Checked<Self> {
        let previous = KNOWLEDGE_INDEX_POOL.with(|slot| slot.borrow_mut().take());
        Self::rebuild_with_mode(previous, graph, tables, false)
    }

    /// Returns `self` to the calling thread's recycled `KnowledgeIndex` pool.
    pub(crate) fn return_pooled(self) {
        let _ = KNOWLEDGE_INDEX_POOL.try_with(|slot| {
            if let Ok(mut cell) = slot.try_borrow_mut()
                && cell.is_none()
            {
                *cell = Some(self);
            }
        });
    }
}

/// RAII wrapper that returns a `KnowledgeIndex` to the calling thread's pool
/// on drop so every machine exit path (including errors) recycles its buffers.
pub(crate) struct PooledKnowledgeGuard {
    index: Option<KnowledgeIndex>,
}

impl PooledKnowledgeGuard {
    #[inline]
    pub(crate) fn new(index: KnowledgeIndex) -> Self {
        Self { index: Some(index) }
    }
}

impl std::ops::Deref for PooledKnowledgeGuard {
    type Target = KnowledgeIndex;

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.index
            .as_ref()
            .expect("pooled knowledge index stays live until drop")
    }
}

impl std::ops::DerefMut for PooledKnowledgeGuard {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.index
            .as_mut()
            .expect("pooled knowledge index stays live until drop")
    }
}

impl Drop for PooledKnowledgeGuard {
    #[inline]
    fn drop(&mut self) {
        if let Some(index) = self.index.take() {
            index.return_pooled();
        }
    }
}

impl KnowledgeIndex {
    pub(crate) fn shared_handle(&self) -> std::sync::Arc<SharedKnowledgeIndex> {
        std::sync::Arc::clone(&self.shared)
    }

    pub(crate) fn save_kept_rows(&self) -> Vec<u32> {
        self.kept_rows.clone()
    }

    pub(crate) fn restore_kept_rows_borrowed(&mut self, saved: Vec<u32>) -> BorrowedHypotheses<'_> {
        self.kept_rows = saved;
        self.shared.materialize_borrowed(&self.kept_rows)
    }

    pub(crate) fn from_shared(shared: std::sync::Arc<SharedKnowledgeIndex>) -> Self {
        let distinct_count = shared.distinct_values.len();
        let row_count = shared.row_ids.len();
        Self {
            shared,
            visited_val: vec![0u32; distinct_count],
            visited_row: vec![0u32; row_count],
            val_stamp: 0,
            row_stamp: 0,
            last_kept_stamp: 0,
            queue: Vec::new(),
            kept_rows: Vec::new(),
            goal_vals: Vec::new(),
        }
    }

    fn next_val_stamp(&mut self) -> u32 {
        if self.val_stamp == u32::MAX {
            self.visited_val.fill(0);
            self.val_stamp = 1;
        } else {
            self.val_stamp += 1;
        }
        self.val_stamp
    }

    fn next_row_stamps(&mut self) -> (u32, u32) {
        if self.row_stamp >= u32::MAX - 1 {
            self.visited_row.fill(0);
            self.row_stamp = 2;
        } else {
            self.row_stamp += 2;
        }
        let kept_stamp = self.row_stamp;
        let visit_stamp = kept_stamp - 1;
        (visit_stamp, kept_stamp)
    }

    pub(crate) fn full_borrowed(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
    ) -> Checked<BorrowedHypotheses<'_>> {
        self.collect_full_rows(graph, tables, id, concerns, point)?;
        Ok(self.shared.materialize_borrowed(&self.kept_rows))
    }

    fn collect_full_rows(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
    ) -> Checked<()> {
        self.shared
            .check_bad_rows(graph, tables, id, concerns, point)?;
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        let shared = &*self.shared;
        self.kept_rows.clear();
        let mut cursor = Some(used_block);
        while let Some(block) = cursor {
            let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
            let rows = shared.block_rows_of(slot);
            if block == used_block {
                let limit = rows.partition_point(|row| row.pos <= used_pos);
                for row in &rows[..limit] {
                    self.kept_rows.push(row.row_idx);
                }
            } else {
                for row in rows {
                    self.kept_rows.push(row.row_idx);
                }
            }
            for &row_idx in shared.edge_target_rows_of(slot) {
                self.kept_rows.push(row_idx);
            }
            cursor = graph.immediate_dominator(block)?;
        }
        if let ProgramPoint::Edge(edge) = point {
            let start = shared
                .exact_edge_rows
                .partition_point(|&(candidate, _)| candidate < edge);
            for &(candidate, row_idx) in &shared.exact_edge_rows[start..] {
                if candidate != edge {
                    break;
                }
                self.kept_rows.push(row_idx);
            }
        }
        for &row_idx in &shared.cleanup_rows {
            if shared.dominates_row(
                graph,
                row_idx as usize,
                point,
                used_block,
                used_pos,
                used_dom,
            )? {
                self.kept_rows.push(row_idx);
            }
        }
        for &row_idx in &shared.extra_rows {
            if shared.dominates_row(
                graph,
                row_idx as usize,
                point,
                used_block,
                used_pos,
                used_dom,
            )? {
                self.kept_rows.push(row_idx);
            }
        }
        if self.kept_rows.len() > 1 && !self.kept_rows.is_sorted() {
            self.kept_rows.sort_unstable();
        }
        Ok(())
    }

    /// Dominating hypotheses at `ProgramPoint::BlockEntry(block)` narrowed to
    /// the connected components of the knowledge rows introduced at `block`
    /// (dominating incoming edge rows and block-entry rows), plus `always_kept`
    /// ground rows. Returns `Ok(None)` when `block` introduces no new knowledge
    /// rows at all, so any contradiction at `block` would already hold before
    /// the branch.
    pub(crate) fn narrowed_borrowed_for_block_entry(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        block: BlockId,
    ) -> Checked<Option<(BorrowedHypotheses<'_>, Vec<usize>)>> {
        let point = ProgramPoint::BlockEntry(block);
        self.shared
            .check_bad_rows(graph, tables, id, concerns, point)?;
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        let slot = usize::try_from(used_block.get() - 1).unwrap_or(usize::MAX);
        let edge_seeds = self.shared.edge_target_rows_of(slot);
        let block_rows = self.shared.block_rows_of(slot);
        let block_limit = block_rows.partition_point(|row| row.pos <= used_pos);
        let has_extra_seed = self.shared.extra_rows.iter().any(|&row_idx| {
            matches!(
                self.shared.row_locations[row_idx as usize],
                RowLocation::Block { block: row_block, pos } if row_block == used_block && pos <= used_pos
            )
        });
        if edge_seeds.is_empty() && block_limit == 0 && !has_extra_seed {
            return Ok(None);
        }
        let val_stamp = self.next_val_stamp();
        let (visit_stamp, kept_stamp) = self.next_row_stamps();
        let shared = &*self.shared;
        let used_start = used_dom.traversal_start();
        let edge_seeds = shared.edge_target_rows_of(slot);
        let block_rows = shared.block_rows_of(slot);
        self.queue.clear();
        self.kept_rows.clear();
        let mut touched_incomplete = false;
        let mut seed_row = |row_idx: u32| {
            let idx = row_idx as usize;
            if self.visited_row[idx] >= visit_stamp {
                return;
            }
            if shared.row_is_incomplete[idx] {
                touched_incomplete = true;
            }
            self.visited_row[idx] = kept_stamp;
            self.kept_rows.push(row_idx);
            let (val_start, val_end) = shared.row_val_ranges[idx];
            for &dense in &shared.row_vals[val_start as usize..val_end as usize] {
                if self.visited_val[dense as usize] != val_stamp {
                    self.visited_val[dense as usize] = val_stamp;
                    self.queue.push(dense);
                }
            }
        };
        for &row_idx in edge_seeds {
            seed_row(row_idx);
        }
        for row in &block_rows[..block_limit] {
            seed_row(row.row_idx);
        }
        for &row_idx in &shared.extra_rows {
            if matches!(
                shared.row_locations[row_idx as usize],
                RowLocation::Block { block: row_block, pos } if row_block == used_block && pos <= used_pos
            ) {
                seed_row(row_idx);
            }
        }
        let seed_ids: Vec<KnowledgeId> = self
            .kept_rows
            .iter()
            .filter_map(|&row_idx| {
                (!shared.row_is_axiom[row_idx as usize]).then_some(shared.row_ids[row_idx as usize])
            })
            .collect();
        let (be_adj_ranges, be_adj_rows) = if shared.extra_rows.is_empty() {
            (&shared.cone_val_row_ranges, &shared.cone_val_rows)
        } else {
            (&shared.val_row_ranges, &shared.val_rows)
        };
        let drain_queue = |queue: &mut Vec<u32>,
                           visited_val: &mut [u32],
                           visited_row: &mut [u32],
                           kept_rows: &mut Vec<u32>|
         -> Checked<()> {
            loop {
                while let Some(dense) = queue.pop() {
                    let (start, end) = be_adj_ranges[dense as usize];
                    let entries = &be_adj_rows[start as usize..end as usize];
                    let limit = entries.partition_point(|entry| {
                        (entry.traversal_start, entry.pos) <= (used_start, used_pos)
                    });
                    for entry in &entries[..limit] {
                        let row_idx = entry.row_idx as usize;
                        if visited_row[row_idx] >= visit_stamp {
                            continue;
                        }
                        visited_row[row_idx] = visit_stamp;
                        if !shared
                            .dominates_row(graph, row_idx, point, used_block, used_pos, used_dom)?
                        {
                            continue;
                        }
                        visited_row[row_idx] = kept_stamp;
                        kept_rows.push(entry.row_idx);
                        let (val_start, val_end) = shared.row_val_ranges[row_idx];
                        for &other_val in &shared.row_vals[val_start as usize..val_end as usize] {
                            if visited_val[other_val as usize] != val_stamp {
                                visited_val[other_val as usize] = val_stamp;
                                queue.push(other_val);
                            }
                        }
                    }
                }
                let mut added_extra = false;
                for &row_idx in &shared.extra_rows {
                    let idx = row_idx as usize;
                    if shared.row_is_incomplete[idx] || visited_row[idx] >= visit_stamp {
                        continue;
                    }
                    let (val_start, val_end) = shared.row_val_ranges[idx];
                    let vals = &shared.row_vals[val_start as usize..val_end as usize];
                    if !vals
                        .iter()
                        .any(|&dense| visited_val[dense as usize] == val_stamp)
                    {
                        continue;
                    }
                    visited_row[idx] = visit_stamp;
                    if !shared.dominates_row(graph, idx, point, used_block, used_pos, used_dom)? {
                        continue;
                    }
                    visited_row[idx] = kept_stamp;
                    kept_rows.push(row_idx);
                    added_extra = true;
                    for &other_val in vals {
                        if visited_val[other_val as usize] != val_stamp {
                            visited_val[other_val as usize] = val_stamp;
                            queue.push(other_val);
                        }
                    }
                }
                if !added_extra {
                    break;
                }
            }
            Ok(())
        };
        drain_queue(
            &mut self.queue,
            &mut self.visited_val,
            &mut self.visited_row,
            &mut self.kept_rows,
        )?;
        if shared.has_incomplete_rows {
            if !touched_incomplete {
                for &row_idx in &shared.always_kept {
                    let idx = row_idx as usize;
                    if !shared.row_is_incomplete[idx] {
                        continue;
                    }
                    let (val_start, val_end) = shared.row_val_ranges[idx];
                    let shares_value = shared.row_vals[val_start as usize..val_end as usize]
                        .iter()
                        .any(|&dense| self.visited_val[dense as usize] == val_stamp);
                    if shares_value
                        && shared
                            .dominates_row(graph, idx, point, used_block, used_pos, used_dom)?
                    {
                        touched_incomplete = true;
                        break;
                    }
                }
            }
            for &row_idx in &shared.always_kept {
                let idx = row_idx as usize;
                if self.visited_row[idx] >= visit_stamp {
                    continue;
                }
                if shared.row_is_incomplete[idx] && !touched_incomplete {
                    continue;
                }
                if !shared.dominates_row(graph, idx, point, used_block, used_pos, used_dom)? {
                    continue;
                }
                self.visited_row[idx] = kept_stamp;
                self.kept_rows.push(row_idx);
                if shared.row_is_incomplete[idx] {
                    let (val_start, val_end) = shared.row_val_ranges[idx];
                    for &dense in &shared.row_vals[val_start as usize..val_end as usize] {
                        if self.visited_val[dense as usize] != val_stamp {
                            self.visited_val[dense as usize] = val_stamp;
                            self.queue.push(dense);
                        }
                    }
                }
            }
            if !self.queue.is_empty() {
                drain_queue(
                    &mut self.queue,
                    &mut self.visited_val,
                    &mut self.visited_row,
                    &mut self.kept_rows,
                )?;
            }
        } else {
            for &row_idx in &shared.always_kept {
                let idx = row_idx as usize;
                if self.visited_row[idx] < visit_stamp
                    && shared.dominates_row(graph, idx, point, used_block, used_pos, used_dom)?
                {
                    self.visited_row[idx] = kept_stamp;
                    self.kept_rows.push(row_idx);
                }
            }
        }
        if self.kept_rows.len() > 1 && !self.kept_rows.is_sorted() {
            self.kept_rows.sort_unstable();
        }
        let known = shared.materialize_borrowed(&self.kept_rows);
        let mut seed_positions = Vec::with_capacity(seed_ids.len());
        for seed_id in seed_ids {
            if let Ok(pos) = known.assumption_rows.binary_search(&seed_id) {
                seed_positions.push(pos);
            } else if let Some(pos) = known.assumption_rows.iter().position(|&id| id == seed_id) {
                seed_positions.push(pos);
            }
        }
        Ok(Some((known, seed_positions)))
    }

    pub(crate) fn narrowed_or_full(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        goal: &Proposition,
    ) -> Checked<NarrowedKnowledge<&Proposition>> {
        self.narrowed_with_adjacency(
            graph,
            tables,
            id,
            concerns,
            point,
            goal,
            false,
            std::convert::identity,
        )
    }

    /// Dominating hypotheses in the backward cone of influence of `goal` (plus
    /// forward definitions that feed a constraint row and `always_kept` rows).
    /// Callers must fall back to `full` when this smaller slice does not prove
    /// `goal`; unlike `narrowed_or_full`, excluded rows are not guaranteed
    /// variable-disjoint from `goal`.
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) fn narrowed_cone(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        goal: &Proposition,
    ) -> Checked<NarrowedKnowledge> {
        self.narrowed_with_adjacency(
            graph,
            tables,
            id,
            concerns,
            point,
            goal,
            true,
            Proposition::clone,
        )
    }

    pub(super) fn borrowed_cone(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        goal: &Proposition,
    ) -> Checked<NarrowedKnowledge<&Proposition>> {
        self.narrowed_with_adjacency(
            graph,
            tables,
            id,
            concerns,
            point,
            goal,
            true,
            std::convert::identity,
        )
    }

    fn narrowed_with_adjacency<'a, Assumption>(
        &'a mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        goal: &Proposition,
        use_cone: bool,
        assumption: impl Fn(&'a Proposition) -> Assumption,
    ) -> Checked<NarrowedKnowledge<Assumption>> {
        self.shared
            .check_bad_rows(graph, tables, id, concerns, point)?;
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        let used_start = used_dom.traversal_start();
        self.goal_vals.clear();
        if !goal.visit_value_ids(|value| self.goal_vals.push(value))
            || proposition_has_symbolic_application(goal)
        {
            self.collect_full_rows(graph, tables, id, concerns, point)?;
            return Ok(NarrowedKnowledge::All(
                self.shared.materialize(&self.kept_rows, assumption),
            ));
        }
        let val_stamp = self.next_val_stamp();
        let (visit_stamp, kept_stamp) = self.next_row_stamps();
        self.last_kept_stamp = kept_stamp;
        let shared = &*self.shared;
        let (adj_ranges, adj_rows) = if use_cone && shared.extra_rows.is_empty() {
            (&shared.cone_val_row_ranges, &shared.cone_val_rows)
        } else {
            (&shared.val_row_ranges, &shared.val_rows)
        };
        self.queue.clear();
        self.kept_rows.clear();
        for &val in &self.goal_vals {
            if let Some(dense) = shared.lookup_val(val)
                && self.visited_val[dense as usize] != val_stamp
            {
                self.visited_val[dense as usize] = val_stamp;
                self.queue.push(dense);
            }
        }
        loop {
            while let Some(dense) = self.queue.pop() {
                let (start, end) = adj_ranges[dense as usize];
                let entries = &adj_rows[start as usize..end as usize];
                let limit = entries.partition_point(|entry| {
                    (entry.traversal_start, entry.pos) <= (used_start, used_pos)
                });
                for entry in &entries[..limit] {
                    let row_idx = entry.row_idx as usize;
                    if self.visited_row[row_idx] >= visit_stamp {
                        continue;
                    }
                    self.visited_row[row_idx] = visit_stamp;
                    if !shared
                        .dominates_row(graph, row_idx, point, used_block, used_pos, used_dom)?
                    {
                        continue;
                    }
                    self.visited_row[row_idx] = kept_stamp;
                    self.kept_rows.push(entry.row_idx);
                    let (val_start, val_end) = shared.row_val_ranges[row_idx];
                    for &other_val in &shared.row_vals[val_start as usize..val_end as usize] {
                        if self.visited_val[other_val as usize] != val_stamp {
                            self.visited_val[other_val as usize] = val_stamp;
                            self.queue.push(other_val);
                        }
                    }
                }
            }
            let mut added_extra = false;
            for &row_idx in &shared.extra_rows {
                let idx = row_idx as usize;
                if shared.row_is_incomplete[idx] || self.visited_row[idx] >= visit_stamp {
                    continue;
                }
                let (val_start, val_end) = shared.row_val_ranges[idx];
                let vals = &shared.row_vals[val_start as usize..val_end as usize];
                if !vals
                    .iter()
                    .any(|&dense| self.visited_val[dense as usize] == val_stamp)
                {
                    continue;
                }
                self.visited_row[idx] = visit_stamp;
                if !shared.dominates_row(graph, idx, point, used_block, used_pos, used_dom)? {
                    continue;
                }
                self.visited_row[idx] = kept_stamp;
                self.kept_rows.push(row_idx);
                added_extra = true;
                for &other_val in vals {
                    if self.visited_val[other_val as usize] != val_stamp {
                        self.visited_val[other_val as usize] = val_stamp;
                        self.queue.push(other_val);
                    }
                }
            }
            if !added_extra {
                break;
            }
        }
        let mut touched_incomplete = false;
        if shared.has_incomplete_rows {
            for &row_idx in &shared.always_kept {
                let idx = row_idx as usize;
                if !shared.row_is_incomplete[idx] {
                    continue;
                }
                let (val_start, val_end) = shared.row_val_ranges[idx];
                let shares_value = shared.row_vals[val_start as usize..val_end as usize]
                    .iter()
                    .any(|&dense| self.visited_val[dense as usize] == val_stamp);
                if shares_value
                    && shared.dominates_row(graph, idx, point, used_block, used_pos, used_dom)?
                {
                    touched_incomplete = true;
                    break;
                }
            }
        }
        for &row_idx in &shared.always_kept {
            let idx = row_idx as usize;
            if shared.row_is_incomplete[idx] && !touched_incomplete {
                continue;
            }
            if self.visited_row[idx] < visit_stamp
                && shared.dominates_row(graph, idx, point, used_block, used_pos, used_dom)?
            {
                self.visited_row[idx] = kept_stamp;
                self.kept_rows.push(row_idx);
                if shared.row_is_incomplete[idx] {
                    let (val_start, val_end) = shared.row_val_ranges[idx];
                    for &other_val in &shared.row_vals[val_start as usize..val_end as usize] {
                        if self.visited_val[other_val as usize] != val_stamp {
                            self.visited_val[other_val as usize] = val_stamp;
                            self.queue.push(other_val);
                        }
                    }
                }
            }
        }
        loop {
            while let Some(dense) = self.queue.pop() {
                let (start, end) = adj_ranges[dense as usize];
                let entries = &adj_rows[start as usize..end as usize];
                let limit = entries.partition_point(|entry| {
                    (entry.traversal_start, entry.pos) <= (used_start, used_pos)
                });
                for entry in &entries[..limit] {
                    let row_idx = entry.row_idx as usize;
                    if self.visited_row[row_idx] >= visit_stamp {
                        continue;
                    }
                    self.visited_row[row_idx] = visit_stamp;
                    if !shared
                        .dominates_row(graph, row_idx, point, used_block, used_pos, used_dom)?
                    {
                        continue;
                    }
                    self.visited_row[row_idx] = kept_stamp;
                    self.kept_rows.push(entry.row_idx);
                    let (val_start, val_end) = shared.row_val_ranges[row_idx];
                    for &other_val in &shared.row_vals[val_start as usize..val_end as usize] {
                        if self.visited_val[other_val as usize] != val_stamp {
                            self.visited_val[other_val as usize] = val_stamp;
                            self.queue.push(other_val);
                        }
                    }
                }
            }
            let mut added_extra = false;
            for &row_idx in &shared.extra_rows {
                let idx = row_idx as usize;
                if shared.row_is_incomplete[idx] || self.visited_row[idx] >= visit_stamp {
                    continue;
                }
                let (val_start, val_end) = shared.row_val_ranges[idx];
                let vals = &shared.row_vals[val_start as usize..val_end as usize];
                if !vals
                    .iter()
                    .any(|&dense| self.visited_val[dense as usize] == val_stamp)
                {
                    continue;
                }
                self.visited_row[idx] = visit_stamp;
                if !shared.dominates_row(graph, idx, point, used_block, used_pos, used_dom)? {
                    continue;
                }
                self.visited_row[idx] = kept_stamp;
                self.kept_rows.push(row_idx);
                added_extra = true;
                for &other_val in vals {
                    if self.visited_val[other_val as usize] != val_stamp {
                        self.visited_val[other_val as usize] = val_stamp;
                        self.queue.push(other_val);
                    }
                }
            }
            if !added_extra {
                break;
            }
        }
        if self.kept_rows.len() > 1 && !self.kept_rows.is_sorted() {
            self.kept_rows.sort_unstable();
        }
        let total = shared.count_dominating(graph, point, used_block, used_pos, used_dom)?;
        let hypotheses = shared.materialize(&self.kept_rows, assumption);
        if self.kept_rows.len() < total {
            Ok(NarrowedKnowledge::Narrowed(hypotheses))
        } else {
            Ok(NarrowedKnowledge::All(hypotheses))
        }
    }

    /// Dominating hypotheses at `point` that were excluded by the immediately
    /// preceding `narrowed_or_full` call, when every excluded row is provably
    /// variable-disjoint from both `goal` and the narrowed component.
    ///
    /// Every incomplete or value-free row is in `shared.always_kept` and thus
    /// already in `self.kept_rows` when dominating; every excluded row therefore
    /// has complete `ValueId` inputs. Returns `Ok(None)` if any excluded row
    /// shares a `ValueId` with a dominating `always_kept` row, so the caller
    /// falls back to `full`.
    pub(crate) fn disconnected_from_last_narrow(
        &mut self,
        graph: &Graph,
        point: ProgramPoint,
    ) -> Checked<Option<BorrowedHypotheses<'_>>> {
        let kept_stamp = self.last_kept_stamp;
        let shared = &*self.shared;
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        let mut disconnected = Vec::new();
        let mut cur = Some(used_block);
        while let Some(block) = cur {
            let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
            let rows = shared.block_rows_of(slot);
            let limit = if block == used_block {
                rows.partition_point(|row| row.pos <= used_pos)
            } else {
                rows.len()
            };
            for row in &rows[..limit] {
                if self.visited_row[row.row_idx as usize] != kept_stamp {
                    disconnected.push(row.row_idx);
                }
            }
            for &row_idx in shared.edge_target_rows_of(slot) {
                if self.visited_row[row_idx as usize] != kept_stamp {
                    disconnected.push(row_idx);
                }
            }
            cur = graph.immediate_dominator(block)?;
        }
        if let ProgramPoint::Edge(used_edge) = point {
            let start = shared
                .exact_edge_rows
                .partition_point(|&(edge, _)| edge < used_edge);
            for &(edge, row_idx) in &shared.exact_edge_rows[start..] {
                if edge != used_edge {
                    break;
                }
                let already_counted = match shared.row_locations[row_idx as usize] {
                    RowLocation::EdgeDominated { target } => {
                        graph.dominance_of(target)?.dominates(used_dom)
                    }
                    RowLocation::Block { .. } | RowLocation::ExactEdge | RowLocation::Cleanup => {
                        false
                    }
                };
                if !already_counted && self.visited_row[row_idx as usize] != kept_stamp {
                    disconnected.push(row_idx);
                }
            }
        }
        for &row_idx in &shared.cleanup_rows {
            if self.visited_row[row_idx as usize] != kept_stamp
                && graph.dominates(shared.row_points[row_idx as usize], point)?
            {
                disconnected.push(row_idx);
            }
        }
        for &row_idx in &shared.extra_rows {
            if self.visited_row[row_idx as usize] != kept_stamp
                && shared.dominates_row(
                    graph,
                    row_idx as usize,
                    point,
                    used_block,
                    used_pos,
                    used_dom,
                )?
            {
                disconnected.push(row_idx);
            }
        }
        if shared.has_incomplete_rows && !disconnected.is_empty() {
            let mut always_val_stamp: Option<u32> = None;
            let always_kept_count = shared.always_kept.len();
            for always_index in 0..always_kept_count {
                let row_idx = self.shared.always_kept[always_index] as usize;
                let (start, end) = self.shared.row_val_ranges[row_idx];
                if start < end && self.visited_row[row_idx] == kept_stamp {
                    let stamp = match always_val_stamp {
                        Some(stamp) => stamp,
                        None => {
                            let fresh = self.next_val_stamp();
                            always_val_stamp = Some(fresh);
                            fresh
                        }
                    };
                    for val_offset in start as usize..end as usize {
                        let dense_val = self.shared.row_vals[val_offset] as usize;
                        self.visited_val[dense_val] = stamp;
                    }
                }
            }
            if let Some(stamp) = always_val_stamp {
                for &row_idx in &disconnected {
                    let (start, end) = self.shared.row_val_ranges[row_idx as usize];
                    if self.shared.row_vals[start as usize..end as usize]
                        .iter()
                        .any(|&val| self.visited_val[val as usize] == stamp)
                    {
                        return Ok(None);
                    }
                }
            }
        }
        if disconnected.len() > 1 && !disconnected.is_sorted() {
            disconnected.sort_unstable();
        }
        Ok(Some(self.shared.materialize_borrowed(&disconnected)))
    }

    fn collect_narrowed_for_values(
        &mut self,
        graph: &Graph,
        point: ProgramPoint,
        values: &[ValueId],
    ) -> Checked<()> {
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        let used_start = used_dom.traversal_start();
        let val_stamp = self.next_val_stamp();
        let (visit_stamp, kept_stamp) = self.next_row_stamps();
        let shared = &*self.shared;
        self.queue.clear();
        self.kept_rows.clear();
        for &val in values {
            if let Some(dense) = shared.lookup_val(val)
                && self.visited_val[dense as usize] != val_stamp
            {
                self.visited_val[dense as usize] = val_stamp;
                self.queue.push(dense);
            }
        }
        loop {
            while let Some(dense) = self.queue.pop() {
                let (start, end) = shared.val_row_ranges[dense as usize];
                let entries = &shared.val_rows[start as usize..end as usize];
                let limit = entries.partition_point(|entry| {
                    (entry.traversal_start, entry.pos) <= (used_start, used_pos)
                });
                for entry in &entries[..limit] {
                    let row_idx = entry.row_idx as usize;
                    if self.visited_row[row_idx] >= visit_stamp {
                        continue;
                    }
                    self.visited_row[row_idx] = visit_stamp;
                    if !shared
                        .dominates_row(graph, row_idx, point, used_block, used_pos, used_dom)?
                    {
                        continue;
                    }
                    self.visited_row[row_idx] = kept_stamp;
                    self.kept_rows.push(entry.row_idx);
                    let (val_start, val_end) = shared.row_val_ranges[row_idx];
                    for &other_val in &shared.row_vals[val_start as usize..val_end as usize] {
                        if self.visited_val[other_val as usize] != val_stamp {
                            self.visited_val[other_val as usize] = val_stamp;
                            self.queue.push(other_val);
                        }
                    }
                }
            }
            let mut added_extra = false;
            for &row_idx in &shared.extra_rows {
                let idx = row_idx as usize;
                if shared.row_is_incomplete[idx] || self.visited_row[idx] >= visit_stamp {
                    continue;
                }
                let (val_start, val_end) = shared.row_val_ranges[idx];
                let vals = &shared.row_vals[val_start as usize..val_end as usize];
                if !vals
                    .iter()
                    .any(|&dense| self.visited_val[dense as usize] == val_stamp)
                {
                    continue;
                }
                self.visited_row[idx] = visit_stamp;
                if !shared.dominates_row(graph, idx, point, used_block, used_pos, used_dom)? {
                    continue;
                }
                self.visited_row[idx] = kept_stamp;
                self.kept_rows.push(row_idx);
                added_extra = true;
                for &other_val in vals {
                    if self.visited_val[other_val as usize] != val_stamp {
                        self.visited_val[other_val as usize] = val_stamp;
                        self.queue.push(other_val);
                    }
                }
            }
            if !added_extra {
                break;
            }
        }
        let mut touched_incomplete = false;
        if shared.has_incomplete_rows {
            for &row_idx in &shared.always_kept {
                let idx = row_idx as usize;
                if !shared.row_is_incomplete[idx] {
                    continue;
                }
                let (val_start, val_end) = shared.row_val_ranges[idx];
                let shares_value = shared.row_vals[val_start as usize..val_end as usize]
                    .iter()
                    .any(|&dense| self.visited_val[dense as usize] == val_stamp);
                if shares_value
                    && shared.dominates_row(graph, idx, point, used_block, used_pos, used_dom)?
                {
                    touched_incomplete = true;
                    break;
                }
            }
        }
        for &row_idx in &shared.always_kept {
            let idx = row_idx as usize;
            if shared.row_is_incomplete[idx] && !touched_incomplete {
                continue;
            }
            if self.visited_row[idx] < visit_stamp
                && shared.dominates_row(graph, idx, point, used_block, used_pos, used_dom)?
            {
                self.visited_row[idx] = kept_stamp;
                self.kept_rows.push(row_idx);
                if shared.row_is_incomplete[idx] {
                    let (val_start, val_end) = shared.row_val_ranges[idx];
                    for &other_val in &shared.row_vals[val_start as usize..val_end as usize] {
                        if self.visited_val[other_val as usize] != val_stamp {
                            self.visited_val[other_val as usize] = val_stamp;
                            self.queue.push(other_val);
                        }
                    }
                }
            }
        }
        if !self.queue.is_empty() {
            loop {
                while let Some(dense) = self.queue.pop() {
                    let (start, end) = shared.val_row_ranges[dense as usize];
                    let entries = &shared.val_rows[start as usize..end as usize];
                    let limit = entries.partition_point(|entry| {
                        (entry.traversal_start, entry.pos) <= (used_start, used_pos)
                    });
                    for entry in &entries[..limit] {
                        let row_idx = entry.row_idx as usize;
                        if self.visited_row[row_idx] >= visit_stamp {
                            continue;
                        }
                        self.visited_row[row_idx] = visit_stamp;
                        if !shared
                            .dominates_row(graph, row_idx, point, used_block, used_pos, used_dom)?
                        {
                            continue;
                        }
                        self.visited_row[row_idx] = kept_stamp;
                        self.kept_rows.push(entry.row_idx);
                        let (val_start, val_end) = shared.row_val_ranges[row_idx];
                        for &other_val in &shared.row_vals[val_start as usize..val_end as usize] {
                            if self.visited_val[other_val as usize] != val_stamp {
                                self.visited_val[other_val as usize] = val_stamp;
                                self.queue.push(other_val);
                            }
                        }
                    }
                }
                let mut added_extra = false;
                for &row_idx in &shared.extra_rows {
                    let idx = row_idx as usize;
                    if shared.row_is_incomplete[idx] || self.visited_row[idx] >= visit_stamp {
                        continue;
                    }
                    let (val_start, val_end) = shared.row_val_ranges[idx];
                    let vals = &shared.row_vals[val_start as usize..val_end as usize];
                    if !vals
                        .iter()
                        .any(|&dense| self.visited_val[dense as usize] == val_stamp)
                    {
                        continue;
                    }
                    self.visited_row[idx] = visit_stamp;
                    if !shared.dominates_row(graph, idx, point, used_block, used_pos, used_dom)? {
                        continue;
                    }
                    self.visited_row[idx] = kept_stamp;
                    self.kept_rows.push(row_idx);
                    added_extra = true;
                    for &other_val in vals {
                        if self.visited_val[other_val as usize] != val_stamp {
                            self.visited_val[other_val as usize] = val_stamp;
                            self.queue.push(other_val);
                        }
                    }
                }
                if !added_extra {
                    break;
                }
            }
        }
        if self.kept_rows.len() > 1 && !self.kept_rows.is_sorted() {
            self.kept_rows.sort_unstable();
        }
        Ok(())
    }

    /// The dominating hypotheses connected to `values` (plus value-free facts).
    /// Used by `joins::argument_bounds` and `result_summaries` so large
    /// machines do not build a `Prover` over hundreds of unrelated facts.
    pub(crate) fn narrowed_for_values(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        values: &[ValueId],
    ) -> Checked<BorrowedHypotheses<'_>> {
        self.shared
            .check_bad_rows(graph, tables, id, concerns, point)?;
        self.collect_narrowed_for_values(graph, point, values)?;
        Ok(self.shared.materialize_borrowed(&self.kept_rows))
    }
}

/// The hypotheses that share a value with `goal`, directly or through a
/// chain of other hypotheses, plus every hypothesis that names no value.
/// `None` when that is all of them.
///
/// A long machine accumulates thousands of available facts (a layout plan
/// that fills a 64-entry record array has over 5,000), and the kernel
/// re-checks every proof evidence in the context of every premise it is given,
/// so passing all of them made each obligation cost time linear in the
/// machine's size. A fact whose values are disjoint from the goal's
/// component can only matter by contradicting the others; the caller keeps
/// that case by retrying with the full set. Dropping premises cannot make
/// the kernel accept more, and the evidence records exactly the rows used.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn connected(goal: &Proposition, hypotheses: &Hypotheses) -> Option<Hypotheses> {
    let premises = || hypotheses.assumptions.iter().chain(&hypotheses.axioms);
    // Dense indices for every value named anywhere, then one union-find
    // pass joining each premise's values.
    let mut values = Vec::new();
    let mut complete = Vec::with_capacity(hypotheses.assumptions.len() + hypotheses.axioms.len());
    for premise in premises() {
        complete.push(premise.visit_value_ids(|value| values.push(value)));
    }
    if !goal.visit_value_ids(|value| values.push(value)) {
        return None;
    }
    values.sort_unstable();
    values.dedup();
    let index = |value: ValueId| values.binary_search(&value).ok();
    let mut parent = (0..values.len()).collect::<Vec<_>>();
    fn root(parent: &mut [usize], mut node: usize) -> usize {
        while parent[node] != node {
            parent[node] = parent[parent[node]];
            node = parent[node];
        }
        node
    }
    for premise in premises() {
        let mut first = None;
        premise.visit_value_ids(|value| {
            let Some(node) = index(value) else { return };
            let node = root(&mut parent, node);
            match first {
                None => first = Some(node),
                Some(other) => parent[node] = root(&mut parent, other),
            }
        });
    }
    let mut goal_roots = Vec::new();
    goal.visit_value_ids(|value| {
        if let Some(node) = index(value) {
            goal_roots.push(root(&mut parent, node));
        }
    });
    goal_roots.sort_unstable();
    goal_roots.dedup();
    // A premise is kept when it names no value, could not be enumerated, or
    // names a value of the goal's component.
    let mut keep = |premise: &Proposition, complete: bool| {
        let mut named = false;
        let mut joined = false;
        premise.visit_value_ids(|value| {
            named = true;
            if let Some(node) = index(value) {
                joined |= goal_roots.binary_search(&root(&mut parent, node)).is_ok();
            }
        });
        !complete || !named || joined
    };
    let mut narrowed = Hypotheses {
        assumption_rows: Vec::new(),
        axiom_rows: Vec::new(),
        assumptions: Vec::new(),
        axioms: Vec::new(),
    };
    let (assumption_complete, axiom_complete) = complete.split_at(hypotheses.assumptions.len());
    for ((premise, row), complete) in hypotheses
        .assumptions
        .iter()
        .zip(&hypotheses.assumption_rows)
        .zip(assumption_complete)
    {
        if keep(premise, *complete) {
            narrowed.assumptions.push(premise.clone());
            narrowed.assumption_rows.push(*row);
        }
    }
    for ((premise, row), complete) in hypotheses
        .axioms
        .iter()
        .zip(&hypotheses.axiom_rows)
        .zip(axiom_complete)
    {
        if keep(premise, *complete) {
            narrowed.axioms.push(premise.clone());
            narrowed.axiom_rows.push(*row);
        }
    }
    (narrowed.assumptions.len() + narrowed.axioms.len()
        < hypotheses.assumptions.len() + hypotheses.axioms.len())
    .then_some(narrowed)
}

pub(crate) fn record_counterexample(
    counterexamples: &mut Vec<(ObligationId, prove::OrderCounterexample)>,
    obligation: ObligationId,
    counterexample: prove::OrderCounterexample,
) {
    if let Some((_, existing)) = counterexamples
        .iter_mut()
        .find(|(existing_id, _)| *existing_id == obligation)
    {
        *existing = counterexample;
    } else {
        counterexamples.push((obligation, counterexample));
    }
}

fn format_raw_counterexample(counterexample: &prove::OrderCounterexample) -> String {
    counterexample
        .assignments
        .iter()
        .map(|(subject, value)| match subject {
            prove::CounterexampleSubject::Value(id) => format!("v{} = {value}", id.get()),
            prove::CounterexampleSubject::Read(term) => format!("{term:?} = {value}"),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Declaration formation and executable obligations search the same proof
/// rules. Their callers provide the exact typed inputs and independent facts;
/// the resulting proof evidence still needs the kernel's acceptance.
pub(crate) fn search_proof_evidence(
    context: &PropositionContext,
    values: &dyn known::ProofValues,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: &[Proposition],
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    diagnose: bool,
) -> Checked<ProofEvidenceEnvelope> {
    search_proof_evidence_with_witnesses(
        context,
        values,
        id,
        obligation,
        goal,
        assumptions,
        axioms,
        unreached,
        &[],
        activity,
        counterexamples,
        diagnose,
    )
}

/// Searches with the full goal budget while omitting diagnostic refusal
/// classification (`diagnose = false`). Used for required obligations on
/// narrowed hypothesis sets so complex proofs do not artificially exhaust the
/// speculative join budget and fall back to full knowledge.
#[derive(Clone, Copy)]
enum SearchBudget {
    Full,
    Speculative,
    CompactFastPath,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn search_proof_evidence_compact_fast_path(
    context: &PropositionContext,
    values: &dyn known::ProofValues,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: &[Proposition],
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
) -> Checked<ProofEvidenceEnvelope> {
    search_proof_evidence_inner(
        context,
        values,
        id,
        obligation,
        goal,
        assumptions,
        axioms,
        unreached,
        &[],
        activity,
        None,
        false,
        SearchBudget::CompactFastPath,
    )
}

pub(crate) fn search_proof_evidence_full_budget(
    context: &PropositionContext,
    values: &dyn known::ProofValues,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: &[Proposition],
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
) -> Checked<ProofEvidenceEnvelope> {
    search_proof_evidence_inner(
        context,
        values,
        id,
        obligation,
        goal,
        assumptions,
        axioms,
        unreached,
        &[],
        activity,
        None,
        false,
        SearchBudget::Full,
    )
}

pub(crate) fn search_proof_evidence_with_witnesses(
    context: &PropositionContext,
    values: &dyn known::ProofValues,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: &[Proposition],
    unreached: &[ValueId],
    call_witnesses: &[prove::CallResultWitness],
    activity: &mut ProofSearchActivity,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    diagnose: bool,
) -> Checked<ProofEvidenceEnvelope> {
    search_proof_evidence_inner(
        context,
        values,
        id,
        obligation,
        goal,
        assumptions,
        axioms,
        unreached,
        call_witnesses,
        activity,
        counterexamples,
        diagnose,
        if diagnose {
            SearchBudget::Full
        } else {
            SearchBudget::Speculative
        },
    )
}

#[allow(clippy::too_many_arguments)]
fn search_proof_evidence_inner(
    context: &PropositionContext,
    values: &dyn known::ProofValues,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: &[Proposition],
    unreached: &[ValueId],
    call_witnesses: &[prove::CallResultWitness],
    activity: &mut ProofSearchActivity,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    diagnose: bool,
    budget: SearchBudget,
) -> Checked<ProofEvidenceEnvelope> {
    #[cfg(feature = "publication-profile")]
    crate::reports::profile::search_inputs((
        id.get(),
        obligation.get(),
        goal,
        assumptions.to_cow(),
        axioms,
        unreached,
        diagnose,
    ));
    #[cfg(feature = "publication-profile")]
    let _sample = crate::reports::profile::SEARCH.start(assumptions.len() + axioms.len());
    let proof = if let Some(direct) = try_direct_proof(context, goal, assumptions, axioms, 0) {
        direct
    } else {
        let mut prover = prove::Prover::from_slice(context, assumptions, axioms, values, activity);
        match budget {
            SearchBudget::Full => {}
            SearchBudget::Speculative => prover = prover.with_speculative_join_budget(),
            SearchBudget::CompactFastPath => prover = prover.with_compact_arrival_budget(),
        }
        prover.prove(goal).map_err(|reason| {
            if !diagnose {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::NoDerivation,
                    reason.to_owned(),
                );
            }
            // Classified by the goal's form, not by which search path failed
            // last, so the outcome does not depend on search order: the form as
            // written, and the form of the operations that define the values it
            // names (`prove::reach`).
            if prover.steps_exhausted() {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::GoalStepsExhausted {
                        limit: prover.step_limit(),
                    },
                    reason.to_owned(),
                );
            }
            if prover.establishes_opposite_boolean(goal) {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::NoDerivation,
                    "the established Boolean value is the opposite of the required value"
                        .to_owned(),
                );
            }
            if prover.proves_modular_offset(goal) {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::NoDerivation,
                    "the two sides differ by a proved nonzero offset at the declared integer width"
                        .to_owned(),
                );
            }
            if let Some(conflict) = prover.known_bit_conflict(goal) {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::NoDerivation,
                    conflict.to_string(),
                );
            }
            if diagnose {
                if let Some(counterexample) = prover.order_counterexample(goal) {
                    let detail = match counterexamples {
                        Some(out) => {
                            record_counterexample(out, obligation, counterexample);
                            "does not follow from the premises in scope".to_owned()
                        }
                        None => format!(
                            "does not follow from the premises in scope (counterexample: {})",
                            format_raw_counterexample(&counterexample)
                        ),
                    };
                    return unproved(id, obligation, UnprovedCause::OrderCounterexample, detail);
                }
                if prover.floor_only() {
                    let mut probe_activity = ProofSearchActivity::default();
                    let mut probe_prover = prove::Prover::from_slice(
                        context,
                        assumptions,
                        axioms,
                        values,
                        &mut probe_activity,
                    );
                    if let Ok(default_proof) = probe_prover.prove(goal)
                        && proof_admission::accept_proof_evidence(
                            context,
                            goal,
                            &assumptions.to_cow(),
                            axioms,
                            &default_proof,
                        )
                        .is_ok()
                    {
                        return unproved(
                            id,
                            obligation,
                            UnprovedCause::NoDerivation,
                            "requires automation beyond the required automatic discharge floor; \
                             cite a lemma, branch, or strengthen premises"
                                .to_owned(),
                        );
                    }
                }
            }
            let cause = if prover.has_rules_for(goal) && !prover.beyond_rules(goal, unreached) {
                UnprovedCause::NoDerivation
            } else if prover.has_input_counterexample_with_calls(goal, unreached, call_witnesses) {
                return unproved(
                    id,
                    obligation,
                    UnprovedCause::NoDerivation,
                    "an input allowed by the stated premises violates this obligation".to_owned(),
                );
            } else {
                UnprovedCause::NoRuleForGoalForm
            };
            unproved(id, obligation, cause, reason.to_owned())
        })?
    };
    let identity = EvidenceIdentity::new(obligation.get()).ok_or_else(|| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Obligation(obligation),
            "obligation identity is not an evidence identity",
        )
    })?;
    Ok(ProofEvidenceEnvelope {
        identity,
        proof_system_marker: ProofSystemMarker::CURRENT,
        proof,
    })
}

pub(crate) fn unproved(
    id: MachineId,
    obligation: ObligationId,
    cause: UnprovedCause,
    detail: String,
) -> Refusal {
    Refusal {
        reason: RefusalReason::Unproved(cause),
        site: terminal_check_tables::RefusalSite::Machine(id, Construct::Obligation(obligation)),
        source_span: None,
        detail,
        obligation: None,
    }
}

/// Kernel axioms for an already formed obligation. Its observations retain
/// their own bounds regardless of what the enclosing comparison asks for.
/// Observation facts follow the graph facts in first occurrence order so
/// explicit proof replay can reconstruct the same positions.
pub(crate) fn formed_observation_axioms<'a>(
    goal: &Proposition,
    graph_axioms: impl Into<std::borrow::Cow<'a, [Proposition]>>,
) -> std::borrow::Cow<'a, [Proposition]> {
    let mut axioms = graph_axioms.into();
    let graph_count = axioms.len();
    goal.visit_scalar_terms(|subject| {
        if let ScalarTerm::StructuralRead { path, .. } = subject
            && let Some(bound) = terminal_semantics::structural_observation_bound(path, subject)
            && !axioms[graph_count..].contains(&bound)
        {
            axioms.to_mut().push(bound);
        }
    });
    axioms
}

/// Direct proof fast path for obligations already satisfied by an assumption,
/// semantic axiom, conjunction elimination, symmetric equality, `Truth`, or
/// reflexive equality, avoiding `Prover`/`Known` setup and fact normalization
/// completely when no proof search is needed.
///
/// Wide conjunction goals build a one-pass `DirectPremiseIndex` so every
/// conjunct resolves in O(1) expected time and shares a single `Arc<ProofNode>`
/// for every enclosing `Conjunction` premise instead of re-scanning premises
/// and cloning parent conjunctions per conjunct.
pub(super) fn try_direct_proof(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: &[Proposition],
    depth: u8,
) -> Option<ProofNode> {
    if depth == 0 && should_index_direct_premises(goal) {
        let mut index = DirectPremiseIndex::build(assumptions, axioms);
        let proof = try_direct_proof_indexed(context, goal, assumptions, axioms, &mut index, 0)?;
        drop(index);
        return Some(std::sync::Arc::try_unwrap(proof).unwrap_or_else(|shared| (*shared).clone()));
    }
    if let Some(proof) = find_direct_premise(goal, assumptions, true)
        .or_else(|| find_direct_premise(goal, PropositionSlice::Contiguous(axioms), false))
    {
        return Some(proof);
    }
    match goal {
        Proposition::Truth => Some(ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        }),
        Proposition::Equal(left, right) => {
            if left == right
                && decide_primitive(context, goal, PrimitiveJudgment::ReflexiveEquality).is_ok()
            {
                return Some(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                });
            }
            if let Some(equality) =
                find_symmetric_equality(left, right, assumptions, true).or_else(|| {
                    find_symmetric_equality(
                        left,
                        right,
                        PropositionSlice::Contiguous(axioms),
                        false,
                    )
                })
            {
                return Some(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::EqualitySymmetry {
                        equality: std::sync::Arc::new(equality),
                    },
                });
            }
            None
        }
        Proposition::IntegerMathEqual(left, right) if left == right => {
            decide_primitive(context, goal, PrimitiveJudgment::ReflexiveEquality)
                .ok()
                .map(|()| ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                })
        }
        Proposition::Conjunction(parts) if depth < 8 && !parts.is_empty() => {
            let mut subproofs = Vec::with_capacity(parts.len());
            for part in parts {
                subproofs.push(std::sync::Arc::new(try_direct_proof(
                    context,
                    part,
                    assumptions,
                    axioms,
                    depth + 1,
                )?));
            }
            Some(ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::ConjunctionIntroduction(subproofs),
            })
        }
        Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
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

const DIRECT_PREMISE_EMPTY_SLOT: u32 = u32::MAX;
const DIRECT_PREMISE_MAX_CONJUNCTION_DEPTH: u8 = 16;
const DIRECT_PREMISE_INDEX_MIN_LEAVES: usize = 16;

fn should_index_direct_premises(goal: &Proposition) -> bool {
    count_conjunction_leaves_bounded(goal, 0, DIRECT_PREMISE_INDEX_MIN_LEAVES)
        >= DIRECT_PREMISE_INDEX_MIN_LEAVES
}

fn count_conjunction_leaves_bounded(goal: &Proposition, depth: u8, limit: usize) -> usize {
    if limit == 0 {
        return 0;
    }
    let Proposition::Conjunction(parts) = goal else {
        return 1;
    };
    if depth >= 8 || parts.is_empty() {
        return 1;
    }
    let mut total = 0usize;
    for part in parts {
        total += count_conjunction_leaves_bounded(part, depth + 1, limit - total);
        if total >= limit {
            return limit;
        }
    }
    total
}

struct DirectPremiseEntry<'premise> {
    hash: u64,
    proposition: &'premise Proposition,
    parent: u32,
    index_or_conjunct: u32,
    is_assumption: bool,
    built_node: Option<std::sync::Arc<ProofNode>>,
}

struct DirectPremiseIndex<'premise> {
    entries: Vec<DirectPremiseEntry<'premise>>,
    proposition_slots: Vec<u32>,
    symmetric_equal_slots: Vec<u32>,
}

impl<'premise> DirectPremiseIndex<'premise> {
    fn build(assumptions: PropositionSlice<'premise>, axioms: &'premise [Proposition]) -> Self {
        let mut total_entries = 0usize;
        let mut total_leaf_entries = 0usize;
        let mut total_equalities = 0usize;
        for premise in assumptions.iter() {
            Self::count_entries(
                premise,
                0,
                &mut total_entries,
                &mut total_leaf_entries,
                &mut total_equalities,
            );
        }
        for premise in axioms {
            Self::count_entries(
                premise,
                0,
                &mut total_entries,
                &mut total_leaf_entries,
                &mut total_equalities,
            );
        }
        let proposition_capacity = if total_leaf_entries == 0 {
            0
        } else {
            total_leaf_entries
                .saturating_mul(2)
                .max(16)
                .next_power_of_two()
        };
        let symmetric_capacity = if total_equalities == 0 {
            0
        } else {
            total_equalities
                .saturating_mul(2)
                .max(16)
                .next_power_of_two()
        };
        let mut index = Self {
            entries: Vec::with_capacity(total_entries),
            proposition_slots: vec![DIRECT_PREMISE_EMPTY_SLOT; proposition_capacity],
            symmetric_equal_slots: vec![DIRECT_PREMISE_EMPTY_SLOT; symmetric_capacity],
        };
        for (premise_index, premise) in assumptions.iter().enumerate() {
            index.record_premise(
                premise,
                DIRECT_PREMISE_EMPTY_SLOT,
                premise_index as u32,
                0,
                true,
            );
        }
        for (premise_index, premise) in axioms.iter().enumerate() {
            index.record_premise(
                premise,
                DIRECT_PREMISE_EMPTY_SLOT,
                premise_index as u32,
                0,
                false,
            );
        }
        index
    }

    fn count_entries(
        proposition: &Proposition,
        depth: u8,
        total_entries: &mut usize,
        total_leaf_entries: &mut usize,
        total_equalities: &mut usize,
    ) {
        *total_entries += 1;
        if let Proposition::Conjunction(parts) = proposition {
            if depth < DIRECT_PREMISE_MAX_CONJUNCTION_DEPTH {
                for part in parts {
                    Self::count_entries(
                        part,
                        depth + 1,
                        total_entries,
                        total_leaf_entries,
                        total_equalities,
                    );
                }
            }
            return;
        }
        *total_leaf_entries += 1;
        if matches!(proposition, Proposition::Equal(..)) {
            *total_equalities += 1;
        }
    }

    fn record_premise(
        &mut self,
        proposition: &'premise Proposition,
        parent: u32,
        index_or_conjunct: u32,
        depth: u8,
        is_assumption: bool,
    ) {
        // Conjunctions act purely as parent pointers for `ConjunctionElimination`;
        // skipping their outer hash keeps indexing strictly O(total leaves) even
        // on deeply nested conjunctions.
        if let Proposition::Conjunction(parts) = proposition {
            if depth < DIRECT_PREMISE_MAX_CONJUNCTION_DEPTH && !parts.is_empty() {
                let entry_index = self.entries.len() as u32;
                self.entries.push(DirectPremiseEntry {
                    hash: 0,
                    proposition,
                    parent,
                    index_or_conjunct,
                    is_assumption,
                    built_node: None,
                });
                for (conjunct, part) in parts.iter().enumerate() {
                    self.record_premise(
                        part,
                        entry_index,
                        conjunct as u32,
                        depth + 1,
                        is_assumption,
                    );
                }
            }
            return;
        }

        if self.proposition_slots.is_empty() {
            return;
        }
        let hash = arena::BuildIndexHasher.hash_one(proposition);
        let mask = self.proposition_slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        loop {
            let slot_entry = self.proposition_slots[slot_index];
            if slot_entry == DIRECT_PREMISE_EMPTY_SLOT {
                break;
            }
            let entry = &self.entries[slot_entry as usize];
            if entry.hash == hash && entry.proposition == proposition {
                return;
            }
            slot_index = (slot_index + 1) & mask;
        }

        let entry_index = self.entries.len() as u32;
        self.entries.push(DirectPremiseEntry {
            hash,
            proposition,
            parent,
            index_or_conjunct,
            is_assumption,
            built_node: None,
        });
        self.proposition_slots[slot_index] = entry_index;

        if let Proposition::Equal(existing_left, existing_right) = proposition
            && !self.symmetric_equal_slots.is_empty()
        {
            let symmetric_hash = arena::BuildIndexHasher.hash_one((existing_right, existing_left));
            let symmetric_mask = self.symmetric_equal_slots.len() - 1;
            let mut symmetric_slot = (symmetric_hash as usize) & symmetric_mask;
            loop {
                let slot_entry = self.symmetric_equal_slots[symmetric_slot];
                if slot_entry == DIRECT_PREMISE_EMPTY_SLOT {
                    self.symmetric_equal_slots[symmetric_slot] = entry_index;
                    break;
                }
                if let Proposition::Equal(recorded_left, recorded_right) =
                    self.entries[slot_entry as usize].proposition
                    && *recorded_left == *existing_left
                    && *recorded_right == *existing_right
                {
                    break;
                }
                symmetric_slot = (symmetric_slot + 1) & symmetric_mask;
            }
        }
    }

    fn find_direct(&mut self, goal: &Proposition) -> Option<std::sync::Arc<ProofNode>> {
        if self.proposition_slots.is_empty() || matches!(goal, Proposition::Conjunction(_)) {
            return None;
        }
        let hash = arena::BuildIndexHasher.hash_one(goal);
        let mask = self.proposition_slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        loop {
            let slot_entry = self.proposition_slots[slot_index];
            if slot_entry == DIRECT_PREMISE_EMPTY_SLOT {
                return None;
            }
            let entry = &self.entries[slot_entry as usize];
            if entry.hash == hash && entry.proposition == goal {
                return Some(self.materialize_shared(slot_entry as usize));
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn find_symmetric_equality(
        &mut self,
        left: &ScalarTerm,
        right: &ScalarTerm,
    ) -> Option<std::sync::Arc<ProofNode>> {
        if self.symmetric_equal_slots.is_empty() {
            return None;
        }
        let hash = arena::BuildIndexHasher.hash_one((left, right));
        let mask = self.symmetric_equal_slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        loop {
            let slot_entry = self.symmetric_equal_slots[slot_index];
            if slot_entry == DIRECT_PREMISE_EMPTY_SLOT {
                return None;
            }
            if let Proposition::Equal(recorded_left, recorded_right) =
                self.entries[slot_entry as usize].proposition
                && *recorded_left == *right
                && *recorded_right == *left
            {
                return Some(self.materialize_shared(slot_entry as usize));
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn materialize_shared(&mut self, entry_index: usize) -> std::sync::Arc<ProofNode> {
        if let Some(existing) = &self.entries[entry_index].built_node {
            return std::sync::Arc::clone(existing);
        }
        let parent = self.entries[entry_index].parent;
        let index_or_conjunct = self.entries[entry_index].index_or_conjunct as usize;
        let is_assumption = self.entries[entry_index].is_assumption;
        let conclusion = self.entries[entry_index].proposition.clone();
        let rule = if parent == DIRECT_PREMISE_EMPTY_SLOT {
            if is_assumption {
                ProofRule::Assumption {
                    index: index_or_conjunct,
                }
            } else {
                ProofRule::SemanticAxiom {
                    index: index_or_conjunct,
                }
            }
        } else {
            let conjunction = self.materialize_shared(parent as usize);
            ProofRule::ConjunctionElimination {
                conjunction,
                conjunct: index_or_conjunct,
            }
        };
        let built = std::sync::Arc::new(ProofNode { conclusion, rule });
        self.entries[entry_index].built_node = Some(std::sync::Arc::clone(&built));
        built
    }
}

fn try_direct_proof_indexed(
    context: &PropositionContext,
    goal: &Proposition,
    assumptions: PropositionSlice<'_>,
    axioms: &[Proposition],
    index: &mut DirectPremiseIndex<'_>,
    depth: u8,
) -> Option<std::sync::Arc<ProofNode>> {
    if let Some(proof) = index.find_direct(goal) {
        return Some(proof);
    }
    match goal {
        Proposition::Truth => Some(std::sync::Arc::new(ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        })),
        Proposition::Equal(left, right) => {
            if left == right
                && decide_primitive(context, goal, PrimitiveJudgment::ReflexiveEquality).is_ok()
            {
                return Some(std::sync::Arc::new(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                }));
            }
            if let Some(equality) = index.find_symmetric_equality(left, right) {
                return Some(std::sync::Arc::new(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::EqualitySymmetry { equality },
                }));
            }
            None
        }
        Proposition::IntegerMathEqual(left, right) if left == right => {
            decide_primitive(context, goal, PrimitiveJudgment::ReflexiveEquality)
                .ok()
                .map(|()| {
                    std::sync::Arc::new(ProofNode {
                        conclusion: goal.clone(),
                        rule: ProofRule::Primitive(PrimitiveJudgment::ReflexiveEquality),
                    })
                })
        }
        Proposition::Conjunction(parts) if depth < 8 && !parts.is_empty() => {
            let mut subproofs = Vec::with_capacity(parts.len());
            for part in parts {
                subproofs.push(try_direct_proof_indexed(
                    context,
                    part,
                    assumptions,
                    axioms,
                    index,
                    depth + 1,
                )?);
            }
            Some(std::sync::Arc::new(ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::ConjunctionIntroduction(subproofs),
            }))
        }
        Proposition::Conjunction(_) => find_direct_premise(goal, assumptions, true)
            .or_else(|| find_direct_premise(goal, PropositionSlice::Contiguous(axioms), false))
            .map(std::sync::Arc::new),
        Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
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
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

fn find_direct_premise(
    goal: &Proposition,
    premises: PropositionSlice<'_>,
    is_assumption: bool,
) -> Option<ProofNode> {
    for (index, premise) in premises.iter().enumerate() {
        if premise == goal {
            return Some(ProofNode {
                conclusion: goal.clone(),
                rule: if is_assumption {
                    ProofRule::Assumption { index }
                } else {
                    ProofRule::SemanticAxiom { index }
                },
            });
        }
        if matches!(premise, Proposition::Conjunction(_))
            && let Some(proof) = find_in_conjunction(
                goal,
                premise,
                &|| ProofNode {
                    conclusion: premise.clone(),
                    rule: if is_assumption {
                        ProofRule::Assumption { index }
                    } else {
                        ProofRule::SemanticAxiom { index }
                    },
                },
                0,
            )
        {
            return Some(proof);
        }
    }
    None
}

fn find_in_conjunction(
    goal: &Proposition,
    current: &Proposition,
    make_parent: &dyn Fn() -> ProofNode,
    depth: u8,
) -> Option<ProofNode> {
    if depth >= DIRECT_PREMISE_MAX_CONJUNCTION_DEPTH {
        return None;
    }
    let Proposition::Conjunction(parts) = current else {
        return None;
    };
    for (conjunct, part) in parts.iter().enumerate() {
        if part == goal {
            return Some(ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::ConjunctionElimination {
                    conjunction: std::sync::Arc::new(make_parent()),
                    conjunct,
                },
            });
        }
        if matches!(part, Proposition::Conjunction(_))
            && let Some(proof) = find_in_conjunction(
                goal,
                part,
                &|| ProofNode {
                    conclusion: part.clone(),
                    rule: ProofRule::ConjunctionElimination {
                        conjunction: std::sync::Arc::new(make_parent()),
                        conjunct,
                    },
                },
                depth + 1,
            )
        {
            return Some(proof);
        }
    }
    None
}

fn find_symmetric_equality(
    left: &ScalarTerm,
    right: &ScalarTerm,
    premises: PropositionSlice<'_>,
    is_assumption: bool,
) -> Option<ProofNode> {
    for (index, premise) in premises.iter().enumerate() {
        if let Proposition::Equal(recorded_left, recorded_right) = premise
            && recorded_left == right
            && recorded_right == left
        {
            return Some(ProofNode {
                conclusion: premise.clone(),
                rule: if is_assumption {
                    ProofRule::Assumption { index }
                } else {
                    ProofRule::SemanticAxiom { index }
                },
            });
        }
        if matches!(premise, Proposition::Conjunction(_))
            && let Some(proof) = find_symmetric_in_conjunction(
                left,
                right,
                premise,
                &|| ProofNode {
                    conclusion: premise.clone(),
                    rule: if is_assumption {
                        ProofRule::Assumption { index }
                    } else {
                        ProofRule::SemanticAxiom { index }
                    },
                },
                0,
            )
        {
            return Some(proof);
        }
    }
    None
}

fn find_symmetric_in_conjunction(
    left: &ScalarTerm,
    right: &ScalarTerm,
    current: &Proposition,
    make_parent: &dyn Fn() -> ProofNode,
    depth: u8,
) -> Option<ProofNode> {
    if depth >= DIRECT_PREMISE_MAX_CONJUNCTION_DEPTH {
        return None;
    }
    let Proposition::Conjunction(parts) = current else {
        return None;
    };
    for (conjunct, part) in parts.iter().enumerate() {
        if let Proposition::Equal(recorded_left, recorded_right) = part
            && recorded_left == right
            && recorded_right == left
        {
            return Some(ProofNode {
                conclusion: part.clone(),
                rule: ProofRule::ConjunctionElimination {
                    conjunction: std::sync::Arc::new(make_parent()),
                    conjunct,
                },
            });
        }
        if matches!(part, Proposition::Conjunction(_))
            && let Some(proof) = find_symmetric_in_conjunction(
                left,
                right,
                part,
                &|| ProofNode {
                    conclusion: part.clone(),
                    rule: ProofRule::ConjunctionElimination {
                        conjunction: std::sync::Arc::new(make_parent()),
                        conjunct,
                    },
                },
                depth + 1,
            )
        {
            return Some(proof);
        }
    }
    None
}

// Short-circuit guards from the constant-folding dispatch create both
// single-entry blocks and edges whose facts must stop at a merge.
#[test]
fn arrival_knowledge_matches_pointwise_dominance() {
    let mut input = crate::test_pipeline::lower_entry_with_core(
        r#"
machine entry(opcode: u8, left: u64, right: u64, known: @[bool8]) -> u64 {
    let left_known: bool8 = left < known.length && known[left];
    let right_known: bool8 = right < known.length && known[right];
    match {
        left_known && right_known && opcode == 2u8 -> left +% right,
        left_known && right_known && opcode == 3u8 -> left -% right,
        left == right && opcode == 4u8 -> 0u64,
        _ -> right
    }
}
"#,
    );
    let results = crate::discharge(&mut input, &mut ProofSearchActivity::default()).unwrap();
    let machine = input
        .module
        .machines
        .iter()
        .max_by_key(|body| body.blocks.len())
        .unwrap();
    let checked = results.machines.get(machine.id).unwrap();
    assert!(checked.verdicts.values().all(Result::is_ok));
    let tables = input.tables.machines.get(machine.id).unwrap();
    let graph = Graph::new(machine.id, machine, tables).unwrap();
    let index = SharedKnowledgeIndex::new(&graph, tables).unwrap();
    assert!(!index.edge_target_rows.is_empty());
    assert!(index.exact_edge_rows.len() > index.edge_target_rows.len());
    for edge in tables.edges.keys() {
        let point = ProgramPoint::Edge(edge);
        let (block, position, dominance) = graph.locate_with_dominance_info(point).unwrap();
        let mut expected = 0;
        for (row, &available) in index.row_points.iter().enumerate() {
            let visible = graph.dominates(available, point).unwrap();
            assert_eq!(
                index
                    .dominates_row(&graph, row, point, block, position, dominance)
                    .unwrap(),
                visible
            );
            expected += usize::from(visible);
        }
        assert_eq!(
            index
                .count_dominating(&graph, point, block, position, dominance)
                .unwrap(),
            expected
        );
    }
}

#[test]
fn direct_premise_index_proves_wide_conjunction_sharing_parent_arc_and_matching_kernel() {
    use semantic_vocabulary::{IntegerSign, IntegerType, PropositionId, ScalarType};

    let integer = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let scalar_type = ScalarType::Integer(integer);
    let value_id = |raw: u64| ValueId::new(raw).expect("nonzero value id");
    let value_term = |raw: u64| ScalarTerm::value(value_id(raw), scalar_type);
    let atom = |raw: u64| Proposition::Atom(PropositionId::new(raw).expect("nonzero atom id"));

    let nested_conjunction = Proposition::Conjunction(vec![
        atom(10),
        Proposition::Equal(value_term(1), value_term(2)),
    ]);
    let mut wide_parts = vec![
        atom(1),
        atom(2),
        atom(3),
        atom(4),
        nested_conjunction,
        atom(5),
    ];
    for extra in 100..115 {
        wide_parts.push(atom(extra));
    }
    let wide_premise = Proposition::Conjunction(wide_parts);
    let assumptions = [wide_premise, atom(1)];
    let axioms = [atom(20)];
    let context = PropositionContext::from_value_types([
        (value_id(1), scalar_type),
        (value_id(2), scalar_type),
        (value_id(3), scalar_type),
    ])
    .expect("value types");

    let mut goal_parts = vec![
        atom(1),
        atom(2),
        atom(3),
        atom(10),
        Proposition::Equal(value_term(2), value_term(1)),
        Proposition::Equal(value_term(3), value_term(3)),
        atom(20),
        Proposition::Truth,
    ];
    for extra in 100..115 {
        goal_parts.push(atom(extra));
    }
    let goal = Proposition::Conjunction(goal_parts);
    let proof = try_direct_proof(
        &context,
        &goal,
        PropositionSlice::Contiguous(&assumptions),
        &axioms,
        0,
    )
    .expect("wide conjunction goal must prove via DirectPremiseIndex");

    proof_admission::accept_proof_evidence(&context, &goal, &assumptions, &axioms, &proof)
        .expect("direct proof from DirectPremiseIndex must pass kernel verification");

    let ProofRule::ConjunctionIntroduction(subproofs) = &proof.rule else {
        panic!("expected ConjunctionIntroduction root");
    };
    let ProofRule::ConjunctionElimination {
        conjunction: first_parent,
        ..
    } = &subproofs[0].rule
    else {
        panic!("expected first conjunct to use ConjunctionElimination");
    };
    let ProofRule::ConjunctionElimination {
        conjunction: second_parent,
        ..
    } = &subproofs[1].rule
    else {
        panic!("expected second conjunct to use ConjunctionElimination");
    };
    assert!(
        std::sync::Arc::ptr_eq(first_parent, second_parent),
        "conjunction eliminations from the same premise must share one Arc<ProofNode>"
    );

    // Negative twin: adding one unproved conjunct must fail closed with None.
    let mut unprovable_parts: Vec<Proposition> = (100..115).map(atom).collect();
    unprovable_parts.push(atom(1));
    unprovable_parts.push(atom(99));
    let unprovable_goal = Proposition::Conjunction(unprovable_parts);
    assert!(
        try_direct_proof(
            &context,
            &unprovable_goal,
            PropositionSlice::Contiguous(&assumptions),
            &axioms,
            0,
        )
        .is_none(),
        "unproved conjunct must return None from try_direct_proof"
    );
}

#[test]
fn try_push_block_entry_row_registers_fresh_value_and_matches_full_rebuild() {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};

    let mut input = crate::test_pipeline::lower_entry_with_core(
        r#"
machine entry(a: u64, b: u64, flag: bool8) -> u64 requires a < 100u64 && b < 100u64 {
    let chosen: u64 = match flag {
        true -> a,
        false -> b
    };
    chosen
}
"#,
    );
    let _results = crate::discharge(&mut input, &mut ProofSearchActivity::default()).unwrap();
    let machine = input
        .module
        .machines
        .iter()
        .max_by_key(|body| body.blocks.len())
        .expect("entry machine")
        .clone();
    let tables = input.tables.machines.get_mut(machine.id).expect("tables");
    let graph = Graph::new(machine.id, &machine, tables).expect("graph");
    let mut incremental = KnowledgeIndex::new(&graph, tables).expect("initial index");

    let fresh_value = ValueId::new(tables.values.keys().map(|id| id.get()).max().unwrap_or(0) + 10)
        .expect("fresh value id");
    let join_block = machine.blocks.last().expect("block").id;
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    let scalar_type = ScalarType::Integer(integer);
    let proposition = Proposition::LessThan(
        ScalarTerm::value(fresh_value, scalar_type),
        ScalarTerm::integer(integer, IntegerValue::Unsigned(42)).expect("42"),
    );
    let fact_id = tables.propositions.intern(proposition);
    let row_id = tables
        .knowledge
        .push(terminal_check_tables::values::KnowledgeRow {
            proposition: fact_id,
            available_from: ProgramPoint::BlockEntry(join_block),
            justification: Justification::BlockInvariant { block: join_block },
            premises: Vec::new(),
        });

    let pushed = incremental
        .try_push_block_entry_row(&graph, tables, join_block, row_id)
        .expect("push succeeds");
    assert!(
        pushed,
        "fresh ValueId in block-entry row must register incrementally without full rebuild"
    );

    let rebuilt = KnowledgeIndex::new(&graph, tables).expect("rebuilt index");
    let query_point = ProgramPoint::BlockEntry(join_block);
    let (block, position, dominance) = graph
        .locate_with_dominance_info(query_point)
        .expect("locate");
    assert_eq!(
        incremental
            .shared
            .count_dominating(&graph, query_point, block, position, dominance)
            .expect("incremental count"),
        rebuilt
            .shared
            .count_dominating(&graph, query_point, block, position, dominance)
            .expect("rebuilt count")
    );
    let dense_slot = (fresh_value.get() - 1) as usize;
    assert_ne!(
        incremental
            .shared
            .val_dense
            .get(dense_slot)
            .copied()
            .unwrap_or(u32::MAX),
        u32::MAX,
        "fresh ValueId must be mapped in val_dense"
    );
    assert_eq!(
        incremental.shared.distinct_values.len(),
        rebuilt.shared.distinct_values.len()
    );
}
