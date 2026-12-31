// Collects per-arrival facts in a join's scope and maintains a dominator-tree index of knowledge rows for inference.

use std::cell::OnceCell;

use proof_admission::CheckedValueEquations;
use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, Proposition, PropositionContext, ScalarTerm, ScalarType, ValueId,
};
use terminal_check_tables::values::{Justification, ValueOrigin};
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, PropId, RefusalReason,
};
use terminal_psi::TerminalMachine;

use super::scope::{
    Renaming, available_value, connective, in_scope, in_scope_indexed, project, rename,
    rename_if_changed,
};
use crate::graph::Graph;
use crate::refusal;

#[derive(Clone, Copy)]
struct RowBlockLocation {
    block_raw: u32, // 1-based BlockId; 0 is the EMPTY sentinel for edge/cleanup rows.
    position: u32,  // 0 for BlockEntry rows, operation_index + 1 for AfterOperation rows.
}

impl RowBlockLocation {
    const EMPTY: Self = Self {
        block_raw: 0,
        position: 0,
    };

    #[inline]
    fn get(self) -> Option<(BlockId, usize)> {
        let block = BlockId::new(u64::from(self.block_raw))?;
        Some((block, self.position as usize))
    }
}

const _: () = assert!(std::mem::size_of::<RowBlockLocation>() == 8);

const EMPTY_ENTRY_NODE: u32 = u32::MAX;

#[inline]
fn push_block_entry_node(
    block_count: usize,
    block_entry_head: &mut Vec<u32>,
    block_entry_tail: &mut Vec<u32>,
    block_entry_nodes: &mut Vec<(u32, u32)>,
    slot: usize,
    row_index: u32,
) {
    if block_entry_head.is_empty() {
        block_entry_head.resize(block_count, EMPTY_ENTRY_NODE);
        block_entry_tail.resize(block_count, EMPTY_ENTRY_NODE);
    }
    let node_index = u32::try_from(block_entry_nodes.len())
        .expect("block-entry knowledge node count exceeds u32");
    assert!(
        node_index != EMPTY_ENTRY_NODE,
        "block-entry knowledge node count exceeds u32 sentinel"
    );
    block_entry_nodes.push((row_index, EMPTY_ENTRY_NODE));
    let tail = block_entry_tail[slot];
    if tail == EMPTY_ENTRY_NODE {
        block_entry_head[slot] = node_index;
    } else {
        block_entry_nodes[tail as usize].1 = node_index;
    }
    block_entry_tail[slot] = node_index;
}

/// Lazily computed hashes of a decoded proposition's top-level conjuncts,
/// aligned with the left-to-right DFS walk over nested `Conjunction` nodes.
enum ConjunctHashes {
    Single(u64),
    Many(Vec<u64>),
}

impl ConjunctHashes {
    fn of<'a>(proposition: &'a Proposition, stack: &mut Vec<&'a Proposition>) -> Self {
        use std::hash::BuildHasher;
        let hash_builder = arena::BuildIndexHasher;
        if !matches!(proposition, Proposition::Conjunction(_)) {
            return Self::Single(hash_builder.hash_one(proposition));
        }
        let mut hashes = Vec::new();
        debug_assert!(stack.is_empty());
        stack.push(proposition);
        while let Some(part) = stack.pop() {
            if let Proposition::Conjunction(conjuncts) = part {
                stack.extend(conjuncts.iter().rev());
            } else {
                hashes.push(hash_builder.hash_one(part));
            }
        }
        Self::Many(hashes)
    }
}

struct DecodedFact {
    proposition: Proposition,
    conjunct_hashes: OnceCell<ConjunctHashes>,
}

/// Lightweight dominator-tree index of knowledge rows for `joins::describe`.
/// Built once per `joins::infer` call and updated in O(1) when a new
/// `BlockInvariant` row is appended at a block entry.
pub(super) struct DominanceRowIndex {
    forwarded_lca: OnceCell<Box<[u32]>>,
    decoded_by_fact: Vec<arena::Handle<Option<DecodedFact>>>,
    decoded: arena::Arena<Option<DecodedFact>>,
    row_ids: Vec<KnowledgeId>, // Dense table of indexed KnowledgeId values.
    row_points: Vec<ProgramPoint>, // Aligned 1:1 with row_ids; available_from point of each row.
    row_block: Vec<RowBlockLocation>, // Aligned 1:1 with row_ids; EMPTY for non-block/non-op rows.
    edge_target: Vec<u32>, // Aligned 1:1 with row_ids; 1-based target BlockId if edge dominates target, else 0.
    block_entry_head: Vec<u32>, // Per-block head into block_entry_nodes (EMPTY_ENTRY_NODE if empty); lazily sized.
    block_entry_tail: Vec<u32>, // Per-block tail into block_entry_nodes for O(1) FIFO append.
    block_entry_nodes: Vec<(u32, u32)>, // Intrusive (stored_row_index, next_node) arena for pos == 0 rows.
    block_rows: arena::CsrTable<(u32, u32)>, // Operation-level (pos > 0) rows per block as (pos, stored_row_index), sorted per block.
    edge_target_rows: arena::CsrTable<u32>, // Row indices whose edge is the sole dominator of each target block.
    exact_edge_rows: Vec<(EdgeId, u32)>, // Sorted by EdgeId for binary search on exact edge queries.
    cleanup_rows: Vec<u32>, // Row indices attached to BeforeCleanup/AfterCleanup points (linearly scanned).
    kept: Vec<u32>,         // Scratch buffer reused across dominating_rows calls.
}

impl DominanceRowIndex {
    pub(super) fn new(graph: &Graph, tables: &MachineTables) -> Checked<Self> {
        let block_count = graph.block_count();
        let row_count = tables.knowledge.len();
        let mut row_ids = Vec::with_capacity(row_count);
        let mut row_points = Vec::with_capacity(row_count);
        let mut row_block = Vec::with_capacity(row_count);
        let mut edge_target = Vec::with_capacity(row_count);
        let mut block_entry_head = Vec::new();
        let mut block_entry_tail = Vec::new();
        let mut block_entry_nodes = Vec::new();
        let block_count_u32 = u32::try_from(block_count).expect("block count exceeds u32");
        let mut block_rows_builder = arena::CsrBuilder::new(block_count_u32);
        let mut edge_target_rows_builder = arena::CsrBuilder::new(block_count_u32);
        let mut pending_block_rows: Vec<(u32, u32, u32)> = Vec::new();
        let mut exact_edge_rows = Vec::new();
        let mut cleanup_rows = Vec::new();
        for (row_pos, (row_id, row)) in tables.knowledge.iter().enumerate() {
            let row_index = u32::try_from(row_pos).unwrap_or(u32::MAX);
            row_ids.push(row_id);
            row_points.push(row.available_from);
            match row.available_from {
                ProgramPoint::BlockEntry(_) | ProgramPoint::AfterOperation(_) => {
                    let (block, position, _) =
                        graph.locate_with_dominance_info(row.available_from)?;
                    let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
                    let pos_u32 = u32::try_from(position).expect("operation position exceeds u32");
                    let block_raw = u32::try_from(block.get()).expect("block identity exceeds u32");
                    if position == 0 {
                        push_block_entry_node(
                            block_count,
                            &mut block_entry_head,
                            &mut block_entry_tail,
                            &mut block_entry_nodes,
                            slot,
                            row_index,
                        );
                    } else {
                        block_rows_builder
                            .count(block_raw - 1)
                            .expect("block row slot within CSR bounds");
                        pending_block_rows.push((block_raw - 1, pos_u32, row_index));
                    }
                    row_block.push(RowBlockLocation {
                        block_raw,
                        position: pos_u32,
                    });
                    edge_target.push(0);
                }
                ProgramPoint::Edge(edge) => {
                    exact_edge_rows.push((edge, row_index));
                    row_block.push(RowBlockLocation::EMPTY);
                    if let Some(target) = graph.edge_dominator(edge)? {
                        let target_raw =
                            u32::try_from(target.get()).expect("block identity exceeds u32");
                        edge_target_rows_builder
                            .count(target_raw - 1)
                            .expect("edge target slot within CSR bounds");
                        edge_target.push(target_raw);
                    } else {
                        edge_target.push(0);
                    }
                }
                ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. } => {
                    cleanup_rows.push(row_index);
                    row_block.push(RowBlockLocation::EMPTY);
                    edge_target.push(0);
                }
            }
        }
        if pending_block_rows.len() > 1 && !pending_block_rows.is_sorted() {
            pending_block_rows.sort_unstable();
        }
        let mut block_rows_fill = block_rows_builder
            .start_fill::<(u32, u32)>()
            .expect("block rows fit in CSR");
        for (slot, pos, row_index) in pending_block_rows {
            block_rows_fill
                .push(slot, (pos, row_index))
                .expect("block row count matches CSR pass");
        }
        let block_rows = block_rows_fill.finish().expect("block rows CSR filled");
        let mut edge_target_rows_fill = edge_target_rows_builder
            .start_fill::<u32>()
            .expect("edge target rows fit in CSR");
        for (row_pos, &target_raw) in edge_target.iter().enumerate() {
            if target_raw != 0 {
                edge_target_rows_fill
                    .push(target_raw - 1, row_pos as u32)
                    .expect("edge target row count matches CSR pass");
            }
        }
        let edge_target_rows = edge_target_rows_fill
            .finish()
            .expect("edge target rows CSR filled");
        if exact_edge_rows.len() > 1 && !exact_edge_rows.is_sorted() {
            exact_edge_rows.sort_unstable();
        }
        Ok(Self {
            forwarded_lca: OnceCell::new(),
            decoded_by_fact: Vec::new(),
            decoded: arena::Arena::new(),
            row_ids,
            row_points,
            row_block,
            edge_target,
            block_entry_head,
            block_entry_tail,
            block_entry_nodes,
            block_rows,
            edge_target_rows,
            exact_edge_rows,
            cleanup_rows,
            kept: Vec::new(),
        })
    }

    // For each scalar value, compute the lowest common dominator of its
    // defining block and every successor block it transitively forwards to.
    // A dominating `BlockInvariant` at `def_block` still dominates every
    // downstream use of `value` iff `def_block` dominates `forwarded_lca(value)`.
    fn forwarded_lca_table(
        &self,
        lowered: &TerminalMachine,
        graph: &Graph,
        tables: &MachineTables,
    ) -> &[u32] {
        self.forwarded_lca.get_or_init(|| {
            let value_count = tables.values.len();
            let mut lca = vec![0u32; value_count];
            for (raw, slot) in lca.iter_mut().enumerate() {
                let Some(id) = ValueId::new((raw + 1) as u64) else {
                    continue;
                };
                let def_block = tables.values.get(id).and_then(|row| match row.origin {
                    ValueOrigin::BlockParameter { block, .. } => Some(block),
                    ValueOrigin::Operation(operation)
                    | ValueOrigin::StorageContent {
                        after: Some(operation),
                        ..
                    } => graph
                        .locate(ProgramPoint::AfterOperation(operation))
                        .ok()
                        .map(|(b, _)| b),
                    ValueOrigin::MachineParameter { .. }
                    | ValueOrigin::StorageContent { after: None, .. }
                    | ValueOrigin::StorageCase { .. } => Some(lowered.entry),
                    ValueOrigin::MachineResult => None,
                });
                if let Some(block) = def_block {
                    *slot = u32::try_from(block.get()).unwrap_or(0);
                }
            }
            let dom_lca = |left_raw: u32, right_raw: u32| -> u32 {
                if left_raw == 0 || right_raw == 0 {
                    return 0;
                }
                if left_raw == right_raw {
                    return left_raw;
                }
                let (Some(mut cursor), Some(right)) = (
                    BlockId::new(u64::from(left_raw)),
                    BlockId::new(u64::from(right_raw)),
                ) else {
                    return 0;
                };
                let Ok(right_dom) = graph.dominance_of(right) else {
                    return 0;
                };
                loop {
                    let Ok(cursor_dom) = graph.dominance_of(cursor) else {
                        return 0;
                    };
                    if cursor_dom.dominates(right_dom) {
                        return u32::try_from(cursor.get()).unwrap_or(0);
                    }
                    match graph.immediate_dominator(cursor) {
                        Ok(Some(parent)) => cursor = parent,
                        _ => return 0,
                    }
                }
            };
            let mut edges: Vec<(usize, Option<usize>, u32)> = Vec::new();
            for block in &lowered.blocks {
                for (target, arguments, _) in block.terminator.successor_arguments() {
                    let target_raw = u32::try_from(target.get()).unwrap_or(0);
                    let target_params = lowered
                        .blocks
                        .get(usize::try_from(target.get() - 1).unwrap_or(usize::MAX))
                        .map(|b| b.parameters.as_slice())
                        .unwrap_or(&[]);
                    for (pos, &argument) in arguments.iter().enumerate() {
                        let arg_slot = usize::try_from(argument.get() - 1).unwrap_or(usize::MAX);
                        if arg_slot >= value_count {
                            continue;
                        }
                        let dst_slot = target_params.get(pos).and_then(|param| {
                            let slot = usize::try_from(param.id.get() - 1).ok()?;
                            (slot < value_count).then_some(slot)
                        });
                        edges.push((arg_slot, dst_slot, target_raw));
                    }
                }
            }
            let mut changed = true;
            while changed {
                changed = false;
                for &(arg_slot, dst_slot, target_raw) in &edges {
                    let dest_lca = dst_slot.map_or(target_raw, |slot| {
                        let dst = lca[slot];
                        if dst == 0 {
                            target_raw
                        } else {
                            dom_lca(target_raw, dst)
                        }
                    });
                    let merged = dom_lca(lca[arg_slot], dest_lca);
                    if merged != lca[arg_slot] {
                        lca[arg_slot] = merged;
                        changed = true;
                    }
                }
            }
            lca.into_boxed_slice()
        })
    }

    fn forwards_out_of_scope(
        &self,
        lowered: &TerminalMachine,
        graph: &Graph,
        tables: &MachineTables,
        def_block: BlockId,
        value: ValueId,
    ) -> bool {
        let lca = self.forwarded_lca_table(lowered, graph, tables);
        let Some(slot) = usize::try_from(value.get() - 1).ok() else {
            return true;
        };
        let Some(&reach_raw) = lca.get(slot) else {
            return true;
        };
        let Some(reach_block) = BlockId::new(u64::from(reach_raw)) else {
            return true;
        };
        let (Ok(def_dom), Ok(reach_dom)) = (
            graph.dominance_of(def_block),
            graph.dominance_of(reach_block),
        ) else {
            return true;
        };
        !def_dom.dominates(reach_dom)
    }

    pub(super) fn push_block_entry(&mut self, block: BlockId, row_id: KnowledgeId) {
        let row_index = u32::try_from(self.row_ids.len()).unwrap_or(u32::MAX);
        self.row_ids.push(row_id);
        self.row_points.push(ProgramPoint::BlockEntry(block));
        self.row_block.push(RowBlockLocation {
            block_raw: u32::try_from(block.get()).expect("block identity exceeds u32"),
            position: 0,
        });
        self.edge_target.push(0);
        let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
        let block_count = self.block_rows.row_count();
        push_block_entry_node(
            block_count,
            &mut self.block_entry_head,
            &mut self.block_entry_tail,
            &mut self.block_entry_nodes,
            slot,
            row_index,
        );
    }

    // A strengthened invariant changes its knowledge row's PropId. Interned
    // facts stay immutable throughout this inference, so rows with different
    // origins can share the expansion and conjunct hashes of the current fact.
    fn decode_rows(&mut self, tables: &MachineTables, rows: &[(KnowledgeId, bool)]) -> Option<()> {
        for &(identity, _) in rows {
            let fact = tables.knowledge.get(identity)?.proposition;
            let position = fact.offset();
            if self
                .decoded_by_fact
                .get(position)
                .is_some_and(|handle| handle.is_valid())
            {
                continue;
            }
            // The rename and scope passes consume owned syntax. Construct
            // simple equations directly from leaves without walking a tree.
            let facts = &tables.propositions;
            let leaf = |term| facts.scalar_view(term)?.leaf();
            let proposition = if let Some((left, right)) = facts.view(fact)?.equality()
                && let (Some(left), Some(right)) = (leaf(left), leaf(right))
            {
                Proposition::Equal(left, right)
            } else {
                facts.get(fact)?
            };
            if position >= self.decoded_by_fact.len() {
                self.decoded_by_fact
                    .resize(position + 1, arena::Handle::invalid());
            }
            self.decoded_by_fact[position] = self.decoded.append(Some(DecodedFact {
                proposition,
                conjunct_hashes: OnceCell::new(),
            }));
        }
        Some(())
    }

    #[inline]
    fn decoded_fact(&self, fact: PropId) -> &DecodedFact {
        self.decoded
            .get(self.decoded_by_fact[fact.offset()])
            .as_ref()
            .expect("decoded dominating proposition")
    }

    pub(super) fn prepare_rows(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        at_edge: ProgramPoint,
        destination: BlockId,
        dominating_rows: &mut Vec<(KnowledgeId, bool)>,
    ) -> Checked<()> {
        let entry = ProgramPoint::BlockEntry(destination);
        self.dominating_rows(graph, at_edge, entry, dominating_rows)?;
        self.decode_rows(tables, dominating_rows).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Block(destination),
                "a knowledge row has no proposition",
            )
        })?;
        Ok(())
    }

    pub(super) fn dominating_rows(
        &mut self,
        graph: &Graph,
        at_edge: ProgramPoint,
        entry: ProgramPoint,
        out: &mut Vec<(KnowledgeId, bool)>,
    ) -> Checked<()> {
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(at_edge)?;
        self.kept.clear();
        let mut current = Some(used_block);
        while let Some(block) = current {
            let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
            if !self.block_entry_head.is_empty() {
                let mut node = self.block_entry_head[slot];
                while node != EMPTY_ENTRY_NODE {
                    let (stored_row_index, next) = self.block_entry_nodes[node as usize];
                    self.kept.push(stored_row_index);
                    node = next;
                }
            }
            let rows = self.block_rows.row(slot as u32);
            let limit = if block == used_block {
                rows.partition_point(|&(position, _)| (position as usize) <= used_pos)
            } else {
                rows.len()
            };
            for &(_, stored_row_index) in &rows[..limit] {
                self.kept.push(stored_row_index);
            }
            self.kept
                .extend_from_slice(self.edge_target_rows.row(slot as u32));
            current = graph.immediate_dominator(block)?;
        }
        if let ProgramPoint::Edge(used_edge) = at_edge {
            let start = self
                .exact_edge_rows
                .partition_point(|&(edge, _)| edge < used_edge);
            for &(edge, stored_row_index) in &self.exact_edge_rows[start..] {
                if edge != used_edge {
                    break;
                }
                let already_counted =
                    BlockId::new(u64::from(self.edge_target[stored_row_index as usize]))
                        .is_some_and(|target| {
                            graph
                                .dominance_of(target)
                                .is_ok_and(|dom| dom.dominates(used_dom))
                        });
                if !already_counted {
                    self.kept.push(stored_row_index);
                }
            }
        }
        for &stored_row_index in &self.cleanup_rows {
            if graph.dominates(self.row_points[stored_row_index as usize], at_edge)? {
                self.kept.push(stored_row_index);
            }
        }
        if self.kept.len() > 1 && !self.kept.is_sorted() {
            self.kept.sort_unstable();
        }
        let (entry_block, entry_pos, entry_dom) = graph.locate_with_dominance_info(entry)?;
        out.clear();
        out.reserve(self.kept.len());
        for &stored_row_index in &self.kept {
            let row_index = stored_row_index as usize;
            let dominates_entry = match self.row_block[row_index].get() {
                Some((block, position)) => {
                    if block == entry_block {
                        position <= entry_pos
                    } else {
                        graph.dominance_of(block)?.dominates(entry_dom)
                    }
                }
                None => graph.dominates(self.row_points[row_index], entry)?,
            };
            out.push((self.row_ids[row_index], !dominates_entry));
        }
        Ok(())
    }
}

// Case membership can appear directly or as a checked storage observation.
fn case_guarded_boolean(
    arms: &[Proposition],
    fixed_values: &[ValueId],
    tables: &MachineTables,
) -> bool {
    arms.iter().all(|arm| {
        let Proposition::Conjunction(parts) = arm else {
            return false;
        };
        let mut guard = false;
        let mut binding = false;
        for part in parts {
            if matches!(part, Proposition::StructuralCaseMembership { .. }) {
                guard = true;
            } else if let Some((value, _, ScalarTerm::Boolean(_))) = extract_value_literal(part) {
                binding |= fixed_values.binary_search(&value).is_ok();
                guard |= tables
                    .values
                    .get(value)
                    .is_some_and(|row| matches!(row.origin, ValueOrigin::StorageCase { .. }));
            }
        }
        guard && binding
    })
}

type Available<'a> = (
    Justification,
    &'a Proposition,
    bool,
    &'a [ValueId],
    PropId,
    Option<BlockId>,
);

/// Only empty buffers cross an arrival boundary. The references used by one
/// description borrow that arrival's decoded rows, never the worker.
#[derive(Default)]
pub(crate) struct DescriptionScratch {
    equations: Vec<&'static Proposition>,
    fixed: Vec<&'static Proposition>,
    pending: Vec<&'static Proposition>,
    entries: Vec<(u64, &'static Proposition)>,
    defined_values: Vec<ValueId>,
    fixed_values: Vec<ValueId>,
    renaming: Renaming,
    stack: Vec<Proposition>,
    scope: Vec<u8>,
    available: Vec<Available<'static>>,
    kept_disjunction_hashes: Vec<(u64, usize)>,
}

/// Erase the lifetime of an empty vector through in-place collection. No
/// reference is converted or extended. The source and destination elements
/// differ only in lifetime.
fn emptied<T, U>(mut rows: Vec<T>) -> Vec<U> {
    rows.clear();
    rows.into_iter()
        .map(|_| unreachable!("cleared rows"))
        .collect()
}

/// What one arrival knows that the join does not, in the join's scope.
pub(super) fn describe(
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &MachineTables,
    graph: &Graph,
    dom_index: &DominanceRowIndex,
    dominating_rows: &[(KnowledgeId, bool)],
    context: &PropositionContext,
    join: &terminal_psi::Block,
    dominating_bindings: Option<&Graph>,
    binding_scope: Option<&Graph>,
    arguments: &[ValueId],
    snapshot_bindings: Vec<Proposition>,
    entry_reads: &[ValueId],
    bounds: Vec<Proposition>,
    scratch: &mut DescriptionScratch,
) -> Checked<Proposition> {
    let rename_error = |detail| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Block(join.id),
            detail,
        )
    };
    let in_binding_scope = |proposition: &Proposition| {
        in_scope(
            lowered,
            tables,
            binding_scope,
            join.id,
            entry_reads,
            proposition,
        )
    };
    let in_scope = |proposition: &Proposition| {
        in_scope(
            lowered,
            tables,
            dominating_bindings,
            join.id,
            entry_reads,
            proposition,
        )
    };
    let mut available = std::mem::take(&mut scratch.available);
    available.reserve(dominating_rows.len());
    for &(row_id, path) in dominating_rows {
        let row = tables
            .knowledge
            .get(row_id)
            .expect("decoded dominating row");
        let fact = row.proposition;
        let proposition = &dom_index.decoded_fact(fact).proposition;
        // Even a structural read records every explicit ValueId visited by
        // any_value_id. Only use this sorted set for occurrence queries.
        // The full proposition still goes through in_scope for place checks.
        let (inputs, _) = tables
            .propositions
            .value_inputs(fact)
            .ok_or_else(|| rename_error("a dominating fact has no value input record"))?;
        let inv_block = match row.available_from {
            ProgramPoint::BlockEntry(block) => Some(block),
            ProgramPoint::AfterOperation(_)
            | ProgramPoint::Edge(_)
            | ProgramPoint::BeforeCleanup { .. }
            | ProgramPoint::AfterCleanup { .. } => None,
        };
        available.push((
            row.justification,
            proposition,
            path,
            inputs,
            fact,
            inv_block,
        ));
    }
    // Operation equations name immutable scalar results, including computed
    // integers. Storage-read equations come from the write log, so expanding
    // one preserves its exact reaching version. The final scope projection
    // still rejects branch-local values that cannot be restated at this join.
    // Other carriers retain only what a formal's storage held at entry.
    let entry_content = |term: &ScalarTerm| {
        matches!(term, ScalarTerm::Value { id, .. }
        if matches!(
            tables.values.get(*id).map(|row| row.origin),
            Some(ValueOrigin::StorageContent { after: None, .. })
                if available_value(lowered, tables, dominating_bindings, join.id, *id)
        ))
    };
    // Keep an in-scope read under its own name when expanding its definition
    // would name an out-of-scope value or reread storage at the arrival.
    // A saved scalar remains valid even if the borrowed input can change.
    let visible_as_itself = |subject: &ScalarTerm, proposition: &Proposition| {
        matches!(subject, ScalarTerm::Value { id, .. }
            if available_value(lowered, tables, dominating_bindings, join.id, *id))
            && (!in_scope(proposition)
                || matches!(
                    proposition,
                    Proposition::Equal(_, ScalarTerm::StructuralRead { .. })
                ))
    };
    // A callee's guarantee `result == expression` defines the call's result
    // just as an operation's equation defines its own. `a >= 0 && a < 200`
    // over a domain's comparison machines lowers to calls in different
    // blocks, and the join can only restate their results through these
    // equations. A result the join can still name stays under its own name,
    // so later proofs keep citing the facts already stated about it. Every
    // arrival still proves the predicate built from them.
    let call_result_equation = |justification: &Justification, proposition: &Proposition| {
        matches!(justification, Justification::CalleeGuarantee { .. })
            && matches!(proposition, Proposition::Equal(ScalarTerm::Value { id, .. }, _)
                if matches!(
                    tables.values.get(*id).map(|row| row.origin),
                    Some(ValueOrigin::Operation(_))
                ) && !available_value(lowered, tables, dominating_bindings, join.id, *id))
    };
    let mut equations = std::mem::take(&mut scratch.equations);
    equations.clear();
    equations.extend(available
        .iter()
        .copied()
        .filter(|&(justification, proposition, _, _, _, _)| {
            (matches!(justification, Justification::OperationSemantics(_))
                || call_result_equation(&justification, proposition))
                && matches!(
                    proposition,
                    Proposition::Equal(subject @ ScalarTerm::Value { .. }, definition)
                        if (matches!(subject.scalar_type(), ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) | ScalarType::Integer(_))
                            || matches!(definition, ScalarTerm::IeeeFloatLiteral(_))
                            // A float read back from storage is the stored
                            // value's exact bits, so it may take that name.
                            || matches!(
                                (subject.scalar_type(), definition),
                                (ScalarType::IeeeFloat(_), ScalarTerm::Value { .. })
                            )
                            || entry_content(definition))
                            && !visible_as_itself(subject, proposition)
                )
        })
        .map(|(_, proposition, _, _, _, _)| proposition));
    let mut defined_values = std::mem::take(&mut scratch.defined_values);
    defined_values.clear();
    defined_values.extend(equations.iter().filter_map(|equation| match equation {
        Proposition::Equal(ScalarTerm::Value { id, .. }, _) => Some(*id),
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
    }));
    if defined_values.len() > 1 {
        if !defined_values.is_sorted() {
            defined_values.sort_unstable();
        }
        defined_values.dedup();
    }
    // What this edge fixes: a value it knows equal to a literal and that no
    // operation defines, which is a preceding join's result under the guard
    // that chose this edge. A fact that names such a value says more here
    // than it does at the join, where the value is free again.
    let mut fixed = std::mem::take(&mut scratch.fixed);
    fixed.clear();
    fixed.extend(
        available
            .iter()
            .copied()
            .filter(|&(justification, proposition, path, _, _, _)| {
                path && !matches!(justification, Justification::OperationSemantics(_))
                    && matches!(
                        proposition,
                        Proposition::Equal(
                            ScalarTerm::Value { id, .. },
                            ScalarTerm::Integer { .. } | ScalarTerm::Boolean(_)
                        ) if defined_values.binary_search(id).is_err()
                    )
            })
            .map(|(_, proposition, _, _, _, _)| proposition),
    );
    let operation_equations = equations.len();
    // A checked block predicate can also relate an earlier parameter to its
    // argument. These conjuncts extend transport after the operation roster
    // above has identified true definitions: an edge fixing a join result to
    // a literal must remain a path selection, not become its definition.
    // Operation equations keep priority, and alternatives are never flattened.
    // Keep an already visible value as itself. The guard and the next call
    // use the current head parameter, even when an earlier arrival proved
    // an equality between that parameter and an incoming expression.
    let mut pending = std::mem::take(&mut scratch.pending);
    pending.clear();
    pending.extend(
        available
            .iter()
            .filter(|(justification, _, _, _, _, _)| {
                matches!(justification, Justification::BlockInvariant { .. })
            })
            .map(|&(_, proposition, _, _, _, _)| proposition),
    );
    while let Some(proposition) = pending.pop() {
        match proposition {
            Proposition::Conjunction(parts) => pending.extend(parts.iter().rev()),
            Proposition::Equal(subject @ ScalarTerm::Value { id: value, .. }, definition)
                if (dominating_bindings.is_none()
                    || !available_value(lowered, tables, dominating_bindings, join.id, *value))
                    && (matches!(
                        subject.scalar_type(),
                        ScalarType::UnsizedBoolean
                            | ScalarType::BooleanBits(_)
                            | ScalarType::Integer(_)
                    ) || entry_content(definition)) =>
            {
                equations.push(proposition)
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
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
        }
    }
    // Every candidate on this arrival sees the same ordered definitions. A
    // path fixing a preceding result has its own roster and its own scope.
    let ordinary = OnceCell::new();
    let definitions = || {
        ordinary
            .get_or_init(|| CheckedValueEquations::check(context, equations.iter().copied()).ok())
    };
    let with_fixed = OnceCell::new();
    let fixed_definitions = || {
        with_fixed.get_or_init(|| {
            CheckedValueEquations::check(
                context,
                equations[..operation_equations]
                    .iter()
                    .chain(&fixed)
                    .chain(&equations[operation_equations..])
                    .copied(),
            )
            .ok()
        })
    };
    let mut fixed_values = std::mem::take(&mut scratch.fixed_values);
    fixed_values.clear();
    fixed_values.extend(fixed.iter().filter_map(|equation| match equation {
        Proposition::Equal(ScalarTerm::Value { id, .. }, _) => Some(*id),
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
    }));
    if fixed_values.len() > 1 {
        if !fixed_values.is_sorted() {
            fixed_values.sort_unstable();
        }
        fixed_values.dedup();
    }
    let names_fixed = |inputs: &[ValueId]| {
        fixed_values
            .iter()
            .any(|value| inputs.binary_search(value).is_ok())
    };
    let hash_builder = arena::BuildIndexHasher;
    // Top-level conjuncts that already dominate this join (`!path`) do not need
    // to be re-stated when denoting a dominating block invariant under `fixed`.
    let mut parts = bounds;
    parts.retain(|part| *part != Proposition::Falsehood && in_scope(part));
    let mut renaming = std::mem::take(&mut scratch.renaming);
    let arguments_to_parameters = arguments
        .iter()
        .copied()
        .zip(join.parameters.iter().map(|parameter| parameter.id));
    let snapshots = snapshot_bindings.iter().filter_map(|binding| {
        if let Proposition::Equal(
            ScalarTerm::Value { id: snapshot, .. },
            ScalarTerm::Value { id: actual, .. },
        ) = binding
        {
            Some((*actual, *snapshot))
        } else {
            None
        }
    });
    renaming
        .reset(
            tables.values.len(),
            arguments_to_parameters.chain(snapshots),
        )
        .map_err(rename_error)?;
    let scalar_bindings = join
        .parameters
        .iter()
        .zip(arguments)
        .filter(|(parameter, _)| !matches!(parameter.scalar_type, ScalarType::Callable(_)))
        .map(|(parameter, argument)| {
            Proposition::Equal(
                ScalarTerm::value(parameter.id, parameter.scalar_type),
                ScalarTerm::value(*argument, parameter.scalar_type),
            )
        });
    let acyclic = !graph.in_cycle(join.id)?;
    let non_loop_head = !graph.predecessors(join.id)?.iter().any(|&pred| {
        graph
            .dominates(
                ProgramPoint::BlockEntry(join.id),
                ProgramPoint::BlockEntry(pred),
            )
            .unwrap_or(false)
    });
    let boolean_join = non_loop_head
        && join.parameters.len() == 1
        && matches!(join.parameters[0].scalar_type, ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_))
        && join.structural_parameters.is_empty()
        && snapshot_bindings.is_empty()
        && entry_reads.is_empty()
        && !fixed_values.is_empty()
        // Forwarded results must carry alternatives across an outer merge
        // where the guard that selected this arrival may no longer dominate.
        && !dom_index.forwards_out_of_scope(lowered, graph, tables, join.id, join.parameters[0].id);
    let mut direct_boolean_binding = false;
    let mut visible_argument = false;
    for binding in scalar_bindings.chain(snapshot_bindings) {
        // A dominating argument keeps its exact identity even if substituting
        // definitions would expand the arithmetic. Later proofs can cite its
        // operation equation. An out-of-scope identity is filtered below.
        if let Some(definitions) = definitions().as_ref()
            && let Ok(defined) = definitions.substitute(&binding)
            && defined != binding
        {
            if in_binding_scope(&defined) {
                direct_boolean_binding |= boolean_join;
                parts.push(defined);
            }
            // A cyclic parameter is rebound. Its expanded arrival describes
            // that iteration; the incoming identity must not shadow it when
            // checking arithmetic on the next visit to a ranked head.
            if !acyclic {
                continue;
            }
        }
        if in_binding_scope(&binding) {
            direct_boolean_binding |= boolean_join;
            visible_argument = boolean_join && in_scope(&binding);
            // A short-circuit stop edge passes its deciding guard as the
            // argument. Renaming the path fact below yields result == literal.
            // Keep guard == literal alongside it so the two arms test the
            // same guard, instead of stating two equations for the result.
            if visible_argument
                && let Some(guard) = fixed.iter().copied().find(|guard| {
                    matches!(guard, Proposition::Equal(ScalarTerm::Value { id, .. }, ScalarTerm::Boolean(_)) if *id == arguments[0])
                })
            {
                parts.push(guard.clone());
            } else {
                parts.push(binding);
            }
        }
    }
    {
        let value_scope_table = &mut scratch.scope;
        value_scope_table.clear();
        let mut in_scope_fast = |proposition: &Proposition| {
            in_scope_indexed(
                lowered,
                tables,
                dominating_bindings,
                join.id,
                entry_reads,
                proposition,
                value_scope_table,
            )
        };
        // The binding and visible guard connect this result to a dominating
        // Boolean choice. Restating it by either renaming or denotation copies
        // the whole chain. Keep choices exposing other facts (e.g. integer
        // alternatives needed beyond a field read) and all path-local facts.
        let visible_guards = direct_boolean_binding
            && fixed.iter().all(|guard| {
                matches!(guard, Proposition::Equal(_, ScalarTerm::Boolean(_)))
                    && in_scope_fast(guard)
            });
        let visible_choice = |part: &Proposition| {
            let Proposition::Disjunction(arms) = part else {
                return false;
            };
            visible_guards
                && (case_guarded_boolean(arms, &fixed_values, tables)
                    || part.any_value_id(|value| {
                        fixed_values.binary_search(&value).is_err()
                            && tables.values.get(value).is_some_and(|row| {
                                matches!(
                                    row.scalar_type,
                                    ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_)
                                ) && matches!(row.origin, ValueOrigin::BlockParameter { .. })
                            })
                            && available_value(lowered, tables, dominating_bindings, join.id, value)
                    }))
        };
        let has_dominating_bool_value = |prop: &Proposition| {
            prop.any_value_id(|value| {
                tables.values.get(value).is_some_and(|row| {
                    matches!(
                        row.scalar_type,
                        ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_)
                    )
                }) && available_value(lowered, tables, dominating_bindings, join.id, value)
            })
        };
        let dominating_boolean_arg = non_loop_head
            && join.parameters.len() == 1
            && matches!(
                join.parameters[0].scalar_type,
                ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_)
            )
            && arguments.first().is_some_and(|&arg| {
                available_value(lowered, tables, dominating_bindings, join.id, arg)
            });
        let is_chained_bool_disjunction = |part: &Proposition| {
            let Proposition::Disjunction(arms) = part else {
                return false;
            };
            let Some(&arg) = arguments.first() else {
                return false;
            };
            arms.iter().any(|arm| match arm {
                Proposition::Disjunction(_) => true,
                Proposition::Conjunction(conjuncts) => conjuncts
                    .iter()
                    .any(|item| matches!(item, Proposition::Disjunction(_))),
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
            }) || part.any_value_id(|value| {
                value != arg
                    && tables.values.get(value).is_some_and(|row| {
                        matches!(
                            row.scalar_type,
                            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_)
                        ) && matches!(row.origin, ValueOrigin::BlockParameter { .. })
                    })
                    && available_value(lowered, tables, dominating_bindings, join.id, value)
            })
        };
        for &(justification, proposition, path, inputs, _, inv_block) in &available {
            let inv_dominates_uses = non_loop_head
                && !path
                && matches!(justification, Justification::BlockInvariant { .. })
                && inv_block.is_some_and(|def_block| {
                    join.parameters.iter().all(|param| {
                        !dom_index
                            .forwards_out_of_scope(lowered, graph, tables, def_block, param.id)
                    })
                });
            let inv_block_ref =
                inv_block.and_then(|blk| lowered.blocks.get(super::scope::block_position(blk)));
            let inv_is_bool_join = inv_block_ref.is_some_and(|b| {
                b.parameters.len() == 1
                    && matches!(
                        b.parameters[0].scalar_type,
                        ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_)
                    )
            });
            let arg_is_inv_param = inv_block_ref.is_some_and(|b| {
                b.parameters
                    .iter()
                    .any(|param| arguments.contains(&param.id))
            });
            let skip_inv_disjunction = |part: &Proposition| {
                dominating_boolean_arg
                    && inv_is_bool_join
                    && matches!(part, Proposition::Disjunction(_))
                    && (!arg_is_inv_param
                        || (inv_dominates_uses && is_chained_bool_disjunction(part)))
            };
            let preserve_choice = !path
                && matches!(justification, Justification::BlockInvariant { .. })
                && ((visible_argument && visible_guards)
                    || (dominating_boolean_arg && inv_is_bool_join));
            if preserve_choice
                && renaming.hits(inputs)
                && (visible_choice(proposition) || skip_inv_disjunction(proposition))
            {
                continue;
            }
            // A dominating fact about an argument is not yet a fact about the
            // destination's fresh parameter. Carry its exact renaming even when
            // the original fact dominates this join (including read premises
            // supplied by operation semantics). Every arrival still proves the
            // inferred predicate; no storage observation is re-read here.
            let mut renamed_pushed = false;
            let mut renamed_out_of_scope = None;
            if !path && matches!(proposition, Proposition::Conjunction(_)) {
                if renaming.hits(inputs) {
                    pending.push(proposition);
                    while let Some(part) = pending.pop() {
                        if let Proposition::Conjunction(conjuncts) = part {
                            pending.extend(conjuncts.iter().rev());
                            continue;
                        }
                        if !renaming.mentions_change(part)
                            || (preserve_choice
                                && (visible_choice(part) || skip_inv_disjunction(part)))
                        {
                            continue;
                        }
                        let renamed = renaming.remap(part.clone()).map_err(rename_error)?;
                        if renamed != *part && in_scope_fast(&renamed) {
                            parts.push(renamed);
                            renamed_pushed = true;
                        }
                    }
                }
            } else if let Some(stated) =
                rename_if_changed(proposition, inputs, &renaming).map_err(rename_error)?
            {
                if in_scope_fast(&stated) {
                    parts.push(stated);
                    renamed_pushed = true;
                } else {
                    renamed_out_of_scope = Some(stated);
                }
            }
            if matches!(justification, Justification::OperationSemantics(_)) {
                continue;
            }
            if !path {
                // Known at the join too, so it is restated only for what this
                // edge adds to it: denote only top-level conjuncts that name a
                // value fixed on this edge, and drop output conjuncts that
                // already dominate this join.
                if matches!(justification, Justification::BlockInvariant { .. })
                    && names_fixed(inputs)
                    && let Some(definitions) = fixed_definitions().as_ref()
                {
                    pending.push(proposition);
                    while let Some(part) = pending.pop() {
                        if let Proposition::Conjunction(conjuncts) = part {
                            pending.extend(conjuncts.iter().rev());
                            continue;
                        }
                        if !part.any_value_id(|value| fixed_values.binary_search(&value).is_ok()) {
                            continue;
                        }
                        if visible_choice(part) {
                            continue;
                        }
                        if let Ok(denotation) = definitions.denotation(part)
                            && denotation != *part
                        {
                            // When re-denoting a dominating `BlockInvariant` disjunction under
                            // `fixed_values`, retain the denoted form only when it eliminates the
                            // disjunction (collapses to a non-disjunctive fact) or strictly
                            // simplifies arms (fewer arms, or drops a fixed value out of the
                            // disjunction while not growing arm count); otherwise the dominating
                            // `BlockInvariant` is already in scope at the join.
                            if let Proposition::Disjunction(original_arms) = part {
                                let mut pieces = vec![&denotation];
                                while let Some(piece) = pieces.pop() {
                                    match piece {
                                        Proposition::Conjunction(conjuncts) => {
                                            pieces.extend(conjuncts.iter().rev());
                                        }
                                        Proposition::Disjunction(denoted_arms) => {
                                            let mentions_dominating_bool =
                                                has_dominating_bool_value(piece);
                                            let inv_param_fixed = inv_block.is_some_and(|blk| {
                                                lowered
                                                    .blocks
                                                    .get(super::scope::block_position(blk))
                                                    .is_some_and(|b| {
                                                        b.parameters.iter().any(|param| {
                                                            fixed_values
                                                                .binary_search(&param.id)
                                                                .is_ok()
                                                        })
                                                    })
                                            });
                                            let keep_piece = if mentions_dominating_bool
                                                && (inv_dominates_uses || !inv_param_fixed)
                                            {
                                                false
                                            } else {
                                                denoted_arms.len() < original_arms.len()
                                                    || (denoted_arms.len() == original_arms.len()
                                                        && !mentions_dominating_bool
                                                        && !piece.any_value_id(|value| {
                                                            fixed_values
                                                                .binary_search(&value)
                                                                .is_ok()
                                                        }))
                                            };
                                            if keep_piece {
                                                let piece = rename(piece.clone(), |value| {
                                                    renaming.target(value)
                                                })
                                                .map_err(rename_error)?;
                                                parts.push(project(piece, &mut |atom| {
                                                    in_scope_fast(&atom).then_some(atom)
                                                }));
                                            }
                                        }
                                        other @ (Proposition::Truth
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
                                        | Proposition::ScalarIeeeFloatComparison {
                                            ..
                                        }
                                        | Proposition::StructuralCaseMembership {
                                            ..
                                        }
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
                                        | Proposition::ModelSpecificWritten { .. }) => {
                                            let piece = rename(other.clone(), |value| {
                                                renaming.target(value)
                                            })
                                            .map_err(rename_error)?;
                                            parts.push(project(piece, &mut |atom| {
                                                in_scope_fast(&atom).then_some(atom)
                                            }));
                                        }
                                    }
                                }
                            } else {
                                let denotation = rename(denotation, |value| renaming.target(value))
                                    .map_err(rename_error)?;
                                parts.push(project(denotation, &mut |atom| {
                                    in_scope_fast(&atom).then_some(atom)
                                }));
                            }
                        }
                    }
                }
                continue;
            }
            // Keep a predicate that already crosses under the exact argument
            // substitution. Expanding its Boolean equalities into cases would
            // discard the reusable form the preceding join established.
            if renamed_pushed {
                continue;
            }
            if renamed_out_of_scope.is_none() && in_scope_fast(proposition) {
                parts.push(proposition.clone());
                continue;
            }
            let denotation = definitions()
                .as_ref()
                .and_then(|definitions| definitions.denotation(proposition).ok())
                .map(|expanded| rename(expanded, |value| renaming.target(value)))
                .transpose()
                .map_err(rename_error)?;
            // A preceding join's result becomes this join's formal on this
            // exact edge. Its predicate follows that identity too, rather than
            // being discarded for naming the preceding result.
            let denotation = match denotation.or(renamed_out_of_scope) {
                Some(stated) => stated,
                None => rename(proposition.clone(), |value| renaming.target(value))
                    .map_err(rename_error)?,
            };
            parts.push(project(denotation, &mut |atom| {
                in_scope_fast(&atom).then_some(atom)
            }));
        }
    }
    // A branch this edge follows decides a Boolean that a callee returned.
    // The callee's guarantee states what that result implies, so the edge
    // also knows the conclusion. The result itself may not cross the join,
    // but the conclusion can once its operands are restated in scope.
    let mut imp_scope_table: Vec<u8> = Vec::new();
    let mut available_by_hash: Option<Vec<(u64, &Proposition)>> = None;
    let mut decided_booleans = None;
    for &(justification, proposition, path, _, _, _) in &available {
        if !path {
            continue;
        }
        let conclusion = match proposition {
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                if in_scope_indexed(
                    lowered,
                    tables,
                    dominating_bindings,
                    join.id,
                    entry_reads,
                    proposition,
                    &mut imp_scope_table,
                ) {
                    continue;
                }
                let index = available_by_hash.get_or_insert_with(|| {
                    use std::hash::BuildHasher;
                    let mut rows: Vec<(u64, &Proposition)> = Vec::with_capacity(available.len());
                    for &(_, known, _, _, _, _) in &available {
                        rows.push((hash_builder.hash_one(known), known));
                    }
                    rows.sort_unstable_by_key(|&(hash, _)| hash);
                    rows
                });
                let premise_hash = {
                    use std::hash::BuildHasher;
                    hash_builder.hash_one(premise.as_ref())
                };
                let start = index.partition_point(|&(hash, _)| hash < premise_hash);
                let found = index[start..]
                    .iter()
                    .take_while(|&&(hash, _)| hash == premise_hash)
                    .any(|&(_, known)| known == premise.as_ref());
                if !found {
                    continue;
                }
                (**conclusion).clone()
            }
            // A guarantee may instead equate the result with a comparison.
            // The decided literal then states that comparison's outcome.
            Proposition::Equal(
                ScalarTerm::Value {
                    id: result_id,
                    scalar_type: result_scalar_type,
                },
                meaning,
            ) if result_scalar_type.is_boolean()
                && matches!(justification, Justification::CalleeGuarantee { .. }) =>
            {
                if in_scope_indexed(
                    lowered,
                    tables,
                    dominating_bindings,
                    join.id,
                    entry_reads,
                    proposition,
                    &mut imp_scope_table,
                ) {
                    continue;
                }
                let bools = decided_booleans.get_or_insert_with(|| {
                    let mut rows = Vec::new();
                    for &(_, known, _, _, _, _) in &available {
                        if let Proposition::Equal(
                            ScalarTerm::Value {
                                id: subject_id,
                                scalar_type,
                            },
                            literal @ ScalarTerm::Boolean(_),
                        ) = known
                            && scalar_type.is_boolean()
                        {
                            rows.push(((*subject_id, *scalar_type), literal));
                        }
                    }
                    // Preserve the first decision for each typed subject.
                    rows.sort_by_key(|&(subject, _)| subject);
                    rows.dedup_by_key(|(subject, _)| *subject);
                    rows
                });
                let Some(decided) = bools
                    .binary_search_by_key(&(*result_id, *result_scalar_type), |&(subject, _)| {
                        subject
                    })
                    .ok()
                    .map(|position| bools[position].1)
                else {
                    continue;
                };
                Proposition::Equal(meaning.clone(), decided.clone())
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
            | Proposition::ModelSpecificWritten { .. } => continue,
        };
        let denotation = definitions()
            .as_ref()
            .and_then(|definitions| definitions.denotation(&conclusion).ok())
            .unwrap_or(conclusion);
        let denotation =
            rename(denotation, |value| renaming.target(value)).map_err(rename_error)?;
        parts.push(project(denotation, &mut |atom| {
            in_scope_indexed(
                lowered,
                tables,
                dominating_bindings,
                join.id,
                entry_reads,
                &atom,
                &mut imp_scope_table,
            )
            .then_some(atom)
        }));
    }
    // A part outside the scope is left out: that weakens the disjunct, never
    // strengthens it. A fact of this edge that denotes `Falsehood` says the
    // arrival is impossible (state_contracts.md, "Unreachable branches"), so
    // the join describes the other arrivals alone: after
    // `false && bump(@mutable counter)` it is the arrival that skipped `bump`.
    // This edge's own arrival obligation must then prove that description
    // from the same contradiction, or the whole predicate is discarded.
    // Flatten top-level conjunctions once, checking for `Falsehood` before any
    // budget trimming so unreachable arrivals still collapse to `Falsehood`.
    let mut common = Vec::new();
    let mut disjunctions = Vec::new();
    let stack = &mut scratch.stack;
    stack.clear();
    for part in parts {
        stack.push(part);
        while let Some(mut fact) = stack.pop() {
            match &mut fact {
                Proposition::Falsehood => return Ok(Proposition::Falsehood),
                Proposition::Truth => {}
                Proposition::Conjunction(conjuncts) => {
                    stack.extend(std::mem::take(conjuncts).into_iter().rev());
                }
                Proposition::Disjunction(_) => disjunctions.push(fact),
                Proposition::Atom(_)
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
                | Proposition::ModelSpecificWritten { .. } => common.push(fact),
            }
        }
    }
    if !disjunctions.is_empty() {
        let mut known_literals = LiteralEqualities::default();
        for fact in &common {
            known_literals.record(fact);
        }
        for &(_, fact, path, _, _, _) in &available {
            if !path {
                known_literals.record(fact);
            }
        }
        // Fixpoint simplification: prune disjunction arms that directly contradict
        // known literal equalities on this edge, and flatten any disjunction that
        // collapses to a single surviving arm back into `common` (exposing any
        // further literal equalities or nested disjunctions it carried).
        let mut progress = true;
        while progress && !disjunctions.is_empty() {
            progress = false;
            let current = std::mem::take(&mut disjunctions);
            for choice in current {
                match prune_disjunction_with_literals(choice, &known_literals) {
                    Proposition::Falsehood => return Ok(Proposition::Falsehood),
                    Proposition::Truth => {
                        progress = true;
                    }
                    still_disjunction @ Proposition::Disjunction(_) => {
                        disjunctions.push(still_disjunction);
                    }
                    collapsed @ Proposition::Conjunction(_)
                    | collapsed @ Proposition::Atom(_)
                    | collapsed @ Proposition::CpuSupports(_)
                    | collapsed @ Proposition::Equal(..)
                    | collapsed @ Proposition::LessThan(..)
                    | collapsed @ Proposition::LessOrEqual(..)
                    | collapsed @ Proposition::IntegerMathEqual(..)
                    | collapsed @ Proposition::IntegerMathLessThan(..)
                    | collapsed @ Proposition::IntegerMathLessOrEqual(..)
                    | collapsed @ Proposition::IeeeFloatComparison { .. }
                    | collapsed @ Proposition::ScalarIeeeFloatComparison { .. }
                    | collapsed @ Proposition::StructuralCaseMembership { .. }
                    | collapsed @ Proposition::Implication { .. }
                    | collapsed @ Proposition::ContentConservation(_)
                    | collapsed @ Proposition::FloatIntegerConversion(_)
                    | collapsed @ Proposition::IeeeFloatIntegerExact { .. }
                    | collapsed @ Proposition::IntegerIeeeFloatExact { .. }
                    | collapsed @ Proposition::DeclarationIdentity(_)
                    | collapsed @ Proposition::IsMere(_)
                    | collapsed @ Proposition::Squash(_)
                    | collapsed @ Proposition::Boxed(_)
                    | collapsed @ Proposition::Universal { .. }
                    | collapsed @ Proposition::PortWritten { .. }
                    | collapsed @ Proposition::ModelSpecificWritten { .. } => {
                        progress = true;
                        stack.push(collapsed);
                        while let Some(mut fact) = stack.pop() {
                            match &mut fact {
                                Proposition::Falsehood => return Ok(Proposition::Falsehood),
                                Proposition::Truth => {}
                                Proposition::Conjunction(conjuncts) => {
                                    stack.extend(std::mem::take(conjuncts).into_iter().rev());
                                }
                                Proposition::Disjunction(_) => disjunctions.push(fact),
                                Proposition::Atom(_)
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
                                | Proposition::ModelSpecificWritten { .. } => {
                                    known_literals.record(&fact);
                                    common.push(fact);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    let dominating_conjuncts = OnceCell::new();
    let mut already_dominates = |fact: &Proposition| -> bool {
        use std::hash::BuildHasher;
        let entries = dominating_conjuncts.get_or_init(|| {
            let mut entries = std::mem::take(&mut scratch.entries);
            let stack = &mut pending;
            for &(_, proposition, path, _, fact, _) in &available {
                if path {
                    continue;
                }
                let conjunct_hashes = &dom_index.decoded_fact(fact).conjunct_hashes;
                match conjunct_hashes.get_or_init(|| ConjunctHashes::of(proposition, stack)) {
                    ConjunctHashes::Single(hash) => entries.push((*hash, proposition)),
                    ConjunctHashes::Many(hashes) => {
                        let mut hash_index = 0usize;
                        stack.push(proposition);
                        while let Some(part) = stack.pop() {
                            if let Proposition::Conjunction(conjuncts) = part {
                                stack.extend(conjuncts.iter().rev());
                            } else {
                                entries.push((hashes[hash_index], part));
                                hash_index += 1;
                            }
                        }
                        debug_assert_eq!(hash_index, hashes.len());
                    }
                }
            }
            entries.sort_unstable_by_key(|&(hash, _)| hash);
            entries
        });
        let hash = hash_builder.hash_one(fact);
        let start = entries.partition_point(|&(entry_hash, _)| entry_hash < hash);
        entries[start..]
            .iter()
            .take_while(|&&(entry_hash, _)| entry_hash == hash)
            .any(|&(_, existing)| existing == fact)
    };
    if dominating_bindings.is_some() && !common.is_empty() {
        common.retain(|fact| !already_dominates(fact));
    }
    if common.len() > 1 {
        if !common.is_sorted() {
            common.sort_unstable();
        }
        common.dedup();
    }
    // Charge two sentinel nodes for the outer `Conjunction` wrapper(s), then
    // keep all fitting non-disjunction facts before considering disjunctions.
    // Checking the remaining node budget before hashing or deduplicating a
    // disjunction avoids spending O(N log N) comparisons and full-tree hashes
    // on oversized disjunctions that would be dropped anyway.
    let mut budget = proof_admission::PredicateBudget::default();
    let mut kept = if budget.proposition(&Proposition::Truth, 0).is_ok()
        && budget.proposition(&Proposition::Truth, 0).is_ok()
    {
        let mut all_common_fit = !common.is_empty();
        if all_common_fit {
            let mut trial = budget;
            for part in &common {
                if trial.proposition(part, 0).is_err() {
                    all_common_fit = false;
                    break;
                }
            }
            if all_common_fit {
                budget = trial;
            }
        }
        let mut selected = if all_common_fit {
            common
        } else {
            let mut fit_common = Vec::new();
            for part in common {
                let mut trial = budget;
                if trial.proposition(&part, 0).is_ok() {
                    budget = trial;
                    fit_common.push(part);
                }
            }
            fit_common
        };
        let kept_disjunction_hashes = &mut scratch.kept_disjunction_hashes;
        kept_disjunction_hashes.clear();
        for choice in disjunctions {
            let mut trial = budget;
            if trial.proposition(&choice, 0).is_err() {
                continue;
            }
            if dominating_bindings.is_some()
                && let Proposition::Disjunction(arms) = &choice
                && arms.iter().any(&mut already_dominates)
            {
                continue;
            }
            if dominating_bindings.is_some() && already_dominates(&choice) {
                continue;
            }
            let choice_hash = {
                use std::hash::BuildHasher;
                hash_builder.hash_one(&choice)
            };
            let duplicate = kept_disjunction_hashes
                .iter()
                .any(|&(hash, index)| hash == choice_hash && selected[index] == choice);
            if duplicate {
                continue;
            }
            budget = trial;
            kept_disjunction_hashes.push((choice_hash, selected.len()));
            selected.push(choice);
        }
        selected
    } else {
        Vec::new()
    };
    scratch.available = emptied(available);
    scratch.equations = emptied(equations);
    scratch.fixed = emptied(fixed);
    scratch.pending = emptied(pending);
    if let Some(entries) = dominating_conjuncts.into_inner() {
        scratch.entries = emptied(entries);
    }
    scratch.defined_values = defined_values;
    scratch.fixed_values = fixed_values;
    scratch.renaming = renaming;
    // Parts are already flat, non-unit and distinct. Each passed the
    // individual budget at depth zero. Check the extra conjunction level
    // before sorting so the same last arrivals lose priority on overflow.
    if kept.len() > 1 {
        let mut combined = proof_admission::PredicateBudget::default();
        combined.step(0).expect("fresh predicate budget");
        if let Some(first_excess) = kept
            .iter()
            .position(|part| combined.proposition(part, 1).is_err())
        {
            kept.truncate(first_excess.max(1));
        }
    }
    if kept.len() < 2 {
        return Ok(kept.pop().unwrap_or(Proposition::Truth));
    }
    if !kept.is_sorted() {
        kept.sort_unstable();
    }
    Ok(Proposition::Conjunction(kept))
}

/// Exact literal equalities known on one arrival edge, indexed by `(ValueId, ScalarType)`.
/// Conflicting literals for the same value and type mark the entry `None` so pruning
/// never assumes an unproved choice.
#[derive(Default)]
struct LiteralEqualities {
    booleans: Vec<((ValueId, ScalarType), Option<bool>)>,
    integers: Vec<(
        (ValueId, ScalarType),
        Option<semantic_vocabulary::IntegerValue>,
    )>,
}

fn extract_value_literal(proposition: &Proposition) -> Option<(ValueId, ScalarType, &ScalarTerm)> {
    let Proposition::Equal(left, right) = proposition else {
        return None;
    };
    if let ScalarTerm::Value { id, scalar_type } = left
        && matches!(right, ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. })
    {
        return Some((*id, *scalar_type, right));
    }
    if let ScalarTerm::Value { id, scalar_type } = right
        && matches!(left, ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. })
    {
        return Some((*id, *scalar_type, left));
    }
    None
}

impl LiteralEqualities {
    fn record(&mut self, proposition: &Proposition) {
        let Some((value_id, scalar_type, literal)) = extract_value_literal(proposition) else {
            return;
        };
        let key = (value_id, scalar_type);
        if let ScalarTerm::Boolean(flag) = literal {
            if let Some((_, existing)) = self.booleans.iter_mut().find(|(entry, _)| *entry == key) {
                if *existing != Some(*flag) {
                    *existing = None;
                }
            } else {
                self.booleans.push((key, Some(*flag)));
            }
        } else if let ScalarTerm::Integer {
            scalar_type: literal_type,
            value,
        } = literal
            && ScalarType::Integer(*literal_type) == scalar_type
        {
            if let Some((_, existing)) = self.integers.iter_mut().find(|(entry, _)| *entry == key) {
                if existing.as_ref() != Some(value) {
                    *existing = None;
                }
            } else {
                self.integers.push((key, Some(*value)));
            }
        }
    }

    fn contradicts(&self, proposition: &Proposition) -> bool {
        let Some((value_id, scalar_type, literal)) = extract_value_literal(proposition) else {
            return false;
        };
        let key = (value_id, scalar_type);
        if let ScalarTerm::Boolean(flag) = literal {
            return self
                .booleans
                .iter()
                .find(|(entry, _)| *entry == key)
                .is_some_and(|&(_, known)| known.is_some_and(|expected| expected != *flag));
        }
        if let ScalarTerm::Integer {
            scalar_type: literal_type,
            value,
        } = literal
            && ScalarType::Integer(*literal_type) == scalar_type
        {
            return self
                .integers
                .iter()
                .find(|(entry, _)| *entry == key)
                .is_some_and(|(_, known)| {
                    known.as_ref().is_some_and(|expected| expected != value)
                });
        }
        false
    }
}

/// Remove disjunction arms directly contradicted by known literal equalities on this edge,
/// and recursively simplify nested conjunctions and disjunctions. Every dropped arm
/// contradicts an exact `(ValueId, ScalarType)` literal equality already in force.
fn prune_disjunction_with_literals(
    mut proposition: Proposition,
    known: &LiteralEqualities,
) -> Proposition {
    if known.booleans.is_empty() && known.integers.is_empty() {
        return proposition;
    }
    match &mut proposition {
        Proposition::Disjunction(arms) => {
            let arms = std::mem::take(arms);
            let mut surviving = Vec::with_capacity(arms.len());
            let mut changed = false;
            for arm in arms {
                let simplified = prune_disjunction_with_literals(arm, known);
                match simplified {
                    Proposition::Falsehood => {
                        changed = true;
                    }
                    Proposition::Truth => return Proposition::Truth,
                    other @ Proposition::Atom(_)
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
                    | other @ Proposition::Conjunction(_)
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
                    | other @ Proposition::ModelSpecificWritten { .. } => surviving.push(other),
                }
            }
            if !changed {
                Proposition::Disjunction(surviving)
            } else {
                connective(surviving, false)
            }
        }
        Proposition::Conjunction(parts) => {
            let parts = std::mem::take(parts);
            let mut surviving = Vec::with_capacity(parts.len());
            let mut changed = false;
            for part in parts {
                let simplified = prune_disjunction_with_literals(part, known);
                match simplified {
                    Proposition::Falsehood => return Proposition::Falsehood,
                    Proposition::Truth => {
                        changed = true;
                    }
                    other @ Proposition::Atom(_)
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
                    | other @ Proposition::Conjunction(_)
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
                    | other @ Proposition::ModelSpecificWritten { .. } => surviving.push(other),
                }
            }
            if !changed {
                Proposition::Conjunction(surviving)
            } else {
                connective(surviving, true)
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
        | Proposition::ModelSpecificWritten { .. } => {
            if known.contradicts(&proposition) {
                Proposition::Falsehood
            } else {
                proposition
            }
        }
    }
}

#[cfg(test)]
mod dominance_row_index_tests {
    use super::*;
    use semantic_vocabulary::{ContractId, OperationId, ScalarQualificationSetId};
    use terminal_check_tables::edges::{Destination, EdgeRow};
    use terminal_check_tables::values::KnowledgeRow;
    use terminal_psi::{
        Block, MachineContract, Operation, OperationKind, OperationResult,
        RegisterTargetApplicability, TerminalMachine, Terminator, ValueDeclaration,
    };

    fn boolean_choices(source: &str) -> Vec<Vec<Proposition>> {
        let mut input = crate::test_pipeline::lower_entry_with_core(source);
        let checked =
            crate::discharge(&mut input, &mut crate::ProofSearchActivity::default()).unwrap();
        let machine = &input.module.machines[0];
        let result = checked.machines.get(machine.id).unwrap();
        assert!(
            result.weakened_joins.is_empty(),
            "{:?}",
            result.weakened_joins
        );
        assert!(result.verdicts.iter().all(|(_, verdict)| verdict.is_ok()));
        let tables = input.tables.machines.get(machine.id).unwrap();
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        let mut choices = Vec::new();
        for &target in graph.reverse_postorder().unwrap() {
            let join = crate::arrivals::block(machine, target).unwrap();
            if graph.incoming_edges(target).unwrap().len() < 2 || join.parameters.len() != 1 {
                continue;
            }
            let row = super::super::scope::predicate_row(tables, target).unwrap();
            let fact = tables.knowledge.get(row).unwrap().proposition;
            let mut predicate = tables.propositions.get(fact).unwrap();
            let Proposition::Disjunction(arms) = &mut predicate else {
                panic!("expected a Boolean choice at {target:?}: {predicate:?}");
            };
            choices.push(std::mem::take(arms));
        }
        choices
    }

    fn assert_flat(arms: &[Proposition]) {
        assert_eq!(arms.len(), 2);
        for arm in arms {
            assert!(
                matches!(arm, Proposition::Conjunction(parts)
                if parts.len() == 2 && parts.iter().all(|part| matches!(part, Proposition::Equal(..)))),
                "{arm:?}"
            );
        }
    }

    #[test]
    fn let_chain_keeps_only_guard_and_binding_after_intervening_operations() {
        let choices = boolean_choices(
            r#"
            machine entry(left: bool8, right: bool8, extra: bool8, count: u64) -> bool8 {
                let first: bool8 = left && right;
                let second: bool8 = first || extra;
                let third: bool8 = second && right;
                let ready: bool8 = count == 0u64;
                transition ready { true -> third, false -> false }
            }
        "#,
        );
        assert_eq!(choices.len(), 3, "{choices:?}");
        assert_flat(&choices[2]);
    }

    const MODE: &str = "data Mode [copy] { case Status; case Bench; case Qualify; }";

    #[test]
    fn status_guard_does_not_repeat_other_cases() {
        let choices = boolean_choices(&format!(
            "{MODE}{}",
            r#"
            machine entry(mode: Mode, matches_flag: bool8) -> bool8 {
                let status: bool8 = match mode {
                    Mode::Status -> true, Mode::Bench -> false, Mode::Qualify -> false
                };
                let selected: bool8 = status && matches_flag;
                !selected
            }
        "#
        ));
        assert_eq!(choices.len(), 2, "{choices:?}");
        assert_eq!(choices[0].len(), 3);
        assert_flat(&choices[1]);
    }

    #[test]
    fn forwarded_inner_boolean_carries_other_cases_to_outer_merge() {
        let choices = boolean_choices(&format!(
            "{MODE}{}",
            r#"
            machine entry(mode: Mode, enabled: bool8, matches_flag: bool8) -> bool8 {
                let selected: bool8 = match enabled {
                    true -> {
                        let status: bool8 = match mode {
                            Mode::Status -> true, Mode::Bench -> false, Mode::Qualify -> false
                        };
                        status && matches_flag
                    },
                    false -> false
                };
                !selected
            }
        "#
        ));
        assert_eq!(choices.len(), 3, "{choices:?}");
        let mut other_cases = Vec::new();
        for arm in &choices[0] {
            let Proposition::Conjunction(parts) = arm else {
                panic!("{arm:?}")
            };
            if parts
                .iter()
                .any(|part| matches!(part, Proposition::Equal(_, ScalarTerm::Boolean(false))))
            {
                other_cases.push(
                    parts
                        .iter()
                        .find(|part| {
                            matches!(part, Proposition::Equal(_, ScalarTerm::Boolean(true)))
                        })
                        .unwrap()
                        .clone(),
                );
            }
        }
        assert_eq!(other_cases.len(), 2);
        other_cases.sort_unstable();
        let expected = Proposition::Disjunction(other_cases);
        assert!(
            choices[1].iter().any(
                |arm| matches!(arm, Proposition::Conjunction(parts) if parts.contains(&expected))
            ),
            "{choices:?}"
        );
    }

    #[test]
    fn rename_structural_read_uses_explicit_values_and_preserves_the_place() {
        let source = ValueId::new(1).unwrap();
        let destination = ValueId::new(2).unwrap();
        let binding = |value| {
            Proposition::Equal(
                ScalarTerm::value(
                    value,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
                ScalarTerm::StructuralRead {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    path: Vec::new(),
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                },
            )
        };
        let mut tables = MachineTables::default();
        let original = binding(source);
        let fact = tables.propositions.intern_ref(&original);
        let (inputs, complete) = tables.propositions.value_inputs(fact).unwrap();
        assert!(!complete);
        let mut renaming = Renaming::default();
        let count = source.get().max(destination.get()) as usize;
        renaming.reset(count, [(source, destination)]).unwrap();
        assert_eq!(
            rename_if_changed(&original, inputs, &renaming).unwrap(),
            Some(binding(destination))
        );
        renaming.reset(count, [(destination, source)]).unwrap();
        assert_eq!(
            rename_if_changed(&original, inputs, &renaming).unwrap(),
            None
        );
    }

    #[test]
    fn dominance_row_index_appends_block_entry_rows_without_shifting_ops() {
        let machine_id = MachineId::new(1).unwrap();
        let block_1 = BlockId::new(1).unwrap();
        let block_2 = BlockId::new(2).unwrap();
        let op1 = OperationId::new(1).unwrap();
        let op2 = OperationId::new(2).unwrap();
        let edge_1 = EdgeId::new(1).unwrap();
        let edge_2 = EdgeId::new(2).unwrap();
        let value_1 = ValueId::new(1).unwrap();
        let value_2 = ValueId::new(2).unwrap();

        let make_const = |id: OperationId, val: ValueId| {
            Operation::unsuspended(
                id,
                OperationResult::Scalar(ValueDeclaration {
                    id: val,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    qualifications: ScalarQualificationSetId::ZERO,
                    secrecy: Default::default(),
                }),
                OperationKind::BooleanConstant { value: true },
            )
        };

        let mut block1 = Block::plain(
            block_1,
            Vec::new(),
            Terminator::Jump {
                edge: edge_1,
                target: block_2,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            },
        );
        block1.operations = vec![make_const(op1, value_1), make_const(op2, value_2)].into();

        let block2 = Block::plain(
            block_2,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: edge_2,
                cleanup_actions: Vec::new().into(),
            },
        );

        let machine = TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: machine_id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block_1,
            blocks: vec![block1, block2].into(),
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
        };

        let mut tables = MachineTables::default();
        let e1_check = tables.edges.push(EdgeRow {
            source: block_1,
            destination: Destination::Block(block_2),
            dispositions: Default::default(),
        });
        let e2_check = tables.edges.push(EdgeRow {
            source: block_2,
            destination: Destination::Return,
            dispositions: Default::default(),
        });
        assert_eq!(e1_check, edge_1);
        assert_eq!(e2_check, edge_2);
        let truth_fact = tables.propositions.intern(Proposition::Truth);
        let k_entry0 = tables.knowledge.push(KnowledgeRow {
            proposition: truth_fact,
            available_from: ProgramPoint::BlockEntry(block_1),
            justification: Justification::BlockInvariant { block: block_1 },
            premises: Vec::new(),
        });
        let k_op1 = tables.knowledge.push(KnowledgeRow {
            proposition: truth_fact,
            available_from: ProgramPoint::AfterOperation(op1),
            justification: Justification::BlockInvariant { block: block_1 },
            premises: Vec::new(),
        });
        let k_op2 = tables.knowledge.push(KnowledgeRow {
            proposition: truth_fact,
            available_from: ProgramPoint::AfterOperation(op2),
            justification: Justification::BlockInvariant { block: block_1 },
            premises: Vec::new(),
        });

        let graph = Graph::new(machine_id, &machine, &tables).expect("valid machine graph");
        let mut index = DominanceRowIndex::new(&graph, &tables).expect("dominance row index");
        let count_entry_rows = |idx: &DominanceRowIndex, slot: usize| -> usize {
            if idx.block_entry_head.is_empty() {
                return 0;
            }
            let mut count = 0;
            let mut node = idx.block_entry_head[slot];
            while node != EMPTY_ENTRY_NODE {
                count += 1;
                node = idx.block_entry_nodes[node as usize].1;
            }
            count
        };
        assert_eq!(count_entry_rows(&index, 0), 1);
        assert_eq!(count_entry_rows(&index, 1), 0);
        assert_eq!(index.block_rows.row(0).len(), 2);

        // Appending a new block-entry invariant goes straight to the intrusive
        // `block_entry_*` list without shifting `block_rows`.
        let k_entry1 = tables.knowledge.push(KnowledgeRow {
            proposition: truth_fact,
            available_from: ProgramPoint::BlockEntry(block_1),
            justification: Justification::BlockInvariant { block: block_1 },
            premises: Vec::new(),
        });
        index.push_block_entry(block_1, k_entry1);
        assert_eq!(count_entry_rows(&index, 0), 2);
        assert_eq!(index.block_rows.row(0).len(), 2);

        // At `AfterOperation(op1)` (pos=1), both entry rows and `k_op1` dominate,
        // while `k_op2` (pos=2) does not.
        let mut out = Vec::new();
        index
            .dominating_rows(
                &graph,
                ProgramPoint::AfterOperation(op1),
                ProgramPoint::BlockEntry(block_2),
                &mut out,
            )
            .expect("dominating rows at op1");
        assert_eq!(
            out,
            vec![(k_entry0, false), (k_op1, false), (k_entry1, false)]
        );
        // The three dominating rows share a single interned fact.
        index.decode_rows(&tables, &out).unwrap();
        assert_eq!(index.decoded.len(), 1);
        assert_eq!(
            index.decoded_fact(truth_fact).proposition,
            Proposition::Truth
        );

        // Intermediate subexpressions need no decoded storage of their own.
        for raw in 3..=256 {
            tables.propositions.intern(Proposition::Equal(
                ScalarTerm::value(
                    ValueId::new(raw).unwrap(),
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ),
                ScalarTerm::Boolean(false),
            ));
        }
        // Strengthening replaces the fact, even though the row and its
        // dominance position stay the same on the following arrival.
        let binding = Proposition::Equal(
            ScalarTerm::value(
                value_1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(true),
        );
        let strengthened = tables.propositions.intern_ref(&binding);
        assert!(strengthened.offset() > 250);
        tables.knowledge.get_mut(k_entry0).unwrap().proposition = strengthened;
        index.decode_rows(&tables, &out).unwrap();
        assert_eq!(index.decoded.len(), 2);
        let fact = tables.knowledge.get(k_entry0).unwrap().proposition;
        let decoded = &index.decoded_fact(fact).proposition;
        assert_eq!(decoded, &binding);
        let (inputs, complete) = tables.propositions.value_inputs(fact).unwrap();
        assert!(complete);
        let mut renaming = Renaming::default();
        for bindings in [
            [(value_1, value_2)],
            [(value_2, value_1)],
            [(value_1, value_1)],
        ] {
            renaming
                .reset(value_1.get().max(value_2.get()) as usize, bindings)
                .unwrap();
            let renamed = rename(binding.clone(), |value| renaming.target(value)).unwrap();
            assert_eq!(
                rename_if_changed(decoded, inputs, &renaming).unwrap(),
                (renamed != binding).then_some(renamed)
            );
        }
        assert_eq!(
            index
                .decoded_fact(tables.knowledge.get(k_op1).unwrap().proposition)
                .proposition,
            Proposition::Truth
        );
        tables.knowledge.get_mut(k_entry0).unwrap().proposition = truth_fact;
        index.decode_rows(&tables, &out).unwrap();
        assert_eq!(index.decoded.len(), 2);
        assert_eq!(
            index.decoded_fact(truth_fact).proposition,
            Proposition::Truth
        );

        // At `BlockEntry(b2)`, all 4 rows in `b1` dominate `b2`.
        index
            .dominating_rows(
                &graph,
                ProgramPoint::BlockEntry(block_2),
                ProgramPoint::BlockEntry(block_2),
                &mut out,
            )
            .expect("dominating rows at b2");
        assert_eq!(
            out,
            vec![
                (k_entry0, false),
                (k_op1, false),
                (k_op2, false),
                (k_entry1, false),
            ]
        );
    }

    #[test]
    fn prune_disjunction_drops_contradicted_nested_arms_and_preserves_consistent_ones() {
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

        let flag_id = ValueId::new(8).unwrap();
        let count_id = ValueId::new(12).unwrap();
        let flag = ScalarTerm::value(
            flag_id,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let count = ScalarTerm::value(count_id, ScalarType::Integer(u64_ty));
        let num = |value: u128| ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(value)).unwrap();

        let mut known = LiteralEqualities::default();
        known.record(&Proposition::Equal(
            flag.clone(),
            ScalarTerm::Boolean(false),
        ));
        known.record(&Proposition::Equal(count.clone(), num(2)));

        let surviving_fact = Proposition::LessOrEqual(num(0), count.clone());
        let nested = Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![
                Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
                Proposition::Equal(count.clone(), num(9)),
            ]),
            Proposition::Conjunction(vec![
                Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
                surviving_fact.clone(),
            ]),
        ]);
        // Direct contradiction collapses the two-arm disjunction to the surviving conjuncts.
        assert_eq!(
            prune_disjunction_with_literals(nested, &known),
            connective(
                vec![
                    Proposition::Equal(flag.clone(), ScalarTerm::Boolean(false)),
                    surviving_fact.clone(),
                ],
                true
            )
        );
        // Integer equality mismatch prunes only the mismatched arm, keeping the consistent arm.
        let int_disj = Proposition::Disjunction(vec![
            Proposition::Equal(count.clone(), num(5)),
            Proposition::Equal(count.clone(), num(2)),
        ]);
        assert_eq!(
            prune_disjunction_with_literals(int_disj, &known),
            Proposition::Equal(count.clone(), num(2))
        );
        // Conflicting literal equalities disable pruning for that value (fail closed).
        known.record(&Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)));
        let ambiguous = Proposition::Disjunction(vec![
            Proposition::Equal(flag.clone(), ScalarTerm::Boolean(true)),
            Proposition::Equal(flag, ScalarTerm::Boolean(false)),
        ]);
        assert_eq!(
            prune_disjunction_with_literals(ambiguous.clone(), &known),
            ambiguous
        );
    }

    #[test]
    fn immutable_boolean_local_preserves_disjunction_and_conjunction_bounds() {
        let check = |source: &str| -> Result<(), String> {
            let mut input = crate::test_pipeline::lower_entry_with_core(source);
            let checked = crate::discharge(&mut input, &mut crate::ProofSearchActivity::default())
                .map_err(|err| format!("{err:?}"))?;
            for machine in &input.module.machines {
                let result = checked.machines.get(machine.id).unwrap();
                for (oid, verdict) in result.verdicts.iter() {
                    if let Err(refusal) = verdict {
                        return Err(format!("{oid:?}: {refusal:?}"));
                    }
                }
            }
            Ok(())
        };

        let base = r#"
public data Item [copy] {
    first: u64;
    start: u64;
    stop: u64;
}

public data Position [copy] {
    index: u64;
}

machine read(
    bytes: @[u8],
    i: u64
) -> u64
    requires i <= bytes.length
    reaches none
{
    i
}

public machine probe(
    items: @[Item],
    pos: Position,
    bytes: @[u8]
) -> u64
    requires pos.index < items.length
    reaches none
{
    let item: Item = items[pos.index];
    let skip: bool8 = item.first >= item.start || item.start >= item.stop || item.stop > bytes.length;
    let size: u64 = match {
        skip -> 0,
        _ -> read(bytes, item.stop)
    };
    size
}
"#;
        // Positive 1: exact issue #30487 local disjunction reproducer.
        assert_eq!(check(base), Ok(()));

        // Positive 2: transition form of the local disjunction.
        let transition_local = base
            .replace("let size: u64 = match", "transition")
            .replace("};\n    size", "}");
        assert_eq!(check(&transition_local), Ok(()));

        // Positive 3: inline disjunction spelling (regression check alongside #30435).
        let inline_disj = base
            .replace(
                "    let skip: bool8 = item.first >= item.start || item.start >= item.stop || item.stop > bytes.length;\n",
                "",
            )
            .replace(
                "skip -> 0,",
                "item.first >= item.start || item.start >= item.stop || item.stop > bytes.length -> 0,",
            );
        assert_eq!(check(&inline_disj), Ok(()));

        // Positive 4: local conjunction (`&&`) spelling.
        let conjunction_local = base
            .replace(
                "let skip: bool8 = item.first >= item.start || item.start >= item.stop || item.stop > bytes.length;",
                "let valid: bool8 = item.first < item.start && item.start < item.stop && item.stop <= bytes.length;",
            )
            .replace(
                "skip -> 0,\n        _ -> read(bytes, item.stop)",
                "valid -> read(bytes, item.stop),\n        _ -> 0",
            );
        assert_eq!(check(&conjunction_local), Ok(()));

        // Positive 5: mutating an UNRELATED field (`item.first`) preserves `item.stop <= bytes.length`.
        let unrelated_mutation = base
            .replace(
                "let item: Item = items[pos.index];",
                "mutable item: Item = items[pos.index];",
            )
            .replace(
                "let size: u64 = match {",
                "item.first = 0;\n    let size: u64 = match {",
            );
        assert_eq!(check(&unrelated_mutation), Ok(()));

        // Positive 6: borrowed local reference `let item: @Item = @items[pos.index];`.
        let ref_local = base.replace(
            "let item: Item = items[pos.index];",
            "let item: @Item = @items[pos.index];",
        );
        assert_eq!(check(&ref_local), Ok(()));

        // Negative 1: removing the final comparison (`|| item.stop > bytes.length`).
        let missing_upper = base.replace(" || item.stop > bytes.length", "");
        assert!(
            check(&missing_upper).is_err(),
            "missing upper bound must refuse"
        );

        // Negative 2: substituting equality (`==`) for upper-bound comparison (`>`).
        let eq_instead_of_gt =
            base.replace("item.stop > bytes.length", "item.stop == bytes.length");
        assert!(
            check(&eq_instead_of_gt).is_err(),
            "equality instead of > must refuse"
        );

        // Negative 3: reading from the `true` arm (`skip -> read(bytes, item.stop)`).
        let wrong_arm = base.replace(
            "skip -> 0,\n        _ -> read(bytes, item.stop)",
            "skip -> read(bytes, item.stop),\n        _ -> 0",
        );
        assert!(
            check(&wrong_arm).is_err(),
            "reading on true arm must refuse"
        );

        // Negative 4a: mutating observed field `item.stop` between evaluating `skip` and branching.
        let mutated_field = base
            .replace(
                "let item: Item = items[pos.index];",
                "mutable item: Item = items[pos.index];",
            )
            .replace(
                "let size: u64 = match {",
                "item.stop = 999;\n    let size: u64 = match {",
            );
        assert!(
            check(&mutated_field).is_err(),
            "mutated observed field must refuse"
        );

        // Negative 4b: overwriting whole observed record `item` between evaluating `skip` and branching.
        let mutated_whole = base
            .replace(
                "let item: Item = items[pos.index];",
                "mutable item: Item = items[pos.index];",
            )
            .replace(
                "requires pos.index < items.length",
                "requires pos.index < items.length\n    requires 0 < items.length",
            )
            .replace(
                "let size: u64 = match {",
                "item = items[0];\n    let size: u64 = match {",
            );
        assert!(
            check(&mutated_whole).is_err(),
            "overwritten observed record must refuse"
        );

        // Negative 4c: mutating observed `@mutable` slice element between evaluating `skip` and branching.
        let mutated_slice = r#"
public data Item [copy] {
    first: u64;
    start: u64;
    stop: u64;
}

public data Position [copy] {
    index: u64;
}

machine read(
    bytes: @[u8],
    i: u64
) -> u64
    requires i <= bytes.length
    reaches none
{
    i
}

public machine probe(
    items: @mutable [Item],
    pos: Position,
    bytes: @[u8]
) -> u64
    requires pos.index < items.length
    reaches none
{
    let skip: bool8 = items[pos.index].first >= items[pos.index].start
        || items[pos.index].start >= items[pos.index].stop
        || items[pos.index].stop > bytes.length;
    items[pos.index].stop = 999;
    let size: u64 = match {
        skip -> 0,
        _ -> read(bytes, items[pos.index].stop)
    };
    size
}
"#;
        assert!(
            check(mutated_slice).is_err(),
            "mutated slice element must refuse"
        );

        // Negative 4d: conjunction reading in the `false` arm must refuse.
        let conj_wrong_arm = conjunction_local.replace(
            "valid -> read(bytes, item.stop),\n        _ -> 0",
            "valid -> 0,\n        _ -> read(bytes, item.stop)",
        );
        assert!(
            check(&conj_wrong_arm).is_err(),
            "conjunction reading on false arm must refuse"
        );
    }
}
