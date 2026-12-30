// Canonicalizes loop- and state-invariant structural and scalar block parameters on
// `LegalizedScalarFunction` by rewriting uses directly to their strictly dominating root.
//
// Omega lowers loops and state machines into nested machines whose live borrows
// (`src: @[u8]`, `ts: @mutable TokenStream`, etc.) and invariant scalars are passed as
// explicit block parameters across every transition edge. When every reachable incoming
// path supplies the same whole, unprojected, strictly dominating root with matching type,
// access, multiplicity, and qualifications, we eliminate the block parameter so
// downstream lowering avoids per-block stack slots, edge copies, and bridge blocks
// without altering values, aliasing, ownership, cleanup, effects, or proofs.
//
// How it works:
// 1. `CfgDominance::rebuild` builds reachability, reverse postorder, Cooper-Harvey-Kennedy
//    immediate dominators, and Euler-tour `(tin, tout)` timestamps so every dominance
//    query runs in O(1).
// 2. Both `eliminate_structural` and `eliminate_scalar` run a two-pass flat-lattice
//    worklist (`Top -> Candidate(root) -> Bottom`). Pass 1 finds roots defined outside
//    the candidate set (entry parameters, entry-block owned homes when entry has no
//    predecessors, or established byte views). Pass 2 catches inner loops that are
//    invariant over a strictly dominating outer block parameter that varied in Pass 1.
// 3. Before mutating anything, we drop any candidate whose target root is itself being
//    eliminated, then audit every occurrence across all blocks (including unreachable
//    blocks) and fail closed on any unsupported instruction or non-dominated use.
// 4. Surviving parameters are renumbered consistently across block declarations,
//    `structural_places`, and embedded `StructuralParameterDeclaration` copies, and all
//    uses and edge bindings are rewritten in place.
//
// Scope boundary: we intentionally leave projected borrows, non-unrestricted
// multiplicities, qualified parameters, `StructuralCase` payload targets, and any
// parameter touched by reference-graph, system, foreign, atomic, claim, or lifecycle
// instructions as explicit block parameters. Downstream stages rely on those explicit
// custody boundaries and should not have to reconstruct them.
//
// Provenance: unit tests live in `tests.rs` and `tests/call_operands.rs`.

use crate::target_lowering::dense_id_map::DenseIdMap;
use legalized_operations::{
    InvariantScalarParameter, LegalizedScalarFunction, LegalizedScalarTerminator as Terminator,
};
use semantic_vocabulary::BlockId;

mod scalar;
mod structural;
mod structural_audit_rewrite;

use scalar::{eliminate_scalar, eliminate_scalar_on_slab};
use structural::{eliminate_structural, eliminate_structural_on_slab};

use crate::graph_scratch::Slab;

#[cfg(test)]
fn eliminate(function: &mut LegalizedScalarFunction) -> Vec<InvariantScalarParameter> {
    CfgDominance::default().eliminate(function, None)
}

impl CfgDominance {
    pub(super) fn eliminate(
        &mut self,
        function: &mut LegalizedScalarFunction,
        declarations: Option<legalized_operations::native_geometry::NativeDeclarations<'_>>,
    ) -> Vec<InvariantScalarParameter> {
        let eliminated = self.eliminate_inner(function, declarations);
        self.trim_scratch();
        eliminated
    }

    pub(super) fn eliminate_on_slab(
        &mut self,
        slab: &mut legalized_operations::LegalizedSlab,
        header: &mut LegalizedScalarFunction,
        declarations: Option<legalized_operations::native_geometry::NativeDeclarations<'_>>,
    ) -> Vec<InvariantScalarParameter> {
        let eliminated = self.eliminate_inner_on_slab(slab, header, declarations);
        self.trim_scratch();
        eliminated
    }

    fn trim_scratch(&mut self) {
        let bytes = self.reachable.capacity() * size_of::<bool>()
            + self.tin.capacity() * size_of::<u32>()
            + self.tout.capacity() * size_of::<u32>()
            + self.tables.bytes()
            + self.successors.bytes()
            + self.predecessors.bytes()
            + self.stack.bytes();
        if bytes > crate::graph_scratch::SCRATCH_BYTES {
            *self = Self::default();
        }
    }

    fn eliminate_inner_on_slab(
        &mut self,
        slab: &mut legalized_operations::LegalizedSlab,
        header: &mut LegalizedScalarFunction,
        declarations: Option<legalized_operations::native_geometry::NativeDeclarations<'_>>,
    ) -> Vec<InvariantScalarParameter> {
        if header.blocks.len() <= 1 {
            return Vec::new();
        }
        let mut has_non_entry_structural = false;
        let mut has_non_entry_scalar = false;
        for block in &header.blocks {
            if block.id == header.entry_block {
                continue;
            }
            has_non_entry_structural |= !block.structural_parameters.is_empty();
            has_non_entry_scalar |= !block.parameters.is_empty();
            if has_non_entry_structural && has_non_entry_scalar {
                break;
            }
        }
        if !has_non_entry_structural && !has_non_entry_scalar {
            return Vec::new();
        }
        let Some(()) = self.rebuild(header) else {
            return Vec::new();
        };
        if has_non_entry_structural {
            eliminate_structural_on_slab(slab, header, self, declarations);
        }
        let mut eliminated = Vec::new();
        if has_non_entry_scalar {
            eliminate_scalar_on_slab(slab, header, self, &mut eliminated);
        }
        eliminated
    }

    fn eliminate_inner(
        &mut self,
        function: &mut LegalizedScalarFunction,
        declarations: Option<legalized_operations::native_geometry::NativeDeclarations<'_>>,
    ) -> Vec<InvariantScalarParameter> {
        if function.blocks.len() <= 1 {
            return Vec::new();
        }
        let mut has_non_entry_structural = false;
        let mut has_non_entry_scalar = false;
        for block in &function.blocks {
            if block.id == function.entry_block {
                continue;
            }
            has_non_entry_structural |= !block.structural_parameters.is_empty();
            has_non_entry_scalar |= !block.parameters.is_empty();
            if has_non_entry_structural && has_non_entry_scalar {
                break;
            }
        }
        if !has_non_entry_structural && !has_non_entry_scalar {
            return Vec::new();
        }
        let Some(()) = self.rebuild(function) else {
            return Vec::new();
        };
        if has_non_entry_structural {
            eliminate_structural(function, self, declarations);
        }
        let mut eliminated = Vec::new();
        if has_non_entry_scalar {
            eliminate_scalar(function, self, &mut eliminated);
        }
        eliminated
    }
}

#[derive(Default)]
pub(super) struct CfgDominance {
    tables: Slab<usize>,
    successors: Slab<usize>,
    predecessors: Slab<usize>,
    stack: Slab<(usize, usize)>,
    entry_idx: usize, // Index of `function.entry_block` in `function.blocks`.
    entry_has_predecessors: bool, // Blocks entry-block owned homes from acting as loop-invariant roots when entry is a loop header.
    reachable: Vec<bool>, // Indexed by block index; unreachable blocks are excluded from lattice edges but still audited.
    tin: Vec<u32>,        // Dominator-tree Euler-tour entry timestamp; 0 for unreachable blocks.
    tout: Vec<u32>, // Dominator-tree Euler-tour exit timestamp; `a` dominates `b` iff `tin[a] <= tin[b]` and `tout[b] <= tout[a]`.
}

impl CfgDominance {
    fn rebuild(&mut self, function: &LegalizedScalarFunction) -> Option<()> {
        let block_count = function.blocks.len();
        let entry_index = function.block_index(function.entry_block)?;
        // Six dense tables. Reuse successor offsets, counts and ranks for
        // the child CSR once immediate dominators have converged.
        let tables = self.tables.zeroed(block_count * 6 + 2);
        let (succ_offsets, tables) = tables.split_at_mut(block_count + 1);
        let (pred_offsets, tables) = tables.split_at_mut(block_count + 1);
        let (postorder, tables) = tables.split_at_mut(block_count);
        let (rpo_index, tables) = tables.split_at_mut(block_count);
        let (pred_counts, idom) = tables.split_at_mut(block_count);
        let succ_targets = &mut self.successors;
        succ_targets.reset();
        for (position, block) in function.blocks.iter().enumerate() {
            let mut missing_target = false;
            visit_terminator_targets(&block.terminator, |target| {
                if !missing_target {
                    if let Some(target_idx) = function.block_index(target) {
                        succ_targets.push(target_idx);
                    } else {
                        missing_target = true;
                    }
                }
            });
            if missing_target {
                return None;
            }
            succ_offsets[position + 1] = succ_targets.len();
        }

        // Compute reachability and reverse postorder via iterative DFS from entry.
        let reachable = &mut self.reachable;
        reachable.clear();
        reachable.resize(block_count, false);
        let mut visited_count = 0;
        let stack = &mut self.stack;
        stack.reset();
        stack.push((entry_index, succ_offsets[entry_index]));
        reachable[entry_index] = true;
        while let Some((node, edge_cursor)) = stack.pop() {
            let edge_end = succ_offsets[node + 1];
            if edge_cursor < edge_end {
                stack.push((node, edge_cursor + 1));
                let succ = succ_targets[edge_cursor];
                if !reachable[succ] {
                    reachable[succ] = true;
                    stack.push((succ, succ_offsets[succ]));
                }
            } else {
                postorder[visited_count] = node;
                visited_count += 1;
            }
        }
        let rpo = &mut postorder[..visited_count];
        rpo.reverse();

        for (order_pos, &block_index) in rpo.iter().enumerate() {
            rpo_index[block_index] = order_pos;
        }

        let mut total_reachable_edges = 0usize;
        for &source_block in rpo.iter() {
            for &target_block in
                &succ_targets[succ_offsets[source_block]..succ_offsets[source_block + 1]]
            {
                pred_counts[target_block] += 1;
                total_reachable_edges += 1;
            }
        }
        let entry_has_predecessors = pred_counts[entry_index] != 0;
        for (position, count) in pred_counts.iter().enumerate() {
            pred_offsets[position + 1] = pred_offsets[position] + count;
        }
        let pred_cursor = pred_counts;
        pred_cursor.copy_from_slice(&pred_offsets[..block_count]);
        let pred_targets = self.predecessors.zeroed(total_reachable_edges);
        for &source_block in rpo.iter() {
            for &target_block in
                &succ_targets[succ_offsets[source_block]..succ_offsets[source_block + 1]]
            {
                let slot = pred_cursor[target_block];
                pred_targets[slot] = source_block;
                pred_cursor[target_block] = slot + 1;
            }
        }

        // Cooper-Harvey-Kennedy immediate dominators in O(B) space.
        idom.fill(usize::MAX);
        idom[entry_index] = entry_index;
        let intersect = |mut left: usize, mut right: usize, idom: &[usize]| -> usize {
            while left != right {
                while rpo_index[left] > rpo_index[right] {
                    left = idom[left];
                }
                while rpo_index[right] > rpo_index[left] {
                    right = idom[right];
                }
            }
            left
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &block_index in rpo.iter().skip(1) {
                let mut new_idom = usize::MAX;
                for &pred_index in
                    &pred_targets[pred_offsets[block_index]..pred_offsets[block_index + 1]]
                {
                    if idom[pred_index] != usize::MAX {
                        new_idom = if new_idom == usize::MAX {
                            pred_index
                        } else {
                            intersect(pred_index, new_idom, idom)
                        };
                    }
                }
                if new_idom != usize::MAX && idom[block_index] != new_idom {
                    idom[block_index] = new_idom;
                    changed = true;
                }
            }
        }

        // Build CSR dominator-tree children and compute Euler-tour `(tin, tout)`
        // timestamps so every `dominates(a, b)` query runs in O(1) time.
        let child_counts = pred_cursor;
        child_counts.fill(0);
        let mut total_children = 0usize;
        for (block_index, &parent_index) in idom.iter().enumerate() {
            if block_index != entry_index && parent_index != usize::MAX {
                child_counts[parent_index] += 1;
                total_children += 1;
            }
        }
        let child_offsets = succ_offsets;
        for (position, count) in child_counts.iter().enumerate() {
            child_offsets[position + 1] = child_offsets[position] + count;
        }
        let child_cursors = child_counts;
        child_cursors.copy_from_slice(&child_offsets[..block_count]);
        let child_targets = &mut rpo_index[..total_children];
        for (block_index, &parent_index) in idom.iter().enumerate() {
            if block_index != entry_index && parent_index != usize::MAX {
                let slot = child_cursors[parent_index];
                child_targets[slot] = block_index;
                child_cursors[parent_index] = slot + 1;
            }
        }

        let tin = &mut self.tin;
        tin.clear();
        tin.resize(block_count, 0);
        let tout = &mut self.tout;
        tout.clear();
        tout.resize(block_count, 0);
        let mut timer = 1u32;
        let tour_stack = stack;
        tin[entry_index] = timer;
        timer += 1;
        tour_stack.push((entry_index, child_offsets[entry_index]));
        while let Some((node, child_cursor)) = tour_stack.pop() {
            let child_end = child_offsets[node + 1];
            if child_cursor < child_end {
                tour_stack.push((node, child_cursor + 1));
                let child = child_targets[child_cursor];
                tin[child] = timer;
                timer += 1;
                tour_stack.push((child, child_offsets[child]));
            } else {
                tout[node] = timer;
                timer += 1;
            }
        }

        self.entry_idx = entry_index;
        self.entry_has_predecessors = entry_has_predecessors;
        Some(())
    }

    fn dominates(&self, dominator: usize, node: usize) -> bool {
        self.reachable[dominator]
            && self.reachable[node]
            && self.tin[dominator] <= self.tin[node]
            && self.tout[node] <= self.tout[dominator]
    }

    fn strictly_dominates(&self, dominator: usize, node: usize) -> bool {
        dominator != node && self.dominates(dominator, node)
    }
}

pub(super) fn solve_flat_lattice_worklist<Id>(
    keys: &[Id],
    incoming: &DenseIdMap<Id, Option<Vec<Id>>>,
    state: &mut DenseIdMap<Id, Lattice<Id>>,
    mut evaluate: impl FnMut(Id, &DenseIdMap<Id, Lattice<Id>>) -> Lattice<Id>,
) where
    Id: arena::NumericId + Copy + Eq,
{
    if keys.is_empty() {
        return;
    }
    let key_count = keys.len();
    let mut slot_of: DenseIdMap<Id, usize> = DenseIdMap::new();
    for (slot_index, &key) in keys.iter().enumerate() {
        slot_of.insert(key, slot_index);
    }

    let mut dependent_counts = vec![0usize; key_count];
    let mut total_dependents = 0usize;
    for &key in keys {
        if state.get(&key).copied().unwrap_or(Lattice::Bottom) == Lattice::Bottom {
            continue;
        }
        let Some(Some(sources)) = incoming.get(&key) else {
            continue;
        };
        for &source_id in sources {
            if source_id != key
                && let Some(&source_slot) = slot_of.get(&source_id)
            {
                dependent_counts[source_slot] += 1;
                total_dependents += 1;
            }
        }
    }
    let mut dependent_offsets = Vec::with_capacity(key_count + 1);
    let mut dependent_cursors = Vec::with_capacity(key_count);
    let mut running = 0usize;
    dependent_offsets.push(0);
    for &count in &dependent_counts {
        dependent_cursors.push(running);
        running += count;
        dependent_offsets.push(running);
    }
    let mut dependents = vec![0usize; total_dependents];
    for (target_slot, &key) in keys.iter().enumerate() {
        if state.get(&key).copied().unwrap_or(Lattice::Bottom) == Lattice::Bottom {
            continue;
        }
        let Some(Some(sources)) = incoming.get(&key) else {
            continue;
        };
        for &source_id in sources {
            if source_id != key
                && let Some(&source_slot) = slot_of.get(&source_id)
            {
                let write_slot = dependent_cursors[source_slot];
                dependents[write_slot] = target_slot;
                dependent_cursors[source_slot] = write_slot + 1;
            }
        }
    }

    let mut in_queue = vec![false; key_count];
    let mut queue = std::collections::VecDeque::with_capacity(key_count);
    for (slot_index, &key) in keys.iter().enumerate() {
        if state.get(&key).copied().unwrap_or(Lattice::Bottom) != Lattice::Bottom {
            in_queue[slot_index] = true;
            queue.push_back(slot_index);
        }
    }
    while let Some(slot_index) = queue.pop_front() {
        in_queue[slot_index] = false;
        let key = keys[slot_index];
        let current = state.get(&key).copied().unwrap_or(Lattice::Bottom);
        if current == Lattice::Bottom {
            continue;
        }
        let next = evaluate(key, state);
        if next != current {
            state.insert(key, next);
            for &dependent_slot in
                &dependents[dependent_offsets[slot_index]..dependent_offsets[slot_index + 1]]
            {
                if !in_queue[dependent_slot]
                    && state
                        .get(&keys[dependent_slot])
                        .copied()
                        .unwrap_or(Lattice::Bottom)
                        != Lattice::Bottom
                {
                    in_queue[dependent_slot] = true;
                    queue.push_back(dependent_slot);
                }
            }
        }
    }
}

pub(super) fn visit_terminator_targets(terminator: &Terminator, mut visit: impl FnMut(BlockId)) {
    match terminator {
        Terminator::Jump { successor, .. } => visit(successor.target),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            visit(when_true.target);
            visit(when_false.target);
        }
        Terminator::StructuralCase { cases, .. } => {
            for case in cases.iter() {
                visit(case.target);
            }
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. }
        | Terminator::Return(_)
        | Terminator::ReturnCleanup { .. } => {}
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Lattice<T: Copy + Eq> {
    Top,
    Candidate(T),
    Bottom,
}

impl<T: Copy + Eq> Lattice<T> {
    fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Top, candidate) | (candidate, Self::Top) => candidate,
            (Self::Candidate(first_value), Self::Candidate(second_value))
                if first_value == second_value =>
            {
                Self::Candidate(first_value)
            }
            _ => Self::Bottom,
        }
    }
}

// ============================================================================
// Part 1: Invariant Borrowed Structural Block Parameters
// ============================================================================

#[cfg(test)]
use {
    crate::target_lowering::dense_id_map::DenseIdSet,
    abstract_operations::{StructuralCopyPath, StructuralScalarStoreDestination},
    calling_conventions::ValuePlacement,
    legalized_operations::{
        LegalizedDescriptorOrigin, LegalizedScalarArgument, LegalizedScalarBlock,
        LegalizedScalarCall, LegalizedScalarInstruction, LegalizedScalarInstructionKind as Kind,
        LegalizedScalarReturnValue, LegalizedScalarSuccessor, LegalizedStructuralBinding,
        LegalizedStructuralCaseSource, LegalizedStructuralContract,
    },
    operation_evidence::provenance::ValueDefinitionSite,
    scalar::{audit_terminator_scalar_uses, audit_unsupported_scalar_uses},
    structural::StructuralRoot,
    structural_audit_rewrite::{
        audit_instruction_places, rewrite_case_source, rewrite_store_destination,
    },
    target_vocabulary::TargetStructuralArgumentSource,
    terminal_psi::StructuralPathSegment,
};

#[cfg(test)]
mod tests;
