// Lowers a checked `asm machine` CFG into ordinary Terminal Psi blocks, block
// parameters computed from scratch-register must-initialization dataflow,
// loop-rank transfers, and `ScalarBlockInvariant` entry/ensures checks.

use std::collections::VecDeque;

use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment, ContentPlaceVersion, PlaceId, Proposition, ScalarTerm,
    ScalarType, StructuralCaseId, ValueId,
};
use terminal_check_tables::Checked;
use terminal_check_tables::values::ValueOrigin;
use terminal_semantics::substitution::clauses::{CaseAnswer, ClauseBindings, substitute_clause};

use super::super::places::Bound;
use super::super::{Lowering, Reached};
use crate::SourceOrigin;
use crate::body::{
    AssemblyGraphBlock, AssemblyGraphExit, Expression, ExpressionKind, Statement, ValueType,
};
use crate::canonical;

#[derive(Clone, Debug, PartialEq, Eq)]
struct AssemblyFieldParam {
    formal_root: PlaceId,
    slot: usize,
    path: Vec<CanonicalStructuralPathSegment>,
    scalar_type: ScalarType,
}

struct AssemblyClauseBindings<'a> {
    actuals: &'a [ValueId],
    field_params: &'a [(AssemblyFieldParam, ValueId)],
}

impl ClauseBindings for AssemblyClauseBindings<'_> {
    type Error = &'static str;

    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Self::Error> {
        let index = usize::try_from(id.get())
            .ok()
            .and_then(|raw_position| raw_position.checked_sub(1))
            .ok_or("assembly clause names invalid scalar formal")?;
        let actual = *self
            .actuals
            .get(index)
            .ok_or("assembly clause names scalar formal outside scope")?;
        Ok(ScalarTerm::Value {
            id: actual,
            scalar_type,
        })
    }

    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if version == ContentPlaceVersion::Current
            && let Some((_, value)) = self
                .field_params
                .iter()
                .find(|(param, _)| param.formal_root == root && param.path.as_slice() == path)
        {
            return Ok(ScalarTerm::Value {
                id: *value,
                scalar_type,
            });
        }
        Err("assembly block clause names an unthreaded structural field")
    }

    fn case(
        &mut self,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
        _case: StructuralCaseId,
    ) -> Result<CaseAnswer, Self::Error> {
        Err("assembly block clause case test is outside checked scalar fields")
    }
}

fn build_directed_edge_csr(
    node_count: usize,
    directed_edges: &mut Vec<(usize, usize)>,
) -> (Vec<usize>, Vec<usize>) {
    directed_edges.sort_unstable();
    directed_edges.dedup();
    let mut builder =
        arena::CsrBuilder::new(u32::try_from(node_count).expect("block count fits u32"));
    for &(source_node, _) in directed_edges.iter() {
        builder
            .count(source_node as u32)
            .expect("edge source in range");
    }
    let mut fill = builder.start_fill::<u32>().expect("edge CSR fits u32");
    for &(source_node, target_node) in directed_edges.iter() {
        fill.push(source_node as u32, target_node as u32)
            .expect("edge scatter matches count");
    }
    let table = fill.finish().expect("edge CSR complete");
    let mut offsets = Vec::with_capacity(node_count + 1);
    offsets.push(0);
    for node_index in 0..node_count {
        offsets.push(offsets[node_index] + table.row(node_index as u32).len());
    }
    let targets = table
        .items()
        .iter()
        .map(|&target| target as usize)
        .collect();
    (offsets, targets)
}

/// Marks every reachable block that lies on at least one directed cycle
/// (either via a self-loop or membership in an SCC of size >= 2) in O(B + E)
/// using iterative Tarjan SCC.
fn mark_cyclic_reachable_blocks_scc(
    block_count: usize,
    reachable: &[bool],
    succ_offsets: &[usize],
    succ_targets: &[usize],
) -> Vec<bool> {
    let mut disc = vec![0u32; block_count];
    let mut low = vec![0u32; block_count];
    let mut on_stack = vec![false; block_count];
    let mut on_cycle = vec![false; block_count];
    let mut tarjan_stack = Vec::with_capacity(block_count);
    let mut dfs_stack: Vec<(usize, usize)> = Vec::with_capacity(block_count);
    let mut next_time = 1u32;

    for start_block in 0..block_count {
        if !reachable[start_block] || disc[start_block] != 0 {
            continue;
        }
        disc[start_block] = next_time;
        low[start_block] = next_time;
        next_time += 1;
        on_stack[start_block] = true;
        tarjan_stack.push(start_block);
        dfs_stack.push((start_block, succ_offsets[start_block]));

        while let Some(&(block_index, edge_index)) = dfs_stack.last() {
            if edge_index < succ_offsets[block_index + 1] {
                dfs_stack.last_mut().expect("non-empty dfs stack").1 = edge_index + 1;
                let target_block = succ_targets[edge_index];
                if !reachable[target_block] {
                    continue;
                }
                if target_block == block_index {
                    on_cycle[block_index] = true;
                }
                if disc[target_block] == 0 {
                    disc[target_block] = next_time;
                    low[target_block] = next_time;
                    next_time += 1;
                    on_stack[target_block] = true;
                    tarjan_stack.push(target_block);
                    dfs_stack.push((target_block, succ_offsets[target_block]));
                } else if on_stack[target_block] {
                    low[block_index] = low[block_index].min(disc[target_block]);
                }
            } else {
                dfs_stack.pop();
                if let Some(&(parent_block, _)) = dfs_stack.last() {
                    low[parent_block] = low[parent_block].min(low[block_index]);
                }
                if low[block_index] == disc[block_index] {
                    let mut scc_start = tarjan_stack.len();
                    while scc_start > 0 {
                        scc_start -= 1;
                        let member_block = tarjan_stack[scc_start];
                        on_stack[member_block] = false;
                        if member_block == block_index {
                            break;
                        }
                    }
                    if tarjan_stack.len() - scc_start > 1 {
                        for &member_block in &tarjan_stack[scc_start..] {
                            on_cycle[member_block] = true;
                        }
                    }
                    tarjan_stack.truncate(scc_start);
                }
            }
        }
    }
    on_cycle
}

fn solve_assembly_must_init_worklist(
    block_count: usize,
    word_count: usize,
    entry_init: &[u64],
    all_scratch: &[u64],
    reachable: &[bool],
    block_gen: &[u64],
    block_kill: &[u64],
    succ_offsets: &[usize],
    succ_targets: &[usize],
    pred_offsets: &[usize],
    pred_sources: &[usize],
) -> Vec<u64> {
    let mut in_init = vec![0u64; block_count * word_count];
    let mut out_init = vec![0u64; block_count * word_count];
    let mut in_worklist = vec![false; block_count];
    let mut worklist = Vec::with_capacity(block_count);

    for (block_index, &is_reachable) in reachable.iter().enumerate().take(block_count) {
        if !is_reachable {
            continue;
        }
        let base = block_index * word_count;
        if block_index == 0 {
            in_init[base..base + word_count].copy_from_slice(entry_init);
        } else {
            in_init[base..base + word_count].copy_from_slice(all_scratch);
        }
        for word in 0..word_count {
            out_init[base + word] =
                (in_init[base + word] & !block_kill[base + word]) | block_gen[base + word];
        }
    }
    for block_index in (1..block_count).rev() {
        if reachable[block_index] {
            in_worklist[block_index] = true;
            worklist.push(block_index);
        }
    }

    let mut next_in = vec![0u64; word_count];
    while let Some(block_index) = worklist.pop() {
        in_worklist[block_index] = false;
        let pred_start = pred_offsets[block_index];
        let pred_end = pred_offsets[block_index + 1];
        if pred_start < pred_end {
            let first_base = pred_sources[pred_start] * word_count;
            next_in.copy_from_slice(&out_init[first_base..first_base + word_count]);
            for &pred_block in &pred_sources[pred_start + 1..pred_end] {
                let pred_base = pred_block * word_count;
                for word in 0..word_count {
                    next_in[word] &= out_init[pred_base + word];
                }
            }
        } else {
            next_in.fill(0);
        }

        let base = block_index * word_count;
        if next_in.as_slice() != &in_init[base..base + word_count] {
            in_init[base..base + word_count].copy_from_slice(&next_in);
            let mut out_changed = false;
            for word in 0..word_count {
                let next_out =
                    (in_init[base + word] & !block_kill[base + word]) | block_gen[base + word];
                if out_init[base + word] != next_out {
                    out_init[base + word] = next_out;
                    out_changed = true;
                }
            }
            if out_changed {
                let succ_start = succ_offsets[block_index];
                let succ_end = succ_offsets[block_index + 1];
                for &succ_block in &succ_targets[succ_start..succ_end] {
                    if succ_block > 0 && reachable[succ_block] && !in_worklist[succ_block] {
                        in_worklist[succ_block] = true;
                        worklist.push(succ_block);
                    }
                }
            }
        }
    }
    in_init
}

impl Lowering<'_> {
    pub(super) fn lower_assembly_graph(
        &mut self,
        hardware_entry: Option<terminal_psi::AssemblyHardwareEntry>,
        scratch_slots: &[usize],
        hardware_registers: &[(usize, language_core::inline_assembly::AsmRegisterView)],
        scalar_clause_slots: &[usize],
        structural_clause_slots: &[usize],
        result_type: Option<ValueType>,
        blocks: &[AssemblyGraphBlock],
        source: SourceOrigin,
    ) -> Checked<Reached<()>> {
        let count = blocks.len();
        if count == 0 {
            return Ok(Reached::Value(()));
        }

        // 1. Reachability from block 0 and flat CSR successor/predecessor tables.
        let mut reachable = vec![false; count];
        let mut forward_edges: Vec<(usize, usize)> = Vec::new();
        let mut reverse_edges: Vec<(usize, usize)> = Vec::new();
        let mut exit_reachable = false;
        let mut queue = VecDeque::new();
        reachable[0] = true;
        queue.push_back(0);
        while let Some(index) = queue.pop_front() {
            let mut visit_edge = |target: Option<usize>| match target {
                Some(next) => {
                    forward_edges.push((index, next));
                    reverse_edges.push((next, index));
                    if !reachable[next] {
                        reachable[next] = true;
                        queue.push_back(next);
                    }
                }
                None => exit_reachable = true,
            };
            let fallthrough = (index + 1 < count).then_some(index + 1);
            match blocks[index].exit {
                AssemblyGraphExit::Fallthrough => visit_edge(fallthrough),
                AssemblyGraphExit::Jump(target) => visit_edge(Some(target)),
                AssemblyGraphExit::ZeroFlag { target, .. } => {
                    visit_edge(Some(target));
                    visit_edge(fallthrough);
                }
                AssemblyGraphExit::Return | AssemblyGraphExit::PrivilegeExit => {}
            }
        }
        let (succ_offsets, succ_targets) = build_directed_edge_csr(count, &mut forward_edges);
        let (pred_offsets, pred_sources) = build_directed_edge_csr(count, &mut reverse_edges);

        // A machine that promises termination owes a rank on every loop.
        // assembly.md, "Contracts and clobbers": each cyclic `asm machine`
        // block carries its own `terminates by`, where its registers are in
        // scope. Name the block that lacks one rather than the whole cycle.
        if self.signature.termination == crate::Termination::Promised {
            let on_cycle =
                mark_cyclic_reachable_blocks_scc(count, &reachable, &succ_offsets, &succ_targets);
            for (index, block) in blocks.iter().enumerate() {
                if !reachable[index] || block.ranking.is_some() || !on_cycle[index] {
                    continue;
                }
                return Err(crate::reject(
                    self.id,
                    block.source,
                    format!(
                        "assembly block `{}` is on a loop in a machine that promises termination: \
                         give `asm machine {}` a `terminates by <register> -> |nat|::Nat::Descending` clause, \
                         or write `terminates?` on the machine",
                        block.label, block.label
                    ),
                ));
            }
        }

        // 2. Must-initialization dataflow for scratch slots across reachable blocks.
        let mut sorted_scratch: Vec<usize> = scratch_slots.to_vec();
        if sorted_scratch.len() > 1 {
            if !sorted_scratch.is_sorted() {
                sorted_scratch.sort_unstable();
            }
            sorted_scratch.dedup();
        }
        let slot_count = self.slots.len();
        let word_count = sorted_scratch.len().div_ceil(64);
        let mut scratch_bit_by_slot = vec![None::<usize>; slot_count];
        for (bit, &slot) in sorted_scratch.iter().enumerate() {
            if let Some(entry) = scratch_bit_by_slot.get_mut(slot) {
                *entry = Some(bit);
            }
        }
        let entry_slots = self.slots.clone();
        let scratch_index = |slot: usize| scratch_bit_by_slot.get(slot).copied().flatten();
        let in_init = if word_count > 0 {
            let mut all_scratch = vec![0u64; word_count];
            let mut entry_init = vec![0u64; word_count];
            for (bit, &slot) in sorted_scratch.iter().enumerate() {
                let mask = 1u64 << (bit % 64);
                all_scratch[bit / 64] |= mask;
                if matches!(entry_slots.get(slot), Some(Some(Bound::Scalar(_)))) {
                    entry_init[bit / 64] |= mask;
                }
            }
            let mut block_gen = vec![0u64; count * word_count];
            let mut block_kill = vec![0u64; count * word_count];
            for (index, block) in blocks.iter().enumerate() {
                if !reachable[index] {
                    continue;
                }
                let base = index * word_count;
                for statement in block.statements.iter() {
                    match statement {
                        Statement::Bind { slot, .. } => {
                            if let Some(bit) = scratch_index(*slot) {
                                let mask = 1u64 << (bit % 64);
                                block_gen[base + bit / 64] |= mask;
                                block_kill[base + bit / 64] &= !mask;
                            }
                        }
                        Statement::AssemblyRegister { slot } => {
                            if let Some(bit) = scratch_index(*slot) {
                                let mask = 1u64 << (bit % 64);
                                block_kill[base + bit / 64] |= mask;
                                block_gen[base + bit / 64] &= !mask;
                            }
                        }
                        Statement::RegisterAccess { .. }
                        | Statement::GlobalDescriptorTable { .. }
                        | Statement::FxState { .. }
                        | Statement::PrivilegeExit { .. }
                        | Statement::AssemblyAdjacent { .. }
                        | Statement::AssemblyGraph { .. }
                        | Statement::Observe { .. }
                        | Statement::CaptureReference { .. }
                        | Statement::Witness { .. }
                        | Statement::Declare { .. }
                        | Statement::Decompose { .. }
                        | Statement::ProveCase { .. }
                        | Statement::Store { .. }
                        | Statement::Evaluate { .. }
                        | Statement::Dispatch { .. }
                        | Statement::Arm { .. } => {}
                    }
                }
            }
            solve_assembly_must_init_worklist(
                count,
                word_count,
                &entry_init,
                &all_scratch,
                &reachable,
                &block_gen,
                &block_kill,
                &succ_offsets,
                &succ_targets,
                &pred_offsets,
                &pred_sources,
            )
        } else {
            Vec::new()
        };

        // 3. Collect outer scalar slots written inside any reachable block.
        let mut written_outer_scalars = Vec::new();
        let mut written_outer_seen = vec![false; slot_count];
        for (index, block) in blocks.iter().enumerate() {
            if !reachable[index] {
                continue;
            }
            for statement in block.statements.iter() {
                if let Statement::Bind { slot, .. } = statement
                    && scratch_index(*slot).is_none()
                    && matches!(entry_slots.get(*slot), Some(Some(Bound::Scalar(_))))
                    && let Some(seen) = written_outer_seen.get_mut(*slot)
                    && !*seen
                {
                    *seen = true;
                    written_outer_scalars.push(*slot);
                }
            }
        }

        // 4. Decide block parameter slots and allocate Terminal Psi blocks.
        let mut block_ids = vec![None::<BlockId>; count];
        let mut block_param_slots = BlockSlicePool::<usize>::new(count);
        let mut block_parameters = BlockSlicePool::<(usize, ValueId)>::new(count);
        let mut block_field_param_specs = BlockSlicePool::<AssemblyFieldParam>::new(count);
        let mut block_field_parameters =
            BlockSlicePool::<(AssemblyFieldParam, ValueId)>::new(count);
        let mut parameter_slot_marks = arena::EpochMarks::new(slot_count);
        let mut parameter_slots: Vec<usize> = Vec::new();

        let is_straight_line_immediate_return = result_type.is_some()
            && blocks[0].requires.is_empty()
            && blocks[0].ranking.is_none()
            && written_outer_scalars.is_empty()
            && self
                .draft()
                .ok()
                .is_some_and(|draft| draft.operations.is_empty())
            && blocks.iter().enumerate().all(|(block_index, block)| {
                let exit_ok = match block.exit {
                    AssemblyGraphExit::Jump(target) => target == block_index + 1,
                    AssemblyGraphExit::Return => block_index + 1 == blocks.len(),
                    AssemblyGraphExit::Fallthrough
                    | AssemblyGraphExit::ZeroFlag { .. }
                    | AssemblyGraphExit::PrivilegeExit => false,
                };
                let stmts_ok = block.statements.iter().all(|stmt| {
                    matches!(
                        stmt,
                        Statement::Bind { slot, value }
                            if hardware_registers.iter().any(|&(register_slot, _)| register_slot == *slot)
                                && matches!(value.kind, ExpressionKind::Integer(_))
                    )
                });
                exit_ok && stmts_ok
            })
            && hardware_registers
                .iter()
                .all(|&(slot, _)| !matches!(entry_slots.get(slot), Some(Some(Bound::Scalar(_)))));
        let reuse_entry_for_block_zero = is_straight_line_immediate_return;

        for (index, block) in blocks.iter().enumerate() {
            if !reachable[index] {
                continue;
            }
            let block_id = if index == 0 && reuse_entry_for_block_zero {
                self.current()?
            } else {
                self.block(block.source)
            };
            block_ids[index] = Some(block_id);

            parameter_slot_marks.clear();
            parameter_slots.clear();
            parameter_slots.extend_from_slice(&written_outer_scalars);
            for &slot in &parameter_slots {
                if slot < slot_count {
                    parameter_slot_marks.mark(slot as u32);
                }
            }
            let base = index * word_count;
            for (bit, &slot) in sorted_scratch.iter().enumerate() {
                if (in_init[base + bit / 64] & (1u64 << (bit % 64))) != 0
                    && slot < slot_count
                    && parameter_slot_marks.mark(slot as u32)
                {
                    parameter_slots.push(slot);
                }
            }
            let mut field_specs = Vec::new();
            if !block.requires.is_empty() {
                let referenced =
                    self.assembly_clause_slots(&block.requires, scalar_clause_slots, block.source)?;
                field_specs = self.assembly_clause_fields(
                    &block.requires,
                    structural_clause_slots,
                    block.source,
                )?;
                for &slot in &referenced {
                    if parameter_slot_marks.is_marked(slot as u32) {
                        continue;
                    }
                    if scratch_index(slot).is_some() {
                        return Err(crate::reject(
                            self.id,
                            block.source,
                            "assembly block entry requires an initialized register on its incoming edge",
                        ));
                    }
                    if !self.is_immutable_machine_parameter(&entry_slots, slot) {
                        if slot < slot_count {
                            parameter_slot_marks.mark(slot as u32);
                        }
                        parameter_slots.push(slot);
                    }
                }
                // Terminal Psi requires at least one runtime argument on edges
                // entering a block with a `ScalarBlockInvariant`.
                if parameter_slots.is_empty() && field_specs.is_empty() {
                    for &slot in &referenced {
                        if slot < slot_count && parameter_slot_marks.mark(slot as u32) {
                            parameter_slots.push(slot);
                        }
                    }
                }
            }
            // A ranked block observes its rank register on entry, so every
            // incoming edge passes that register's current value.
            if let Some(slot) = block.ranking
                && !parameter_slot_marks.is_marked(slot as u32)
            {
                if let Some(bit) = scratch_index(slot)
                    && (in_init[base + bit / 64] & (1u64 << (bit % 64))) == 0
                {
                    return Err(crate::reject(
                        self.id,
                        block.source,
                        "an assembly loop rank register must be initialized on every edge into its block",
                    ));
                }
                if slot < slot_count {
                    parameter_slot_marks.mark(slot as u32);
                }
                parameter_slots.push(slot);
            }
            let params_start = block_parameters.begin_block();
            for (ordinal, &slot) in parameter_slots.iter().enumerate() {
                let value = self.allocate_assembly_block_parameter(block_id, slot, ordinal)?;
                block_parameters.push((slot, value));
            }
            block_parameters.finish_block(index, params_start);
            if let Some(slot) = block.ranking {
                let rank = self.assembly_rank_value(slot, block_parameters.slice(index))?;
                self.rank_assembly_block(block_id, rank)?;
            }
            let scalar_param_count = parameter_slots.len();
            let field_params_start = block_field_parameters.begin_block();
            for (field_ordinal, spec) in field_specs.iter().enumerate() {
                let value = self.allocate_assembly_field_parameter(
                    block_id,
                    spec.scalar_type,
                    scalar_param_count + field_ordinal,
                )?;
                block_field_parameters.push((spec.clone(), value));
            }
            block_field_parameters.finish_block(index, field_params_start);
            let slots_start = block_param_slots.begin_block();
            block_param_slots.extend_from_slice(&parameter_slots);
            block_param_slots.finish_block(index, slots_start);
            let field_specs_start = block_field_param_specs.begin_block();
            block_field_param_specs.extend(field_specs);
            block_field_param_specs.finish_block(index, field_specs_start);
        }

        let exit_block = exit_reachable.then(|| self.block(source));
        let exit_param_slots = written_outer_scalars.clone();
        let mut exit_parameters = Vec::with_capacity(exit_param_slots.len());
        if let Some(exit_id) = exit_block {
            for &slot in &exit_param_slots {
                let value =
                    self.allocate_assembly_block_parameter(exit_id, slot, exit_parameters.len())?;
                exit_parameters.push((slot, value));
            }
        }

        // 5. Install `ScalarBlockInvariant` on every reachable block with `requires`.
        for (index, block) in blocks.iter().enumerate() {
            if !reachable[index] || block.requires.is_empty() {
                continue;
            }
            let block_id = block_ids[index].expect("reachable block has an id");
            let predicate = self.substitute_assembly_clauses(
                &block.requires,
                scalar_clause_slots,
                block_parameters.slice(index),
                block_field_parameters.slice(index),
                &entry_slots,
                block.source,
            )?;
            self.outputs
                .invariants
                .push(terminal_psi::ScalarBlockInvariant {
                    machine: self.id,
                    header: block_id,
                    predicate,
                    arrivals: Vec::new(),
                });
            self.sources.predicate_establishments.push((
                block_id,
                terminal_check_tables::program::EstablishedCondition::AssemblyBlockEntry(
                    Box::from(block.label.as_ref()),
                ),
            ));
        }

        // 6. Jump from the enclosing block into block 0 (unless block 0 reuses it directly).
        if !reuse_entry_for_block_zero {
            let entry_id = block_ids[0].expect("block 0 is reachable");
            let entry_arguments = self.assembly_edge_arguments(
                block_param_slots.slice(0),
                block_field_param_specs.slice(0),
                blocks[0].source,
            )?;
            self.jump(entry_id, entry_arguments, blocks[0].source)?;
        }

        // 7. Lower each reachable block's statements, ensures, and terminator.
        let previous_hardware_entry = self.assembly_hardware_entry;
        self.assembly_hardware_entry = hardware_entry;
        let lowered_blocks_result = (|| -> Checked<()> {
            for (index, block) in blocks.iter().enumerate() {
                if !reachable[index] {
                    continue;
                }
                let block_id = block_ids[index].expect("reachable block has an id");
                self.enter(block_id);
                self.slots.clone_from(&entry_slots);
                for &slot in scratch_slots {
                    *self.slot_mut(slot)? = Some(Bound::UninitializedRegister);
                }
                for &(slot, param_val) in block_parameters.slice(index) {
                    if matches!(
                        self.slots.get(slot),
                        Some(Some(Bound::Scalar(_)) | Some(Bound::UninitializedRegister))
                    ) {
                        *self.slot_mut(slot)? = Some(Bound::Scalar(param_val));
                    }
                }

                let mut ended = false;
                for statement in block.statements.iter() {
                    if let Reached::Ended(_) = self.statement(statement)? {
                        ended = true;
                        break;
                    }
                }
                if ended {
                    continue;
                }

                if !block.ensures.is_empty() {
                    let ensures_block = self.block(block.source);
                    let referenced = self.assembly_clause_slots(
                        &block.ensures,
                        scalar_clause_slots,
                        block.source,
                    )?;
                    let ensures_field_specs = self.assembly_clause_fields(
                        &block.ensures,
                        structural_clause_slots,
                        block.source,
                    )?;
                    let mut ensures_param_slots = Vec::with_capacity(referenced.len());
                    for &slot in &referenced {
                        if !self.is_immutable_machine_parameter(&self.slots, slot) {
                            ensures_param_slots.push(slot);
                        }
                    }
                    if ensures_param_slots.is_empty() && ensures_field_specs.is_empty() {
                        ensures_param_slots.extend_from_slice(&referenced);
                    }
                    let mut ensures_parameters = Vec::with_capacity(ensures_param_slots.len());
                    for &slot in &ensures_param_slots {
                        let value = self.allocate_assembly_block_parameter(
                            ensures_block,
                            slot,
                            ensures_parameters.len(),
                        )?;
                        ensures_parameters.push((slot, value));
                    }
                    let mut ensures_field_parameters =
                        Vec::with_capacity(ensures_field_specs.len());
                    for spec in &ensures_field_specs {
                        let value = self.allocate_assembly_field_parameter(
                            ensures_block,
                            spec.scalar_type,
                            ensures_parameters.len() + ensures_field_parameters.len(),
                        )?;
                        ensures_field_parameters.push((spec.clone(), value));
                    }
                    let predicate = self.substitute_assembly_clauses(
                        &block.ensures,
                        scalar_clause_slots,
                        &ensures_parameters,
                        &ensures_field_parameters,
                        &self.slots,
                        block.source,
                    )?;
                    self.outputs
                        .invariants
                        .push(terminal_psi::ScalarBlockInvariant {
                            machine: self.id,
                            header: ensures_block,
                            predicate,
                            arrivals: Vec::new(),
                        });
                    self.sources.predicate_establishments.push((
                        ensures_block,
                        terminal_check_tables::program::EstablishedCondition::AssemblyBlockEntry(
                            Box::from(block.label.as_ref()),
                        ),
                    ));
                    let ensures_arguments = self.assembly_edge_arguments(
                        &ensures_param_slots,
                        &ensures_field_specs,
                        block.source,
                    )?;
                    self.jump(ensures_block, ensures_arguments, block.source)?;
                    self.enter(ensures_block);
                }

                let fallthrough_dest =
                    |block_index: usize| -> (BlockId, &[usize], &[AssemblyFieldParam]) {
                        if block_index + 1 < count {
                            (
                                block_ids[block_index + 1]
                                    .expect("fallthrough target is reachable"),
                                block_param_slots.slice(block_index + 1),
                                block_field_param_specs.slice(block_index + 1),
                            )
                        } else {
                            (
                                exit_block.expect("exit block is reachable"),
                                &exit_param_slots,
                                &[],
                            )
                        }
                    };

                let rank_of = |target: usize| {
                    blocks
                        .get(target)
                        .and_then(|target_block| target_block.ranking)
                        .map(|slot| (slot, block_param_slots.slice(target)))
                };
                match block.exit {
                    AssemblyGraphExit::Fallthrough => {
                        let (dest, params, fields) = fallthrough_dest(index);
                        let arguments =
                            self.assembly_edge_arguments(params, fields, block.source)?;
                        if let Some((slot, slots)) = rank_of(index + 1) {
                            self.assembly_rank_edge(dest, slot, slots, &arguments)?;
                        }
                        self.jump(dest, arguments, block.source)?;
                    }
                    AssemblyGraphExit::Jump(target) => {
                        let dest = block_ids[target].expect("jump target is reachable");
                        let target_param_slots = block_param_slots.slice(target);
                        let target_field_specs = block_field_param_specs.slice(target);
                        let arguments = self.assembly_edge_arguments(
                            target_param_slots,
                            target_field_specs,
                            block.source,
                        )?;
                        if let Some((slot, slots)) = rank_of(target) {
                            self.assembly_rank_edge(dest, slot, slots, &arguments)?;
                        }
                        if is_straight_line_immediate_return
                            && target == index + 1
                            && target_field_specs.is_empty()
                        {
                            let mut adjacent_registers =
                                Vec::with_capacity(target_param_slots.len());
                            let mut all_hardware = true;
                            for &slot in target_param_slots {
                                if let Some(&(_, view)) = hardware_registers
                                    .iter()
                                    .find(|&&(register_slot, _)| register_slot == slot)
                                {
                                    adjacent_registers.push(view);
                                } else {
                                    all_hardware = false;
                                    break;
                                }
                            }
                            if all_hardware {
                                self.draft()?.assembly_exit =
                                    Some(terminal_psi::AssemblyExitConstraint::Adjacent {
                                        target: dest,
                                        registers: (adjacent_registers).into(),
                                    });
                            }
                        }
                        self.jump(dest, arguments, block.source)?;
                    }
                    AssemblyGraphExit::ZeroFlag {
                        zf_slot,
                        target,
                        when_set,
                    } => {
                        let Some(Bound::Scalar(cond)) = *self.slot_mut(zf_slot)? else {
                            return Err(crate::reject(
                                self.id,
                                block.source,
                                "assembly conditional branch requires an established zero flag",
                            ));
                        };
                        let taken_dest = block_ids[target].expect("branch target is reachable");
                        let taken_arguments = self.assembly_edge_arguments(
                            block_param_slots.slice(target),
                            block_field_param_specs.slice(target),
                            block.source,
                        )?;
                        let (fall_dest, fall_params, fall_fields) = fallthrough_dest(index);
                        let fall_arguments =
                            self.assembly_edge_arguments(fall_params, fall_fields, block.source)?;
                        if let Some((slot, slots)) = rank_of(target) {
                            self.assembly_rank_edge(taken_dest, slot, slots, &taken_arguments)?;
                        }
                        if let Some((slot, slots)) = rank_of(index + 1) {
                            self.assembly_rank_edge(fall_dest, slot, slots, &fall_arguments)?;
                        }
                        if when_set {
                            self.branch(
                                cond,
                                (taken_dest, taken_arguments),
                                (fall_dest, fall_arguments),
                                block.source,
                            )?;
                        } else {
                            self.branch(
                                cond,
                                (fall_dest, fall_arguments),
                                (taken_dest, taken_arguments),
                                block.source,
                            )?;
                        }
                    }
                    AssemblyGraphExit::Return => {
                        if let Some(expected_result) = result_type {
                            let mut preferred = None;
                            let mut single = None;
                            let mut initialized_count = 0usize;
                            for &(slot, view) in hardware_registers {
                                if matches!(self.slots.get(slot), Some(Some(Bound::Scalar(_)))) {
                                    initialized_count += 1;
                                    if initialized_count == 1 {
                                        single = Some((slot, view));
                                    }
                                    if preferred.is_none() && matches!(view.name(), "eax" | "w0") {
                                        preferred = Some((slot, view));
                                    }
                                }
                            }
                            let chosen =
                                preferred.or(if initialized_count == 1 { single } else { None });
                            let Some((slot, view)) = chosen else {
                                return Err(crate::reject(
                                    self.id,
                                    block.source,
                                    "checked assembly return needs an initialized scalar return register",
                                ));
                            };
                            let slot_type = self.slot_type(slot)?;
                            if slot_type.scalar() != expected_result.scalar() {
                                return Err(crate::reject(
                                    self.id,
                                    block.source,
                                    "the initialized register's scalar type does not agree with the assembly machine's declared result",
                                ));
                            }
                            let value = Expression {
                                call_context: None,
                                kind: ExpressionKind::Slot(slot),
                                result: Some(expected_result),
                                source: block.source,
                            };
                            if is_straight_line_immediate_return {
                                self.complete(
                                    &super::Target::AssemblyReturn(view, value),
                                    block.source,
                                )?;
                            } else {
                                self.complete_value(&value)?;
                            }
                        } else {
                            self.return_unit(block.source)?;
                        }
                    }
                    AssemblyGraphExit::PrivilegeExit => {
                        return Err(self.internal(
                            "privilege-exit block did not terminate in its instruction stream",
                        ));
                    }
                }
            }
            Ok(())
        })();
        self.assembly_hardware_entry = previous_hardware_entry;
        lowered_blocks_result?;

        // 8. Resume in the post-assembly continuation block if reachable.
        if let Some(exit_id) = exit_block {
            self.enter(exit_id);
            self.slots = entry_slots;
            for &slot in scratch_slots {
                *self.slot_mut(slot)? = Some(Bound::UninitializedRegister);
            }
            for &(slot, param_val) in &exit_parameters {
                *self.slot_mut(slot)? = Some(Bound::Scalar(param_val));
            }
            Ok(Reached::Value(()))
        } else {
            Ok(Reached::Ended(source))
        }
    }

    fn assembly_rank_value(
        &self,
        slot: usize,
        parameters: &[(usize, ValueId)],
    ) -> Checked<terminal_psi::TerminalIntegerRankValue> {
        let Some(ScalarType::Integer(integer_type)) = self.slot_type(slot)?.scalar() else {
            return Err(self.internal("assembly rank register is not an integer"));
        };
        let value = parameters
            .iter()
            .find(|(param, _)| *param == slot)
            .map(|(_, value)| *value)
            .ok_or_else(|| self.internal("assembly rank register is not a block parameter"))?;
        Ok(terminal_psi::TerminalIntegerRankValue {
            integer_type,
            value,
        })
    }

    /// Record the rank an edge into a ranked block passes: the argument
    /// bound to the target's rank register parameter.
    fn assembly_rank_edge(
        &mut self,
        target: BlockId,
        slot: usize,
        target_slots: &[usize],
        arguments: &[ValueId],
    ) -> Checked<()> {
        let Some(ScalarType::Integer(integer_type)) = self.slot_type(slot)?.scalar() else {
            return Err(self.internal("assembly rank register is not an integer"));
        };
        let value = target_slots
            .iter()
            .position(|&param| param == slot)
            .and_then(|param_index| arguments.get(param_index).copied())
            .ok_or_else(|| self.internal("assembly rank register is not a block parameter"))?;
        self.rank_assembly_transfer(
            target,
            terminal_psi::TerminalIntegerRankValue {
                integer_type,
                value,
            },
        )
    }

    fn is_immutable_machine_parameter(&self, slots: &[Option<Bound>], slot: usize) -> bool {
        let Some(Some(Bound::Scalar(value))) = slots.get(slot) else {
            return false;
        };
        matches!(
            self.tables.values.get(*value).map(|row| row.origin),
            Some(ValueOrigin::MachineParameter { .. })
        )
    }

    fn allocate_assembly_block_parameter(
        &mut self,
        block: BlockId,
        slot: usize,
        index: usize,
    ) -> Checked<ValueId> {
        let value_type = self.slot_type(slot)?;
        let scalar = value_type
            .scalar()
            .ok_or_else(|| self.internal("non-scalar assembly slot"))?;
        let position = self.position(index)?;
        let value = self.value(scalar, ValueOrigin::BlockParameter { block, position });
        self.parameter(block, value, scalar)?;
        self.qualify(value, value_type.qualification())?;
        Ok(value)
    }

    fn allocate_assembly_field_parameter(
        &mut self,
        block: BlockId,
        scalar: ScalarType,
        index: usize,
    ) -> Checked<ValueId> {
        let position = self.position(index)?;
        let value = self.value(scalar, ValueOrigin::BlockParameter { block, position });
        self.parameter(block, value, scalar)?;
        Ok(value)
    }

    fn assembly_clause_slots(
        &self,
        clauses: &[Proposition],
        scalar_clause_slots: &[usize],
        source: SourceOrigin,
    ) -> Checked<Vec<usize>> {
        let mut referenced = Vec::new();
        let mut seen = vec![false; self.slots.len()];
        for clause in clauses {
            let mut missing = false;
            clause.visit_value_ids(|value| {
                let index = usize::try_from(value.get() - 1).ok();
                if let Some(slot) =
                    index.and_then(|slot_index| scalar_clause_slots.get(slot_index).copied())
                {
                    if let Some(flag) = seen.get_mut(slot) {
                        if !*flag {
                            *flag = true;
                            referenced.push(slot);
                        }
                    } else if !referenced.contains(&slot) {
                        referenced.push(slot);
                    }
                } else {
                    missing = true;
                }
            });
            if missing {
                return Err(crate::reject(
                    self.id,
                    source,
                    "assembly block entry requires an initialized register on its incoming edge",
                ));
            }
        }
        Ok(referenced)
    }

    fn assembly_clause_fields(
        &self,
        clauses: &[Proposition],
        structural_clause_slots: &[usize],
        source: SourceOrigin,
    ) -> Checked<Vec<AssemblyFieldParam>> {
        let mut fields = Vec::new();
        let mut unsupported = false;
        for clause in clauses {
            clause.visit_scalar_terms(|term| {
                let (version, root, path) = match term {
                    ScalarTerm::IntegerField {
                        version,
                        root,
                        path,
                        ..
                    }
                    | ScalarTerm::BooleanField {
                        version,
                        root,
                        path,
                        ..
                    }
                    | ScalarTerm::IeeeFloatField {
                        version,
                        root,
                        path,
                        ..
                    } => (*version, *root, path),
                    _ => return,
                };
                if version != ContentPlaceVersion::Current {
                    unsupported = true;
                    return;
                }
                let index = usize::try_from(root.get() - 1).ok();
                let Some(slot) =
                    index.and_then(|slot_index| structural_clause_slots.get(slot_index).copied())
                else {
                    unsupported = true;
                    return;
                };
                let candidate = AssemblyFieldParam {
                    formal_root: root,
                    slot,
                    path: path.clone(),
                    scalar_type: term.scalar_type(),
                };
                if !fields.contains(&candidate) {
                    fields.push(candidate);
                }
            });
        }
        if unsupported {
            return Err(crate::reject(
                self.id,
                source,
                "assembly block clause names structural storage outside its checked scope",
            ));
        }
        Ok(fields)
    }

    fn substitute_assembly_clauses(
        &self,
        clauses: &[Proposition],
        scalar_clause_slots: &[usize],
        block_parameters: &[(usize, ValueId)],
        field_params: &[(AssemblyFieldParam, ValueId)],
        slots: &[Option<Bound>],
        source: SourceOrigin,
    ) -> Checked<Proposition> {
        let mut parameter_by_slot = vec![None::<ValueId>; slots.len()];
        for &(slot, param_val) in block_parameters {
            if let Some(entry) = parameter_by_slot.get_mut(slot)
                && entry.is_none()
            {
                *entry = Some(param_val);
            }
        }
        let placeholder = ValueId::new(1).expect("nonzero value id");
        let mut actuals = vec![placeholder; scalar_clause_slots.len()];
        for (index, &slot) in scalar_clause_slots.iter().enumerate() {
            if let Some(param_val) = parameter_by_slot.get(slot).copied().flatten() {
                actuals[index] = param_val;
            } else if let Some(Some(Bound::Scalar(value))) = slots.get(slot)
                && matches!(
                    self.tables.values.get(*value).map(|row| row.origin),
                    Some(ValueOrigin::MachineParameter { .. })
                )
            {
                actuals[index] = *value;
            }
        }
        let mut predicates = Vec::with_capacity(clauses.len());
        for clause in clauses {
            let mut valid = true;
            clause.visit_value_ids(|value| {
                let index = usize::try_from(value.get() - 1).ok();
                let Some(slot) =
                    index.and_then(|slot_index| scalar_clause_slots.get(slot_index).copied())
                else {
                    valid = false;
                    return;
                };
                valid &= parameter_by_slot.get(slot).copied().flatten().is_some()
                    || self.is_immutable_machine_parameter(slots, slot);
            });
            if !valid {
                return Err(crate::reject(
                    self.id,
                    source,
                    "assembly block entry requires an initialized register on its incoming edge",
                ));
            }
            let mut bindings = AssemblyClauseBindings {
                actuals: &actuals,
                field_params,
            };
            let substituted = substitute_clause(clause, &mut bindings)
                .map_err(|detail| crate::reject(self.id, source, detail))?;
            predicates.push(canonical::canonical_clause(substituted, self.id)?);
        }
        canonical::conjunction(predicates, self.id)
    }

    fn assembly_edge_arguments(
        &mut self,
        parameter_slots: &[usize],
        field_parameters: &[AssemblyFieldParam],
        source: SourceOrigin,
    ) -> Checked<Vec<ValueId>> {
        let mut arguments = Vec::with_capacity(parameter_slots.len() + field_parameters.len());
        for &slot in parameter_slots {
            match *self.slot_mut(slot)? {
                Some(Bound::Scalar(value)) => arguments.push(value),
                Some(Bound::Home(_)) => {
                    let expression = Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(slot),
                        result: Some(self.slot_type(slot)?),
                        source,
                    };
                    match self.scalar(&expression)? {
                        Reached::Value(value) => arguments.push(value),
                        Reached::Ended(_) => {
                            return Err(self.internal("loading assembly slot home terminated"));
                        }
                    }
                }
                Some(Bound::UninitializedRegister) => {
                    return Err(crate::reject(
                        self.id,
                        source,
                        "assembly edge carries an uninitialized register",
                    ));
                }
                _ => {
                    return Err(self.internal("assembly edge slot has no scalar binding"));
                }
            }
        }
        for field in field_parameters {
            arguments.push(self.load_assembly_field_argument(field, source)?);
        }
        Ok(arguments)
    }

    fn load_assembly_field_argument(
        &mut self,
        field: &AssemblyFieldParam,
        source: SourceOrigin,
    ) -> Checked<ValueId> {
        let mut current_type = self.slot_type(field.slot)?;
        let mut expression = Expression {
            call_context: None,
            kind: ExpressionKind::Slot(field.slot),
            result: Some(current_type),
            source,
        };
        for segment in &field.path {
            match segment {
                CanonicalStructuralPathSegment::Field(field_id) => {
                    let ValueType::Record(record, ..) = current_type else {
                        return Err(self.internal("assembly field projection base is not a record"));
                    };
                    let (field_index, field_type) = self
                        .record_type(record)?
                        .fields()
                        .iter()
                        .enumerate()
                        .find_map(|(field_index, row)| {
                            (row.id == *field_id).then_some((field_index, row.value_type))
                        })
                        .ok_or_else(|| {
                            self.internal("assembly field projection names no field of its record")
                        })?;
                    current_type = field_type;
                    expression = Expression {
                        call_context: None,
                        kind: ExpressionKind::Field {
                            base: std::sync::Arc::new(expression),
                            field: field_index,
                        },
                        result: Some(current_type),
                        source,
                    };
                }
                CanonicalStructuralPathSegment::Referent => {
                    let ValueType::Record(record, qualification, regions) = current_type else {
                        return Err(
                            self.internal("assembly referent projection base is not a reference")
                        );
                    };
                    let crate::StorageShape::Reference { referent, .. } =
                        self.record_type(record)?.shape
                    else {
                        return Err(
                            self.internal("assembly referent projection is not a reference type")
                        );
                    };
                    current_type = match self.record_type(referent)?.shape {
                        crate::StorageShape::PrimitiveScalar {
                            scalar_type,
                            qualification,
                        } => ValueType::Scalar(scalar_type, qualification),
                        _ => ValueType::Record(referent, qualification, regions),
                    };
                    expression = Expression {
                        call_context: None,
                        kind: ExpressionKind::Referent(std::sync::Arc::new(expression)),
                        result: Some(current_type),
                        source,
                    };
                }
                _ => {
                    return Err(crate::reject(
                        self.id,
                        source,
                        "assembly block clause structural projection is outside checked scalar fields",
                    ));
                }
            }
        }
        match self.scalar(&expression)? {
            Reached::Value(value) => Ok(value),
            Reached::Ended(_) => Err(self.internal("loading assembly structural field terminated")),
        }
    }
}

// Flat two-allocation per-block slice pool replacing `vec![Vec::<T>::new(); count]`.
struct BlockSlicePool<T> {
    ranges: Vec<(u32, u32)>, // [start, end) slice into `items` per block index.
    items: Vec<T>,
}

impl<T> BlockSlicePool<T> {
    fn new(block_count: usize) -> Self {
        Self {
            ranges: vec![(0, 0); block_count],
            items: Vec::new(),
        }
    }

    fn begin_block(&self) -> u32 {
        self.items.len() as u32
    }

    fn push(&mut self, item: T) {
        self.items.push(item);
    }

    fn extend_from_slice(&mut self, slice: &[T])
    where
        T: Clone,
    {
        self.items.extend_from_slice(slice);
    }

    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        self.items.extend(iter);
    }

    fn finish_block(&mut self, block_index: usize, start: u32) {
        self.ranges[block_index] = (start, self.items.len() as u32);
    }

    fn slice(&self, block_index: usize) -> &[T] {
        let Some(&(start, end)) = self.ranges.get(block_index) else {
            return &[];
        };
        &self.items[start as usize..end as usize]
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BlockSlicePool, build_directed_edge_csr, mark_cyclic_reachable_blocks_scc,
        solve_assembly_must_init_worklist,
    };

    #[test]
    fn tarjan_scc_and_must_init_worklist_handle_cycles_kills_and_unreachable_blocks() {
        let reachable = [true, true, true, true, false];
        let mut forward = vec![(0, 1), (1, 2), (1, 3), (2, 1), (3, 3), (4, 4), (1, 2)];
        let mut reverse = forward.iter().map(|&(src, dst)| (dst, src)).collect();
        let (succ_offsets, succ_targets) = build_directed_edge_csr(5, &mut forward);
        let (pred_offsets, pred_sources) = build_directed_edge_csr(5, &mut reverse);

        let on_cycle =
            mark_cyclic_reachable_blocks_scc(5, &reachable, &succ_offsets, &succ_targets);
        assert_eq!(on_cycle, vec![false, true, true, true, false]);

        let in_init = solve_assembly_must_init_worklist(
            5,
            1,
            &[0u64],
            &[7u64],
            &reachable,
            &[3u64, 0u64, 4u64, 0u64, 7u64],
            &[0u64, 2u64, 0u64, 0u64, 0u64],
            &succ_offsets,
            &succ_targets,
            &pred_offsets,
            &pred_sources,
        );
        assert_eq!(in_init, vec![0u64, 1u64, 1u64, 1u64, 0u64]);

        let in_init_seeded = solve_assembly_must_init_worklist(
            5,
            1,
            &[4u64],
            &[7u64],
            &reachable,
            &[3u64, 0u64, 4u64, 0u64, 7u64],
            &[0u64, 2u64, 0u64, 0u64, 0u64],
            &succ_offsets,
            &succ_targets,
            &pred_offsets,
            &pred_sources,
        );
        assert_eq!(in_init_seeded, vec![4u64, 5u64, 5u64, 5u64, 0u64]);
    }

    #[test]
    fn block_slice_pool_isolates_block_slices_and_handles_empty_or_oob_blocks() {
        let mut pool = BlockSlicePool::<usize>::new(4);
        let s0 = pool.begin_block();
        pool.extend_from_slice(&[2, 5]);
        pool.finish_block(0, s0);

        let s2 = pool.begin_block();
        pool.push(9);
        pool.finish_block(2, s2);

        assert_eq!(pool.slice(0), &[2, 5]);
        assert_eq!(pool.slice(1), &[]);
        assert_eq!(pool.slice(2), &[9]);
        assert_eq!(pool.slice(3), &[]);
        assert_eq!(pool.slice(7), &[]);
    }
}
