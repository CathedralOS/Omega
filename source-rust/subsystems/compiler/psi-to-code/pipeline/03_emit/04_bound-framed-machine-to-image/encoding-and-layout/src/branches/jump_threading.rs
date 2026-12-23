// We bypass x86-64 relay blocks whose only instruction is a 5-byte `jmp rel32`
// (`0xe9`) without changing any row width, patching only redirected branch displacements.
use crate::x86_branch_relaxation::{charge, charge_count};
use machine_code::layout::relaxation_policy::{
    OptimizedX86BranchRelaxationError as Error, X86BranchRelaxationWorkAxis as Axis,
};
use machine_code::{EncodedControlIndex, ResolvedBranchEvidence, ResolvedSelectedFunctionLayout};
use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use selected_instructions::SelectedBlockId;

#[derive(Clone, Copy)]
enum Destination {
    Forward(usize),            // Unvisited relay block pointing to the next block index.
    Visiting(usize), // Active DFS node; keeps its `next` link so the unwind pass overwrites the chain in place.
    Cycle,           // Relay chain loops back onto itself; incoming branches stay unchanged.
    End(SelectedBlockId, u64), // Non-relay terminal block and its byte offset.
}

#[derive(Clone, Copy)]
enum BlockIndex<'a> {
    Direct(&'a [machine_code::ResolvedSelectedBlockLayout]), // Blocks already sorted by `SelectedBlockId`.
    Sorted(&'a [(SelectedBlockId, usize)]), // Scratch `(id, block_index)` table for unsorted block layouts.
}

impl BlockIndex<'_> {
    fn lookup(self, block: SelectedBlockId) -> Option<usize> {
        match self {
            Self::Direct(blocks) => lookup_sorted_block(blocks, block),
            Self::Sorted(indices) => lookup_block_index(indices, block),
        }
    }
}

fn fill_block_indices(
    function: &ResolvedSelectedFunctionLayout,
    indices: &mut Vec<(SelectedBlockId, usize)>,
) {
    indices.clear();
    indices.reserve(function.blocks.len());
    for (i, b) in function.blocks.iter().enumerate() {
        indices.push((b.block, i));
    }
    if !indices.is_sorted_by_key(|(id, _)| *id) {
        indices.sort_unstable_by_key(|(id, _)| *id);
    }
}

fn lookup_block_index(
    indices: &[(SelectedBlockId, usize)],
    block: SelectedBlockId,
) -> Option<usize> {
    if let Some(&(id, index)) = indices.get(block.0 as usize)
        && id == block
    {
        return Some(index);
    }
    indices
        .binary_search_by_key(&block, |(id, _)| *id)
        .ok()
        .map(|pos| indices[pos].1)
}

fn destinations(
    function: &ResolvedSelectedFunctionLayout,
    block_index: BlockIndex<'_>,
    result: &mut Vec<Destination>,
) -> Result<(), Error> {
    result.clear();
    result.reserve(function.blocks.len());
    let mut any_forward = false;
    for block in &function.blocks {
        let dest = match block.instructions.as_slice() {
            [row]
                if let Some(ResolvedBranchEvidence::Jump(jump)) = row.branch.as_deref()
                    && matches!(row.bytes.as_slice(), [0xe9, _, _, _, _]) =>
            {
                any_forward = true;
                Destination::Forward(
                    block_index
                        .lookup(jump.target_block)
                        .ok_or(Error::MissingTargetBlock(jump.target_block))?,
                )
            }
            _ => Destination::End(block.block, block.offset),
        };
        result.push(dest);
    }
    if !any_forward {
        return Ok(());
    }
    // Resolve the exit of every forwarding chain in place without an auxiliary
    // path buffer: `Visiting(next)` preserves the chain links so the second pass
    // overwrites only visited nodes (including cycles and self-loops) in O(n) total.
    for start in 0..result.len() {
        if !matches!(result[start], Destination::Forward(_)) {
            continue;
        }
        let mut cursor = start;
        let exit = loop {
            match result[cursor] {
                Destination::Forward(next) => {
                    result[cursor] = Destination::Visiting(next);
                    cursor = next;
                }
                Destination::Visiting(_) => break Destination::Cycle,
                known @ Destination::Cycle | known @ Destination::End(..) => break known,
            }
        };
        let mut back = start;
        while let Destination::Visiting(next) = result[back] {
            result[back] = exit;
            back = next;
        }
    }
    Ok(())
}

fn has_forwarding_block(function: &ResolvedSelectedFunctionLayout) -> bool {
    function.blocks.iter().any(|block| {
        matches!(
            block.instructions.as_slice(),
            [row]
                if matches!(row.branch.as_deref(), Some(ResolvedBranchEvidence::Jump(_)))
                    && matches!(row.bytes.as_slice(), [0xe9, _, _, _, _])
        )
    })
}

fn lookup_sorted_block(
    blocks: &[machine_code::ResolvedSelectedBlockLayout],
    block: SelectedBlockId,
) -> Option<usize> {
    let direct = block.0 as usize;
    if blocks.get(direct).is_some_and(|entry| entry.block == block) {
        return Some(direct);
    }
    blocks
        .binary_search_by_key(&block, |entry| entry.block)
        .ok()
}

fn thread_one_function(
    function: &mut ResolvedSelectedFunctionLayout,
    forms: &EncodedControlIndex,
    budget: OptimizationWorkBudget,
    indices: &mut Vec<(SelectedBlockId, usize)>,
    exits: &mut Vec<Destination>,
) -> Result<OptimizationWorkUsage, Error> {
    let mut usage = OptimizationWorkUsage::default();
    let blocks_sorted = function.blocks.is_sorted_by_key(|block| block.block);
    if !blocks_sorted {
        fill_block_indices(function, indices);
    }
    // Even without relay blocks, we still charge `rule_evaluations` and
    // validate every target so budget usage and `MissingTargetBlock` errors
    // match the full threading path.
    if !has_forwarding_block(function) {
        let block_index = if blocks_sorted {
            BlockIndex::Direct(&function.blocks)
        } else {
            BlockIndex::Sorted(indices)
        };
        for row in function.blocks.iter().flat_map(|b| &b.instructions) {
            let Some(branch) = row.branch.as_deref() else {
                continue;
            };
            charge(
                &mut usage.rule_evaluations,
                budget.rule_evaluations(),
                Axis::RuleEvaluations,
            )?;
            let target = match branch {
                ResolvedBranchEvidence::Jump(j) => j.target_block,
                ResolvedBranchEvidence::Conditional(c) => c.when_taken_block,
            };
            if block_index.lookup(target).is_none() {
                return Err(Error::MissingTargetBlock(target));
            }
        }
        return Ok(usage);
    }
    let block_index = if blocks_sorted {
        BlockIndex::Direct(&function.blocks)
    } else {
        BlockIndex::Sorted(indices)
    };
    destinations(function, block_index, exits)?;
    for block_idx in 0..function.blocks.len() {
        for row_idx in 0..function.blocks[block_idx].instructions.len() {
            let target_id = {
                let row = &function.blocks[block_idx].instructions[row_idx];
                let Some(branch) = row.branch.as_deref() else {
                    continue;
                };
                match branch {
                    ResolvedBranchEvidence::Jump(j) => j.target_block,
                    ResolvedBranchEvidence::Conditional(c) => c.when_taken_block,
                }
            };
            charge(
                &mut usage.rule_evaluations,
                budget.rule_evaluations(),
                Axis::RuleEvaluations,
            )?;
            let index = if blocks_sorted {
                lookup_sorted_block(&function.blocks, target_id)
            } else {
                lookup_block_index(indices, target_id)
            }
            .ok_or(Error::MissingTargetBlock(target_id))?;
            let row = &mut function.blocks[block_idx].instructions[row_idx];
            let Some(branch) = row.branch.as_deref_mut() else {
                return Err(Error::MalformedBranch(row.instruction));
            };
            let elided_jump =
                row.bytes.is_empty() && matches!(branch, ResolvedBranchEvidence::Jump(_));
            let (target, offset, displacement) = match branch {
                ResolvedBranchEvidence::Jump(j) => (
                    &mut j.target_block,
                    &mut j.target_offset,
                    &mut j.byte_displacement,
                ),
                ResolvedBranchEvidence::Conditional(c) => (
                    &mut c.when_taken_block,
                    &mut c.when_taken_offset,
                    &mut c.byte_displacement,
                ),
            };
            // Baseline layout may have elided a jump into a relay. Threading
            // preserves widths, so this edge has no displacement to patch.
            if elided_jump {
                if *offset != row.offset || *displacement != 0 {
                    return Err(Error::MalformedBranch(row.instruction));
                }
                continue;
            }
            let Destination::End(end, end_offset) = exits[index] else {
                continue;
            };
            if *target == end {
                continue;
            }
            let form = forms
                .get(row.instruction)
                .and_then(|forms| forms.matching(row.alternative, row.bytes.len()))
                .ok_or(Error::MalformedBranch(row.instruction))?;
            let delta = i64::try_from(i128::from(end_offset) - i128::from(row.offset))
                .map_err(|_| Error::OffsetOverflow)?;
            if !form
                .reaches(delta)
                .map_err(|_| Error::MalformedBranch(row.instruction))?
            {
                continue;
            }
            charge(&mut usage.candidates, budget.candidates(), Axis::Candidates)?;
            charge(
                &mut usage.validation_steps,
                budget.validation_steps(),
                Axis::ValidationSteps,
            )?;
            charge(&mut usage.commits, budget.commits(), Axis::Commits)?;
            row.bytes = form
                .patch(delta)
                .map_err(|_| Error::MalformedBranch(row.instruction))?;
            *target = end;
            *offset = end_offset;
            *displacement = delta
                .checked_sub(i64::from(form.reference_offset))
                .ok_or(Error::OffsetOverflow)?;
        }
    }
    Ok(usage)
}

pub(super) fn thread(
    functions: &mut [ResolvedSelectedFunctionLayout],
    controls: &[EncodedControlIndex],
    budget: OptimizationWorkBudget,
) -> Result<OptimizationWorkUsage, Error> {
    if functions.len() != controls.len() {
        return Err(Error::ArtifactMismatch);
    }
    let mut usage = OptimizationWorkUsage {
        iterations: 1,
        ..Default::default()
    };
    let per_function = if worker_budget::current_workers() > 1 && functions.len() >= 2 {
        use worker_budget::prelude::*;
        functions
            .par_iter_mut()
            .zip(controls.par_iter())
            .map_init(
                || (Vec::new(), Vec::new()),
                |(indices, exits), (function, forms)| {
                    thread_one_function(function, forms, budget, indices, exits)
                },
            )
            .collect::<Result<Vec<_>, _>>()?
    } else {
        let mut indices = Vec::new();
        let mut exits = Vec::new();
        functions
            .iter_mut()
            .zip(controls)
            .map(|(function, forms)| {
                thread_one_function(function, forms, budget, &mut indices, &mut exits)
            })
            .collect::<Result<Vec<_>, _>>()?
    };
    for part in per_function {
        charge_count(
            &mut usage.rule_evaluations,
            part.rule_evaluations,
            budget.rule_evaluations(),
            Axis::RuleEvaluations,
        )?;
        charge_count(
            &mut usage.candidates,
            part.candidates,
            budget.candidates(),
            Axis::Candidates,
        )?;
        charge_count(
            &mut usage.validation_steps,
            part.validation_steps,
            budget.validation_steps(),
            Axis::ValidationSteps,
        )?;
        charge_count(
            &mut usage.commits,
            part.commits,
            budget.commits(),
            Axis::Commits,
        )?;
    }
    Ok(usage)
}
