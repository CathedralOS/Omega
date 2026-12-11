//! Bypass blocks whose only instruction is a direct x86 jump. All row widths
//! stay fixed, so only a redirected branch's displacement needs patching.
use crate::x86_branch_relaxation::charge;
use machine_code::layout::relaxation_policy::{
    OptimizedX86BranchRelaxationError as Error, X86BranchRelaxationWorkAxis as Axis,
};
use machine_code::{EncodedControlIndex, ResolvedBranchEvidence, ResolvedSelectedFunctionLayout};
use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use selected_instructions::SelectedBlockId;

#[derive(Clone, Copy)]
enum Destination {
    Forward(usize),
    Visiting,
    Cycle,
    End(SelectedBlockId, u64),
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
    indices: &[(SelectedBlockId, usize)],
    result: &mut Vec<Destination>,
    path: &mut Vec<usize>,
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
                    lookup_block_index(indices, jump.target_block)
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
    // Resolve the exit of every forwarding chain. A chain entering a loop keeps
    // its original branches, including the branch entering the loop.
    path.clear();
    for start in 0..result.len() {
        let mut cursor = start;
        let exit = loop {
            match result[cursor] {
                Destination::Forward(next) => {
                    path.push(cursor);
                    result[cursor] = Destination::Visiting;
                    cursor = next;
                }
                Destination::Visiting => break Destination::Cycle,
                known => break known,
            }
        };
        for position in path.drain(..) {
            result[position] = exit;
        }
    }
    Ok(())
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
    let mut indices = Vec::new();
    let mut exits = Vec::new();
    let mut path = Vec::new();
    for (function, forms) in functions.iter_mut().zip(controls) {
        fill_block_indices(function, &mut indices);
        destinations(function, &indices, &mut exits, &mut path)?;
        for row in function.blocks.iter_mut().flat_map(|b| &mut b.instructions) {
            let Some(branch) = row.branch.as_deref_mut() else {
                continue;
            };
            charge(
                &mut usage.rule_evaluations,
                budget.rule_evaluations(),
                Axis::RuleEvaluations,
            )?;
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
            let index =
                lookup_block_index(&indices, *target).ok_or(Error::MissingTargetBlock(*target))?;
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
