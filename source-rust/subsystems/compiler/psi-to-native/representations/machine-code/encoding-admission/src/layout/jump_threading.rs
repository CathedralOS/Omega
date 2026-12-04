//! Check redirects against the original blocks and independently decode their final bytes.
use machine_code::layout::relaxation_policy::OptimizedX86BranchRelaxationError as Error;
use machine_code::{
    EncodedControlIndex, ResolvedBranchEvidence, ResolvedMachineLayout, ResolvedSelectedFormRow,
    ResolvedSelectedFunctionLayout,
};
use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use selected_instructions::SelectedBlockId;
use std::collections::BTreeMap;
use target::Architecture;

/// Walk backwards from blocks containing work. This identifies the terminal
/// destination without trusting any intermediate branch in the rewritten layout.
/// Cycles and their predecessors have no terminal destination.
fn exits(
    function: &ResolvedSelectedFunctionLayout,
) -> BTreeMap<SelectedBlockId, (SelectedBlockId, u64)> {
    let mut incoming = BTreeMap::<_, Vec<_>>::new();
    let mut pending = Vec::new();
    for block in &function.blocks {
        if let [row] = block.instructions.as_slice()
            && let Some(ResolvedBranchEvidence::Jump(jump)) = row.branch.as_deref()
            && matches!(row.bytes.as_slice(), [0xe9, _, _, _, _])
        {
            incoming
                .entry(jump.target_block)
                .or_default()
                .push(block.block);
        } else {
            pending.push((block.block, (block.block, block.offset)));
        }
    }
    let mut destinations = BTreeMap::new();
    while let Some((block, end)) = pending.pop() {
        destinations.insert(block, end);
        if let Some(predecessors) = incoming.remove(&block) {
            pending.extend(predecessors.into_iter().map(|pred| (pred, end)));
        }
    }
    destinations
}

pub fn validate(
    before: &ResolvedMachineLayout,
    after: &ResolvedMachineLayout,
    controls: &[EncodedControlIndex],
    budget: OptimizationWorkBudget,
    usage: OptimizationWorkUsage,
) -> Result<(), Error> {
    if before.target.architecture != Architecture::X86_64
        || before.target != after.target
        || before.roots() != after.roots()
        || before.selected != after.selected
        || before.policy != after.policy
        || before.functions.len() != after.functions.len()
        || before.functions.len() != controls.len()
        || !usage.within(budget)
    {
        return Err(Error::ArtifactMismatch);
    }
    let mut count = OptimizationWorkUsage {
        iterations: 1,
        ..Default::default()
    };
    for ((old, new), forms) in before.functions.iter().zip(&after.functions).zip(controls) {
        if old.machine != new.machine
            || old.byte_count != new.byte_count
            || old.blocks.len() != new.blocks.len()
        {
            return Err(Error::ArtifactMismatch);
        }
        let exits = exits(old);
        for (original, block) in old.blocks.iter().zip(&new.blocks) {
            if original.block != block.block
                || original.offset != block.offset
                || original.byte_count != block.byte_count
                || original.instructions.len() != block.instructions.len()
            {
                return Err(Error::ArtifactMismatch);
            }
            for (source, row) in original.instructions.iter().zip(&block.instructions) {
                let Some(previous) = source.branch.as_deref() else {
                    if source != row {
                        return Err(Error::ArtifactMismatch);
                    }
                    continue;
                };
                count.rule_evaluations += 1;
                let old_id = match previous {
                    ResolvedBranchEvidence::Jump(jump) => jump.target_block,
                    ResolvedBranchEvidence::Conditional(branch) => branch.when_taken_block,
                };
                let Some(&(id, offset)) = exits.get(&old_id).filter(|(id, _)| *id != old_id) else {
                    if source != row {
                        return Err(Error::ArtifactMismatch);
                    }
                    continue;
                };
                let form = forms
                    .get(source.instruction)
                    .and_then(|forms| forms.matching(source.alternative, source.bytes.len()))
                    .ok_or(Error::ArtifactMismatch)?;
                let delta = i64::try_from(i128::from(offset) - i128::from(source.offset))
                    .map_err(|_| Error::OffsetOverflow)?;
                if !form.reaches(delta).map_err(|_| Error::ArtifactMismatch)? {
                    if source != row {
                        return Err(Error::ArtifactMismatch);
                    }
                    continue;
                }
                check_row(source, row, previous, id, offset, form)?;
                count.candidates += 1;
                count.commits += 1;
                count.validation_steps += 1;
            }
        }
    }
    if usage != count {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}

fn check_row(
    source: &ResolvedSelectedFormRow,
    row: &ResolvedSelectedFormRow,
    previous: &ResolvedBranchEvidence,
    dest: SelectedBlockId,
    offset: u64,
    form: &machine_code::EncodedBranchAlternative,
) -> Result<(), Error> {
    let mut expected = previous.clone();
    let (target, at, displacement) = match &mut expected {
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
    *target = dest;
    *at = offset;
    *displacement = i64::try_from(
        i128::from(offset) - i128::from(source.offset) - i128::from(form.reference_offset),
    )
    .map_err(|_| Error::OffsetOverflow)?;
    if source.instruction != row.instruction
        || source.alternative != row.alternative
        || source.offset != row.offset
        || source.internal_machine_fixup != row.internal_machine_fixup
        || source.normalized_foreign_call_fixup != row.normalized_foreign_call_fixup
        || source.image_address_fixup != row.image_address_fixup
        || row.branch.as_deref() != Some(&expected)
        || form.read_target(&row.bytes, source.offset, Architecture::X86_64) != Some(offset)
    {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}
