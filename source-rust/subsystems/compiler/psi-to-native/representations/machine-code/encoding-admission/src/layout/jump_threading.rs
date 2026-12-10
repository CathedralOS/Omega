//! Check redirects against the original blocks and independently decode their final bytes.
use machine_code::layout::relaxation_policy::OptimizedX86BranchRelaxationError as Error;
use machine_code::{
    EncodedControlIndex, ResolvedBranchEvidence, ResolvedMachineLayout, ResolvedSelectedFormRow,
    ResolvedSelectedFunctionLayout,
};
use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use selected_instructions::SelectedBlockId;
use target::Architecture;

/// Resolve terminal destinations across trampoline chains via O(B) path
/// compression without trusting any rewritten intermediate branch.
/// Cycles and their predecessors have no terminal destination.
struct TrampolineExits {
    positions: Vec<(SelectedBlockId, usize)>,
    destinations: Vec<Option<(SelectedBlockId, u64)>>,
}

impl TrampolineExits {
    fn from_function(function: &ResolvedSelectedFunctionLayout) -> Self {
        let count = function.blocks.len();
        let mut positions: Vec<(SelectedBlockId, usize)> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(idx, block)| (block.block, idx))
            .collect();
        if !positions.is_sorted_by_key(|(id, _)| *id) {
            positions.sort_unstable_by_key(|(id, _)| *id);
        }
        let pos_of = |id: SelectedBlockId| -> Option<usize> {
            positions
                .binary_search_by_key(&id, |(block_id, _)| *block_id)
                .ok()
                .map(|pos| positions[pos].1)
        };

        #[derive(Clone, Copy)]
        enum State {
            Forward(usize),
            Visiting,
            Cycle,
            End(SelectedBlockId, u64),
        }

        let mut states: Vec<State> = function
            .blocks
            .iter()
            .map(|block| {
                if let [row] = block.instructions.as_slice()
                    && let Some(ResolvedBranchEvidence::Jump(jump)) = row.branch.as_deref()
                    && matches!(row.bytes.as_slice(), [0xe9, _, _, _, _])
                {
                    match pos_of(jump.target_block) {
                        Some(next) => State::Forward(next),
                        None => State::Cycle,
                    }
                } else {
                    State::End(block.block, block.offset)
                }
            })
            .collect();

        let mut path = Vec::new();
        for start in 0..count {
            let mut cur = start;
            let exit = loop {
                match states[cur] {
                    State::Forward(next) => {
                        path.push(cur);
                        states[cur] = State::Visiting;
                        cur = next;
                    }
                    State::Visiting => break State::Cycle,
                    known => break known,
                }
            };
            for node in path.drain(..) {
                states[node] = exit;
            }
        }

        let destinations = states
            .into_iter()
            .map(|state| match state {
                State::End(block, offset) => Some((block, offset)),
                State::Forward(_) | State::Visiting | State::Cycle => None,
            })
            .collect();

        Self {
            positions,
            destinations,
        }
    }

    fn get(&self, id: SelectedBlockId) -> Option<(SelectedBlockId, u64)> {
        let pos = self
            .positions
            .binary_search_by_key(&id, |(block_id, _)| *block_id)
            .ok()?;
        self.destinations[self.positions[pos].1]
    }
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
        let exits = TrampolineExits::from_function(old);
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
                let Some((id, offset)) = exits.get(old_id).filter(|(id, _)| *id != old_id) else {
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
