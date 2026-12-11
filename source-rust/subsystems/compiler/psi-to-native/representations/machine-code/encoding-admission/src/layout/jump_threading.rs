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

fn trampoline_target(block: &machine_code::ResolvedSelectedBlockLayout) -> Option<SelectedBlockId> {
    if let [row] = block.instructions.as_slice()
        && let Some(ResolvedBranchEvidence::Jump(jump)) = row.branch.as_deref()
        && matches!(row.bytes.as_slice(), [0xe9, _, _, _, _])
    {
        Some(jump.target_block)
    } else {
        None
    }
}

impl TrampolineExits {
    fn from_function(function: &ResolvedSelectedFunctionLayout) -> Self {
        if !function
            .blocks
            .iter()
            .any(|block| trampoline_target(block).is_some())
        {
            return Self {
                positions: Vec::new(),
                destinations: Vec::new(),
            };
        }
        let count = function.blocks.len();
        let mut positions: Vec<(SelectedBlockId, usize)> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(block_index, block)| (block.block, block_index))
            .collect();
        if !positions.is_sorted_by_key(|(id, _)| *id) {
            positions.sort_unstable_by_key(|(id, _)| *id);
        }
        let find_block_index = |id: SelectedBlockId| -> Option<usize> {
            positions
                .binary_search_by_key(&id, |(block_id, _)| *block_id)
                .ok()
                .map(|block_lookup_index| positions[block_lookup_index].1)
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
                if let Some(target_block) = trampoline_target(block) {
                    match find_block_index(target_block) {
                        Some(next_block_index) => State::Forward(next_block_index),
                        None => State::Cycle,
                    }
                } else {
                    State::End(block.block, block.offset)
                }
            })
            .collect();

        let mut path = Vec::new();
        for start_block_index in 0..count {
            let mut current_block_index = start_block_index;
            let exit = loop {
                match states[current_block_index] {
                    State::Forward(next_block_index) => {
                        path.push(current_block_index);
                        states[current_block_index] = State::Visiting;
                        current_block_index = next_block_index;
                    }
                    State::Visiting => break State::Cycle,
                    known => break known,
                }
            };
            for visited_block_index in path.drain(..) {
                states[visited_block_index] = exit;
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
        if self.positions.is_empty() {
            return None;
        }
        let block_lookup_index = self
            .positions
            .binary_search_by_key(&id, |(block_id, _)| *block_id)
            .ok()?;
        self.destinations[self.positions[block_lookup_index].1]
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

fn branch_matches_redirect(
    previous: &ResolvedBranchEvidence,
    actual: &ResolvedBranchEvidence,
    destination_block: SelectedBlockId,
    destination_offset: u64,
    displacement: i64,
) -> bool {
    match (previous, actual) {
        (ResolvedBranchEvidence::Jump(prev), ResolvedBranchEvidence::Jump(curr)) => {
            let machine_code::ResolvedJumpEvidence {
                source_block,
                target_edge,
                target_block: _,
                target_offset: _,
                byte_displacement: _,
                decoded_effects,
            } = prev;
            curr.source_block == *source_block
                && curr.target_edge == *target_edge
                && curr.target_block == destination_block
                && curr.target_offset == destination_offset
                && curr.byte_displacement == displacement
                && curr.decoded_effects == *decoded_effects
        }
        (ResolvedBranchEvidence::Conditional(prev), ResolvedBranchEvidence::Conditional(curr)) => {
            let machine_code::ResolvedConditionalBranchEvidence {
                predicate,
                source_block,
                when_taken_edge,
                when_taken_block: _,
                when_taken_offset: _,
                when_fallthrough_edge,
                when_fallthrough_block,
                when_fallthrough_offset,
                byte_displacement: _,
                decoded_register_reads,
                decoded_effects,
            } = prev;
            curr.predicate == *predicate
                && curr.source_block == *source_block
                && curr.when_taken_edge == *when_taken_edge
                && curr.when_taken_block == destination_block
                && curr.when_taken_offset == destination_offset
                && curr.when_fallthrough_edge == *when_fallthrough_edge
                && curr.when_fallthrough_block == *when_fallthrough_block
                && curr.when_fallthrough_offset == *when_fallthrough_offset
                && curr.byte_displacement == displacement
                && curr.decoded_register_reads == *decoded_register_reads
                && curr.decoded_effects == *decoded_effects
        }
        _ => false,
    }
}

fn check_row(
    source: &ResolvedSelectedFormRow,
    row: &ResolvedSelectedFormRow,
    previous: &ResolvedBranchEvidence,
    destination_block: SelectedBlockId,
    destination_offset: u64,
    form: &machine_code::EncodedBranchAlternative,
) -> Result<(), Error> {
    if source.instruction != row.instruction
        || source.alternative != row.alternative
        || source.offset != row.offset
        || source.internal_machine_fixup != row.internal_machine_fixup
        || source.normalized_foreign_call_fixup != row.normalized_foreign_call_fixup
        || source.image_address_fixup != row.image_address_fixup
    {
        return Err(Error::ArtifactMismatch);
    }
    let displacement = i64::try_from(
        i128::from(destination_offset)
            - i128::from(source.offset)
            - i128::from(form.reference_offset),
    )
    .map_err(|_| Error::OffsetOverflow)?;
    let Some(actual) = row.branch.as_deref() else {
        return Err(Error::ArtifactMismatch);
    };
    if !branch_matches_redirect(
        previous,
        actual,
        destination_block,
        destination_offset,
        displacement,
    ) || form.read_target(&row.bytes, source.offset, Architecture::X86_64)
        != Some(destination_offset)
    {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}
