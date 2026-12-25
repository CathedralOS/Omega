// Support module validating x86_64 branch-relaxation records and orchestrating chained layout-optimization replay (`jump_threading`, `relaxation`, `x86_fallthrough`).
use machine_code::ResolvedMachineLayout;
use machine_code::layout::evidence::X86BranchRelaxationPolicy;
use machine_code::layout::evidence::relaxation_identity::{
    RevisionRoots, artifact_identity, revision_identity,
};
use machine_code::layout::relaxation_policy::{
    OptimizedX86BranchRelaxationError, ResolvedLayoutOptimizationError, ensure_x86_target,
    validate_roots,
};
use machine_code::layout::{X86BranchRelaxationAudit, X86BranchRelaxationRecord};
use optimization_selections::OptimizationPhaseSelections;
use register_model::ValidatedPhysicalRegisterModel;
use target::NativeTarget;
pub fn validate_optimized_x86_branch_relaxation(
    physical: &ValidatedPhysicalRegisterModel,
    source: &ResolvedMachineLayout,
    artifact: &X86BranchRelaxationRecord,
) -> Result<(), OptimizedX86BranchRelaxationError> {
    validate_roots(source, physical)?;
    let audit = validate_current_x86_branch_relaxation(
        physical,
        &source.roots(),
        source.target(),
        artifact,
    )?;
    // The record must start from this baseline's rows. Every attempt in the
    // first sweep names the revision of the rows it inspected; with no
    // conditional branch to inspect, the sweep leaves the rows unchanged.
    let started_from_source = match audit.attempts.first() {
        None => artifact.functions() == source.functions(),
        Some(first) => {
            first.iteration == 1
                && first.input
                    == revision_identity(revision_roots(source.target()), source.functions())
        }
    };
    if !started_from_source {
        return Err(OptimizedX86BranchRelaxationError::ArtifactMismatch);
    }
    Ok(())
}

fn revision_roots(target: NativeTarget) -> RevisionRoots {
    RevisionRoots { target }
}

fn validate_current_x86_branch_relaxation<'a>(
    physical: &ValidatedPhysicalRegisterModel,
    source: &machine_code::ResolvedLayoutRoots,
    target: NativeTarget,
    artifact: &'a X86BranchRelaxationRecord,
) -> Result<&'a X86BranchRelaxationAudit, OptimizedX86BranchRelaxationError> {
    ensure_x86_target(target, physical)?;
    if artifact.machine != source.machine
        || artifact.pre_layout != source.pre_layout
        || artifact.target != target
        || artifact.policy != X86BranchRelaxationPolicy::X86RelaxConditionalBranchesToRel8
        || !artifact.usage.within(artifact.budget)
    {
        return Err(OptimizedX86BranchRelaxationError::ArtifactMismatch);
    }
    let audit = artifact
        .audit
        .as_deref()
        .ok_or(OptimizedX86BranchRelaxationError::ArtifactMismatch)?;
    let roots = revision_roots(target);
    if audit.output_revision != revision_identity(roots, artifact.functions())
        || audit.identity
            != artifact_identity(
                roots,
                artifact.policy,
                artifact.budget,
                artifact.usage,
                audit.output_revision,
                &audit.attempts,
                &audit.actions,
                artifact.functions(),
            )
    {
        return Err(OptimizedX86BranchRelaxationError::ArtifactMismatch);
    }
    Ok(audit)
}

pub fn validate_resolved_layout_optimization(
    physical: &ValidatedPhysicalRegisterModel,
    baseline: &ResolvedMachineLayout,
    selections: &OptimizationPhaseSelections,
    current: &machine_code::OptimizedMachineLayout,
) -> Result<(), ResolvedLayoutOptimizationError> {
    current.validate_receipts()?;
    if &current.selections != selections {
        return Err(ResolvedLayoutOptimizationError::SelectionMismatch);
    }
    let needs_intermediate =
        current.threading.is_some() && (current.relaxation.is_some() || current.elision.is_some());
    if current.baseline != baseline.roots()
        || current.threaded_for_replay.is_some() != needs_intermediate
    {
        return Err(ResolvedLayoutOptimizationError::CurrentProgramMismatch);
    }
    let controls = &current.program.control_alternatives;
    let mut previous = baseline;
    if let Some(usage) = current.threading {
        let threaded = current
            .threaded_for_replay
            .as_deref()
            .unwrap_or(current.layout());
        super::jump_threading::validate(previous, threaded, controls, current.budget, usage)
            .map_err(ResolvedLayoutOptimizationError::Relaxation)?;
        previous = threaded;
    }
    if let Some(relaxation) = &current.relaxation {
        let machine_code::layout::X86BranchRelaxationRun::Retained(record) = relaxation else {
            return Err(ResolvedLayoutOptimizationError::CurrentProgramMismatch);
        };
        validate_optimized_x86_branch_relaxation(physical, previous, record)
            .map_err(ResolvedLayoutOptimizationError::Relaxation)?;
        validate_layout_transition(previous, record.layout(), controls)
            .map_err(ResolvedLayoutOptimizationError::Relaxation)?;
        previous = record.layout();
    }
    if let Some(usage) = current.elision {
        super::x86_fallthrough::validate(
            previous,
            current.layout(),
            controls,
            current.budget,
            usage,
        )
        .map_err(ResolvedLayoutOptimizationError::Relaxation)?;
    } else if previous != current.layout() {
        return Err(ResolvedLayoutOptimizationError::CurrentProgramMismatch);
    }
    Ok(())
}

/// A relaxation may shorten a conditional and move instruction addresses.
/// Its input has already established the instruction identities, edges and ordinary bytes.
pub fn validate_layout_transition(
    baseline: &ResolvedMachineLayout,
    output: &ResolvedMachineLayout,
    controls: &[machine_code::EncodedControlIndex],
) -> Result<(), OptimizedX86BranchRelaxationError> {
    validate_transition(baseline, output, controls, false)
}

pub(super) enum BlockOffsets<'a> {
    Direct(&'a [machine_code::ResolvedSelectedBlockLayout]),
    Sorted(Vec<(selected_instructions::SelectedBlockId, u64)>),
}

impl<'a> BlockOffsets<'a> {
    fn from_blocks(blocks: &'a [machine_code::ResolvedSelectedBlockLayout]) -> Self {
        if blocks.is_sorted_by_key(|block| block.block) {
            return Self::Direct(blocks);
        }
        let mut entries: Vec<_> = blocks
            .iter()
            .map(|block| (block.block, block.offset))
            .collect();
        entries.sort_unstable_by_key(|(id, _)| *id);
        Self::Sorted(entries)
    }

    #[inline]
    pub(super) fn get(&self, block: selected_instructions::SelectedBlockId) -> Option<u64> {
        let hint = block.0 as usize;
        match self {
            Self::Direct(blocks) => {
                if let Some(entry) = blocks.get(hint)
                    && entry.block == block
                {
                    return Some(entry.offset);
                }
                blocks
                    .binary_search_by_key(&block, |entry| entry.block)
                    .ok()
                    .map(|block_position| blocks[block_position].offset)
            }
            Self::Sorted(entries) => {
                if let Some(&(id, offset)) = entries.get(hint)
                    && id == block
                {
                    return Some(offset);
                }
                entries
                    .binary_search_by_key(&block, |(id, _)| *id)
                    .ok()
                    .map(|entry_position| entries[entry_position].1)
            }
        }
    }
}

pub(super) fn validate_transition(
    baseline: &ResolvedMachineLayout,
    output: &ResolvedMachineLayout,
    controls: &[machine_code::EncodedControlIndex],
    elide_fallthrough: bool,
) -> Result<(), OptimizedX86BranchRelaxationError> {
    let mismatch = OptimizedX86BranchRelaxationError::ArtifactMismatch;
    if output.selected != baseline.selected
        || output.machine != baseline.machine
        || output.pre_layout != baseline.pre_layout
        || output.policy != baseline.policy
        || output.target != baseline.target
        || output.target.architecture != target::Architecture::X86_64
        || output.functions.len() != baseline.functions.len()
        || output.functions.len() != controls.len()
    {
        return Err(mismatch);
    }
    for ((before, after), forms) in baseline
        .functions
        .iter()
        .zip(&output.functions)
        .zip(controls)
    {
        if before.machine != after.machine || before.blocks.len() != after.blocks.len() {
            return Err(mismatch);
        }
        let mut offsets: Option<BlockOffsets<'_>> = None;
        let mut output_byte_offset = 0_u64;
        for (block_index, (original, block)) in before.blocks.iter().zip(&after.blocks).enumerate()
        {
            if original.block != block.block
                || block.offset != output_byte_offset
                || original.instructions.len() != block.instructions.len()
            {
                return Err(mismatch);
            }
            for (source, row) in original.instructions.iter().zip(&block.instructions) {
                let instruction_end_offset = output_byte_offset
                    .checked_add(row.bytes.len() as u64)
                    .ok_or(OptimizedX86BranchRelaxationError::OffsetOverflow)?;
                if row.offset != output_byte_offset
                    || row.instruction != source.instruction
                    || row.internal_machine_fixup != source.internal_machine_fixup
                    || row.normalized_foreign_call_fixup != source.normalized_foreign_call_fixup
                    || row.image_address_fixup != source.image_address_fixup
                {
                    return Err(mismatch);
                }
                match (source.branch.as_deref(), row.branch.as_deref()) {
                    (None, None)
                        if row.bytes == source.bytes && row.alternative == source.alternative => {}
                    (Some(previous), Some(current)) => {
                        let offsets =
                            offsets.get_or_insert_with(|| BlockOffsets::from_blocks(&after.blocks));
                        if source.bytes.is_empty() {
                            let (
                                machine_code::ResolvedBranchEvidence::Jump(before),
                                machine_code::ResolvedBranchEvidence::Jump(after),
                            ) = (previous, current)
                            else {
                                return Err(mismatch);
                            };
                            if !row.bytes.is_empty()
                                || row.alternative != source.alternative
                                || before.source_block != after.source_block
                                || before.target_edge != after.target_edge
                                || before.target_block != after.target_block
                                || before.decoded_effects != after.decoded_effects
                                || after.byte_displacement != 0
                                || after.target_offset != row.offset
                                || offsets.get(after.target_block) != Some(row.offset)
                            {
                                return Err(mismatch);
                            }
                            output_byte_offset = instruction_end_offset;
                            continue;
                        }
                        if elide_fallthrough
                            && matches!(previous, machine_code::ResolvedBranchEvidence::Jump(jump)
                                if before.blocks.get(block_index + 1).is_some_and(|next| next.block == jump.target_block))
                            && original
                                .instructions
                                .last()
                                .is_some_and(|last| last.instruction == source.instruction)
                        {
                            if !super::x86_fallthrough::preserves_jump(source, row, offsets, forms)
                            {
                                return Err(mismatch);
                            }
                            output_byte_offset = instruction_end_offset;
                            continue;
                        }
                        let options = forms
                            .get(row.instruction)
                            .ok_or(OptimizedX86BranchRelaxationError::ArtifactMismatch)?;
                        let form = options
                            .matching(row.alternative, row.bytes.len())
                            .ok_or(OptimizedX86BranchRelaxationError::ArtifactMismatch)?;
                        let unchanged_form = row.alternative == source.alternative
                            && row.bytes.len() == source.bytes.len();
                        let shortened_conditional = !elide_fallthrough
                            && matches!(
                                current,
                                machine_code::ResolvedBranchEvidence::Conditional(_)
                            )
                            && options
                                .shortened
                                .as_ref()
                                .is_some_and(|short| std::ptr::eq(short, form))
                            && row.bytes.len() < source.bytes.len();
                        if !(unchanged_form || shortened_conditional)
                            || !branch_preserves_edge(
                                previous,
                                current,
                                form,
                                row,
                                instruction_end_offset,
                                offsets,
                            )
                        {
                            return Err(mismatch);
                        }
                    }
                    _ => return Err(mismatch),
                }
                output_byte_offset = instruction_end_offset;
            }
            if block.byte_count != output_byte_offset - block.offset {
                return Err(mismatch);
            }
        }
        if after.byte_count != output_byte_offset {
            return Err(mismatch);
        }
    }
    Ok(())
}

fn branch_preserves_edge(
    original: &machine_code::ResolvedBranchEvidence,
    current: &machine_code::ResolvedBranchEvidence,
    form: &machine_code::EncodedBranchAlternative,
    row: &machine_code::ResolvedSelectedFormRow,
    end: u64,
    offsets: &BlockOffsets,
) -> bool {
    use machine_code::ResolvedBranchEvidence::{Conditional, Jump};
    let (target_block, target_offset, displacement) = match (original, current) {
        (Jump(before), Jump(after))
            if before.source_block == after.source_block
                && before.target_edge == after.target_edge
                && before.target_block == after.target_block
                && before.decoded_effects == after.decoded_effects
                && after.decoded_effects.as_ref() == &form.footprint.encoded =>
        {
            (
                after.target_block,
                after.target_offset,
                after.byte_displacement,
            )
        }
        (Conditional(before), Conditional(after))
            if before.predicate == after.predicate
                && before.source_block == after.source_block
                && before.when_taken_edge == after.when_taken_edge
                && before.when_taken_block == after.when_taken_block
                && before.when_fallthrough_edge == after.when_fallthrough_edge
                && before.when_fallthrough_block == after.when_fallthrough_block
                && offsets.get(after.when_fallthrough_block) == Some(end)
                && after.when_fallthrough_offset == end
                && before.decoded_effects == after.decoded_effects
                && after.decoded_effects.as_ref() == &form.footprint.encoded
                && before.decoded_register_reads == after.decoded_register_reads
                && after.decoded_register_reads.as_ref()
                    == form.footprint.register_reads.as_slice() =>
        {
            (
                after.when_taken_block,
                after.when_taken_offset,
                after.byte_displacement,
            )
        }
        _ => return false,
    };
    offsets.get(target_block) == Some(target_offset)
        && i128::from(displacement) == i128::from(target_offset) - i128::from(end)
        && form.read_target(&row.bytes, row.offset, target::Architecture::X86_64)
            == Some(target_offset)
}
