// Support module validating x86_64 fallthrough-jump elision against original jump targets, independently derived block offsets, and work-usage counts.
use machine_code::layout::relaxation_policy::OptimizedX86BranchRelaxationError as Error;
use machine_code::{
    EncodedControlIndex, ResolvedBranchEvidence, ResolvedMachineLayout, ResolvedSelectedFormRow,
};
use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use selected_instructions::MachineAlternativeFamily;

pub fn validate(
    before: &ResolvedMachineLayout,
    after: &ResolvedMachineLayout,
    controls: &[EncodedControlIndex],
    budget: OptimizationWorkBudget,
    usage: OptimizationWorkUsage,
) -> Result<(), Error> {
    if usage.iterations != 1 || !usage.within(budget) {
        return Err(Error::ArtifactMismatch);
    }
    super::relaxation::validate_transition(before, after, controls, true)?;
    let mut evaluations = 0_u64;
    let mut commits = 0_u64;
    for function in &before.functions {
        evaluations += function.blocks.len().saturating_sub(1) as u64;
        for blocks in function.blocks.windows(2) {
            if blocks[0].instructions.last().is_some_and(|instruction_row| {
                !instruction_row.bytes.is_empty()
                    && matches!(
                        instruction_row.branch.as_deref(),
                        Some(ResolvedBranchEvidence::Jump(jump)) if jump.target_block == blocks[1].block
                    )
            }) {
                commits += 1;
            }
        }
    }
    let expected = OptimizationWorkUsage {
        rule_evaluations: evaluations,
        candidates: commits,
        commits,
        iterations: 1,
        ..Default::default()
    };
    if usage != expected {
        return Err(Error::ArtifactMismatch);
    }
    Ok(())
}

pub(super) fn preserves_jump(
    source: &ResolvedSelectedFormRow,
    row: &ResolvedSelectedFormRow,
    offsets: &super::relaxation::BlockOffsets<'_>,
    forms: &EncodedControlIndex,
) -> bool {
    let (Some(ResolvedBranchEvidence::Jump(before)), Some(ResolvedBranchEvidence::Jump(after))) =
        (source.branch.as_deref(), row.branch.as_deref())
    else {
        return false;
    };
    row.bytes.is_empty()
        && row.alternative == source.alternative
        && row.alternative.family == MachineAlternativeFamily::Jump
        && before.source_block == after.source_block
        && before.target_edge == after.target_edge
        && before.target_block == after.target_block
        && before.decoded_effects == after.decoded_effects
        && after.byte_displacement == 0
        && after.target_offset == row.offset
        && offsets.get(after.target_block) == Some(row.offset)
        && source.offset.checked_add(source.bytes.len() as u64) == Some(before.target_offset)
        && before.byte_displacement == 0
        && forms
            .get(source.instruction)
            .and_then(|forms| forms.matching(source.alternative, source.bytes.len()))
            .is_some_and(|form| {
                form.footprint.encoded == *before.decoded_effects
                    && form.read_target(&source.bytes, source.offset, target::Architecture::X86_64)
                        == Some(before.target_offset)
            })
}
