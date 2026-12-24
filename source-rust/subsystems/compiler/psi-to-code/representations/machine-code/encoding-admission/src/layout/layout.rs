// We independently validate function-relative machine layouts (`ResolvedMachineLayout`) and
// layout-optimization transitions (`jump_threading`, `relaxation`, `x86_fallthrough`).
// `validate_current_resolved_layout` checks a layout that retains original successors (allowing
// x86_64 rel8 conditional relaxation only when `X86RelaxConditionalBranchesToRel8` is enabled),
// `validate_baseline_resolved_layout` requires near branch forms, and
// `validate_optimized_resolved_selected_form_layout` replays explicitly retained allocation
// inputs alongside recomputed `layout_requirements`.
//
// Scope boundary: this module checks function-relative block ordering, branch displacements,
// and intra-function layout optimizations. Inter-function call resolution and image-level
// relocations belong to downstream stages.

pub mod geometry;
pub mod jump_threading;
pub mod relaxation;
mod validation;
pub mod x86_fallthrough;
use geometry::declared_size_matches;
use isa_aarch64::Aarch64SelectedFormEncodingError;
use isa_x86_64::X86_64SelectedFormEncodingError;
use machine_code::SelectedFormEncoding;
pub use machine_code::{
    ResolvedBranchEvidence, ResolvedConditionalBranchEvidence, ResolvedConditionalBranchPredicate,
    ResolvedSelectedFormRow, ResolvedSelectedFunctionLayout, SelectedFunctionLayoutPolicy,
};
use selected_instructions::SelectedInstructionId;
use semantic_vocabulary::MachineId;
pub use validation::{derive_order, validate_function, validate_row};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedResolvedSelectedFormLayoutError {
    CurrentProgram(post_allocation_machine::program_validation::PhysicalProgramValidationError),
    RootMismatch,
    UnsupportedFunctionShape(MachineId),
    DuplicateInstruction(SelectedInstructionId),
    MissingInstruction(SelectedInstructionId),
    AlternativeMismatch(SelectedInstructionId),
    UnexpectedEncodingState(SelectedInstructionId),
    OffsetOverflow,
    BranchFallthroughMismatch(SelectedInstructionId),
    BranchEffectsMismatch(SelectedInstructionId),
    BranchSizeMismatch(SelectedInstructionId),
    X86_64(X86_64SelectedFormEncodingError),
    Aarch64(Aarch64SelectedFormEncodingError),
    ArtifactMismatch,
}

impl std::fmt::Display for OptimizedResolvedSelectedFormLayoutError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "optimized resolved selected-form layout failed: {self:?}"
        )
    }
}

impl std::error::Error for OptimizedResolvedSelectedFormLayoutError {}

fn check_control_alternatives(
    program: &machine_code::ResolvedMachineProgram,
) -> Result<(), OptimizedResolvedSelectedFormLayoutError> {
    let functions = program.layout.functions();
    let invalid = OptimizedResolvedSelectedFormLayoutError::RootMismatch;
    if functions.len() != program.control_alternatives.len() {
        return Err(invalid);
    }
    let mut rows = program.encoding.rows();
    for (function, index) in functions.iter().zip(program.control_alternatives.iter()) {
        let count = function
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum();
        let Some((current, rest)) = rows.split_at_checked(count) else {
            return Err(invalid);
        };
        if !index.matches_function_rows(current) {
            return Err(invalid);
        }
        rows = rest;
    }
    if !rows.is_empty() {
        return Err(invalid);
    }
    Ok(())
}

/// Explicit replay relates the current layout to its admitted original owners.
pub struct ResolvedLayoutValidation<'source> {
    pub physical: &'source post_allocation_machine::PostAllocationMachineProgram,
    pub replay: post_allocation_machine::program_validation::PhysicalProgramReplay<'source>,
    pub pre_layout: &'source SelectedFormEncoding,
    pub artifact: &'source machine_code::ResolvedMachineProgram,
}

pub fn validate_optimized_resolved_selected_form_layout(
    input: ResolvedLayoutValidation<'_>,
) -> Result<(), OptimizedResolvedSelectedFormLayoutError> {
    let ResolvedLayoutValidation {
        physical,
        replay,
        pre_layout,
        artifact,
    } = input;
    post_allocation_machine::program_validation::validate_current_program(physical, replay)
        .map_err(OptimizedResolvedSelectedFormLayoutError::CurrentProgram)?;
    check_layout_inputs(artifact)?;
    if pre_layout != artifact.encoding.as_ref() {
        return Err(OptimizedResolvedSelectedFormLayoutError::RootMismatch);
    }
    if physical != artifact.source.as_ref() {
        return Err(OptimizedResolvedSelectedFormLayoutError::RootMismatch);
    }
    let layout_requirements = crate::layout_requirements::prepare_layout_requirements(physical);
    validation::validate(
        &layout_requirements,
        artifact.context.physical(),
        pre_layout,
        &artifact.layout,
        false,
    )
}

/// Compare a layout that retains the original successors to its encoding. When
/// a rule changes edges, `validate_resolved_layout_optimization` replays the
/// transitions from those original successors to the emitted branches.
pub fn validate_current_resolved_layout(
    program: &machine_code::ResolvedMachineProgram,
) -> Result<(), OptimizedResolvedSelectedFormLayoutError> {
    let allow_x86_short = program
        .context
        .publication
        .selections()
        .contains(optimization_selections::Optimization::X86RelaxConditionalBranchesToRel8);
    validate_layout_forms(program, allow_x86_short)
}

/// The baseline uses the near branch forms even when the final layout may shorten them.
pub fn validate_baseline_resolved_layout(
    program: &machine_code::ResolvedMachineProgram,
) -> Result<(), OptimizedResolvedSelectedFormLayoutError> {
    validate_layout_forms(program, false)
}

fn validate_layout_forms(
    program: &machine_code::ResolvedMachineProgram,
    allow_x86_short: bool,
) -> Result<(), OptimizedResolvedSelectedFormLayoutError> {
    check_layout_inputs(program)?;
    if allow_x86_short && program.context.target.architecture != target::Architecture::X86_64 {
        return Err(OptimizedResolvedSelectedFormLayoutError::RootMismatch);
    }
    let layout_requirements =
        crate::layout_requirements::prepare_layout_requirements(&program.source);
    validation::validate(
        &layout_requirements,
        program.context.physical(),
        &program.encoding,
        &program.layout,
        allow_x86_short,
    )
}

fn check_layout_inputs(
    program: &machine_code::ResolvedMachineProgram,
) -> Result<(), OptimizedResolvedSelectedFormLayoutError> {
    check_control_alternatives(program)?;
    crate::validate_encoded_integrity(&program.context, &program.frame, &program.encoding)
        .map_err(|_| OptimizedResolvedSelectedFormLayoutError::RootMismatch)?;
    if !program.context.plan.names(&program.source.machine)
        || program.source.target != program.context.target
    {
        return Err(OptimizedResolvedSelectedFormLayoutError::RootMismatch);
    }
    Ok(())
}
