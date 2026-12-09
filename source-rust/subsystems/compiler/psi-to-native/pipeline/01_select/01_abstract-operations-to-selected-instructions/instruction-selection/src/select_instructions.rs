//! Select target instructions for one prepared body and its admitted installations.
#![forbid(unsafe_code)]

mod input;
mod installation_resources;
mod instruction_selection;
mod selected;

#[cfg(feature = "test-support")]
pub mod test_support;

use input::BoundExecutionPlan;
pub use input::SelectionInput;
pub use selected::OptimizedSelectionPipelineError;
pub use selected_instruction_body::SelectedInstructionBody;

/// Select instructions for a prepared execution plan.
pub fn select_instructions(
    input: SelectionInput,
) -> Result<SelectedInstructionBody, OptimizedSelectionPipelineError> {
    let (program, semantic, private_references) = input.body.into_selection();
    let target = program.plan.plan();
    if target.psi != semantic.program.psi || target.entry != semantic.program.entry {
        return Err(OptimizedSelectionPipelineError::BodyBindings(
            "physical planning inputs name different programs or entries",
        ));
    }
    let installations = crate::installation_resources::InstallationRequirements {
        interrupts: semantic.admission.installed_interrupts(),
        callbacks: semantic.admission.native_callbacks(),
        entry_execution: input.entry_execution,
        stack: input.stack,
    }
    .bind(&program.plan)
    .map_err(OptimizedSelectionPipelineError::Installation)?;
    let register_environment =
        register_environment::baseline_target_register_environment(target.target)
            .map_err(OptimizedSelectionPipelineError::RegisterEnvironment)?;
    let mut bound = BoundExecutionPlan::bind(&program.plan, installations.facts())
        .map_err(OptimizedSelectionPipelineError::Binding)?;
    bound.remainder_mask = program
        .target_rules
        .selections()
        .contains(optimization_core::Optimization::UnsignedPowerOfTwoRemainderMask);
    bound.scaled_loads = true;
    // x86-64 packed vector encodings use VEX (AVX) prefixes, which firmware on
    // freestanding UEFI targets does not guarantee to enable before entry, and
    // callers that disable `SelectedPackedVectorPromotion` opt out of
    // opportunistic 128-bit vector copies and zero-fill as well.
    bound.allow_vector128_copy = installations.permits_opportunistic_vector_registers()
        && !matches!(target.profile, Some(target::TargetProfile::UefiX64))
        && program
            .selections
            .contains(optimization_core::Optimization::SelectedPackedVectorPromotion);
    let selected = instruction_selection::select_bound_instructions(&bound, &register_environment)
        .map_err(OptimizedSelectionPipelineError::Selection)?;
    let custody = selected::selection_custody_core(&program, &register_environment, &bound);
    let receipt = selected.receipt();
    let selected_program = selected_instructions::SelectedProgram {
        plan: selected.shared_plan(),
        optimization_unit: receipt.optimization_unit(),
        work_schedule: receipt.work_schedule(),
    };
    Ok(SelectedInstructionBody::new(
        selected_instruction_body::issuer::INSTRUCTION_SELECTION,
        selected_instruction_body::SelectedInstructionParts {
            body: std::sync::Arc::new(
                physical_program::NativeBodyFacts::retain_selected_body_facts(
                    semantic,
                    private_references,
                    installations,
                ),
            ),
            program: selected_program,
            custody,
            register_environment,
            selections: program.selections,
            budget_per_pass: program.budget_per_pass,
        },
    ))
}
