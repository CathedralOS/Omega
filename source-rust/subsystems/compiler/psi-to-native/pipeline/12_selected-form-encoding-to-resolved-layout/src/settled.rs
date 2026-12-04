pub use machine_code::layout::relaxation_policy::ResolvedLayoutOptimizationError;
use machine_code::layout::relaxation_policy::selected_layout_rules;
#[cfg(test)]
use machine_code::layout::relaxation_policy::x86_rel8_selected;
#[cfg(test)]
use machine_code::layout::relaxation_policy::{
    FUNCTION_RELATIVE_LAYOUT_RULE_CATALOG, FunctionRelativeLayoutCatalogError,
};
#[cfg(test)]
use optimization_core::Optimization;
use optimization_core::OptimizationExecutionPhase;
use std::sync::Arc;
#[cfg(test)]
use target::Architecture;

use crate::x86_branch_relaxation;
use encoding_admission::layout::relaxation;

pub use resolved_layout::ResolvedFunctionLayout;

pub(super) fn settle<Contracts>(
    mut program: machine_code::ResolvedMachineProgram,
    contracts: machine_code::layout::EncodedBodyContracts<Contracts>,
    fixed_activations: std::sync::Arc<[encoded_body::entries::IssuedFixedActivationCall]>,
) -> Result<ResolvedFunctionLayout<Contracts>, ResolvedLayoutOptimizationError> {
    let selections = program
        .context
        .publication
        .selections()
        .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
    let budget = program.context.publication.budget();
    let rules = selected_layout_rules(&selections, program.layout.target().architecture)
        .map_err(ResolvedLayoutOptimizationError::Catalog)?;
    let baseline = program.layout.roots();
    let audit = contracts.audit_requested();
    let original = audit.then(|| Arc::clone(&program.layout));
    let controls = &program.control_alternatives;
    let threading = if rules.thread_direct_branches {
        Some(
            crate::jump_threading::thread(
                &mut Arc::make_mut(&mut program.layout).functions,
                controls,
                budget,
            )
            .map_err(ResolvedLayoutOptimizationError::Relaxation)?,
        )
    } else {
        None
    };
    let threaded_for_replay = (audit
        && rules.thread_direct_branches
        && (rules.relax_conditional_branches || rules.elide_fallthrough_jumps))
        .then(|| Arc::clone(&program.layout));
    let relaxation = if rules.relax_conditional_branches {
        let record = x86_branch_relaxation::stage_optimized_x86_branch_relaxation(
            program.context.physical(),
            &program.layout,
            controls,
            budget,
            audit,
        )
        .map_err(ResolvedLayoutOptimizationError::Relaxation)?;
        program.layout = record.shared_layout();
        Some(Arc::new(record))
    } else {
        None
    };
    let elision = if rules.elide_fallthrough_jumps {
        Some(
            crate::x86_fallthrough::elide(
                &mut Arc::make_mut(&mut program.layout).functions,
                controls,
                budget,
            )
            .map_err(ResolvedLayoutOptimizationError::Relaxation)?,
        )
    } else {
        None
    };
    let layout = machine_code::OptimizedMachineLayout {
        baseline,
        program,
        selections,
        budget,
        relaxation,
        elision,
        threading,
        threaded_for_replay,
    };
    if let Some(original) = original {
        relaxation::validate_resolved_layout_optimization(
            layout.program.context.physical(),
            &original,
            &layout.selections,
            &layout,
        )?;
    }
    Ok(ResolvedFunctionLayout::from_resolution(
        resolved_layout_issuer::RESOLVER,
        layout,
        contracts,
        fixed_activations,
    ))
}

#[cfg(test)]
mod tests {
    use optimization_core::OptimizationSelections;

    use super::{
        Architecture, FUNCTION_RELATIVE_LAYOUT_RULE_CATALOG, FunctionRelativeLayoutCatalogError,
        Optimization, OptimizationExecutionPhase, x86_rel8_selected,
    };

    #[test]
    fn ordered_catalog_covers_every_declared_function_relative_layout_optimization_once() {
        let declared = Optimization::ALL
            .into_iter()
            .filter(|optimization| {
                optimization.execution_phase() == OptimizationExecutionPhase::FunctionRelativeLayout
            })
            .collect::<Vec<_>>();
        // Build vocabulary tags stay stable when a rule joins an existing phase.
        // Layout chooses widths after destinations and elides jumps last.
        let catalog = FUNCTION_RELATIVE_LAYOUT_RULE_CATALOG.map(|entry| entry.optimization());
        assert_eq!(
            catalog,
            [
                Optimization::X86ThreadDirectBranches,
                Optimization::X86RelaxConditionalBranchesToRel8,
                Optimization::X86ElideFallthroughJumps,
            ]
        );
        let mut by_tag = catalog;
        by_tag.sort();
        assert_eq!(declared, by_tag);
        let selections = OptimizationSelections::new(
            FUNCTION_RELATIVE_LAYOUT_RULE_CATALOG.map(|entry| entry.optimization()),
        )
        .unwrap();
        let phase = selections.project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
        assert_eq!(x86_rel8_selected(&phase, Architecture::X86_64), Ok(true));
        assert_eq!(
            x86_rel8_selected(&phase, Architecture::Aarch64),
            Err(FunctionRelativeLayoutCatalogError::UnsupportedTarget {
                optimization: Optimization::X86RelaxConditionalBranchesToRel8,
                required: Architecture::X86_64,
                actual: Architecture::Aarch64,
            })
        );
    }

    #[test]
    fn selection_vocabulary_routes_phases_and_rejects_foreign_phase_projections() {
        let empty = OptimizationSelections::new([])
            .unwrap()
            .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
        assert_eq!(x86_rel8_selected(&empty, Architecture::X86_64), Ok(false));

        let foreign =
            OptimizationSelections::new([Optimization::SelectedIncomingU12ExactAddImmediate])
                .unwrap()
                .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
        assert_eq!(x86_rel8_selected(&foreign, Architecture::X86_64), Ok(false));

        let mixed = OptimizationSelections::new([
            Optimization::X86RelaxConditionalBranchesToRel8,
            Optimization::SelectedIncomingU12ExactAddImmediate,
        ])
        .unwrap()
        .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
        assert_eq!(x86_rel8_selected(&mixed, Architecture::X86_64), Ok(true));

        let wrong_phase =
            OptimizationSelections::new([Optimization::X86RelaxConditionalBranchesToRel8])
                .unwrap()
                .project_phase(OptimizationExecutionPhase::SelectedLowering);
        assert_eq!(
            x86_rel8_selected(&wrong_phase, Architecture::X86_64),
            Err(FunctionRelativeLayoutCatalogError::WrongPhase(
                optimization_core::OptimizationPhaseMismatch {
                    expected: OptimizationExecutionPhase::FunctionRelativeLayout,
                    actual: OptimizationExecutionPhase::SelectedLowering,
                },
            ))
        );
    }
}
