// We run the ordered function-relative layout optimizations on a
// `ResolvedMachineProgram` (`settle`): direct-branch threading, x86-64
// conditional-branch relaxation to `rel8`, and x86-64 fallthrough-jump elision,
// gated by the publication's phase selections and budget. When `audit` is true,
// we retain the pre-optimization layout (and a post-threading snapshot whenever
// downstream passes also run) and validate the settled `OptimizedMachineLayout`
// immediately via `relaxation::validate_resolved_layout_optimization`.

// Rule-catalog coverage and phase-projection tests live in `mod tests` below.

pub use machine_code::layout::relaxation_policy::ResolvedLayoutOptimizationError;
use machine_code::layout::relaxation_policy::selected_layout_rules;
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

pub(super) fn settle(
    mut program: machine_code::ResolvedMachineProgram,
    audit: bool,
) -> Result<machine_code::OptimizedMachineLayout, ResolvedLayoutOptimizationError> {
    let selections = program
        .context
        .publication
        .selections()
        .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
    let budget = program.context.publication.budget();
    let rules = selected_layout_rules(&selections, program.layout.target().architecture)
        .map_err(ResolvedLayoutOptimizationError::Catalog)?;
    let baseline = program.layout.roots();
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
        let record = if audit {
            x86_branch_relaxation::stage_optimized_x86_branch_relaxation(
                program.context.physical(),
                &program.layout,
                controls,
                budget,
                true,
            )
        } else {
            x86_branch_relaxation::stage_optimized_x86_branch_relaxation_owned(
                program.context.physical(),
                program.layout,
                controls,
                budget,
            )
        }
        .map_err(ResolvedLayoutOptimizationError::Relaxation)?;
        use machine_code::layout::X86BranchRelaxationRun;
        if rules.elide_fallthrough_jumps && !audit {
            let usage = record.usage();
            program.layout = record.layout;
            Some(X86BranchRelaxationRun::ConsumedByElision(usage))
        } else {
            program.layout = record.shared_layout();
            Some(X86BranchRelaxationRun::Retained(Arc::new(record)))
        }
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
    Ok(layout)
}

#[cfg(test)]
mod tests {
    use machine_code::layout::relaxation_policy::SelectedLayoutRules;
    use optimization_core::OptimizationSelections;

    use super::{
        Architecture, FUNCTION_RELATIVE_LAYOUT_RULE_CATALOG, FunctionRelativeLayoutCatalogError,
        Optimization, OptimizationExecutionPhase, selected_layout_rules,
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
                Optimization::PgoBlockLayout,
                Optimization::PostAllocPeephole,
                Optimization::TailCallTrampolineBypass,
            ]
        );
        let mut by_tag = catalog;
        by_tag.sort();
        assert_eq!(declared, by_tag);
    }

    #[test]
    fn selection_vocabulary_routes_phases_and_rejects_foreign_phase_projections() {
        let empty = OptimizationSelections::new([])
            .unwrap()
            .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
        assert_eq!(
            selected_layout_rules(&empty, Architecture::X86_64),
            Ok(SelectedLayoutRules::default())
        );

        let foreign =
            OptimizationSelections::new([Optimization::SelectedIncomingU12ExactAddImmediate])
                .unwrap()
                .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
        assert_eq!(
            selected_layout_rules(&foreign, Architecture::X86_64),
            Ok(SelectedLayoutRules::default())
        );

        let mixed = OptimizationSelections::new([
            Optimization::X86RelaxConditionalBranchesToRel8,
            Optimization::SelectedIncomingU12ExactAddImmediate,
        ])
        .unwrap()
        .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
        assert_eq!(
            selected_layout_rules(&mixed, Architecture::X86_64),
            Ok(SelectedLayoutRules {
                relax_conditional_branches: true,
                ..Default::default()
            })
        );

        let wrong_phase =
            OptimizationSelections::new([Optimization::X86RelaxConditionalBranchesToRel8])
                .unwrap()
                .project_phase(OptimizationExecutionPhase::SelectedLowering);
        assert_eq!(
            selected_layout_rules(&wrong_phase, Architecture::X86_64),
            Err(FunctionRelativeLayoutCatalogError::WrongPhase(
                optimization_core::OptimizationPhaseMismatch {
                    expected: OptimizationExecutionPhase::FunctionRelativeLayout,
                    actual: OptimizationExecutionPhase::SelectedLowering,
                },
            ))
        );
    }
}
