// Computes per-entry reachable callable invocations over an optimized unit and
// seals them into `NativeExecutionFacts` bound to the exact target identity.

use super::NativeCallableBindings;
use target_operations::TargetOperationPlan;
use terminal_semantics::callable_values::CallableValueProgram;

// The actual optimized-unit query result prepared before retained selection.
// Its private association prevents a result from another graph, entry or
// work schedule from being attached to this target's instruction plan.
#[derive(Debug)]
pub struct PreparedCallableInvocations {
    psi: terminal_psi::TerminalPsiIdentity,
    optimization_unit: optimization_core::OptimizationUnitIdentity,
    work_schedule: semantic_vocabulary::WorkScheduleIdentity,
    entry: semantic_vocabulary::MachineId,
    invocations: std::sync::Arc<terminal_semantics::callable_values::ReachableCallableInvocations>, // Reachable invocations starting from `entry`.
    entry_invocations: Vec<(
        semantic_vocabulary::MachineId,
        std::sync::Arc<terminal_semantics::callable_values::ReachableCallableInvocations>,
    )>, // Separate fixed-point summaries for each activated callback, interrupt, or selected-body root so whole-program unions never widen an independent entry's inputs.
}

impl PreparedCallableInvocations {
    pub fn new(
        unit: &optimization_unit::PsiOptimizationUnit,
        bindings: &NativeCallableBindings,
    ) -> Result<Self, &'static str> {
        let program = callable_program_with_providers(unit, bindings)?;
        let roots = bindings.private_entries();
        let invocations =
            terminal_semantics::callable_values::reachable_callable_invocations_with_roots(
                &program,
                bindings.roots(unit.entry),
                roots,
            )?;
        // Each activated callback, interrupt or selected-body root is a real
        // independent entry. Prepare its own fixed point with the same exact
        // registrar associations: a whole-program union would widen its inputs,
        // while dropping root activation would omit nested installations.
        let secondary_entries: Vec<_> = invocations
            .roots
            .iter()
            .copied()
            .filter(|&entry| entry != unit.entry)
            .collect();
        let compute_entry = |entry: semantic_vocabulary::MachineId| {
            let summary =
                terminal_semantics::callable_values::reachable_callable_invocations_with_roots(
                    &program,
                    [entry],
                    roots,
                )?;
            Ok::<_, &'static str>((entry, std::sync::Arc::new(summary)))
        };
        let entry_invocations =
            if worker_budget::current_workers() > 1 && secondary_entries.len() >= 2 {
                use worker_budget::prelude::*;
                secondary_entries
                    .par_iter()
                    .copied()
                    .with_max_len(1)
                    .map(compute_entry)
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                secondary_entries
                    .into_iter()
                    .map(compute_entry)
                    .collect::<Result<Vec<_>, _>>()?
            };
        // The summaries own their results. Release each machine's temporary
        // descriptor flow and SSA rows on the pool that built them.
        if worker_budget::current_workers() > 1 && program.graph.len() >= 2 {
            use worker_budget::prelude::*;
            program.graph.into_par_iter().for_each(drop);
            program.bodies.into_par_iter().for_each(drop);
        }
        Ok(Self {
            psi: unit.psi,
            optimization_unit: unit.identity,
            work_schedule: unit.work_schedule,
            entry: unit.entry,
            invocations: std::sync::Arc::new(invocations),
            entry_invocations,
        })
    }

    pub(crate) fn for_target(
        &self,
        target: &TargetOperationPlan,
        evidence: crate::preparation::PreparationEvidence<'_>,
        selection: optimization_core::OptimizationSelectionIdentity,
        budget_per_pass: optimization_core::OptimizationWorkBudget,
    ) -> Result<target_vocabulary::NativeExecutionFacts, target_vocabulary::NativeExecutionFactsError>
    {
        if self.psi != target.psi
            || self.optimization_unit != evidence.optimization_unit
            || self.work_schedule != evidence.work_schedule
            || self.entry != target.entry
        {
            return Err(target_vocabulary::NativeExecutionFactsError::Invalid(
                "callable invocation facts differ from the actual target unit, schedule or entry",
            ));
        }
        target_vocabulary::NativeExecutionFacts::seal(
            target_vocabulary::NativeExecutionRoots {
                psi: self.psi,
                optimization_unit: self.optimization_unit,
                work_schedule: self.work_schedule,
                selection,
                budget_per_pass,
                entry: self.entry,
            },
            std::sync::Arc::clone(&self.invocations),
            self.entry_invocations.clone(),
        )
    }
}

pub(super) fn callable_program_with_providers<'unit>(
    unit: &'unit optimization_unit::PsiOptimizationUnit,
    bindings: &NativeCallableBindings,
) -> Result<CallableValueProgram<'unit>, &'static str> {
    optimization_unit_semantics::callable_values::optimized_callable_values(unit)?
        .with_boundary_implementations(bindings.checked_bodies())
}
