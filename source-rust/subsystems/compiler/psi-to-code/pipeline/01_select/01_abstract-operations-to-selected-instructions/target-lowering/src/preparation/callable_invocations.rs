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

/// The invocation solver owns its flow rows. It needs the immutable catalog
/// but no longer borrows the function bodies that the target workers consume.
pub(crate) struct CallableProjection<'a> {
    rows: terminal_semantics::callable_values::CallableValueRows,
    bindings: &'a NativeCallableBindings,
    structural_types: abstract_operations::StructuralTypeCatalog,
    psi: terminal_psi::TerminalPsiIdentity,
    optimization_unit: optimization_core::OptimizationUnitIdentity,
    work_schedule: semantic_vocabulary::WorkScheduleIdentity,
    entry: semantic_vocabulary::MachineId,
}

impl<'a> CallableProjection<'a> {
    pub(crate) fn new<Workers: legalized_operations::function_ranges::FunctionRanges>(
        unit: &optimization_unit::PsiOptimizationUnit,
        bindings: &'a NativeCallableBindings,
        reusable: Option<optimization_unit_semantics::descriptor_results::ReusableReferenceGraph>,
        invalidated_machines: &[semantic_vocabulary::MachineId],
    ) -> Result<Self, &'static str> {
        let rows = callable_program_with_providers_reusing::<Workers>(
            unit,
            bindings,
            reusable,
            invalidated_machines,
        )?
        .into_rows();
        Ok(Self {
            rows,
            bindings,
            structural_types: unit.structural_types.clone(),
            psi: unit.psi,
            optimization_unit: unit.identity,
            work_schedule: unit.work_schedule,
            entry: unit.entry,
        })
    }

    pub(crate) fn solve<Workers: legalized_operations::function_ranges::FunctionRanges>(
        self,
        callables: &terminal_psi::TerminalCallableCatalog,
    ) -> Result<PreparedCallableInvocations, &'static str> {
        let Self {
            rows,
            bindings,
            structural_types,
            psi,
            optimization_unit,
            work_schedule,
            entry,
        } = self;
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            structural_types.as_slice(),
        );
        let view =
            rows.view_with_catalog(callables, structural_types.as_slice(), Some(&type_index));
        let roots = bindings.private_entries();
        let invocations =
            terminal_semantics::callable_values::reachable_callable_invocations_with_roots(
                view,
                bindings.roots(entry),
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
            .filter(|&candidate| candidate != entry)
            .collect();
        let compute_entry = |entry: semantic_vocabulary::MachineId| {
            let summary =
                terminal_semantics::callable_values::reachable_callable_invocations_with_roots(
                    view,
                    [entry],
                    roots,
                )?;
            Ok::<_, &'static str>((entry, std::sync::Arc::new(summary)))
        };
        let parts = legalized_operations::function_ranges::map_ranges::<Workers, _>(
            secondary_entries.len(),
            |range| {
                secondary_entries[range]
                    .iter()
                    .copied()
                    .map(compute_entry)
                    .collect::<Result<Vec<_>, _>>()
            },
        );
        let mut entry_invocations = Vec::with_capacity(secondary_entries.len());
        for part in parts {
            entry_invocations.extend(part?);
        }
        drop(rows);
        Ok(PreparedCallableInvocations {
            psi,
            optimization_unit,
            work_schedule,
            entry,
            invocations: std::sync::Arc::new(invocations),
            entry_invocations,
        })
    }
}
impl PreparedCallableInvocations {
    #[cfg(any(test, feature = "test-support"))]
    pub fn new(
        unit: &optimization_unit::PsiOptimizationUnit,
        bindings: &NativeCallableBindings,
    ) -> Result<Self, &'static str> {
        use legalized_operations::function_ranges::SingleRange;
        CallableProjection::new::<SingleRange>(unit, bindings, None, &[])?
            .solve::<SingleRange>(&unit.callables)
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
    callable_program_with_providers_reusing::<legalized_operations::function_ranges::SingleRange>(
        unit,
        bindings,
        None,
        &[],
    )
}

fn callable_program_with_providers_reusing<
    'unit,
    Workers: legalized_operations::function_ranges::FunctionRanges,
>(
    unit: &'unit optimization_unit::PsiOptimizationUnit,
    bindings: &NativeCallableBindings,
    reusable: Option<optimization_unit_semantics::descriptor_results::ReusableReferenceGraph>,
    invalidated_machines: &[semantic_vocabulary::MachineId],
) -> Result<CallableValueProgram<'unit>, &'static str> {
    optimization_unit_semantics::callable_values::optimized_callable_values_reusing::<Workers>(
        unit,
        reusable,
        invalidated_machines,
    )?
    .with_boundary_implementations(bindings.checked_bodies())
}
