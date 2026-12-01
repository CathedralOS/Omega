use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractFunction;
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};
use std::collections::BTreeMap;
use target::NativeTarget;
use target_operations::{BoundarySettlementBinding, ScalarFunctionAbi, TargetFunction};

mod native_boundaries;

pub(super) fn lower_function(
    function: &AbstractFunction,
    optimized: &optimization_unit::PsiOptimizationFunction,
    target: NativeTarget,
    profile: Option<target::TargetProfile>,
    functions: &DenseIdMap<MachineId, &AbstractFunction>,
    dynamic_dispatch: &terminal_psi::TerminalDynamicDispatchCatalog,
    callables: &terminal_psi::TerminalCallableCatalog,
    borrowed_reference_sources: super::control_flow::references::BorrowedSources,
    stored_reference_effects: super::control_flow::references::StoredEffectCatalog,
    scalar_abis: &DenseIdMap<MachineId, ScalarFunctionAbi>,
    structural_types: &StructuralTypeLookup<'_>,
    boundary_machines: &DenseIdMap<BoundaryMachineId, &terminal_psi::BoundaryMachineDeclaration>,
    settlements: &DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>,
    selected_calls: &crate::target_lowering::selected_boundary_calls::SelectedCallsByCall,
    native_callbacks: &BTreeMap<
        (semantic_vocabulary::MachineId, OperationId),
        Vec<target_operations::TargetNativeCallbackArgument>,
    >,
    installed_interrupts: Option<&provider_admission::AdmittedInstalledInterruptCohort>,
) -> Result<TargetFunction, LoweringError> {
    if let Some((operation, boundary)) =
        native_boundaries::unsupported_scalar_call(function, settlements, selected_calls)
    {
        return Err(
            LoweringError::ScalarBoundaryArgumentsRequireNativeRealization {
                machine: function.machine,
                operation,
                boundary,
            },
        );
    }
    super::control_flow::lower(
        function,
        optimized,
        target,
        profile,
        functions,
        dynamic_dispatch,
        callables,
        borrowed_reference_sources,
        stored_reference_effects,
        structural_types,
        boundary_machines,
        settlements,
        selected_calls,
        scalar_abis,
        native_callbacks,
        installed_interrupts,
    )
}
