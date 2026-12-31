// Per-function target lowering enters here via `lower_function`. Before
// handing the function to `control_flow::lower`, we run a fast preflight in
// `native_boundaries::unsupported_scalar_call` to reject any scalar-bearing
// boundary call whose settlement does not supply a native or recognized
// builtin realization. Once that gate clears, `control_flow::lower` lowers the
// function's blocks, storage homes, and calls into a `TargetFunction`.

// This module only owns per-function preflight and dispatch into control-flow
// lowering. Plan-wide ABI derivation, settlement roster admission, and
// parallel fan-out live in `coordination`, while block-level lowering lives in
// `control_flow`.

use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractFunction;
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};
use target::NativeTarget;
use target_operations::{BoundarySettlementBinding, ScalarFunctionAbi};

mod native_boundaries;

pub(super) fn lower_function(
    function: &AbstractFunction,
    optimized: &optimization_unit::PsiOptimizationFunction,
    scratch: &mut super::control_flow::GraphScratch,
    target: NativeTarget,
    profile: Option<target::TargetProfile>,
    functions: &DenseIdMap<MachineId, &AbstractFunction>,
    callables: &terminal_psi::TerminalCallableCatalog,
    borrowed_reference_sources: super::control_flow::references::BorrowedSources,
    stored_reference_effects: &super::control_flow::references::StoredEffectCatalog,
    scalar_abis: &DenseIdMap<MachineId, ScalarFunctionAbi>,
    structural_types: &StructuralTypeLookup<'_>,
    boundary_machines: &DenseIdMap<BoundaryMachineId, &terminal_psi::BoundaryMachineDeclaration>,
    settlements: &DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>,
    selected_calls: &crate::target_lowering::selected_boundary_calls::SelectedCallsByCall,
    native_callbacks: &crate::target_lowering::coordination::native_callbacks::NativeCallbacksByOperation,
    installed_interrupts: Option<&provider_admission::AdmittedInstalledInterruptCohort>,
    allow_scalar_cleanup: bool,
) -> Result<super::control_flow::LoweredPendingFunction, LoweringError> {
    if let Some((operation, boundary)) =
        native_boundaries::unsupported_scalar_call(optimized, settlements, selected_calls)
    {
        return Err(
            LoweringError::ScalarBoundaryArgumentsRequireNativeRealization {
                machine: function.machine,
                operation,
                boundary,
            },
        );
    }
    super::control_flow::lower_pending(
        function,
        optimized,
        scratch,
        target,
        profile,
        functions,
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
        allow_scalar_cleanup,
    )
}
