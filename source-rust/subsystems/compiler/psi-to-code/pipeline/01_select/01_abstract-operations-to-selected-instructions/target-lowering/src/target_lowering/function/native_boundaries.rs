// Scans a function's boundary calls for scalar arguments whose settlement
// lacks an installed provider, normalized foreign call, or supported builtin
// realization.

use super::{AbstractFunction, BoundaryMachineId, BoundarySettlementBinding, OperationId};
use crate::target_lowering::dense_id_map::DenseIdMap;
use abstract_operations::AbstractOperation;
use target_operations::BoundaryRealization;
pub(super) fn unsupported_scalar_call(
    function: &AbstractFunction,
    settlements: &DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>,
    selected_calls: &crate::target_lowering::selected_boundary_calls::SelectedCallsByCall,
) -> Option<(OperationId, BoundaryMachineId)> {
    function.operations().find_map(|operation| {
        let AbstractOperation::BoundaryCall {
            psi_operation,
            boundary,
            arguments,
            ..
        } = operation
        else {
            return None;
        };
        (!arguments.is_empty()
            && !selected_calls.contains_key(&(
                function.machine,
                (*psi_operation).into(),
                *boundary,
            ))
            && !matches!(
                settlements
                    .get(boundary)
                    .map(|binding| &binding.realization),
                Some(target_operations::BoundarySettlementRealization::Builtin(
                    BoundaryRealization::HostedExitProcessI32(_)
                        | BoundaryRealization::HostedWriteByteI32(_)
                        | BoundaryRealization::AlphaConsoleWriteByte
                        | BoundaryRealization::NearestIeeeFloatArithmetic(_)
                        | BoundaryRealization::AccessorScalarAccess(_)
                        | BoundaryRealization::RunPartition(_)
                        | BoundaryRealization::RunSlice(_)
                        | BoundaryRealization::ByteRun(_)
                        | BoundaryRealization::ZeroedRun { .. }
                        | BoundaryRealization::CoreResident(_)
                        | BoundaryRealization::CoreResidentPinnedFieldMut { .. }
                        | BoundaryRealization::CoreEach(_)
                )) | Some(
                    target_operations::BoundarySettlementRealization::NormalizedForeignCall(_)
                )
            ))
        .then_some((*psi_operation, *boundary))
    })
}
