// Lowers the UEFI x64 `ProgramImageRetainedSuffixStart` compiler builtin into
// `TargetUnitOperation::ProgramImageAddress`, publishing its 64-bit address
// result home.

use super::RowSite;
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use abstract_operations::{AbstractBoundaryResult, AbstractOperation};
use semantic_vocabulary::{BoundaryMachineId, IntegerType, ScalarType};
use target_operations::{
    BoundaryExecutionBinding, BoundaryRealization, BoundarySettlementBinding,
    BoundarySettlementRealization, CompilerBuiltinExecution, TargetUnitOperation,
    TargetUnitScalarHomeRequirement,
};

pub(crate) fn lower(
    operation: &AbstractOperation,
    profile: Option<target::TargetProfile>,
    declarations: &DenseIdMap<BoundaryMachineId, &terminal_psi::BoundaryMachineDeclaration>,
    settlements: &DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>,
    site: &mut RowSite<'_, '_>,
) -> Result<(), LoweringError> {
    let (_, _, live, operations, provenance) = site.parts();
    let AbstractOperation::BoundaryCall {
        psi_operation,
        suspension_crossing: None,
        result,
        boundary,
        arguments,
        structural_arguments,
        completion_claim_sources: _,
        completion_receipts,
    } = operation
    else {
        return Err(LoweringError::ProviderInstallationIdentityMismatch);
    };
    let mismatch = |reason: String| LoweringError::boundary_realization(*boundary, reason);
    let binding = settlements
        .get(boundary)
        .ok_or(LoweringError::MissingBoundarySettlement(*boundary))?;
    let declaration = declarations
        .get(boundary)
        .ok_or(LoweringError::UnknownBoundarySettlement(*boundary))?;
    let execution = BoundaryExecutionBinding::CompilerBuiltin(
        CompilerBuiltinExecution::ProgramImageRetainedSuffixStart,
    );
    let scalar = ScalarType::Integer(
        IntegerType::address(64)
            .map_err(|_| mismatch("invalid 64-bit address scalar type".into()))?,
    );
    let AbstractBoundaryResult::Scalar(result) = result else {
        return Err(mismatch(format!("expected scalar result, got {result:?}")));
    };
    if profile != Some(target::TargetProfile::UefiX64) {
        return Err(mismatch(format!(
            "requires UefiX64 profile, got {profile:?}"
        )));
    }
    if binding.execution != execution
        || binding.realization
            != BoundarySettlementRealization::Builtin(
                BoundaryRealization::ProgramImageRetainedSuffixStart,
            )
    {
        return Err(mismatch(format!(
            "unexpected settlement binding: execution={:?} realization={:?}",
            binding.execution, binding.realization
        )));
    }
    if !declaration.scalar_parameters.is_empty()
        || !declaration.structural_parameters.is_empty()
        || !arguments.is_empty()
        || !structural_arguments.is_empty()
    {
        return Err(mismatch("expected zero parameters and arguments".into()));
    }
    if declaration.result != terminal_psi::BoundaryMachineResult::Scalar(scalar.into())
        || result.scalar_type != scalar
    {
        return Err(mismatch(format!(
            "expected address(64) result, got decl={:?} op={:?}",
            declaration.result, result.scalar_type
        )));
    }
    if !completion_receipts.is_empty() {
        return Err(mismatch(format!(
            "unexpected completion receipts: {}",
            completion_receipts.len()
        )));
    }
    let shape = crate::target_lowering::scalar_abi::fixed_native_scalar_shape(scalar)
        .ok_or_else(|| mismatch("missing native scalar shape for address(64)".into()))?;
    let result_home = TargetUnitScalarHomeRequirement {
        defining_operation: *psi_operation,
        source_value: result.value,
        scalar_type: scalar,
        shape,
    };
    crate::target_lowering::unit::known_integers::insert_known_unit_integer(
        &mut live.integers,
        result.value,
        crate::target_lowering::unit::known_integers::KnownUnitInteger::Home(result_home),
    )?;
    provenance.operations.push(*psi_operation);
    operations.push(TargetUnitOperation::ProgramImageAddress {
        psi_operation: *psi_operation,
        boundary: *boundary,
        execution,
        result_home,
    });
    Ok(())
}
