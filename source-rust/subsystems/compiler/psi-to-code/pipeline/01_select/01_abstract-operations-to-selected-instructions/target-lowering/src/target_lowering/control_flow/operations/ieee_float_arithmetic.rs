// Lowers `NearestIeeeFloatArithmetic` compiler-builtin boundary calls into
// `IeeeFloatClassify` (conventional sum home) or `NearestIeeeFloatArithmetic`
// (scalar home).

use super::RowSite;
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::unit::known_integers::insert_scalar_home;
use abstract_operations::{AbstractBoundaryResult, AbstractOperation};
use semantic_vocabulary::BoundaryMachineId;
use target::NativeTarget;
use target_operations::{
    BoundaryExecutionBinding, BoundaryRealization, BoundarySettlementBinding,
    BoundarySettlementRealization, CompilerBuiltinExecution, TargetUnitOperation,
    TargetUnitScalarHomeRequirement,
};

pub(crate) fn lower<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
    target: NativeTarget,
    boundary_machines: &DenseIdMap<BoundaryMachineId, &terminal_psi::BoundaryMachineDeclaration>,
    settlements: &DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::BoundaryCall {
        psi_operation,
        suspension_crossing,
        result,
        boundary,
        arguments,
        structural_arguments,
        completion_claim_sources,
        completion_receipts,
    } = operation
    else {
        unreachable!("inline float arithmetic routes only boundary calls")
    };
    let mismatch = LoweringError::BoundaryRealizationMismatch(*boundary);
    if suspension_crossing.is_some() {
        return Err(mismatch);
    }
    let binding = settlements
        .get(boundary)
        .ok_or(LoweringError::MissingBoundarySettlement(*boundary))?;
    let declaration = boundary_machines
        .get(boundary)
        .copied()
        .ok_or(LoweringError::UnknownBoundarySettlement(*boundary))?;
    let BoundarySettlementRealization::Builtin(BoundaryRealization::NearestIeeeFloatArithmetic(
        realization,
    )) = binding.realization
    else {
        return Err(mismatch);
    };
    let execution = BoundaryExecutionBinding::CompilerBuiltin(
        CompilerBuiltinExecution::NearestIeeeFloatArithmetic {
            operation: realization.operation,
            format: realization.format,
        },
    );
    if realization.operation == target_operations::IeeeFloatArithmeticOperation::Classify {
        let AbstractBoundaryResult::Structural(result) = result else {
            return Err(mismatch);
        };
        let operand = semantic_vocabulary::ScalarType::IeeeFloat(realization.format);
        if binding.execution != execution
            || !realization.supports_target(target)
            || declaration.scalar_parameters != [operand]
            || !declaration.structural_parameters.is_empty()
            || !matches!(&declaration.result, terminal_psi::BoundaryMachineResult::Structural(declared) if declared.structural_type == result.structural_type && declared.multiplicity == result.multiplicity && declared.qualifications == result.qualifications && declared.projected_qualifications == result.projected_qualifications)
            || arguments.len() != 1
            || !structural_arguments.is_empty()
            || !completion_claim_sources.is_empty()
            || !completion_receipts.is_empty()
        {
            return Err(mismatch);
        }
        let argument = super::scalar_sources::source(arguments[0], function, live)?;
        if argument.scalar_type() != operand {
            return Err(mismatch);
        }
        if !result.is_unrestricted_plain() || !result.qualification_establishments.is_empty() {
            return Err(mismatch);
        }
        if live.structural_homes.get(&result.place).is_some() {
            return Err(mismatch);
        }
        let layout = types
            .get(result.structural_type)
            .and_then(|declaration| target_operations::conventional_float_class_layout(declaration))
            .ok_or(LoweringError::BoundaryRealizationMismatch(*boundary))?;
        let layout = target_operations::TargetStructuralHomeLayout::Sum(layout.into());
        let home = target_operations::TargetStructuralHomeRequirement {
            origin: target_operations::TargetStructuralHomeOrigin::OperationResult {
                operation: *psi_operation,
                result: result.clone(),
            },
            layout,
        };
        live.structural_homes.insert(
            result.place,
            super::LiveStructuralHome::operation(*psi_operation, result, home.layout.shape()),
        );
        provenance.operations.push(*psi_operation);
        operations.push(TargetUnitOperation::IeeeFloatClassify {
            psi_operation: *psi_operation,
            boundary: *boundary,
            execution,
            realization,
            result_home: home,
            argument,
        });
        return Ok(());
    }
    let scalar = realization.operation.result_type(realization.format);
    let operand = realization.operation.operand_type(realization.format);
    let AbstractBoundaryResult::Scalar(result) = result else {
        return Err(mismatch);
    };
    if binding.execution != execution
        || !realization.supports_target(target)
        || !realization.signature_matches(&declaration.scalar_parameters, scalar)
        || !declaration.structural_parameters.is_empty()
        || !matches!(declaration.result, terminal_psi::BoundaryMachineResult::Scalar(declared) if declared.scalar_type == scalar)
        || result.scalar_type != scalar
        || arguments.len() != realization.operation.operand_count()
        || !structural_arguments.is_empty()
        || !completion_claim_sources.is_empty()
        || !completion_receipts.is_empty()
    {
        return Err(mismatch);
    }
    let mut sources = Vec::with_capacity(arguments.len());
    for &argument in arguments {
        sources.push(super::scalar_sources::source(argument, function, live)?);
    }
    if sources.iter().any(|source| source.scalar_type() != operand) {
        return Err(LoweringError::ValueTypeMismatch(result.value));
    }
    let shape =
        crate::target_lowering::scalar_abi::fixed_native_scalar_shape(scalar).ok_or(mismatch)?;
    let result_home = TargetUnitScalarHomeRequirement {
        defining_operation: *psi_operation,
        source_value: result.value,
        scalar_type: scalar,
        shape,
    };
    insert_scalar_home(&mut live.integers, &mut live.scalar_homes, result_home)?;
    provenance.operations.push(*psi_operation);
    operations.push(TargetUnitOperation::NearestIeeeFloatArithmetic {
        psi_operation: *psi_operation,
        boundary: *boundary,
        execution,
        realization,
        result_home,
        arguments: sources.into(),
    });
    Ok(())
}
