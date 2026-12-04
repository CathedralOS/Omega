/*
Realizing a Terminal Psi boundary machine on a native target requires binding the selected provider or compiler builtin to its exact execution coordinates, normalized foreign or system-call mechanism, and conventional structural output geometry. We organize boundary execution bindings (`execution`), concrete builtin and foreign-call realizations (`realizations`), boundary invocation arguments, and conventional sum layouts for float classification and atomic compare-exchange outcomes under `boundary`.

Keeping conventional `FloatClass` and single-attempt atomic outcome layout derivations alongside boundary settlement arguments ensures that admission and instruction selection derive identical sum geometry from structural declarations without relying on source type names.
*/

use calling_conventions::{ConventionalSumLayout, MachineRegister, ValueShape};
use semantic_vocabulary::{BoundaryMachineId, IntegerValue, OperationId, ScalarType, ValueId};
use terminal_psi::{StructuralArgument, StructuralTypeDeclaration};

mod execution;
pub use execution::{
    BoundaryExecutionBinding, CompilerBuiltinExecution, ExternalExecutionBinding,
    IeeeFloatArithmeticOperation, IeeeFloatBinaryOperation, IeeeFloatIntegerCarrier,
    IeeeFloatRoundingDirection, IeeeFloatToIntegerDomain, NativeBindingExecution,
    ProviderExecutionBinding, ProviderPlanReportIdentity,
};
mod realizations;
pub use realizations::{
    AccessorScalarAccessRealization, BoundaryRealization, BoundarySettlementRealization,
    ClaimCompletionOnlyRealization, CompilerImport, DirectPortReadU8Realization,
    ForeignCallOperands, HostedExitProcessI32Realization, HostedReadByteRealization,
    HostedWriteByteI32Realization, LinuxWriteLineRealization, MetadataOnlyPortRealization,
    NativeBindingStack, NearestIeeeFloatArithmeticRealization, NormalizedForeignCallBinding,
    NormalizedForeignCallMechanism, NormalizedForeignExecution, NormalizedForeignScalarArgument,
    NormalizedForeignStructuralArgument, NormalizedSystemCallBinding, TableBindingSource,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryScalarArgument {
    pub source_value: ValueId,
    pub scalar_type: ScalarType,
    pub immediate: IntegerValue,
    pub destination: MachineRegister,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryByteSequenceArgument {
    pub argument: StructuralArgument,
    pub literal_operation: OperationId,
    pub structural_type: StructuralTypeDeclaration,
    pub bytes: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundarySettlementBinding {
    pub boundary: BoundaryMachineId,
    pub execution: BoundaryExecutionBinding,
    pub realization: BoundarySettlementRealization,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternalCompletionBinding {
    Boundary(BoundarySettlementBinding),
    Checked {
        callee: semantic_vocabulary::MachineId,
        origin: crate::NativeCallOrigin,
        call_plan: calling_conventions::CallPlan,
    },
}

pub fn conventional_float_class_layout(
    declaration: &StructuralTypeDeclaration,
) -> Option<ConventionalSumLayout> {
    if !declaration.is_float_class_shape() {
        return None;
    }
    let layout = calling_conventions::evaluate_conventional_sum_layout(
        &[],
        &[
            vec![],
            vec![ValueShape::integer(1, 1)],
            vec![ValueShape::integer(1, 1)],
            vec![ValueShape::integer(1, 1)],
            vec![ValueShape::integer(1, 1)],
        ],
    )
    .ok()?;
    if layout.shape != ValueShape::integer(8, 4)
        || layout.tag_byte_offset != 0
        || layout.tag_shape != ValueShape::integer(4, 4)
        || layout.cases[1..].iter().any(|case| {
            !matches!(
                case.fields.as_slice(),
                [field] if field.byte_offset == 4 && field.shape == ValueShape::integer(1, 1)
            )
        })
    {
        return None;
    }
    Some(layout)
}

pub fn conventional_atomic_once_layout(
    declaration: &StructuralTypeDeclaration,
    integer: semantic_vocabulary::IntegerType,
    custody: language_core::atomic::AtomicCompareExchangeOnceResultCustody,
) -> Option<ConventionalSumLayout> {
    let integer = semantic_vocabulary::ClosedIntegerType::try_from(integer).ok()?;
    conventional_atomic_once_layout_closed(declaration, integer, custody)
}

pub fn conventional_atomic_once_layout_closed(
    declaration: &StructuralTypeDeclaration,
    integer: semantic_vocabulary::ClosedIntegerType,
    custody: language_core::atomic::AtomicCompareExchangeOnceResultCustody,
) -> Option<ConventionalSumLayout> {
    terminal_psi::types::atomic_once_outcome_cases(
        declaration,
        ScalarType::Integer(integer.as_checking()),
        custody,
    )
    .or_else(|| {
        (integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && integer.bits() == 8)
            .then(|| {
                terminal_psi::types::atomic_once_outcome_cases(
                    declaration,
                    ScalarType::Boolean,
                    custody,
                )
            })
            .flatten()
    })?;
    if integer.is_address() {
        return None;
    }
    let field = ValueShape::for_closed_integer(integer)?;
    let cases = custody
        .outcome_identity
        .cases()
        .iter()
        .map(|case| {
            if case.payload.is_some() {
                vec![field]
            } else {
                Vec::new()
            }
        })
        .collect::<Vec<_>>();
    calling_conventions::evaluate_conventional_sum_layout(&[], &cases).ok()
}

#[cfg(test)]
mod tests;
