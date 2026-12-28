// `boundary` binds each Terminal Psi boundary machine to its admitted execution target
// (`execution`), its concrete builtin, system-call, or foreign-call realization (`realizations`),
// and the boundary-specific invocation arguments carried into instruction selection.

// We also derive conventional sum layouts for `FloatClass` and single-attempt atomic
// compare-exchange outcomes directly from structural type declarations here so admission and
// instruction selection agree on exact tag offsets and payload geometry without matching source
// type names.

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
    ForeignCallOperands, HostedExitProcessI32Realization, HostedWriteByteI32Realization,
    LinuxWriteLineRealization, MetadataOnlyPortRealization, NativeBindingStack,
    NearestIeeeFloatArithmeticRealization, NormalizedForeignCallBinding,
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
    Boundary(std::sync::Arc<BoundarySettlementBinding>),
    Checked {
        callee: semantic_vocabulary::MachineId,
        origin: std::sync::Arc<crate::NativeCallOrigin>,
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
    // `FloatClass` is a 5-case sum where case 0 is unit (NaN) and cases 1..=4 each carry a
    // 1-byte sign flag at offset 4 after a 4-byte discriminant, yielding an 8-byte, 4-aligned value.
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

pub fn conventional_atomic_once_layout_closed(
    declaration: &StructuralTypeDeclaration,
    integer: semantic_vocabulary::ClosedIntegerType,
    custody: language_core::atomic::AtomicCompareExchangeOnceResultCustody,
) -> Option<ConventionalSumLayout> {
    if integer.is_address() {
        return None;
    }
    let field = ValueShape::for_closed_integer(integer)?;
    // `AtomicBool` uses an unsigned 8-bit storage carrier, so fall back to matching a `Boolean`
    // logical payload when the source declaration did not spell `u8`.
    terminal_psi::types::atomic_once_outcome_cases(
        declaration,
        ScalarType::Integer(integer.as_checking()),
        custody,
    )
    .or_else(|| {
        (integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && integer.bits() == 8)
            .then(|| {
                // `AtomicBool` uses an unsigned 8-bit storage carrier, so fall back to matching a `Boolean`
                // logical payload when the source declaration did not spell `u8`.
                terminal_psi::types::atomic_once_outcome_cases(
                    declaration,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    custody,
                )
            })
            .flatten()
    })?;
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
