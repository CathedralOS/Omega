// Validates selected-form requests against the canonical x86-64 physical
// register model, resolves operand views to hardware GPR codes, and enforces
// return-home and two-address alias-partition invariants.

use super::X86_64SelectedFormEncodingError as Error;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, SaturatingOperation,
    SelectedInstructionKind as Kind,
};
use target_x86_64::form_effects::saturating_forms::SaturatingForm;
use target_x86_64::form_effects::trapping_forms::TrappingShape;

pub(crate) fn guard_canonical(physical: &ValidatedPhysicalRegisterModel) -> Result<(), Error> {
    if physical.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    Ok(())
}

pub(super) fn byte_loop_registers<const N: usize>(
    physical: &ValidatedPhysicalRegisterModel,
    requested: MachineAlternativeKey,
    family: Family,
    operands: &[RegisterViewId],
    preserved: usize,
) -> Result<[u8; N], Error> {
    guard_canonical(physical)?;
    if requested != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::EncodedFormMismatch);
    }
    if operands.len() != N {
        return Err(Error::OperandCountMismatch);
    }
    let mut regs = [0u8; N];
    for (slot, &id) in regs.iter_mut().zip(operands) {
        *slot = resolve_gpr64_code(physical, id)?;
    }
    for position in preserved..N {
        if regs[..position].contains(&regs[position]) {
            return Err(Error::EncodedFormMismatch);
        }
    }
    Ok(regs)
}

pub(crate) fn validate_request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<(), Error> {
    guard_canonical(physical)?;
    let (family, count, max_variant) = form_shape(kind)?;
    if alternative.family != family || alternative.variant > max_variant {
        return Err(Error::AlternativeMismatch);
    }
    if operands.len() != count {
        return Err(Error::OperandCountMismatch);
    }
    Ok(())
}

fn form_shape(kind: Kind) -> Result<(Family, usize, u32), Error> {
    Ok(match kind {
        Kind::InstalledInterruptCpuCheck { .. } => (Family::InstalledInterruptCpuCheck, 4, 0),
        Kind::InstalledInterruptTaskCommit { .. } => (Family::InstalledInterruptTaskCommit, 3, 0),
        Kind::InstalledInterruptTablePublication { .. } => {
            (Family::InstalledInterruptTablePublication, 2, 0)
        }
        Kind::RegisterAccess { operation } => (
            super::register_access::family(operation)?,
            operation.input_carriers().len() + usize::from(operation.produces_value()),
            0,
        ),
        Kind::AccessorScalarAccess { form, .. } => (Family::AccessorScalarAccess(form), 2, 0),
        Kind::FloatResultPolicy { form } => {
            (Family::FloatResultPolicy(form), form.operand_count() + 1, 0)
        }
        Kind::AtomicAccess { form } => (
            Family::AtomicAccess(form),
            usize::from(form.operand_count()),
            0,
        ),
        Kind::NearestIeeeFloatArithmetic { form } => (
            Family::NearestIeeeFloatArithmetic(form),
            form.operand_count() + 1,
            0,
        ),
        Kind::PortWrite { .. } => (Family::PortWrite, 0, 0),
        Kind::AtomicFence => (Family::AtomicFence, 0, 0),
        Kind::Crash => (Family::Crash, 0, 0),
        Kind::PrivilegedCrash => (Family::PrivilegedCrash, 0, 0),
        Kind::CompareI64Zero => (Family::CompareI64Zero, 1, 0),
        Kind::CompareI64 => (Family::CompareI64, 2, 0),
        Kind::CompareI64Immediate { .. } => (Family::CompareI64Immediate, 1, 0),
        Kind::MaterializeI64 { .. } => (Family::MaterializeI64, 1, 1),
        Kind::ImageAddress { .. } => (Family::ImageAddress, 1, 0),
        Kind::CopyI64 => (Family::CopyI64, 2, 0),
        Kind::MaterializeBooleanEqual => (Family::MaterializeBooleanEqual, 1, 0),
        Kind::MaterializeBooleanNotEqual => (Family::MaterializeBooleanNotEqual, 1, 0),
        Kind::MaterializeBooleanU64LessThan => (Family::MaterializeBooleanU64LessThan, 1, 0),
        Kind::MaterializeBooleanI64LessThan => (Family::MaterializeBooleanI64LessThan, 1, 0),
        Kind::MaterializeBooleanU64LessOrEqual => (Family::MaterializeBooleanU64LessOrEqual, 1, 0),
        Kind::MaterializeBooleanI64LessOrEqual => (Family::MaterializeBooleanI64LessOrEqual, 1, 0),
        Kind::SelectI64 { .. } => (Family::SelectI64, 3, 0),
        Kind::ZeroExtendU8 => (Family::ZeroExtendU8, 2, 0),
        Kind::ZeroExtendU16 => (Family::ZeroExtendU16, 2, 0),
        Kind::ExtendIntegerWord(_) => (Family::ExtendIntegerWord, 2, 0),
        Kind::SignExtendI8 => (Family::SignExtendI8, 2, 0),
        Kind::SignExtendI16 => (Family::SignExtendI16, 2, 0),
        Kind::SignExtendI32 => (Family::SignExtendI32, 2, 0),
        Kind::ZeroExtendU32 => (Family::ZeroExtendU32, 2, 0),
        Kind::ByteViewAddress => (Family::ByteViewAddress, 3, 0),
        Kind::AddShiftedLeftI64 { .. } => (Family::AddShiftedLeftI64, 3, 0),
        Kind::ExactAddI64 { .. } => (Family::ExactAddI64, 3, 0),
        Kind::WrappingAddI64 => (Family::WrappingAddI64, 3, 0),
        Kind::BitwiseAndI64 => (Family::BitwiseAndI64, 3, 0),
        Kind::BitwiseOrI64 => (Family::BitwiseOrI64, 3, 0),
        Kind::BitwiseXorI64 => (Family::BitwiseXorI64, 3, 0),
        Kind::BitwiseNotI64 => (Family::BitwiseNotI64, 2, 0),
        Kind::Bmi1TrailingZerosU64 => (Family::Bmi1TrailingZerosU64, 2, 0),
        Kind::Bmi1TrailingZerosU32 => (Family::Bmi1TrailingZerosU32, 2, 0),
        Kind::CountOnesU64 => (Family::CountOnesU64, 2, 0),
        Kind::CountOnesU32 => (Family::CountOnesU32, 2, 0),
        Kind::Sse42CountOnesU64 => (Family::Sse42CountOnesU64, 2, 0),
        Kind::Sse42CountOnesU32 => (Family::Sse42CountOnesU32, 2, 0),
        Kind::TrailingZerosU64 => (Family::TrailingZerosU64, 2, 0),
        Kind::TrailingZerosU32 => (Family::TrailingZerosU32, 2, 0),
        Kind::LeadingZerosU64 => (Family::LeadingZerosU64, 2, 0),
        Kind::LeadingZerosU32 => (Family::LeadingZerosU32, 2, 0),
        Kind::SwapBytesU64 => (Family::SwapBytesU64, 2, 0),
        Kind::SwapBytesU32 => (Family::SwapBytesU32, 2, 0),
        Kind::ExactDivideU64 { .. } => (Family::ExactDivideU64, 4, 0),
        Kind::ExactRemainderU64 { .. } => (Family::ExactRemainderU64, 4, 0),
        Kind::MultiplyHighU64 => (Family::MultiplyHighU64, 4, 0),
        Kind::MultiplyHighI64 => (Family::MultiplyHighI64, 4, 0),
        Kind::WrappingRemainderI64 { .. } => (Family::WrappingRemainderI64, 4, 0),
        Kind::WrappingDivideI64 { .. } => (Family::WrappingDivideI64, 4, 0),
        Kind::ExactDivideI64 { .. } => (Family::ExactDivideI64, 4, 0),
        Kind::ExactRemainderI64 { .. } => (Family::ExactRemainderI64, 4, 0),
        Kind::SaturatingAdd { carrier } => (
            Family::SaturatingAdd(carrier),
            SaturatingForm::of(SaturatingOperation::Add, carrier).operand_count(),
            0,
        ),
        Kind::SaturatingSubtract { carrier } => (
            Family::SaturatingSubtract(carrier),
            SaturatingForm::of(SaturatingOperation::Subtract, carrier).operand_count(),
            0,
        ),
        Kind::SaturatingDivide { carrier, .. } => (
            Family::SaturatingDivide(carrier),
            SaturatingForm::of(SaturatingOperation::Divide, carrier).operand_count(),
            0,
        ),
        Kind::SaturatingRemainder { carrier, .. } => (
            Family::SaturatingRemainder(carrier),
            SaturatingForm::of(SaturatingOperation::Remainder, carrier).operand_count(),
            0,
        ),
        Kind::SaturatingMultiply { carrier } => (
            Family::SaturatingMultiply(carrier),
            SaturatingForm::of(SaturatingOperation::Multiply, carrier).operand_count(),
            0,
        ),
        Kind::TrappingInteger { form } => (
            Family::TrappingInteger(form),
            TrappingShape::of(form).operand_count(),
            0,
        ),
        Kind::ExactSubtractI64 { .. } => (Family::ExactSubtractI64, 3, 3),
        Kind::WrappingSubtractI64 => (Family::WrappingSubtractI64, 3, 3),
        Kind::ExactMultiplyI64 { .. } => (Family::ExactMultiplyI64, 3, 3),
        Kind::WrappingMultiplyI64 => (Family::WrappingMultiplyI64, 3, 3),
        Kind::WrappingShiftLeftI64 => (Family::WrappingShiftLeftI64, 3, 0),
        Kind::WrappingShiftRightI64 => (Family::WrappingShiftRightI64, 3, 0),
        Kind::WrappingShiftRightU64 => (Family::WrappingShiftRightU64, 3, 0),
        Kind::ExactShiftLeftI64 { .. } => (Family::ExactShiftLeftI64, 3, 0),
        Kind::ExactShiftRightI64 { .. } => (Family::ExactShiftRightI64, 3, 0),
        Kind::ExactShiftRightU64 { .. } => (Family::ExactShiftRightU64, 3, 0),
        Kind::Bmi1AndnI64 => (Family::Bmi1AndnI64, 3, 0),
        Kind::Bmi1BlsrI64 => (Family::Bmi1BlsrI64, 2, 0),
        Kind::Bmi2BzhiU64 => (Family::Bmi2BzhiU64, 3, 0),
        Kind::Bmi2WrappingShiftI64 { .. } => (Family::Bmi2WrappingShiftI64, 3, 0),
        Kind::Bmi2ExactShiftI64 { .. } => (Family::Bmi2ExactShiftI64, 3, 0),
        Kind::ExactAddI64Immediate { .. } => (Family::ExactAddI64Immediate, 2, 0),
        Kind::ExactMultiplyI64Immediate { .. } => (Family::ExactMultiplyI64Immediate, 2, 0),
        Kind::WrappingMultiplyI64Immediate { .. } => (Family::WrappingMultiplyI64Immediate, 2, 0),
        Kind::ExactSubtractI64Immediate { .. } => (Family::ExactSubtractI64Immediate, 2, 0),
        Kind::WrappingSubtractI64Immediate { .. } => (Family::WrappingSubtractI64Immediate, 2, 0),
        Kind::ShiftLeftI64Immediate { .. } => (Family::ShiftLeftI64Immediate, 2, 0),
        Kind::ShiftRightU64Immediate { .. } => (Family::ShiftRightU64Immediate, 2, 0),
        Kind::ShiftRightI64Immediate { .. } => (Family::ShiftRightI64Immediate, 2, 0),
        Kind::RotateRightI64Immediate { .. } => (Family::RotateRightI64Immediate, 2, 0),
        Kind::RotateRightI32Immediate { .. } => (Family::RotateRightI32Immediate, 2, 0),
        Kind::BitwiseAndI64Mask { .. } => (Family::BitwiseAndI64Mask, 2, 0),
        Kind::WrappingAddI64Immediate { .. } => (Family::WrappingAddI64Immediate, 2, 0),
        Kind::BitwiseAndI64Immediate { .. } => (Family::BitwiseAndI64Immediate, 2, 0),
        Kind::BitwiseOrI64Immediate { .. } => (Family::BitwiseOrI64Immediate, 2, 0),
        Kind::BitwiseXorI64Immediate { .. } => (Family::BitwiseXorI64Immediate, 2, 0),
        Kind::ReturnScalar => (Family::ReturnScalar, 1, 0),
        Kind::ReturnAggregate { fragment_count } => {
            if !(1..=2).contains(&fragment_count) {
                return Err(Error::EncodedFormMismatch);
            }
            (Family::ReturnAggregate, usize::from(fragment_count), 0)
        }
        Kind::ReturnUnit => (Family::ReturnUnit, 0, 0),
        Kind::MultiplyAddI64
        | Kind::CompareShiftedI64 { .. }
        | Kind::CompareShiftedI32 { .. }
        | Kind::TestShiftedI64 { .. }
        | Kind::TestShiftedI32 { .. }
        | Kind::ShiftedAluI32 { .. }
        | Kind::ShiftedAluI64 { .. }
        | Kind::ExtractBitsU64 { .. }
        | Kind::ConditionalCompareI64 { .. }
        | Kind::ConditionalCompareI64Immediate { .. } => {
            return Err(Error::AlternativeMismatch);
        }
        selected_instructions::layout_dependent_selected_transfers!()
        | selected_instructions::dedicated_selected_forms!() => {
            return Err(Error::LayoutDependentForm);
        }
    })
}

pub(crate) fn validate_return_home(kind: Kind, regs: &[u8]) -> Result<(), Error> {
    if matches!(kind, Kind::ReturnScalar) && regs != [0] {
        return Err(Error::EncodedFormMismatch);
    }
    if let Kind::ReturnAggregate { fragment_count } = kind
        && (!(1..=2).contains(&fragment_count) || regs != &[0, 2][..usize::from(fragment_count)])
    {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

pub(crate) fn resolve_gpr64_code(
    physical: &ValidatedPhysicalRegisterModel,
    id: RegisterViewId,
) -> Result<u8, Error> {
    let view = physical
        .model()
        .view(id)
        .ok_or(Error::UnknownOrNonGpr64View(id))?;
    if view.bits != 64 || !view.allocatable {
        return Err(Error::UnknownOrNonGpr64View(id));
    }
    // `rsp` (hardware code 4) is intentionally absent: it is not allocatable as
    // a general-purpose operand and is reserved for stack/frame addressing.
    match view.name.as_ref() {
        "rax" => Ok(0),
        "rcx" => Ok(1),
        "rdx" => Ok(2),
        "rbx" => Ok(3),
        "rbp" => Ok(5),
        "rsi" => Ok(6),
        "rdi" => Ok(7),
        "r8" => Ok(8),
        "r9" => Ok(9),
        "r10" => Ok(10),
        "r11" => Ok(11),
        "r12" => Ok(12),
        "r13" => Ok(13),
        "r14" => Ok(14),
        "r15" => Ok(15),
        _ => Err(Error::UnknownOrNonGpr64View(id)),
    }
}

pub(crate) fn resolve_scalar_registers(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    operands: &[RegisterViewId],
) -> Result<Vec<u8>, Error> {
    // Float scalar returns arrive in `xmm0` rather than `rax`. We map `xmm0` to
    // dummy code 0 here so `validate_return_home` accepts it through the same
    // `[0]` check; `ReturnScalar` emits bare `ret` and never encodes the code.
    if matches!(
        kind,
        Kind::ReturnScalar | Kind::ReturnAggregate { fragment_count: 1 }
    ) && let &[id] = operands
        && physical
            .model()
            .view(id)
            .is_some_and(|view| view.name.as_ref() == "xmm0")
    {
        return Ok(vec![0]);
    }
    resolve_registers(physical, operands)
}

pub(crate) fn resolve_registers(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<Vec<u8>, Error> {
    operands
        .iter()
        .map(|&id| resolve_gpr64_code(physical, id))
        .collect()
}

pub(crate) fn resolve_exact_gpr64_codes<const N: usize>(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<[u8; N], Error> {
    if operands.len() != N {
        return Err(Error::OperandCountMismatch);
    }
    let mut codes = [0u8; N];
    for (slot_index, &id) in operands.iter().enumerate() {
        codes[slot_index] = resolve_gpr64_code(physical, id)?;
    }
    Ok(codes)
}

// Non-commutative or two-address x86-64 SUB/IMUL forms split into four
// alternative variants keyed by `(dst == l, dst == r)` so the encoder emits a
// fixed sequence per variant without inspecting aliasing dynamically.
pub(crate) fn validate_alias_partition(
    kind: Kind,
    alternative: MachineAlternativeKey,
    regs: &[u8],
) -> Result<(), Error> {
    if !matches!(
        kind,
        Kind::ExactSubtractI64 { .. }
            | Kind::WrappingSubtractI64
            | Kind::ExactMultiplyI64 { .. }
            | Kind::WrappingMultiplyI64
    ) {
        return Ok(());
    }
    let &[l, r, dst] = regs else {
        return Err(Error::OperandCountMismatch);
    };
    let expected = match (dst == l, dst == r) {
        (true, true) => 0,
        (true, false) => 1,
        (false, true) => 2,
        (false, false) => 3,
    };
    if alternative.variant != expected {
        return Err(Error::AlternativeMismatch);
    }
    Ok(())
}
