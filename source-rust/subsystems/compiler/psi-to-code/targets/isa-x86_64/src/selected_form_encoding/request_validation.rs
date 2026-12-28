// Validates selected-form requests against the canonical x86-64 physical
// register model, resolves operand views to hardware GPR codes, and enforces
// return-home and two-address alias-partition invariants.

use super::X86_64SelectedFormEncodingError as Error;
use register_model::{RegisterUnitId, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, SaturatingOperation,
    SelectedInstructionKind as Kind,
};
use std::sync::OnceLock;
use target_x86_64::form_effects::saturating_forms::SaturatingForm;
use target_x86_64::form_effects::trapping_forms::TrappingShape;

const INVALID_REGISTER_CODE: u8 = u8::MAX;

/// Pre-resolved dense view-ID lookup tables for the canonical x86-64 physical
/// register model so hot encoding paths map `RegisterViewId` to hardware codes
/// in O(1) without per-operand string matching.
pub(crate) struct CanonicalViewTables {
    gpr64_codes: Box<[u8]>,
    xmm128_codes: Box<[u8]>,
    pub(crate) rsp_view: RegisterViewId,
    pub(crate) xmm0_view: RegisterViewId,
    pub(crate) condition_flags_units: Vec<RegisterUnitId>,
    pub(crate) ymm0_and_flags_units: Vec<RegisterUnitId>,
    pub(crate) rsp_units: Vec<RegisterUnitId>,
    pub(crate) rsp_and_rip_units: Vec<RegisterUnitId>,
}

pub(crate) fn canonical_view_tables() -> &'static CanonicalViewTables {
    static TABLES: OnceLock<CanonicalViewTables> = OnceLock::new();
    TABLES.get_or_init(|| {
        let validated = crate::validated_x86_64_physical_register_model();
        let model = validated.model();
        let max_id = model
            .views
            .iter()
            .map(|view| view.id.0 as usize)
            .max()
            .unwrap_or(0);
        let table_len = max_id + 1;
        let mut gpr64_codes = vec![INVALID_REGISTER_CODE; table_len];
        let mut xmm128_codes = vec![INVALID_REGISTER_CODE; table_len];
        for view in &model.views {
            let slot_index = view.id.0 as usize;
            if view.bits == 64 && view.allocatable {
                let code = match view.name.as_ref() {
                    "rax" => Some(0),
                    "rcx" => Some(1),
                    "rdx" => Some(2),
                    "rbx" => Some(3),
                    "rbp" => Some(5),
                    "rsi" => Some(6),
                    "rdi" => Some(7),
                    "r8" => Some(8),
                    "r9" => Some(9),
                    "r10" => Some(10),
                    "r11" => Some(11),
                    "r12" => Some(12),
                    "r13" => Some(13),
                    "r14" => Some(14),
                    "r15" => Some(15),
                    _ => None,
                };
                if let Some(code) = code {
                    gpr64_codes[slot_index] = code;
                }
            }
            if let Some(xmm_code) = target_x86_64::X86VectorBank::Xmm.encoding(validated, view.id) {
                xmm128_codes[slot_index] = xmm_code;
            }
        }
        let rsp_view_row = model
            .view_named("rsp")
            .expect("canonical x86-64 model defines rsp");
        let xmm0_view_row = model
            .view_named("xmm0")
            .expect("canonical x86-64 model defines xmm0");
        let condition_flags_units = model
            .view_named("condition_flags")
            .expect("canonical x86-64 model defines condition_flags")
            .units
            .clone();
        let mut ymm0_and_flags = condition_flags_units.clone();
        ymm0_and_flags.extend(
            &model
                .view_named("ymm0")
                .expect("canonical x86-64 model defines ymm0")
                .units,
        );
        let ymm0_and_flags_units = register_model::sorted_units(ymm0_and_flags);
        CanonicalViewTables {
            gpr64_codes: gpr64_codes.into_boxed_slice(),
            xmm128_codes: xmm128_codes.into_boxed_slice(),
            rsp_view: rsp_view_row.id,
            xmm0_view: xmm0_view_row.id,
            condition_flags_units,
            ymm0_and_flags_units,
            rsp_units: rsp_view_row.units.clone(),
            rsp_and_rip_units: crate::register_model::units_of(&["rsp", "rip"]),
        }
    })
}

#[inline(always)]
pub(crate) fn canonical_gpr64_code(view_id: RegisterViewId) -> Option<u8> {
    let tables = canonical_view_tables();
    let code = *tables.gpr64_codes.get(view_id.0 as usize)?;
    (code != INVALID_REGISTER_CODE).then_some(code)
}

#[inline(always)]
pub(crate) fn canonical_xmm128_code(view_id: RegisterViewId) -> Option<u8> {
    let tables = canonical_view_tables();
    let code = *tables.xmm128_codes.get(view_id.0 as usize)?;
    (code != INVALID_REGISTER_CODE).then_some(code)
}

/// Stack-allocated register code list avoiding heap allocation for all scalar
/// selected forms (up to 8 operands, spilling only if ever exceeded).
pub(crate) struct InlineRegisterCodes {
    inline: [u8; 8],
    len: usize,
    overflow: Vec<u8>,
}

impl std::ops::Deref for InlineRegisterCodes {
    type Target = [u8];

    #[inline(always)]
    fn deref(&self) -> &[u8] {
        if self.overflow.is_empty() {
            &self.inline[..self.len]
        } else {
            &self.overflow
        }
    }
}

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
    let mut registers = [0u8; N];
    for (slot, &id) in registers.iter_mut().zip(operands) {
        *slot = resolve_gpr64_code(physical, id)?;
    }
    for position in preserved..N {
        if registers[..position].contains(&registers[position]) {
            return Err(Error::EncodedFormMismatch);
        }
    }
    Ok(registers)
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
        Kind::LzcntU64 => (Family::LzcntU64, 2, 0),
        Kind::LzcntU32 => (Family::LzcntU32, 2, 0),
        Kind::LeadingZerosNonZeroU64 => (Family::LeadingZerosNonZeroU64, 2, 0),
        Kind::LeadingZerosNonZeroU32 => (Family::LeadingZerosNonZeroU32, 2, 0),
        Kind::TrailingZerosNonZeroU64 => (Family::TrailingZerosNonZeroU64, 2, 0),
        Kind::TrailingZerosNonZeroU32 => (Family::TrailingZerosNonZeroU32, 2, 0),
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

pub(crate) fn validate_return_home(kind: Kind, registers: &[u8]) -> Result<(), Error> {
    if matches!(kind, Kind::ReturnScalar) && registers != [0] {
        return Err(Error::EncodedFormMismatch);
    }
    if let Kind::ReturnAggregate { fragment_count } = kind
        && (!(1..=2).contains(&fragment_count)
            || registers != &[0, 2][..usize::from(fragment_count)])
    {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

pub(crate) fn resolve_gpr64_code(
    physical: &ValidatedPhysicalRegisterModel,
    id: RegisterViewId,
) -> Result<u8, Error> {
    if physical.identity() == crate::canonical_x86_64_physical_register_model_identity() {
        return canonical_gpr64_code(id).ok_or(Error::UnknownOrNonGpr64View(id));
    }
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
) -> Result<InlineRegisterCodes, Error> {
    // Float scalar returns arrive in `xmm0` rather than `rax`. We map `xmm0` to
    // dummy code 0 here so `validate_return_home` accepts it through the same
    // `[0]` check; `ReturnScalar` emits bare `ret` and never encodes the code.
    if matches!(
        kind,
        Kind::ReturnScalar | Kind::ReturnAggregate { fragment_count: 1 }
    ) && let &[id] = operands
    {
        let is_xmm0 =
            if physical.identity() == crate::canonical_x86_64_physical_register_model_identity() {
                id == canonical_view_tables().xmm0_view
            } else {
                physical
                    .model()
                    .view(id)
                    .is_some_and(|view| view.name.as_ref() == "xmm0")
            };
        if is_xmm0 {
            return Ok(InlineRegisterCodes {
                inline: [0; 8],
                len: 1,
                overflow: Vec::new(),
            });
        }
    }
    resolve_inline_registers(physical, operands)
}

fn resolve_inline_registers(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<InlineRegisterCodes, Error> {
    if operands.len() <= 8 {
        let mut inline = [0u8; 8];
        for (slot_index, &id) in operands.iter().enumerate() {
            inline[slot_index] = resolve_gpr64_code(physical, id)?;
        }
        Ok(InlineRegisterCodes {
            inline,
            len: operands.len(),
            overflow: Vec::new(),
        })
    } else {
        let overflow = resolve_registers(physical, operands)?;
        Ok(InlineRegisterCodes {
            inline: [0; 8],
            len: 0,
            overflow,
        })
    }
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
    registers: &[u8],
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
    let &[l, r, dst] = registers else {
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
