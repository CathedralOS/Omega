use super::movn_materialization::append_canonical_materialization;
use super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, byte_sequences, enc, float_bits,
};
use crate::aarch64_physical_register_model_ref;
use crate::saturating_forms::SaturatingRealization;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily as Fam, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior, RegisterOperation, SelectedInstructionKind as Kind,
    is_float_bit_transfer,
};
use semantic_vocabulary::IntegerValue;

pub const AARCH64_BYTE_LITERAL_ADDRESS_PAGE_FIELD_OFFSET: u16 = 0;
pub const AARCH64_BYTE_LITERAL_ADDRESS_PAGE_OFFSET_FIELD_OFFSET: u16 = 4;

const BOUND_WORDS: [(u64, u32); 11] = [
    (i8::MAX as u64, 0xb240_1be0),
    (i8::MIN as i64 as u64, 0xb279_e3e0),
    (i16::MAX as u64, 0xb240_3be0),
    (i16::MIN as i64 as u64, 0xb271_c3e0),
    (i32::MAX as u64, 0xb240_7be0),
    (i32::MIN as i64 as u64, 0xb261_83e0),
    (i64::MAX as u64, 0xb240_fbe0),
    (i64::MIN as u64, 0xb241_03e0),
    (u8::MAX as u64, 0xb240_1fe0),
    (u16::MAX as u64, 0xb240_3fe0),
    (u32::MAX as u64, 0xb240_7fe0),
];

pub fn encode_aarch64_selected_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Encoded, Error> {
    if let Some(res) = byte_sequences::try_encode(physical, kind, alternative, operands) {
        return res;
    }
    if is_float_bit_transfer(kind) {
        return float_bits::encode(physical, kind, alternative, operands);
    }
    validate_request(physical, kind, alternative, operands)?;
    let regs = resolve_scalar_registers(physical, kind, operands)?;
    validate_return_home(kind, &regs)?;
    let bytes = encode_words(kind, &regs)?;
    Ok(Encoded {
        bytes,
        footprint: footprint(kind, operands),
    })
}

pub fn validate_aarch64_selected_form_encoding(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let canonical = encode_aarch64_selected_form(physical, kind, alternative, operands)?;
    enc::check_bytes(bytes, &canonical.bytes)?;
    Ok(canonical)
}

fn validate_request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<(), Error> {
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    let (family, count) = family_and_operand_count(kind)?;
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    if operands.len() != count {
        return Err(Error::OperandCountMismatch);
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum SimpleForm {
    Fixed(u32),
    Cset(u8),
    Rr(u32),
    RmRd(u32),
    Cmp0,
    CmpImm(IntegerValue),
    CmpReg,
    Rri12(u32, IntegerValue),
    Rrr(u32),
    Rem(u32),
}

impl SimpleForm {
    const fn operands(self) -> usize {
        match self {
            Self::Fixed(_) => 0,
            Self::Cset(_) | Self::Cmp0 | Self::CmpImm(_) => 1,
            Self::Rr(_) | Self::RmRd(_) | Self::CmpReg | Self::Rri12(_, _) => 2,
            Self::Rrr(_) | Self::Rem(_) => 3,
        }
    }

    fn io(self) -> (Vec<u16>, Vec<u16>, bool, bool) {
        match self {
            Self::Fixed(_) => (vec![], vec![], false, false),
            Self::Cset(_) => (vec![], vec![0], false, true),
            Self::Rr(_) | Self::RmRd(_) | Self::Rri12(_, _) => (vec![0], vec![1], false, false),
            Self::Cmp0 | Self::CmpImm(_) => (vec![0], vec![], true, false),
            Self::CmpReg => (vec![0, 1], vec![], true, false),
            Self::Rrr(_) | Self::Rem(_) => (vec![0, 1], vec![2], false, false),
        }
    }

    fn emit(self, w: &mut Vec<u32>, r: &[u8]) -> Result<(), Error> {
        match self {
            Self::Fixed(word) => w.push(word),
            Self::Cset(cond) => {
                w.push(0x9a9f_07e0 | ((u32::from(cond) ^ 1) << 12) | u32::from(r[0]));
            }
            Self::Rr(op) => w.push(enc::rr(op, r[1], r[0])),
            Self::RmRd(op) => w.push(op | (u32::from(r[0]) << 16) | u32::from(r[1])),
            Self::Cmp0 => w.push(enc::cmp_imm(true, r[0], 0)),
            Self::CmpImm(imm) => w.push(enc::cmp_imm(true, r[0], u12(imm)?)),
            Self::CmpReg => w.push(enc::cmp_reg(r[0], r[1])),
            Self::Rri12(op, imm) => w.push(enc::rri12(op, r[1], r[0], u12(imm)?)),
            Self::Rrr(op) => w.push(enc::rrr(op, r[2], r[0], r[1])),
            Self::Rem(div_op) => {
                if r[2] == r[0] || r[2] == r[1] {
                    return Err(Error::EncodedFormMismatch);
                }
                w.extend([
                    enc::rrr(div_op, r[2], r[0], r[1]),
                    enc::msub(r[2], r[2], r[1], r[0]),
                ]);
            }
        }
        Ok(())
    }
}

#[rustfmt::skip]
fn simple_form(kind: Kind) -> Option<(Fam, SimpleForm)> {
    use SimpleForm as S;
    Some(match kind {
        Kind::AtomicFence => (Fam::AtomicFence, S::Fixed(enc::DMB_ISH)),
        Kind::Crash => (Fam::Crash, S::Fixed(enc::BRK_0)),
        Kind::MaterializeBooleanEqual => (Fam::MaterializeBooleanEqual, S::Cset(enc::EQ)),
        Kind::MaterializeBooleanU64LessThan => (Fam::MaterializeBooleanU64LessThan, S::Cset(enc::LO)),
        Kind::MaterializeBooleanI64LessThan => (Fam::MaterializeBooleanI64LessThan, S::Cset(enc::LT)),
        Kind::MaterializeBooleanU64LessOrEqual => (Fam::MaterializeBooleanU64LessOrEqual, S::Cset(enc::LS)),
        Kind::MaterializeBooleanI64LessOrEqual => (Fam::MaterializeBooleanI64LessOrEqual, S::Cset(enc::LE)),
        Kind::ExtendIntegerWord(extension) => {
            // SBFM/UBFM extract and extend bits [0, bits) from the source.
            let base = if extension.is_signed() { 0x9340_0000 } else { 0xd340_0000 };
            (Fam::ExtendIntegerWord, S::Rr(base | (u32::from(extension.bits() - 1) << 10)))
        }
        Kind::ZeroExtendU8 => (Fam::ZeroExtendU8, S::Rr(0xd340_1c00)),
        Kind::ZeroExtendU16 => (Fam::ZeroExtendU16, S::Rr(0xd340_3c00)),
        Kind::ZeroExtendU32 => (Fam::ZeroExtendU32, S::Rr(0xd340_7c00)),
        Kind::SignExtendI8 => (Fam::SignExtendI8, S::Rr(0x9340_1c00)),
        Kind::SignExtendI16 => (Fam::SignExtendI16, S::Rr(0x9340_3c00)),
        Kind::SignExtendI32 => (Fam::SignExtendI32, S::Rr(0x9340_7c00)),
        Kind::CopyI64 => (Fam::CopyI64, S::RmRd(0xaa00_03e0)),
        Kind::BitwiseNotI64 => (Fam::BitwiseNotI64, S::RmRd(0xaa20_03e0)),
        Kind::CompareI64Zero => (Fam::CompareI64Zero, S::Cmp0),
        Kind::CompareI64Immediate { immediate } => (Fam::CompareI64Immediate, S::CmpImm(immediate)),
        Kind::CompareI64 => (Fam::CompareI64, S::CmpReg),
        Kind::ExactAddI64Immediate { immediate, .. } => (Fam::ExactAddI64Immediate, S::Rri12(0x9100_0000, immediate)),
        Kind::ExactSubtractI64Immediate { immediate, .. } => (Fam::ExactSubtractI64Immediate, S::Rri12(0xd100_0000, immediate)),
        Kind::ByteViewAddress => (Fam::ByteViewAddress, S::Rrr(0x8b00_0000)),
        Kind::WrappingAddI64 => (Fam::WrappingAddI64, S::Rrr(0x8b00_0000)),
        Kind::ExactAddI64 { .. } => (Fam::ExactAddI64, S::Rrr(0x8b00_0000)),
        Kind::WrappingSubtractI64 => (Fam::WrappingSubtractI64, S::Rrr(0xcb00_0000)),
        Kind::ExactSubtractI64 { .. } => (Fam::ExactSubtractI64, S::Rrr(0xcb00_0000)),
        Kind::WrappingMultiplyI64 => (Fam::WrappingMultiplyI64, S::Rrr(0x9b00_7c00)),
        Kind::ExactMultiplyI64 { .. } => (Fam::ExactMultiplyI64, S::Rrr(0x9b00_7c00)),
        Kind::BitwiseAndI64 => (Fam::BitwiseAndI64, S::Rrr(0x8a00_0000)),
        Kind::BitwiseOrI64 => (Fam::BitwiseOrI64, S::Rrr(0xaa00_0000)),
        Kind::BitwiseXorI64 => (Fam::BitwiseXorI64, S::Rrr(0xca00_0000)),
        Kind::ExactDivideU64 { .. } => (Fam::ExactDivideU64, S::Rrr(0x9ac0_0800)),
        Kind::WrappingDivideI64 { .. } => (Fam::WrappingDivideI64, S::Rrr(0x9ac0_0c00)),
        Kind::ExactDivideI64 { .. } => (Fam::ExactDivideI64, S::Rrr(0x9ac0_0c00)),
        Kind::ExactRemainderU64 { .. } => (Fam::ExactRemainderU64, S::Rem(0x9ac0_0800)),
        Kind::WrappingRemainderI64 { .. } => (Fam::WrappingRemainderI64, S::Rem(0x9ac0_0c00)),
        Kind::ExactRemainderI64 { .. } => (Fam::ExactRemainderI64, S::Rem(0x9ac0_0c00)),
        Kind::WrappingShiftLeftI64 => (Fam::WrappingShiftLeftI64, S::Rrr(0x9ac0_2000)),
        Kind::ExactShiftLeftI64 { .. } => (Fam::ExactShiftLeftI64, S::Rrr(0x9ac0_2000)),
        Kind::WrappingShiftRightU64 => (Fam::WrappingShiftRightU64, S::Rrr(0x9ac0_2400)),
        Kind::ExactShiftRightU64 { .. } => (Fam::ExactShiftRightU64, S::Rrr(0x9ac0_2400)),
        Kind::WrappingShiftRightI64 => (Fam::WrappingShiftRightI64, S::Rrr(0x9ac0_2800)),
        Kind::ExactShiftRightI64 { .. } => (Fam::ExactShiftRightI64, S::Rrr(0x9ac0_2800)),
        _ => return None,
    })
}

fn family_and_operand_count(kind: Kind) -> Result<(Fam, usize), Error> {
    if let Some((family, form)) = simple_form(kind) {
        return Ok((family, form.operands()));
    }
    Ok(match kind {
        Kind::PackedAddI16x8 => (Fam::PackedAddI16x8, 3),
        Kind::PackedSubI16x8 => (Fam::PackedSubI16x8, 3),
        Kind::PackedAddU8x16 => (Fam::PackedAddU8x16, 3),
        Kind::PackedMinI16x8 => (Fam::PackedMinI16x8, 3),
        Kind::PackedCmpGtI16x8 => (Fam::PackedCmpGtI16x8, 3),
        Kind::PackedBitAndI16x8 => (Fam::PackedBitAndI16x8, 3),
        Kind::PackedBitAndNotI16x8 => (Fam::PackedBitAndNotI16x8, 3),
        Kind::PackedAbsI16x8 => (Fam::PackedAbsI16x8, 2),
        Kind::PackedShiftRightArithmeticI16x8 { .. } => (Fam::PackedShiftRightArithmeticI16x8, 2),
        Kind::PackedLoadI16x4ZeroExtend => (Fam::PackedLoadI16x4ZeroExtend, 2),
        Kind::PackedWidenU8x8ToI16x8 => (Fam::PackedWidenU8x8ToI16x8, 2),
        Kind::PackedNarrowI16x8ToU8x8Saturating => (Fam::PackedNarrowI16x8ToU8x8Saturating, 2),
        Kind::PackedWidenU8x4ToI16x8 => (Fam::PackedWidenU8x4ToI16x8, 2),
        Kind::PackedNarrowI16x8ToU8x4Saturating => (Fam::PackedNarrowI16x8ToU8x4Saturating, 2),
        Kind::PackedShuffleI16x8 { .. }
        | Kind::PackedShuffleGeneralI16x8 { .. }
        | Kind::PackedLoad128 { .. }
        | Kind::PackedStore128 { .. }
        | Kind::PackedLoad64ZeroExtend { .. }
        | Kind::PackedStore64 { .. }
        | Kind::PackedLoad32ZeroExtend { .. }
        | Kind::PackedStore32 { .. }
        | Kind::PackedMaterializeZero
        | Kind::PackedFromGpr64ZeroExtend
        | Kind::PackedFromGpr64Pair
        | Kind::PackedAddI16x8Reg
        | Kind::PackedSubI16x8Reg
        | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
        | Kind::PackedShuffleI16x8Reg { .. }
        | Kind::PackedWidenU8x8ToI16x8Reg
        | Kind::PackedNarrowI16x8ToU8x8SaturatingReg
        | Kind::PackedAddU8x16Reg
        | Kind::PackedMinI16x8Reg
        | Kind::PackedCmpGtI16x8Reg
        | Kind::PackedBitAndI16x8Reg
        | Kind::PackedBitAndNotI16x8Reg
        | Kind::PackedAbsI16x8Reg
        | Kind::PrivilegedCrash
        | Kind::InstalledInterruptCpuCheck { .. }
        | Kind::InstalledInterruptTaskCommit { .. }
        | Kind::InstalledInterruptTablePublication { .. }
        | Kind::PortWrite { .. } => return Err(Error::AlternativeMismatch),
        Kind::AccessorScalarAccess { form, .. } => (Fam::AccessorScalarAccess(form), 2),
        Kind::AtomicAccess { form } => (Fam::AtomicAccess(form), usize::from(form.operand_count())),
        Kind::NearestIeeeFloatArithmetic { form } => (
            Fam::NearestIeeeFloatArithmetic(form),
            form.operand_count() + 1,
        ),
        Kind::FloatResultPolicy { form } => {
            (Fam::FloatResultPolicy(form), form.operand_count() + 1)
        }
        Kind::RegisterAccess {
            operation: RegisterOperation::MemoryFence(fence),
        } => {
            if fence.target() != selected_instructions::RegisterTargetApplicability::Aarch64 {
                return Err(Error::AlternativeMismatch);
            }
            (Fam::MemoryFence, 0)
        }
        Kind::RegisterAccess { operation } => (
            if operation.produces_value() {
                Fam::SystemRegisterRead
            } else {
                Fam::SystemRegisterWrite
            },
            1,
        ),
        Kind::TrappingInteger { form } => (
            Fam::TrappingInteger(form),
            super::trapping_forms::operand_count(form),
        ),
        Kind::MaterializeI64 { .. } => (Fam::MaterializeI64, 1),
        Kind::ImageAddress { .. } => (Fam::ImageAddress, 1),
        Kind::SaturatingAdd { carrier }
        | Kind::SaturatingSubtract { carrier }
        | Kind::SaturatingDivide { carrier, .. }
        | Kind::SaturatingRemainder { carrier, .. }
        | Kind::SaturatingMultiply { carrier } => {
            let family = match kind {
                Kind::SaturatingAdd { .. } => Fam::SaturatingAdd(carrier),
                Kind::SaturatingSubtract { .. } => Fam::SaturatingSubtract(carrier),
                Kind::SaturatingDivide { .. } => Fam::SaturatingDivide(carrier),
                Kind::SaturatingRemainder { .. } => Fam::SaturatingRemainder(carrier),
                _ => Fam::SaturatingMultiply(carrier),
            };
            let count = SaturatingRealization::of_kind(kind)
                .ok_or(Error::EncodedFormMismatch)?
                .operand_count();
            (family, count)
        }
        Kind::ReturnScalar => (Fam::ReturnScalar, 1),
        Kind::ReturnAggregate { fragment_count } => {
            if !(1..=2).contains(&fragment_count) {
                return Err(Error::EncodedFormMismatch);
            }
            (Fam::ReturnAggregate, usize::from(fragment_count))
        }
        Kind::ReturnUnit => (Fam::ReturnUnit, 0),
        _ => return Err(Error::LayoutDependentForm),
    })
}

fn validate_return_home(kind: Kind, regs: &[u8]) -> Result<(), Error> {
    if matches!(kind, Kind::ReturnScalar) && regs != [0] {
        return Err(Error::EncodedFormMismatch);
    }
    if let Kind::ReturnAggregate { fragment_count } = kind
        && (!(1..=2).contains(&fragment_count) || regs != &([0, 1][..usize::from(fragment_count)]))
    {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

fn resolve_scalar_registers(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    operands: &[RegisterViewId],
) -> Result<Vec<u8>, Error> {
    if kind == Kind::ReturnScalar
        && physical
            .model()
            .view_named("d0")
            .is_some_and(|v| operands == [v.id])
    {
        return Ok(vec![0]);
    }
    resolve_registers(physical, operands)
}

pub(super) fn request_registers<const COUNT: usize>(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
    operands: &[RegisterViewId],
    first_early: usize,
) -> Result<[u8; COUNT], Error> {
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    let regs: [u8; COUNT] = resolve_registers(physical, operands)?
        .try_into()
        .map_err(|_| Error::OperandCountMismatch)?;
    if (first_early..COUNT).any(|slot| regs[..slot].contains(&regs[slot])) {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(regs)
}

pub(crate) fn resolve_registers(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<Vec<u8>, Error> {
    operands
        .iter()
        .map(|&id| {
            let view = physical
                .model()
                .view(id)
                .ok_or(Error::UnknownOrNonGpr64View(id))?;
            view.name
                .strip_prefix('x')
                .and_then(|s| s.parse::<u8>().ok())
                .filter(|&i| i <= 30 && view.bits == 64 && view.allocatable)
                .ok_or(Error::UnknownOrNonGpr64View(id))
        })
        .collect()
}

fn integer_bits(value: IntegerValue) -> Result<u64, Error> {
    match value {
        IntegerValue::Signed(v) => i64::try_from(v)
            .map(|v| v as u64)
            .map_err(|_| Error::IntegerOutsideI64Bits),
        IntegerValue::Unsigned(v) => u64::try_from(v).map_err(|_| Error::IntegerOutsideI64Bits),
    }
}

fn u12(value: IntegerValue) -> Result<u16, Error> {
    match value {
        IntegerValue::Unsigned(v) if v <= 4095 => Ok(v as u16),
        _ => Err(Error::ImmediateOutsideU12),
    }
}

fn encode_words(kind: Kind, r: &[u8]) -> Result<Vec<u8>, Error> {
    let mut w = Vec::with_capacity(8);
    if let Some((_, form)) = simple_form(kind) {
        form.emit(&mut w, r)?;
        return Ok(enc::to_bytes(&w));
    }
    match kind {
        Kind::AccessorScalarAccess { .. } => return Err(Error::EncodedFormMismatch),
        Kind::AtomicAccess { form } => return super::atomic::encode(form, r),
        Kind::NearestIeeeFloatArithmetic { form } => {
            return super::ieee_float_arithmetic::encode(form, r);
        }
        Kind::FloatResultPolicy { form } => return super::float_result_policy::encode(form, r),
        Kind::RegisterAccess {
            operation: RegisterOperation::MemoryFence(fence),
        } => {
            if !r.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            return super::register_access::encode_fence(fence).ok_or(Error::AlternativeMismatch);
        }
        Kind::RegisterAccess { operation } => {
            return super::register_access::encode(operation, r);
        }
        Kind::TrappingInteger { form } => {
            let s = form.source_count();
            if r[s..]
                .iter()
                .enumerate()
                .any(|(i, late)| r[..s].contains(late) || r[s + i + 1..].contains(late))
            {
                return Err(Error::EncodedFormMismatch);
            }
            super::trapping_forms::append_words(&mut w, form, r);
        }
        Kind::MaterializeI64 { value } => {
            append_canonical_materialization(&mut w, r[0], integer_bits(value)?);
        }
        Kind::ImageAddress { .. } => {
            w.extend([
                0x9000_0000 | u32::from(r[0]),
                enc::rri12(0x9100_0000, r[0], r[0], 0),
            ]);
        }
        selected_instructions::saturating_add_or_subtract_pattern!()
        | Kind::SaturatingDivide { .. }
        | Kind::SaturatingRemainder { .. }
        | Kind::SaturatingMultiply { .. } => append_saturating(&mut w, kind, r)?,
        Kind::PackedAddU8x16
        | Kind::PackedAddI16x8
        | Kind::PackedSubI16x8
        | Kind::PackedMinI16x8
        | Kind::PackedCmpGtI16x8
        | Kind::PackedBitAndI16x8
        | Kind::PackedBitAndNotI16x8 => {
            let op = match kind {
                Kind::PackedAddU8x16 => 0x4e21_8400_u32,
                Kind::PackedAddI16x8 => 0x4e61_8400_u32,
                Kind::PackedSubI16x8 => 0x6e61_8400_u32,
                Kind::PackedMinI16x8 => 0x4e61_6c00_u32,
                Kind::PackedCmpGtI16x8 => 0x4e61_3400_u32,
                Kind::PackedBitAndI16x8 => 0x4e21_1c00_u32,
                Kind::PackedBitAndNotI16x8 => 0x4e60_1c20_u32,
                _ => unreachable!(),
            };
            w.extend([
                0x3dc0_0000 | (u32::from(r[0]) << 5),
                0x3dc0_0001 | (u32::from(r[1]) << 5),
                op,
                0x3d80_0000 | (u32::from(r[2]) << 5),
            ]);
        }
        Kind::PackedAbsI16x8 => {
            w.extend([
                0x3dc0_0000 | (u32::from(r[0]) << 5),
                0x4e60_b800,
                0x3d80_0000 | (u32::from(r[1]) << 5),
            ]);
        }
        Kind::PackedWidenU8x8ToI16x8 => {
            w.extend([
                0xfd40_0000 | (u32::from(r[0]) << 5),
                0x2f08_a400,
                0x3d80_0000 | (u32::from(r[1]) << 5),
            ]);
        }
        Kind::PackedNarrowI16x8ToU8x8Saturating => {
            w.extend([
                0x3dc0_0000 | (u32::from(r[0]) << 5),
                0x2e21_2800,
                0xfd00_0000 | (u32::from(r[1]) << 5),
            ]);
        }
        Kind::PackedShiftRightArithmeticI16x8 { count } => {
            if count >= 16 {
                return Err(Error::EncodedFormMismatch);
            }
            let shift_op = if count == 0 {
                0xd503_201f_u32 // nop
            } else {
                0x4f10_0400 | ((u32::from(16 - count)) << 16) // sshr v0.8h, v0.8h, #count
            };
            w.extend([
                0x3dc0_0000 | (u32::from(r[0]) << 5),
                shift_op,
                0x3d80_0000 | (u32::from(r[1]) << 5),
            ]);
        }
        Kind::PackedLoadI16x4ZeroExtend => {
            w.extend([
                0xfd40_0000 | (u32::from(r[0]) << 5), // ldr d0, [r0] (zero-extends upper 64 bits)
                0x3d80_0000 | (u32::from(r[1]) << 5), // str q0, [r1]
            ]);
        }
        Kind::PackedWidenU8x4ToI16x8 => {
            w.extend([
                0xbd40_0000 | (u32::from(r[0]) << 5), // ldr s0, [r0] (zero-extends upper 96 bits)
                0x2f08_a400,                          // ushll v0.8h, v0.8b, #0
                0x3d80_0000 | (u32::from(r[1]) << 5), // str q0, [r1]
            ]);
        }
        Kind::PackedNarrowI16x8ToU8x4Saturating => {
            w.extend([
                0x3dc0_0000 | (u32::from(r[0]) << 5), // ldr q0, [r0]
                0x2e21_2800,                          // sqxtun v0.8b, v0.8h
                0xbd00_0000 | (u32::from(r[1]) << 5), // str s0, [r1]
            ]);
        }
        Kind::ReturnScalar | Kind::ReturnAggregate { .. } | Kind::ReturnUnit => {
            w.push(u32::from_le_bytes(crate::ORDINARY_RETURN_BYTES));
        }
        _ => return Err(Error::LayoutDependentForm),
    }
    Ok(enc::to_bytes(&w))
}

fn bound_word(bound: u64, rd: u8) -> Result<u32, Error> {
    BOUND_WORDS
        .iter()
        .find(|(v, _)| *v == bound)
        .map(|(_, word)| word | u32::from(rd))
        .ok_or(Error::EncodedFormMismatch)
}

fn append_saturating(w: &mut Vec<u32>, kind: Kind, r: &[u8]) -> Result<(), Error> {
    let real = SaturatingRealization::of_kind(kind).ok_or(Error::EncodedFormMismatch)?;
    let (left, right, val) = (r[0], r[1], r[2]);
    if real.operand_count() == 4
        && (r[2..].iter().any(|late| r[..2].contains(late)) || r[2] == r[3])
    {
        return Err(Error::EncodedFormMismatch);
    }
    match real {
        SaturatingRealization::AddU64 => w.extend([
            enc::rrr(0xab00_0000, val, left, right),
            enc::rr(0xda9f_3000, val, val),
        ]),
        SaturatingRealization::SubtractUnsigned => w.extend([
            enc::rrr(0xeb00_0000, val, left, right),
            enc::rr(0x9a9f_2000, val, val),
        ]),
        SaturatingRealization::DivideUnsigned => {
            w.push(enc::rrr(0x9ac0_0800, val, left, right));
        }
        SaturatingRealization::Remainder { signed } => {
            if val == left || val == right {
                return Err(Error::EncodedFormMismatch);
            }
            w.extend([
                enc::rrr(
                    if signed { 0x9ac0_0c00 } else { 0x9ac0_0800 },
                    val,
                    left,
                    right,
                ),
                enc::msub(val, val, right, left),
            ]);
        }
        SaturatingRealization::ClampNarrow { operation, .. } => {
            let s = r[3];
            let op = match operation {
                selected_instructions::SaturatingOperation::Add => 0x8b00_0000,
                selected_instructions::SaturatingOperation::Subtract => 0xcb00_0000,
                selected_instructions::SaturatingOperation::Divide => 0x9ac0_0c00,
                selected_instructions::SaturatingOperation::Multiply => 0x9b00_7c00,
                selected_instructions::SaturatingOperation::Remainder => unreachable!(),
            };
            w.push(enc::rrr(op, val, left, right));
            for (i, bound) in real.clamp_bounds().into_iter().enumerate() {
                let cond = if i == 0 {
                    real.upper_condition() as u8
                } else {
                    enc::LT
                };
                w.extend([
                    bound_word(bound, s)?,
                    enc::cmp_reg(val, s),
                    enc::csel(val, s, val, cond),
                ]);
            }
        }
        SaturatingRealization::MultiplyI64 => {
            let s = r[3];
            w.extend([
                enc::rrr(0x9b40_7c00, s, left, right),
                enc::rrr(0x9b00_7c00, val, left, right),
                0xeb80_fc1f | (u32::from(val) << 16) | (u32::from(s) << 5),
                enc::rr(0x937f_fc00, s, s),
                enc::rr(0xd240_f800, s, s),
                enc::csel(val, s, val, enc::NE),
            ]);
        }
        SaturatingRealization::MultiplyU64 => {
            let s = r[3];
            w.extend([
                enc::rrr(0x9bc0_7c00, s, left, right),
                enc::rrr(0x9b00_7c00, val, left, right),
                enc::cmp_imm(true, s, 0),
                enc::rr(0xda9f_0000, val, val),
            ]);
        }
        SaturatingRealization::OverflowI64 { subtract } => {
            let s = r[3];
            w.extend([
                enc::rr(0x937f_fc00, s, left),
                enc::rr(0xd240_f800, s, s),
                enc::rrr(
                    if subtract { 0xeb00_0000 } else { 0xab00_0000 },
                    val,
                    left,
                    right,
                ),
                enc::csel(val, s, val, enc::VS),
            ]);
        }
        SaturatingRealization::DivideI64 => {
            let s = r[3];
            w.extend([
                enc::rrr(0x9ac0_0c00, val, left, right),
                bound_word(i64::MIN as u64, s)?,
                enc::cmp_reg(val, s),
                0xba41_0800 | (u32::from(right) << 5),
                bound_word(i64::MAX as u64, s)?,
                enc::csel(val, s, val, enc::EQ),
            ]);
        }
    }
    Ok(())
}

pub(crate) fn footprint(kind: Kind, operands: &[RegisterViewId]) -> Footprint {
    match kind {
        Kind::AtomicAccess { form } => return super::atomic::footprint(form, operands),
        Kind::NearestIeeeFloatArithmetic { form } => {
            return super::ieee_float_arithmetic::footprint(form, operands);
        }
        Kind::FloatResultPolicy { form } => {
            return super::float_result_policy::footprint(form, operands);
        }
        _ => {}
    }
    let (read_idx, write_idx, writes_nzcv, reads_nzcv) = if let Some((_, form)) = simple_form(kind)
    {
        form.io()
    } else {
        let (r, w, z) = match kind {
            Kind::AccessorScalarAccess { form, .. } => {
                if form.write {
                    (vec![0, 1], vec![], false)
                } else {
                    (vec![0], vec![1], false)
                }
            }
            Kind::RegisterAccess {
                operation: RegisterOperation::MemoryFence(_),
            }
            | Kind::ReturnScalar
            | Kind::ReturnAggregate { .. }
            | Kind::ReturnUnit
            | Kind::ConditionalBranchNonZero
            | Kind::ConditionalBranchU64LessThan
            | Kind::ConditionalBranchI64LessThan => (vec![], vec![], false),
            Kind::RegisterAccess { operation } => {
                if operation.produces_value() {
                    (vec![], vec![0], false)
                } else {
                    (vec![0], vec![], false)
                }
            }
            Kind::TrappingInteger { form } => (
                (0..form.source_count() as u16).collect(),
                (form.source_count() as u16..super::trapping_forms::operand_count(form) as u16)
                    .collect(),
                true,
            ),
            Kind::PackedAddI16x8
            | Kind::PackedSubI16x8
            | Kind::PackedAddU8x16
            | Kind::PackedMinI16x8
            | Kind::PackedCmpGtI16x8
            | Kind::PackedBitAndI16x8
            | Kind::PackedBitAndNotI16x8 => (vec![0, 1, 2], vec![], false),
            Kind::PackedAbsI16x8
            | Kind::PackedShiftRightArithmeticI16x8 { .. }
            | Kind::PackedLoadI16x4ZeroExtend
            | Kind::PackedWidenU8x8ToI16x8
            | Kind::PackedNarrowI16x8ToU8x8Saturating
            | Kind::PackedWidenU8x4ToI16x8
            | Kind::PackedNarrowI16x8ToU8x4Saturating => (vec![0, 1], vec![], false),
            Kind::MaterializeI64 { .. } | Kind::ImageAddress { .. } => (vec![], vec![0], false),
            selected_instructions::saturating_add_or_subtract_pattern!()
            | Kind::SaturatingDivide { .. }
            | Kind::SaturatingRemainder { .. }
            | Kind::SaturatingMultiply { .. } => {
                let r = SaturatingRealization::of_kind(kind).expect("saturating realization");
                (
                    vec![0, 1],
                    (2..r.operand_count() as u16).collect(),
                    r.defines_nzcv(),
                )
            }
            _ => unreachable!("non-scalar forms have dedicated footprints"),
        };
        (r, w, z, false)
    };
    let register_reads = read_idx.iter().map(|&i| operands[usize::from(i)]).collect();
    let register_writes = write_idx
        .iter()
        .map(|&i| operands[usize::from(i)])
        .collect();
    let physical = aarch64_physical_register_model_ref();
    let units = |name: &str| physical.view_named(name).unwrap().units.clone();
    let encoded = match kind {
        Kind::RegisterAccess {
            operation: RegisterOperation::MemoryFence(_),
        } => MachineEncodedEffects::catalog_fence_v1(),
        Kind::RegisterAccess { operation } => {
            super::register_access::effects(operation.produces_value())
        }
        Kind::AtomicFence => MachineEncodedEffects::atomic_fence_v1(),
        Kind::Crash => MachineEncodedEffects::crash_v1(&units("pc")),
        Kind::TrappingInteger { .. } => super::trapping_forms::effects(read_idx, write_idx),
        Kind::ReturnScalar | Kind::ReturnAggregate { .. } | Kind::ReturnUnit => {
            MachineEncodedEffects {
                external_operand_reads: vec![],
                external_operand_writes: vec![],
                implicit_unit_uses: units("x30"),
                implicit_unit_defs: units("pc"),
                implicit_unit_clobbers: vec![],
                memory: MachineEncodedMemoryEffect::NoneV1,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
                    target: physical.view_named("x30").unwrap().id,
                },
            }
        }
        Kind::ConditionalBranchNonZero
        | Kind::ConditionalBranchU64LessThan
        | Kind::ConditionalBranchI64LessThan => {
            let mut uses = units("nzcv");
            uses.extend(units("pc"));
            uses.sort_unstable();
            uses.dedup();
            MachineEncodedEffects {
                external_operand_reads: vec![],
                external_operand_writes: vec![],
                implicit_unit_uses: uses,
                implicit_unit_defs: units("pc"),
                implicit_unit_clobbers: vec![],
                memory: MachineEncodedMemoryEffect::NoneV1,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::ConditionalRelativeBranchV1,
            }
        }
        Kind::PackedAddI16x8
        | Kind::PackedSubI16x8
        | Kind::PackedAddU8x16
        | Kind::PackedMinI16x8
        | Kind::PackedCmpGtI16x8
        | Kind::PackedBitAndI16x8
        | Kind::PackedBitAndNotI16x8 => {
            let mut clobbers = units("q0");
            clobbers.extend(units("q1"));
            clobbers.sort_unstable();
            clobbers.dedup();
            MachineEncodedEffects {
                external_operand_reads: read_idx,
                external_operand_writes: write_idx,
                implicit_unit_uses: vec![],
                implicit_unit_defs: vec![],
                implicit_unit_clobbers: clobbers,
                memory: MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                    left_pointer_operand: 0,
                    right_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::FallThroughV1,
            }
        }
        Kind::PackedAbsI16x8 | Kind::PackedShiftRightArithmeticI16x8 { .. } => {
            MachineEncodedEffects {
                external_operand_reads: read_idx,
                external_operand_writes: write_idx,
                implicit_unit_uses: vec![],
                implicit_unit_defs: vec![],
                implicit_unit_clobbers: units("q0"),
                memory: MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::FallThroughV1,
            }
        }
        Kind::PackedWidenU8x8ToI16x8 | Kind::PackedLoadI16x4ZeroExtend => MachineEncodedEffects {
            external_operand_reads: read_idx,
            external_operand_writes: write_idx,
            implicit_unit_uses: vec![],
            implicit_unit_defs: vec![],
            implicit_unit_clobbers: units("q0"),
            memory: MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::FallThroughV1,
        },
        Kind::PackedNarrowI16x8ToU8x8Saturating => MachineEncodedEffects {
            external_operand_reads: read_idx,
            external_operand_writes: write_idx,
            implicit_unit_uses: vec![],
            implicit_unit_defs: vec![],
            implicit_unit_clobbers: units("q0"),
            memory: MachineEncodedMemoryEffect::PackedUnary16To8BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::FallThroughV1,
        },
        Kind::PackedWidenU8x4ToI16x8 => MachineEncodedEffects {
            external_operand_reads: read_idx,
            external_operand_writes: write_idx,
            implicit_unit_uses: vec![],
            implicit_unit_defs: vec![],
            implicit_unit_clobbers: units("q0"),
            memory: MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::FallThroughV1,
        },
        Kind::PackedNarrowI16x8ToU8x4Saturating => MachineEncodedEffects {
            external_operand_reads: read_idx,
            external_operand_writes: write_idx,
            implicit_unit_uses: vec![],
            implicit_unit_defs: vec![],
            implicit_unit_clobbers: units("q0"),
            memory: MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
            },
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::FallThroughV1,
        },
        _ => {
            let mut eff = MachineEncodedEffects::fallthrough_v1(read_idx, write_idx);
            if writes_nzcv {
                eff.implicit_unit_defs = units("nzcv");
            }
            if reads_nzcv {
                eff.implicit_unit_uses = units("nzcv");
            }
            eff
        }
    };
    Footprint {
        register_reads,
        register_writes,
        writes_nzcv,
        encoded,
    }
}
