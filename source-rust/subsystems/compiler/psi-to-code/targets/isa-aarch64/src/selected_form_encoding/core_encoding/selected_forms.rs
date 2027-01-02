// Top-level dispatch, scalar/saturating instruction-word emission, and
// machine-effect footprint derivation for AArch64 selected forms.

use super::super::movn_materialization::canonical_materialization_words;
use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, byte_sequences, enc, float_bits, packed_neon,
    scalar_float_reg,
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

// Single-word `orr Xd, xzr, #bound` logical-immediate encodings for every
// integer clamp bound used by saturating arithmetic, avoiding multi-word
// `movz`/`movk` materializations in the clamp sequences.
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
    if let Some(result) = byte_sequences::try_encode(physical, kind, alternative, operands) {
        return result;
    }
    if let Some(result) = packed_neon::try_encode(physical, kind, alternative, operands) {
        return result;
    }
    if let Some(result) = scalar_float_reg::try_encode(physical, kind, alternative, operands) {
        return result;
    }
    if is_float_bit_transfer(kind) {
        return float_bits::encode(physical, kind, alternative, operands);
    }
    validate_request(physical, kind, alternative, operands)?;
    let (regs_buf, regs_len) = resolve_scalar_registers(physical, kind, operands)?;
    let registers = &regs_buf[..regs_len];
    validate_return_home(kind, registers)?;
    let bytes = encode_words(kind, registers)?;
    let footprint = try_footprint(kind, operands).ok_or(Error::LayoutDependentForm)?;
    Ok(Encoded { bytes, footprint })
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

pub(crate) fn validate_request(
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
    Csel(u8, u32),
    Rr(u32),
    Ror(u32, u8),
    Rr2(u32, u32),
    Copy,
    RmRd(u32),
    Cmp0,
    CmpImm(IntegerValue),
    CmpReg(u32),
    CcmpReg(u8, u8),
    CcmpImm(u8, u8, u8),
    Rri12(u32, IntegerValue),
    Rrr(u32),
    Rrrr(u32),
    Rem(u32),
}

impl SimpleForm {
    const fn operands(self) -> usize {
        match self {
            Self::Fixed(_) => 0,
            Self::Cset(_) | Self::Cmp0 | Self::CmpImm(_) | Self::CcmpImm(_, _, _) => 1,
            Self::Rr(_)
            | Self::Ror(..)
            | Self::Rr2(_, _)
            | Self::Copy
            | Self::RmRd(_)
            | Self::CmpReg(_)
            | Self::CcmpReg(_, _)
            | Self::Rri12(_, _) => 2,
            Self::Rrr(_) | Self::Rem(_) | Self::Csel(..) => 3,
            Self::Rrrr(_) => 4,
        }
    }

    fn io(self) -> (Vec<u16>, Vec<u16>, bool, bool) {
        match self {
            Self::Fixed(_) => (vec![], vec![], false, false),
            Self::Cset(_) => (vec![], vec![0], false, true),
            Self::Csel(..) => (vec![0, 1], vec![2], false, true),
            Self::Rr(_)
            | Self::Ror(..)
            | Self::Rr2(_, _)
            | Self::Copy
            | Self::RmRd(_)
            | Self::Rri12(_, _) => (vec![0], vec![1], false, false),
            Self::Cmp0 | Self::CmpImm(_) => (vec![0], vec![], true, false),
            Self::CmpReg(_) => (vec![0, 1], vec![], true, false),
            Self::CcmpImm(_, _, _) => (vec![0], vec![], true, true),
            Self::CcmpReg(_, _) => (vec![0, 1], vec![], true, true),
            Self::Rrr(_) | Self::Rem(_) => (vec![0, 1], vec![2], false, false),
            Self::Rrrr(_) => (vec![0, 1, 2], vec![3], false, false),
        }
    }

    fn emit(self, words: &mut enc::WordBuf<16>, registers: &[u8]) -> Result<(), Error> {
        match self {
            Self::Fixed(word) => words.push(word),
            Self::Cset(cond) => {
                // `cset Xd, cond` is an alias for `csinc Xd, xzr, xzr, invert(cond)`,
                // so we flip bit 0 of `cond` (`cond ^ 1`).
                words.push(0x9a9f_07e0 | ((u32::from(cond) ^ 1) << 12) | u32::from(registers[0]));
            }
            Self::Csel(cond, bits) => {
                words.push(enc::csel(registers[2], registers[0], registers[1], cond) | bits)
            }
            Self::Rr(opcode) => words.push(enc::rr(opcode, registers[1], registers[0])),
            Self::Ror(base, shift) => words.push(
                base | (u32::from(registers[0]) << 16)
                    | (u32::from(shift) << 10)
                    | (u32::from(registers[0]) << 5)
                    | u32::from(registers[1]),
            ),
            Self::Rr2(op1, op2) => {
                words.push(enc::rr(op1, registers[1], registers[0]));
                words.push(enc::rr(op2, registers[1], registers[1]));
            }
            Self::Copy => {
                // Elide self-moves (`mov Xd, Xd`) so coalesced copies emit 0 bytes.
                if registers[0] != registers[1] {
                    words.push(
                        0xaa00_03e0 | (u32::from(registers[0]) << 16) | u32::from(registers[1]),
                    );
                }
            }
            Self::RmRd(opcode) => {
                words.push(opcode | (u32::from(registers[0]) << 16) | u32::from(registers[1]))
            }
            Self::Cmp0 => words.push(enc::cmp_imm(true, registers[0], 0)),
            Self::CmpImm(imm) => words.push(enc::cmp_imm(true, registers[0], add_sub_field(imm)?)),
            Self::CmpReg(bits) => words.push(enc::rrr(bits, 31, registers[0], registers[1])),
            Self::CcmpReg(cond, nzcv) | Self::CcmpImm(_, cond, nzcv) => {
                let (base, right_operand) = if let Self::CcmpImm(imm5, ..) = self {
                    if imm5 > 31 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    (0xfa40_0800_u32, imm5)
                } else {
                    (0xfa40_0000_u32, registers[1])
                };
                if nzcv > 15 {
                    return Err(Error::EncodedFormMismatch);
                }
                words.push(
                    base | (u32::from(right_operand) << 16)
                        | (u32::from(cond) << 12)
                        | (u32::from(registers[0]) << 5)
                        | u32::from(nzcv),
                );
            }
            Self::Rri12(opcode, imm) => words.push(enc::rri12(
                opcode,
                registers[1],
                registers[0],
                add_sub_field(imm)?,
            )),
            Self::Rrr(opcode) => {
                words.push(enc::rrr(opcode, registers[2], registers[0], registers[1]))
            }
            Self::Rrrr(opcode) => words.push(
                opcode
                    | (u32::from(registers[1]) << 16)
                    | (u32::from(registers[2]) << 10)
                    | (u32::from(registers[0]) << 5)
                    | u32::from(registers[3]),
            ),
            Self::Rem(div_op) => {
                // `udiv`/`sdiv` writes the quotient into `regs[2]` before `msub`
                // reads `regs[0]` (dividend) and `regs[1]` (divisor), so `regs[2]` must
                // not alias either source.
                if registers[2] == registers[0] || registers[2] == registers[1] {
                    return Err(Error::EncodedFormMismatch);
                }
                words.extend_slice(&[
                    enc::rrr(div_op, registers[2], registers[0], registers[1]),
                    enc::msub(registers[2], registers[2], registers[1], registers[0]),
                ]);
            }
        }
        Ok(())
    }
}

fn shifted_register_bits(direction: selected_instructions::ShiftDirection, shift: u8) -> u32 {
    use selected_instructions::ShiftDirection::*;
    let kind = match direction {
        Left => 0,
        RightUnsigned => 1,
        RightSigned => 2,
    };
    (kind << 22) | (u32::from(shift) << 10)
}

const fn aarch64_select_cond(condition: selected_instructions::SelectI64Condition) -> u8 {
    use selected_instructions::SelectI64Condition as C;
    match condition {
        C::Equal => enc::EQ,
        C::NotEqual => enc::NE,
        C::U64LessThan => enc::LO,
        C::I64LessThan => enc::LT,
        C::U64GreaterOrEqual => enc::HS,
        C::I64GreaterOrEqual => enc::GE,
        C::U64LessOrEqual => enc::LS,
        C::I64LessOrEqual => enc::LE,
        C::U64GreaterThan => enc::HI,
        C::I64GreaterThan => enc::GT,
    }
}

#[rustfmt::skip]
fn simple_form(kind: Kind) -> Option<(Fam, SimpleForm)> {
    use SimpleForm as S;
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    Some(match kind {
        Kind::AtomicFence => (Fam::AtomicFence, S::Fixed(enc::DMB_ISH)),
        Kind::RegisterAccess { operation: RegisterOperation::CpuPause } => {
            (Fam::CpuPause, S::Fixed(0xd503_203f))
        }
        Kind::RegisterAccess { operation: RegisterOperation::CpuNop } => {
            (Fam::CpuNop, S::Fixed(0xd503_201f))
        }
        Kind::Crash => (Fam::Crash, S::Fixed(enc::BRK_0)),
        Kind::MaterializeBooleanEqual => (Fam::MaterializeBooleanEqual, S::Cset(enc::EQ)),
        Kind::MaterializeBooleanNotEqual => (Fam::MaterializeBooleanNotEqual, S::Cset(enc::NE)),
        Kind::MaterializeBooleanU64LessThan => (Fam::MaterializeBooleanU64LessThan, S::Cset(enc::LO)),
        Kind::MaterializeBooleanI64LessThan => (Fam::MaterializeBooleanI64LessThan, S::Cset(enc::LT)),
        Kind::MaterializeBooleanU64LessOrEqual => (Fam::MaterializeBooleanU64LessOrEqual, S::Cset(enc::LS)),
        Kind::MaterializeBooleanI64LessOrEqual => (Fam::MaterializeBooleanI64LessOrEqual, S::Cset(enc::LE)),
        Kind::SelectI64 { condition } => (Fam::SelectI64, S::Csel(aarch64_select_cond(condition), 0)),
        Kind::SelectTransformedI64 { condition, transform } => {
            use selected_instructions::SelectArmTransform as T;
            let bits = match transform {
                T::Increment => 1 << 10,
                T::Invert => 1 << 30,
                T::Negate => (1 << 30) | (1 << 10),
            };
            (Fam::SelectI64, S::Csel(aarch64_select_cond(condition), bits))
        },
        Kind::ConditionalCompareI64 { condition, nzcv } => (
            Fam::ConditionalCompareI64,
            S::CcmpReg(aarch64_select_cond(condition), nzcv),
        ),
        Kind::ConditionalCompareI64Immediate {
            immediate,
            condition,
            nzcv,
        } => (
            Fam::ConditionalCompareI64Immediate,
            S::CcmpImm(immediate, aarch64_select_cond(condition), nzcv),
        ),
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
        Kind::CopyI64 => (Fam::CopyI64, S::Copy),
        Kind::BitwiseNotI64 => (Fam::BitwiseNotI64, S::RmRd(0xaa20_03e0)),
        Kind::TrailingZerosU64 => (Fam::TrailingZerosU64, S::Rr2(0xdac0_0000, 0xdac0_1000)),
        Kind::TrailingZerosU32 => (Fam::TrailingZerosU32, S::Rr2(0x5ac0_0000, 0x5ac0_1000)),
        Kind::LeadingZerosU64 => (Fam::LeadingZerosU64, S::Rr(0xdac0_1000)),
        Kind::LeadingZerosU32 => (Fam::LeadingZerosU32, S::Rr(0x5ac0_1000)),
        Kind::SwapBytesU64 => (Fam::SwapBytesU64, S::Rr(0xdac0_0c00)),
        Kind::SwapBytesU32 => (Fam::SwapBytesU32, S::Rr(0x5ac0_0800)),
        Kind::CompareI64Zero => (Fam::CompareI64Zero, S::Cmp0),
        Kind::CompareI64Immediate { immediate } => (Fam::CompareI64Immediate, S::CmpImm(immediate.into_integer_value())),
        Kind::CompareI64 => (Fam::CompareI64, S::CmpReg(0xeb00_0000)),
        Kind::CompareShiftedI64 { shift_kind, shift } if shift < 64 => (Fam::CompareShiftedI64, S::CmpReg(0xeb00_0000 | shifted_register_bits(shift_kind, shift))),
        Kind::CompareShiftedI32 { shift_kind, shift } if shift < 32 => (Fam::CompareShiftedI32, S::CmpReg(0x6b00_0000 | shifted_register_bits(shift_kind, shift))),
        Kind::TestShiftedI64 { shift_kind, shift } if shift < 64 => (Fam::TestShiftedI64, S::CmpReg(0xea00_0000 | shifted_register_bits(shift_kind, shift))),
        Kind::TestShiftedI32 { shift_kind, shift } if shift < 32 => (Fam::TestShiftedI32, S::CmpReg(0x6a00_0000 | shifted_register_bits(shift_kind, shift))),
        Kind::ExactAddI64Immediate { immediate, .. } => (Fam::ExactAddI64Immediate, S::Rri12(0x9100_0000, immediate.into_integer_value())),
        Kind::ExactSubtractI64Immediate { immediate, .. } => (Fam::ExactSubtractI64Immediate, S::Rri12(0xd100_0000, immediate.into_integer_value())),
        Kind::WrappingAddI64Immediate { offset } => {
            let opcode = if offset < 0 { 0xd100_0000 } else { 0x9100_0000 };
            let magnitude = IntegerValue::Unsigned(u128::from(offset.unsigned_abs()));
            (Fam::WrappingAddI64Immediate, S::Rri12(opcode, magnitude))
        }
        Kind::WrappingSubtractI64Immediate { immediate } => (Fam::WrappingSubtractI64Immediate, S::Rri12(0xd100_0000, immediate.into_integer_value())),
        Kind::ShiftLeftI64Immediate { shift } if (1..=63).contains(&shift) => {
            let immr = u32::from(64 - shift);
            let imms = u32::from(63 - shift);
            (Fam::ShiftLeftI64Immediate, S::Rr(0xd340_0000 | (immr << 16) | (imms << 10)))
        }
        Kind::ShiftRightU64Immediate { shift } if (1..=63).contains(&shift) => {
            (Fam::ShiftRightU64Immediate, S::Rr(0xd340_fc00 | (u32::from(shift) << 16)))
        }
        Kind::ShiftRightI64Immediate { shift } if (1..=63).contains(&shift) => {
            (Fam::ShiftRightI64Immediate, S::Rr(0x9340_fc00 | (u32::from(shift) << 16)))
        }
        Kind::RotateRightI64Immediate { shift } if (1..=63).contains(&shift) => {
            (Fam::RotateRightI64Immediate, S::Ror(0x93c0_0000, shift))
        }
        Kind::RotateRightI32Immediate { shift } if (1..=31).contains(&shift) => {
            (Fam::RotateRightI32Immediate, S::Ror(0x1380_0000, shift))
        }
        Kind::BitwiseAndI64Mask { width } if (1..=63).contains(&width) => {
            (Fam::BitwiseAndI64Mask, S::Rr(0x9240_0000 | (u32::from(width - 1) << 10)))
        }
        Kind::ExtractBitsU64 { shift, width }
            if shift >= 1 && width >= 1 && u16::from(shift) + u16::from(width) <= 64 =>
        {
            let immr = u32::from(shift);
            let imms = u32::from(shift + width - 1);
            (
                Fam::ExtractBitsU64,
                S::Rr(0xd340_0000 | (immr << 16) | (imms << 10)),
            )
        }
        Kind::BitwiseAndI64Immediate { mask }
        | Kind::BitwiseOrI64Immediate { mask }
        | Kind::BitwiseXorI64Immediate { mask } => {
            let imm13 =
                selected_instructions::instructions::aarch64_logical_immediate_encoding(mask)?;
            let (family, base) = match kind {
                Kind::BitwiseAndI64Immediate { .. } => (Fam::BitwiseAndI64Immediate, 0x9200_0000),
                Kind::BitwiseOrI64Immediate { .. } => (Fam::BitwiseOrI64Immediate, 0xb200_0000),
                Kind::BitwiseXorI64Immediate { .. } => (Fam::BitwiseXorI64Immediate, 0xd200_0000),
                _ => return None,
            };
            (family, S::Rr(base | (imm13 << 10)))
        }
        Kind::ByteViewAddress => (Fam::ByteViewAddress, S::Rrr(0x8b00_0000)),
        Kind::AddShiftedLeftI64 { shift } if (1..=63).contains(&shift) => {
            (Fam::AddShiftedLeftI64, S::Rrr(0x8b00_0000 | (u32::from(shift) << 10)))
        }
        Kind::ShiftedAluI64 { op: alu_operation, shift_kind, shift }
        | Kind::ShiftedAluI32 { op: alu_operation, shift_kind, shift } => {
            let narrow = matches!(kind, Kind::ShiftedAluI32 { .. });
            if shift >= if narrow { 32 } else { 64 } { return None; }
            let base = match alu_operation {
                selected_instructions::ShiftedAluOp::Add => 0x8b00_0000,
                selected_instructions::ShiftedAluOp::Subtract => 0xcb00_0000,
                selected_instructions::ShiftedAluOp::BitwiseAnd => 0x8a00_0000,
                selected_instructions::ShiftedAluOp::BitwiseOr => 0xaa00_0000,
                selected_instructions::ShiftedAluOp::BitwiseXor => 0xca00_0000,
            };
            (
                if narrow { Fam::ShiftedAluI32 } else { Fam::ShiftedAluI64 },
                S::Rrr((if narrow {base & 0x7fff_ffff} else {base}) | shifted_register_bits(shift_kind, shift)),
            )
        }
        Kind::WrappingAddI64 => (Fam::WrappingAddI64, S::Rrr(0x8b00_0000)),
        Kind::ExactAddI64 { .. } => (Fam::ExactAddI64, S::Rrr(0x8b00_0000)),
        Kind::WrappingSubtractI64 => (Fam::WrappingSubtractI64, S::Rrr(0xcb00_0000)),
        Kind::ExactSubtractI64 { .. } => (Fam::ExactSubtractI64, S::Rrr(0xcb00_0000)),
        Kind::WrappingMultiplyI64 => (Fam::WrappingMultiplyI64, S::Rrr(0x9b00_7c00)),
        Kind::ExactMultiplyI64 { .. } => (Fam::ExactMultiplyI64, S::Rrr(0x9b00_7c00)),
        Kind::MultiplyHighU64 => (Fam::MultiplyHighU64, S::Rrr(0x9bc0_7c00)),
        Kind::MultiplyHighI64 => (Fam::MultiplyHighI64, S::Rrr(0x9b40_7c00)),
        Kind::MultiplyAddI64 => (Fam::MultiplyAddI64, S::Rrrr(0x9b00_0000)),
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

fn is_conditional_branch(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::ConditionalBranchNonZero
            | Kind::ConditionalBranchZero
            | Kind::ConditionalBranchU64LessThan
            | Kind::ConditionalBranchI64LessThan
            | Kind::ConditionalBranchU64GreaterOrEqual
            | Kind::ConditionalBranchI64GreaterOrEqual
            | Kind::ConditionalBranchU64LessOrEqual
            | Kind::ConditionalBranchU64GreaterThan
    )
}

fn family_and_operand_count(kind: Kind) -> Result<(Fam, usize), Error> {
    if let Some((family, form)) = simple_form(kind) {
        return Ok((family, form.operands()));
    }
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    Ok(match kind {
        Kind::PrivilegedCrash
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
        Kind::RegisterAccess {
            operation:
                RegisterOperation::Aarch64EnableDit | RegisterOperation::Aarch64SpeculationBarrier,
        } => (Fam::MemoryFence, 0),
        Kind::RegisterAccess {
            operation: RegisterOperation::PrefetchRead { .. },
        } => (Fam::PrefetchRead, 1),
        Kind::RegisterAccess {
            operation: RegisterOperation::CpuFeatureProbe(_),
        } => (Fam::CpuFeatureProbe, 1),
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
            super::super::trapping_forms::operand_count(form),
        ),
        Kind::MaterializeI64 { .. } => (Fam::MaterializeI64, 1),
        Kind::ImageAddress { .. } => (Fam::ImageAddress, 1),
        Kind::SaturatingAdd { carrier }
        | Kind::SaturatingSubtract { carrier }
        | Kind::SaturatingDivide { carrier, .. }
        | Kind::SaturatingRemainder { carrier, .. }
        | Kind::SaturatingMultiply { carrier } => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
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
        Kind::Load64Pair { .. } => (Fam::Load64Pair, 3),
        Kind::Store64Pair { .. } => (Fam::Store64Pair, 3),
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

fn validate_return_home(kind: Kind, registers: &[u8]) -> Result<(), Error> {
    if matches!(kind, Kind::ReturnScalar) && registers != [0] {
        return Err(Error::EncodedFormMismatch);
    }
    if let Kind::ReturnAggregate { fragment_count } = kind
        && (!(1..=2).contains(&fragment_count)
            || registers != &([0, 1][..usize::from(fragment_count)]))
    {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

fn resolve_scalar_registers(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    operands: &[RegisterViewId],
) -> Result<([u8; 8], usize), Error> {
    let fixed_view = if kind == Kind::ReturnScalar {
        Some("d0")
    } else if kind == (Kind::ReturnAggregate { fragment_count: 1 }) {
        Some("q0")
    } else {
        None
    };
    if let Some(name) = fixed_view
        && physical
            .model()
            .view_named(name)
            .is_some_and(|view| operands == [view.id])
    {
        return Ok(([0; 8], 1));
    }
    let mut registers = [0u8; 8];
    for (index, &id) in operands.iter().enumerate() {
        registers[index] = resolve_gpr64(physical, id)?;
    }
    Ok((registers, operands.len()))
}

pub(in crate::selected_form_encoding) fn request_registers<const COUNT: usize>(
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
    let mut registers = [0u8; COUNT];
    for (index, &id) in operands.iter().enumerate() {
        let register = resolve_gpr64(physical, id)?;
        if index < COUNT {
            registers[index] = register;
        }
    }
    if operands.len() != COUNT {
        return Err(Error::OperandCountMismatch);
    }
    if (first_early..COUNT).any(|slot| registers[..slot].contains(&registers[slot])) {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(registers)
}

#[inline]
pub(crate) fn resolve_gpr64(
    physical: &ValidatedPhysicalRegisterModel,
    id: RegisterViewId,
) -> Result<u8, Error> {
    target_aarch64::Aarch64RegisterBank::X
        .encoding(physical, id)
        .filter(|_| {
            physical
                .model()
                .view(id)
                .is_some_and(|view| view.allocatable)
        })
        .ok_or(Error::UnknownOrNonGpr64View(id))
}

fn integer_bits(value: IntegerValue) -> Result<u64, Error> {
    match value {
        IntegerValue::Signed(raw) => i64::try_from(raw)
            .map(|signed| signed as u64)
            .map_err(|_| Error::IntegerOutsideI64Bits),
        IntegerValue::Unsigned(raw) => u64::try_from(raw).map_err(|_| Error::IntegerOutsideI64Bits),
    }
}

fn add_sub_field(value: IntegerValue) -> Result<u16, Error> {
    let IntegerValue::Unsigned(bits) = value else {
        return Err(Error::ImmediateOutsideU12);
    };
    u64::try_from(bits)
        .ok()
        .and_then(target_aarch64::form_effects::add_sub_immediate_field)
        .ok_or(Error::ImmediateOutsideU12)
}

fn encode_words(kind: Kind, registers: &[u8]) -> Result<Vec<u8>, Error> {
    if let Some((_, form)) = simple_form(kind) {
        let mut words = enc::WordBuf::<16>::new();
        form.emit(&mut words, registers)?;
        return Ok(words.into_bytes());
    }
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    match kind {
        Kind::AccessorScalarAccess { .. } => return Err(Error::EncodedFormMismatch),
        Kind::AtomicAccess { form } => return super::super::atomic::encode(form, registers),
        Kind::NearestIeeeFloatArithmetic { form } => {
            return super::super::ieee_float_arithmetic::encode(form, registers);
        }
        Kind::FloatResultPolicy { form } => {
            return super::super::float_result_policy::encode(form, registers);
        }
        Kind::RegisterAccess {
            operation: RegisterOperation::MemoryFence(fence),
        } => {
            if !registers.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            return super::super::register_access::encode_fence(fence)
                .ok_or(Error::AlternativeMismatch);
        }
        Kind::RegisterAccess {
            operation: RegisterOperation::Aarch64EnableDit,
        } => {
            if !registers.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            return Ok(crate::MSR_DIT_IMM1.to_le_bytes().to_vec());
        }
        Kind::RegisterAccess {
            operation: RegisterOperation::Aarch64SpeculationBarrier,
        } => {
            if !registers.is_empty() {
                return Err(Error::OperandCountMismatch);
            }
            return Ok(crate::SB_BARRIER.to_le_bytes().to_vec());
        }
        Kind::RegisterAccess {
            operation: RegisterOperation::PrefetchRead { streaming },
        } => {
            let [base] = registers else {
                return Err(Error::OperandCountMismatch);
            };
            if *base > 30 {
                return Err(Error::AlternativeMismatch);
            }
            let word = 0xf980_0000 | (u32::from(*base) << 5) | u32::from(streaming);
            return Ok(word.to_le_bytes().to_vec());
        }
        Kind::RegisterAccess { operation } => {
            return super::super::register_access::encode(operation, registers);
        }
        Kind::InstalledInterruptCpuCheck { .. }
        | Kind::InstalledInterruptTaskCommit { .. }
        | Kind::InstalledInterruptTablePublication { .. }
        | Kind::PortWrite { .. }
        | Kind::AtomicFence
        | Kind::ScalarFloatBinaryReg { .. }
        | Kind::ScalarFloatUnaryReg { .. }
        | Kind::ScalarFloatCompareReg { .. }
        | Kind::CopyFloat64
        | Kind::ScalarFloatCompareFlags { .. }
        | Kind::Crash
        | Kind::PrivilegedCrash
        | Kind::MaterializeScalarFloatImmediate { .. }
        | Kind::MaterializeI64 { .. }
        | Kind::CopyI64
        | Kind::Float32ToBits
        | Kind::Float64ToBits
        | Kind::BitsToFloat32
        | Kind::BitsToFloat64
        | Kind::SaveFloatingControl { .. }
        | Kind::RestoreFloatingControl { .. }
        | selected_instructions::selected_instruction_family!(packed_memory)
        | selected_instructions::selected_instruction_family!(packed_float)
        | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
        | selected_instructions::selected_instruction_family!(packed_shifts)
        | selected_instructions::selected_instruction_family!(packed_width_changes)
        | selected_instructions::selected_instruction_family!(packed_permutation)
        | selected_instructions::selected_instruction_family!(packed_bitwise)
        | selected_instructions::selected_instruction_family!(packed_register)
        | selected_instructions::selected_instruction_family!(byte_sequence)
        | selected_instructions::selected_instruction_family!(frame_access)
        | selected_instructions::selected_instruction_family!(memory)
        | selected_instructions::selected_instruction_family!(branch)
        | selected_instructions::selected_instruction_family!(call_return)
        | selected_instructions::selected_instruction_family!(comparison)
        | selected_instructions::selected_instruction_family!(bit_count)
        | selected_instructions::selected_instruction_family!(shift)
        | selected_instructions::selected_instruction_family!(extension)
        | selected_instructions::selected_instruction_family!(bitwise)
        | selected_instructions::selected_instruction_family!(division)
        | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
    }
    let mut words = enc::WordBuf::<16>::new();
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    match kind {
        Kind::TrappingInteger { form } => {
            let source_count = form.source_count();
            if registers[source_count..]
                .iter()
                .enumerate()
                .any(|(offset, late)| {
                    registers[..source_count].contains(late)
                        || registers[source_count + offset + 1..].contains(late)
                })
            {
                return Err(Error::EncodedFormMismatch);
            }
            super::super::trapping_forms::append_words(&mut words, form, registers);
        }
        Kind::MaterializeI64 { value } => {
            let (materialization_words, word_count) = canonical_materialization_words(
                registers[0],
                integer_bits(value.into_integer_value())?,
            );
            words.extend_slice(&materialization_words[..word_count]);
        }
        Kind::ImageAddress { .. } => {
            words.extend_slice(&[
                0x9000_0000 | u32::from(registers[0]),
                enc::rri12(0x9100_0000, registers[0], registers[0], 0),
            ]);
        }
        selected_instructions::saturating_add_or_subtract_pattern!()
        | Kind::SaturatingDivide { .. }
        | Kind::SaturatingRemainder { .. }
        | Kind::SaturatingMultiply { .. } => append_saturating(&mut words, kind, registers)?,
        Kind::Load64Pair { byte_offset } | Kind::Store64Pair { byte_offset } => {
            let is_load = matches!(kind, Kind::Load64Pair { .. });
            if byte_offset % 8 != 0
                || byte_offset > 504
                || (is_load && registers[1] == registers[2])
            {
                return Err(Error::EncodedFormMismatch);
            }
            let base = if is_load { 0xa940_0000 } else { 0xa900_0000 };
            words.push(
                base | ((byte_offset / 8) << 15)
                    | (u32::from(registers[2]) << 10)
                    | (u32::from(registers[0]) << 5)
                    | u32::from(registers[1]),
            );
        }
        Kind::ReturnScalar | Kind::ReturnAggregate { .. } | Kind::ReturnUnit => {
            words.push(u32::from_le_bytes(crate::ORDINARY_RETURN_BYTES));
        }
        Kind::InvokeNoNormal { .. }
        | Kind::TailCall { .. }
        | Kind::LoadPacked { .. }
        | Kind::StorePacked { .. }
        | Kind::HostedExitProcessI32
        | Kind::HostedWriteByteI32 { .. }
        | Kind::Store { .. }
        | Kind::AddressOffset { .. }
        | Kind::ByteViewAddress
        | Kind::MultiplyAddI64
        | Kind::Load8Indexed
        | Kind::Load16Indexed
        | Kind::Load32Indexed
        | Kind::Load64Indexed
        | Kind::LoadIndexed { .. }
        | Kind::StoreIndexed { .. }
        | Kind::CompareMemI64 { .. }
        | Kind::CompareMemI64Immediate { .. }
        | Kind::AddMemI64 { .. }
        | Kind::Load64 { .. }
        | Kind::Load8 { .. }
        | Kind::Load16 { .. }
        | Kind::Load32 { .. }
        | Kind::Store64 { .. }
        | Kind::CallUnit { .. }
        | Kind::ExactDivideU64 { .. }
        | Kind::ExactRemainderU64 { .. }
        | Kind::WrappingRemainderI64 { .. }
        | Kind::WrappingDivideI64 { .. }
        | Kind::ExactDivideI64 { .. }
        | Kind::ExactRemainderI64 { .. }
        | Kind::MultiplyHighU64
        | Kind::MultiplyHighI64
        | Kind::WrappingAddI64
        | Kind::WrappingSubtractI64
        | Kind::WrappingMultiplyI64
        | Kind::CopyI64
        | Kind::ExactAddI64 { .. }
        | Kind::ExactSubtractI64 { .. }
        | Kind::ExactMultiplyI64 { .. }
        | Kind::ExactAddI64Immediate { .. }
        | Kind::ExactMultiplyI64Immediate { .. }
        | Kind::WrappingMultiplyI64Immediate { .. }
        | Kind::ExactSubtractI64Immediate { .. }
        | Kind::WrappingSubtractI64Immediate { .. }
        | Kind::WrappingAddI64Immediate { .. }
        | Kind::CallScalar { .. }
        | Kind::NormalizedForeignCall { .. }
        | Kind::CallAggregate { .. }
        | selected_instructions::selected_instruction_family!(packed_memory)
        | selected_instructions::selected_instruction_family!(packed_float)
        | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
        | selected_instructions::selected_instruction_family!(packed_shifts)
        | selected_instructions::selected_instruction_family!(packed_width_changes)
        | selected_instructions::selected_instruction_family!(packed_permutation)
        | selected_instructions::selected_instruction_family!(packed_bitwise)
        | selected_instructions::selected_instruction_family!(packed_register)
        | selected_instructions::selected_instruction_family!(scalar_float)
        | selected_instructions::selected_instruction_family!(system)
        | selected_instructions::selected_instruction_family!(byte_sequence)
        | selected_instructions::selected_instruction_family!(frame_access)
        | selected_instructions::selected_instruction_family!(branch)
        | selected_instructions::selected_instruction_family!(comparison)
        | selected_instructions::selected_instruction_family!(bit_count)
        | selected_instructions::selected_instruction_family!(shift)
        | selected_instructions::selected_instruction_family!(extension)
        | selected_instructions::selected_instruction_family!(bitwise) => {
            return Err(Error::LayoutDependentForm);
        }
    }
    Ok(words.into_bytes())
}

fn bound_word(bound: u64, rd: u8) -> Result<u32, Error> {
    BOUND_WORDS
        .iter()
        .find(|(candidate, _)| *candidate == bound)
        .map(|(_, word)| word | u32::from(rd))
        .ok_or(Error::EncodedFormMismatch)
}

fn append_saturating(
    words: &mut enc::WordBuf<16>,
    kind: Kind,
    registers: &[u8],
) -> Result<(), Error> {
    let real = SaturatingRealization::of_kind(kind).ok_or(Error::EncodedFormMismatch)?;
    let (left, right, result_register) = (registers[0], registers[1], registers[2]);
    if real.operand_count() == 4
        && (registers[2..]
            .iter()
            .any(|late| registers[..2].contains(late))
            || registers[2] == registers[3])
    {
        return Err(Error::EncodedFormMismatch);
    }
    match real {
        SaturatingRealization::AddU64 => words.extend_slice(&[
            enc::rrr(0xab00_0000, result_register, left, right),
            enc::rr(0xda9f_3000, result_register, result_register),
        ]),
        SaturatingRealization::SubtractUnsigned => words.extend_slice(&[
            enc::rrr(0xeb00_0000, result_register, left, right),
            enc::rr(0x9a9f_2000, result_register, result_register),
        ]),
        SaturatingRealization::DivideUnsigned => {
            words.push(enc::rrr(0x9ac0_0800, result_register, left, right));
        }
        SaturatingRealization::Remainder { signed } => {
            if result_register == left || result_register == right {
                return Err(Error::EncodedFormMismatch);
            }
            words.extend_slice(&[
                enc::rrr(
                    if signed { 0x9ac0_0c00 } else { 0x9ac0_0800 },
                    result_register,
                    left,
                    right,
                ),
                enc::msub(result_register, result_register, right, left),
            ]);
        }
        SaturatingRealization::ClampNarrow { operation, .. } => {
            let scratch = registers[3];
            let opcode = match operation {
                selected_instructions::SaturatingOperation::Add => 0x8b00_0000,
                selected_instructions::SaturatingOperation::Subtract => 0xcb00_0000,
                selected_instructions::SaturatingOperation::Divide => 0x9ac0_0c00,
                selected_instructions::SaturatingOperation::Multiply => 0x9b00_7c00,
                selected_instructions::SaturatingOperation::Remainder => {
                    return Err(Error::EncodedFormMismatch);
                }
            };
            words.push(enc::rrr(opcode, result_register, left, right));
            for (bound_index, bound) in real.clamp_bounds().into_iter().enumerate() {
                let cond = if bound_index == 0 {
                    real.upper_condition() as u8
                } else {
                    enc::LT
                };
                words.extend_slice(&[
                    bound_word(bound, scratch)?,
                    enc::cmp_reg(result_register, scratch),
                    enc::csel(result_register, scratch, result_register, cond),
                ]);
            }
        }
        SaturatingRealization::MultiplyI64 => {
            // `smulh` gives the high 64 bits and `mul` gives the low 64 bits;
            // signed overflow occurs iff `high != (low >> 63)` (`subs xzr, s, res, asr #63`).
            // On overflow, `asr s, s, #63` + `eor s, s, #i64::MAX` produces
            // `i64::MIN` when `high < 0` and `i64::MAX` when `high >= 0`.
            let scratch = registers[3];
            words.extend_slice(&[
                enc::rrr(0x9b40_7c00, scratch, left, right),
                enc::rrr(0x9b00_7c00, result_register, left, right),
                0xeb80_fc1f | (u32::from(result_register) << 16) | (u32::from(scratch) << 5),
                enc::rr(0x937f_fc00, scratch, scratch),
                enc::rr(0xd240_f800, scratch, scratch),
                enc::csel(result_register, scratch, result_register, enc::NE),
            ]);
        }
        SaturatingRealization::MultiplyU64 => {
            let scratch = registers[3];
            words.extend_slice(&[
                enc::rrr(0x9bc0_7c00, scratch, left, right),
                enc::rrr(0x9b00_7c00, result_register, left, right),
                enc::cmp_imm(true, scratch, 0),
                enc::rr(0xda9f_0000, result_register, result_register),
            ]);
        }
        SaturatingRealization::OverflowI64 { subtract } => {
            // Pre-compute the signed clamp bound from `left`'s sign (`asr` +
            // `eor #i64::MAX` -> `i64::MIN` if `left < 0`, else `i64::MAX`)
            // before `adds`/`subs` sets `V`, then select it on overflow (`VS`).
            let scratch = registers[3];
            words.extend_slice(&[
                enc::rr(0x937f_fc00, scratch, left),
                enc::rr(0xd240_f800, scratch, scratch),
                enc::rrr(
                    if subtract { 0xeb00_0000 } else { 0xab00_0000 },
                    result_register,
                    left,
                    right,
                ),
                enc::csel(result_register, scratch, result_register, enc::VS),
            ]);
        }
        SaturatingRealization::DivideI64 => {
            // The only signed 64-bit division overflow is `i64::MIN / -1`, for
            // which AArch64 `sdiv` yields `i64::MIN`. `cmp res, #i64::MIN`
            // followed by `ccmn right, #1, #0, eq` sets `EQ` iff both hold,
            // letting `csel` clamp the result to `i64::MAX`.
            let scratch = registers[3];
            words.extend_slice(&[
                enc::rrr(0x9ac0_0c00, result_register, left, right),
                bound_word(i64::MIN as u64, scratch)?,
                enc::cmp_reg(result_register, scratch),
                0xba41_0800 | (u32::from(right) << 5),
                bound_word(i64::MAX as u64, scratch)?,
                enc::csel(result_register, scratch, result_register, enc::EQ),
            ]);
        }
    }
    Ok(())
}

pub(crate) fn footprint(kind: Kind, operands: &[RegisterViewId]) -> Footprint {
    try_footprint(kind, operands).expect("non-scalar forms have dedicated footprints")
}

fn try_footprint(kind: Kind, operands: &[RegisterViewId]) -> Option<Footprint> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    match kind {
        Kind::AtomicAccess { form } => {
            return Some(super::super::atomic::footprint(form, operands));
        }
        Kind::NearestIeeeFloatArithmetic { form } => {
            return Some(super::super::ieee_float_arithmetic::footprint(
                form, operands,
            ));
        }
        Kind::FloatResultPolicy { form } => {
            return Some(super::super::float_result_policy::footprint(form, operands));
        }
        Kind::RegisterAccess { .. }
        | Kind::InstalledInterruptCpuCheck { .. }
        | Kind::InstalledInterruptTaskCommit { .. }
        | Kind::InstalledInterruptTablePublication { .. }
        | Kind::PortWrite { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::AtomicFence
        | Kind::ScalarFloatBinaryReg { .. }
        | Kind::ScalarFloatUnaryReg { .. }
        | Kind::ScalarFloatCompareReg { .. }
        | Kind::CopyFloat64
        | Kind::ScalarFloatCompareFlags { .. }
        | Kind::Crash
        | Kind::PrivilegedCrash
        | Kind::MaterializeScalarFloatImmediate { .. }
        | Kind::MaterializeI64 { .. }
        | Kind::CopyI64
        | Kind::Float32ToBits
        | Kind::Float64ToBits
        | Kind::BitsToFloat32
        | Kind::BitsToFloat64
        | Kind::SaveFloatingControl { .. }
        | Kind::RestoreFloatingControl { .. }
        | selected_instructions::selected_instruction_family!(packed_memory)
        | selected_instructions::selected_instruction_family!(packed_float)
        | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
        | selected_instructions::selected_instruction_family!(packed_shifts)
        | selected_instructions::selected_instruction_family!(packed_width_changes)
        | selected_instructions::selected_instruction_family!(packed_permutation)
        | selected_instructions::selected_instruction_family!(packed_bitwise)
        | selected_instructions::selected_instruction_family!(packed_register)
        | selected_instructions::selected_instruction_family!(byte_sequence)
        | selected_instructions::selected_instruction_family!(frame_access)
        | selected_instructions::selected_instruction_family!(memory)
        | selected_instructions::selected_instruction_family!(branch)
        | selected_instructions::selected_instruction_family!(call_return)
        | selected_instructions::selected_instruction_family!(comparison)
        | selected_instructions::selected_instruction_family!(bit_count)
        | selected_instructions::selected_instruction_family!(shift)
        | selected_instructions::selected_instruction_family!(extension)
        | selected_instructions::selected_instruction_family!(bitwise)
        | selected_instructions::selected_instruction_family!(division)
        | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
    }
    let (read_idx, write_idx, writes_nzcv, reads_nzcv) = if let Some((_, form)) = simple_form(kind)
    {
        form.io()
    } else if is_conditional_branch(kind) {
        (vec![], vec![], false, false)
    } else {
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
        let (read_indices, write_indices, writes_nzcv) = match kind {
            Kind::AccessorScalarAccess { form, .. } => {
                if form.write {
                    (vec![0, 1], vec![], false)
                } else {
                    (vec![0], vec![1], false)
                }
            }
            Kind::RegisterAccess {
                operation:
                    RegisterOperation::MemoryFence(_)
                    | RegisterOperation::Aarch64EnableDit
                    | RegisterOperation::Aarch64SpeculationBarrier,
            }
            | Kind::ReturnScalar
            | Kind::ReturnAggregate { .. }
            | Kind::ReturnUnit => (vec![], vec![], false),
            Kind::RegisterAccess {
                operation: RegisterOperation::PrefetchRead { .. },
            } => (vec![0], vec![], false),
            Kind::RegisterAccess { operation } => {
                if operation.produces_value() {
                    (vec![], vec![0], false)
                } else {
                    (vec![0], vec![], false)
                }
            }
            Kind::TrappingInteger { form } => (
                (0..form.source_count() as u16).collect(),
                (form.source_count() as u16
                    ..super::super::trapping_forms::operand_count(form) as u16)
                    .collect(),
                true,
            ),
            Kind::Load64Pair { .. } => (vec![0], vec![1, 2], false),
            Kind::Store64Pair { .. } => (vec![0, 1, 2], vec![], false),
            Kind::MaterializeI64 { .. } | Kind::ImageAddress { .. } => (vec![], vec![0], false),
            selected_instructions::saturating_add_or_subtract_pattern!()
            | Kind::SaturatingDivide { .. }
            | Kind::SaturatingRemainder { .. }
            | Kind::SaturatingMultiply { .. } => {
                let realization = SaturatingRealization::of_kind(kind)?;
                (
                    vec![0, 1],
                    (2..realization.operand_count() as u16).collect(),
                    realization.defines_nzcv(),
                )
            }
            Kind::InvokeNoNormal { .. }
            | Kind::TailCall { .. }
            | Kind::InstalledInterruptCpuCheck { .. }
            | Kind::InstalledInterruptTaskCommit { .. }
            | Kind::InstalledInterruptTablePublication { .. }
            | Kind::PortWrite { .. }
            | Kind::AtomicFence
            | Kind::AtomicAccess { .. }
            | Kind::Crash
            | Kind::PrivilegedCrash
            | Kind::LoadPacked { .. }
            | Kind::StorePacked { .. }
            | Kind::HostedExitProcessI32
            | Kind::HostedWriteByteI32 { .. }
            | Kind::Store { .. }
            | Kind::AddressOffset { .. }
            | Kind::ByteViewAddress
            | Kind::MultiplyAddI64
            | Kind::Load8Indexed
            | Kind::Load16Indexed
            | Kind::Load32Indexed
            | Kind::Load64Indexed
            | Kind::LoadIndexed { .. }
            | Kind::StoreIndexed { .. }
            | Kind::CompareMemI64 { .. }
            | Kind::CompareMemI64Immediate { .. }
            | Kind::AddMemI64 { .. }
            | Kind::Load64 { .. }
            | Kind::Load8 { .. }
            | Kind::Load16 { .. }
            | Kind::Load32 { .. }
            | Kind::Store64 { .. }
            | Kind::CallUnit { .. }
            | Kind::ExactDivideU64 { .. }
            | Kind::ExactRemainderU64 { .. }
            | Kind::WrappingRemainderI64 { .. }
            | Kind::WrappingDivideI64 { .. }
            | Kind::ExactDivideI64 { .. }
            | Kind::ExactRemainderI64 { .. }
            | Kind::MultiplyHighU64
            | Kind::MultiplyHighI64
            | Kind::WrappingAddI64
            | Kind::WrappingSubtractI64
            | Kind::WrappingMultiplyI64
            | Kind::CopyI64
            | Kind::ExactAddI64 { .. }
            | Kind::ExactSubtractI64 { .. }
            | Kind::ExactMultiplyI64 { .. }
            | Kind::ExactAddI64Immediate { .. }
            | Kind::ExactMultiplyI64Immediate { .. }
            | Kind::WrappingMultiplyI64Immediate { .. }
            | Kind::ExactSubtractI64Immediate { .. }
            | Kind::WrappingSubtractI64Immediate { .. }
            | Kind::WrappingAddI64Immediate { .. }
            | Kind::CallScalar { .. }
            | Kind::NormalizedForeignCall { .. }
            | Kind::CallAggregate { .. }
            | selected_instructions::selected_instruction_family!(packed_memory)
            | selected_instructions::selected_instruction_family!(packed_float)
            | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
            | selected_instructions::selected_instruction_family!(packed_shifts)
            | selected_instructions::selected_instruction_family!(packed_width_changes)
            | selected_instructions::selected_instruction_family!(packed_permutation)
            | selected_instructions::selected_instruction_family!(packed_bitwise)
            | selected_instructions::selected_instruction_family!(packed_register)
            | selected_instructions::selected_instruction_family!(scalar_float)
            | selected_instructions::selected_instruction_family!(byte_sequence)
            | selected_instructions::selected_instruction_family!(frame_access)
            | selected_instructions::selected_instruction_family!(branch)
            | selected_instructions::selected_instruction_family!(comparison)
            | selected_instructions::selected_instruction_family!(bit_count)
            | selected_instructions::selected_instruction_family!(shift)
            | selected_instructions::selected_instruction_family!(extension)
            | selected_instructions::selected_instruction_family!(bitwise) => return None,
        };
        (read_indices, write_indices, writes_nzcv, false)
    };
    let register_reads = read_idx
        .iter()
        .map(|&operand_index| operands[usize::from(operand_index)])
        .collect();
    let register_writes = write_idx
        .iter()
        .map(|&operand_index| operands[usize::from(operand_index)])
        .collect();
    struct CanonicalAArch64ScalarUnits {
        nzcv: Vec<register_model::RegisterUnitId>,
        pc: Vec<register_model::RegisterUnitId>,
        x30: Vec<register_model::RegisterUnitId>,
        x30_view: RegisterViewId,
        nzcv_and_pc: Vec<register_model::RegisterUnitId>,
    }
    static CANONICAL_UNITS: std::sync::OnceLock<CanonicalAArch64ScalarUnits> =
        std::sync::OnceLock::new();
    let static_units = CANONICAL_UNITS.get_or_init(|| {
        let physical = aarch64_physical_register_model_ref();
        let nzcv = physical.view_named("nzcv").unwrap().units.clone();
        let pc = physical.view_named("pc").unwrap().units.clone();
        let x30_entry = physical.view_named("x30").unwrap();
        let nzcv_and_pc = register_model::sorted_units(nzcv.iter().chain(pc.iter()).copied());
        CanonicalAArch64ScalarUnits {
            nzcv,
            pc,
            x30: x30_entry.units.clone(),
            x30_view: x30_entry.id,
            nzcv_and_pc,
        }
    });
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog.
    let encoded = if is_conditional_branch(kind) {
        MachineEncodedEffects {
            external_operand_reads: vec![],
            external_operand_writes: vec![],
            implicit_state: selected_instructions::ImplicitMachineState::None,
            implicit_unit_uses: static_units.nzcv_and_pc.clone(),
            implicit_unit_defs: static_units.pc.clone(),
            implicit_unit_clobbers: vec![],
            memory: MachineEncodedMemoryEffect::NoneV1,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::ConditionalRelativeBranchV1,
        }
    } else {
        match kind {
            Kind::RegisterAccess {
                operation: RegisterOperation::PrefetchRead { .. },
            } => MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new()),
            Kind::RegisterAccess {
                operation: RegisterOperation::CpuPause | RegisterOperation::CpuNop,
            } => MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new()),
            Kind::RegisterAccess {
                operation:
                    RegisterOperation::MemoryFence(_)
                    | RegisterOperation::Aarch64EnableDit
                    | RegisterOperation::Aarch64SpeculationBarrier,
            } => MachineEncodedEffects::catalog_fence_v1(),
            Kind::RegisterAccess {
                operation: RegisterOperation::CpuFeatureProbe(_),
            } => target_aarch64::form_effects::register_access::probe_effects(),
            Kind::RegisterAccess { operation } => {
                super::super::register_access::effects(operation.produces_value())
            }
            Kind::AtomicFence => MachineEncodedEffects::atomic_fence_v1(),
            Kind::Crash => MachineEncodedEffects::crash_v1(&static_units.pc),
            Kind::TrappingInteger { .. } => {
                super::super::trapping_forms::effects(read_idx, write_idx)
            }
            Kind::ReturnScalar | Kind::ReturnAggregate { .. } | Kind::ReturnUnit => {
                MachineEncodedEffects {
                    external_operand_reads: vec![],
                    external_operand_writes: vec![],
                    implicit_state: selected_instructions::ImplicitMachineState::None,
                    implicit_unit_uses: static_units.x30.clone(),
                    implicit_unit_defs: static_units.pc.clone(),
                    implicit_unit_clobbers: vec![],
                    memory: MachineEncodedMemoryEffect::NoneV1,
                    stack: MachineEncodedStackEffect::UnchangedV1,
                    trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                    control: MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
                        target: static_units.x30_view,
                    },
                }
            }
            Kind::Load64Pair { .. } => {
                let mut eff = MachineEncodedEffects::fallthrough_v1(read_idx, write_idx);
                eff.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: 16,
                };
                eff.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
                eff
            }
            Kind::Store64Pair { .. } => {
                let mut eff = MachineEncodedEffects::fallthrough_v1(read_idx, write_idx);
                eff.memory = MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 };
                eff.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
                eff
            }
            Kind::InvokeNoNormal { .. }
            | Kind::TailCall { .. }
            | Kind::InstalledInterruptCpuCheck { .. }
            | Kind::InstalledInterruptTaskCommit { .. }
            | Kind::InstalledInterruptTablePublication { .. }
            | Kind::PortWrite { .. }
            | Kind::AccessorScalarAccess { .. }
            | Kind::AtomicAccess { .. }
            | Kind::PrivilegedCrash
            | Kind::LoadPacked { .. }
            | Kind::StorePacked { .. }
            | Kind::HostedExitProcessI32
            | Kind::HostedWriteByteI32 { .. }
            | Kind::Store { .. }
            | Kind::AddressOffset { .. }
            | Kind::ByteViewAddress
            | Kind::MultiplyAddI64
            | Kind::Load8Indexed
            | Kind::Load16Indexed
            | Kind::Load32Indexed
            | Kind::Load64Indexed
            | Kind::LoadIndexed { .. }
            | Kind::StoreIndexed { .. }
            | Kind::CompareMemI64 { .. }
            | Kind::CompareMemI64Immediate { .. }
            | Kind::AddMemI64 { .. }
            | Kind::Load64 { .. }
            | Kind::Load8 { .. }
            | Kind::Load16 { .. }
            | Kind::Load32 { .. }
            | Kind::Store64 { .. }
            | Kind::ImageAddress { .. }
            | Kind::CallUnit { .. }
            | Kind::MaterializeI64 { .. }
            | Kind::MultiplyHighU64
            | Kind::MultiplyHighI64
            | Kind::SaturatingAdd { .. }
            | Kind::SaturatingSubtract { .. }
            | Kind::SaturatingMultiply { .. }
            | Kind::WrappingAddI64
            | Kind::WrappingSubtractI64
            | Kind::WrappingMultiplyI64
            | Kind::CopyI64
            | Kind::ExactAddI64 { .. }
            | Kind::ExactSubtractI64 { .. }
            | Kind::ExactMultiplyI64 { .. }
            | Kind::ExactAddI64Immediate { .. }
            | Kind::ExactMultiplyI64Immediate { .. }
            | Kind::WrappingMultiplyI64Immediate { .. }
            | Kind::ExactSubtractI64Immediate { .. }
            | Kind::WrappingSubtractI64Immediate { .. }
            | Kind::WrappingAddI64Immediate { .. }
            | Kind::CallScalar { .. }
            | Kind::NormalizedForeignCall { .. }
            | Kind::CallAggregate { .. }
            | selected_instructions::selected_instruction_family!(packed_memory)
            | selected_instructions::selected_instruction_family!(packed_float)
            | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
            | selected_instructions::selected_instruction_family!(packed_shifts)
            | selected_instructions::selected_instruction_family!(packed_width_changes)
            | selected_instructions::selected_instruction_family!(packed_permutation)
            | selected_instructions::selected_instruction_family!(packed_bitwise)
            | selected_instructions::selected_instruction_family!(packed_register)
            | selected_instructions::selected_instruction_family!(scalar_float)
            | selected_instructions::selected_instruction_family!(byte_sequence)
            | selected_instructions::selected_instruction_family!(frame_access)
            | selected_instructions::selected_instruction_family!(branch)
            | selected_instructions::selected_instruction_family!(comparison)
            | selected_instructions::selected_instruction_family!(bit_count)
            | selected_instructions::selected_instruction_family!(shift)
            | selected_instructions::selected_instruction_family!(extension)
            | selected_instructions::selected_instruction_family!(bitwise)
            | selected_instructions::selected_instruction_family!(division) => {
                let mut eff = MachineEncodedEffects::fallthrough_v1(read_idx, write_idx);
                if writes_nzcv {
                    eff.implicit_unit_defs = static_units.nzcv.clone();
                }
                if reads_nzcv {
                    eff.implicit_unit_uses = static_units.nzcv.clone();
                }
                eff
            }
        }
    };
    Some(Footprint {
        register_reads,
        register_writes,
        writes_nzcv,
        encoded,
    })
}
