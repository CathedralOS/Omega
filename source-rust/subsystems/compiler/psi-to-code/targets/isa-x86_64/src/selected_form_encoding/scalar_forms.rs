// Encodes scalar integer, bitwise, shift, saturating, trapping, and
// control-flow selected forms into x86-64 bytes and computes their register and
// flag footprints.

use super::emit::{
    append_boolean, append_self_clear, append_self_test, byte_literal_address_bytes, modrm, rex,
    rex64, rr64,
};
use super::{X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint};
use crate::register_model::units_of;
use register_model::RegisterViewId;
use selected_instructions::{
    MachineAlternativeKey, MachineEncodedControlEffect, MachineEncodedEffects,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    SaturatingCarrier, SaturatingOperation, SelectedInstructionKind as Kind, TrappingForm,
    dedicated_selected_forms, exact_add_or_sub_pair_pattern, exact_shift_i64_pair_pattern,
    exact_wrapping_divrem_set_pattern, layout_dependent_selected_transfers,
    saturating_add_or_subtract_pattern,
};
use semantic_vocabulary::IntegerValue;
use target_x86_64::form_effects::saturating_forms::SaturatingForm;
use target_x86_64::form_effects::trapping_forms::{
    DividendGuard, RangeCheck, TrappingArithmetic, TrappingShape,
};

const CMOVG: u8 = 0x4f;
const CMOVL: u8 = 0x4c;
const CMOVA: u8 = 0x47;
const JNO: u8 = 0x71;
const JB: u8 = 0x72;
const JAE: u8 = 0x73;
const JE: u8 = 0x74;
const JNE: u8 = 0x75;

fn append_input_copy(bytes: &mut Vec<u8>, wide: bool, source: u8, destination: u8) {
    if source == destination {
        return;
    }
    let prefix = rex(wide, source, 0, destination);
    if prefix != 0x40 {
        bytes.push(prefix);
    }
    bytes.extend([0x89, modrm(3, source, destination)]);
}

fn append_bitwise_immediate(
    bytes: &mut Vec<u8>,
    source: u8,
    destination: u8,
    extension: u8,
    immediate: i32,
) {
    // AND with a nonnegative imm32 clears bits 31..63. Writing the
    // 32-bit destination zero-extends, and SF is zero at either width.
    // OR, XOR and sign-extended negative masks still use the upper half.
    let wide = extension != 4 || immediate < 0;
    append_input_copy(bytes, wide, source, destination);
    let prefix = rex(wide, 0, 0, destination);
    if prefix != 0x40 {
        bytes.push(prefix);
    }
    if let Ok(short) = i8::try_from(immediate) {
        bytes.extend([0x83, modrm(3, extension, destination), short as u8]);
    } else {
        if destination == 0 {
            // Accumulator opcodes 0D, 25 and 35 omit the ModRM byte.
            bytes.push(0x05 | (extension << 3));
        } else {
            bytes.extend([0x81, modrm(3, extension, destination)]);
        }
        bytes.extend(immediate.to_le_bytes());
    }
}

// Group 2 has a count-one opcode with the same flag semantics as C1 /n, 1.
// A 32-bit operation needs a prefix only for the high register bank.
fn append_immediate_shift(bytes: &mut Vec<u8>, wide: bool, register: u8, operation: u8, count: u8) {
    let prefix = rex(wide, 0, 0, register);
    if prefix != 0x40 {
        bytes.push(prefix);
    }
    let operand = modrm(3, operation, register);
    if count == 1 {
        bytes.extend([0xd1, operand]);
    } else {
        bytes.extend([0xc1, operand, count]);
    }
}

fn integer_bits(value: IntegerValue) -> Result<u64, Error> {
    match value {
        IntegerValue::Signed(signed_value) => i64::try_from(signed_value)
            .map(|converted| converted as u64)
            .map_err(|_| Error::IntegerOutsideI64Bits),
        IntegerValue::Unsigned(unsigned_value) => {
            u64::try_from(unsigned_value).map_err(|_| Error::IntegerOutsideI64Bits)
        }
    }
}

fn u12(value: IntegerValue) -> Result<u32, Error> {
    match value {
        IntegerValue::Unsigned(raw_value) if raw_value <= i32::MAX as u128 => Ok(raw_value as u32),
        IntegerValue::Signed(_) | IntegerValue::Unsigned(_) => Err(Error::ImmediateOutsideU12),
    }
}

fn i32_imm(value: IntegerValue) -> Result<i32, Error> {
    match value {
        IntegerValue::Unsigned(raw_value) if raw_value <= i32::MAX as u128 => Ok(raw_value as i32),
        IntegerValue::Signed(raw_value) => {
            i32::try_from(raw_value).map_err(|_| Error::ImmediateOutsideU12)
        }
        _ => Err(Error::ImmediateOutsideU12),
    }
}

fn sat_op(kind: Kind) -> Option<(SaturatingOperation, SaturatingCarrier)> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    Some(match kind {
        Kind::SaturatingAdd { carrier } => (SaturatingOperation::Add, carrier),
        Kind::SaturatingSubtract { carrier } => (SaturatingOperation::Subtract, carrier),
        Kind::SaturatingDivide { carrier, .. } => (SaturatingOperation::Divide, carrier),
        Kind::SaturatingRemainder { carrier, .. } => (SaturatingOperation::Remainder, carrier),
        Kind::SaturatingMultiply { carrier } => (SaturatingOperation::Multiply, carrier),
        _ => return None,
    })
}

fn append_clamp(bytes: &mut Vec<u8>, value: u8, scratch: u8, bound: u64, cc: u8) {
    bytes.extend([0x48 | (scratch >> 3), 0xb8 | (scratch & 7)]);
    bytes.extend(bound.to_le_bytes());
    rr64(bytes, 0x39, scratch, value);
    bytes.extend([rex64(value, 0, scratch), 0x0f, cc, modrm(3, value, scratch)]);
}

fn append_imul(bytes: &mut Vec<u8>, source: u8, destination: u8) {
    bytes.extend([
        rex64(destination, 0, source),
        0x0f,
        0xaf,
        modrm(3, destination, source),
    ]);
}

fn append_cmovo(bytes: &mut Vec<u8>, source: u8, destination: u8) {
    bytes.extend([
        rex64(destination, 0, source),
        0x0f,
        0x40,
        modrm(3, destination, source),
    ]);
}

fn append_idiv(bytes: &mut Vec<u8>, divisor: u8) {
    bytes.extend([0x48, 0x99, rex64(0, 0, divisor), 0xf7, modrm(3, 7, divisor)]);
}

fn append_trap_unless(bytes: &mut Vec<u8>, cc: u8) {
    bytes.extend([cc, 2, 0x0f, 0x0b]);
}

fn append_lea_reg(bytes: &mut Vec<u8>, left: u8, right: u8, destination: u8) {
    // `rbp` and `r13` (low 3 bits == 5) cannot serve as a SIB base with mod=00
    // without forcing a `disp8 = 0` byte. Swapping a non-5 register into the
    // base slot saves a byte whenever only one operand is `rbp`/`r13`.
    let (base, index) = if left & 7 == 5 && right & 7 != 5 {
        (right, left)
    } else {
        (left, right)
    };
    let disp0 = base & 7 == 5;
    bytes.extend([
        rex64(destination, index, base),
        0x8d,
        modrm(u8::from(disp0), destination, 4),
        ((index & 7) << 3) | (base & 7),
    ]);
    if disp0 {
        bytes.push(0);
    }
}

fn append_lea_scaled(
    bytes: &mut Vec<u8>,
    base: u8,
    index: u8,
    shift: u8,
    destination: u8,
) -> Result<(), Error> {
    // SIB index code 4 (`100b`, normally `rsp`) means "no index register" in x86-64.
    if !(1..=3).contains(&shift) || index == 4 {
        return Err(Error::EncodedFormMismatch);
    }
    let disp0 = base & 7 == 5;
    bytes.extend([
        rex64(destination, index, base),
        0x8d,
        modrm(u8::from(disp0), destination, 4),
        (shift << 6) | ((index & 7) << 3) | (base & 7),
    ]);
    if disp0 {
        bytes.push(0);
    }
    Ok(())
}

/// Encodes `lea destination, [0 + index * (1 << shift)]` (8 bytes) using SIB
/// `base = 5` with `mod = 00` and a zero `disp32`. Rejects `rsp` (`index == 4`)
/// because SIB index `4` encodes "no index register".
fn append_lea_scaled_no_base(
    bytes: &mut Vec<u8>,
    index: u8,
    shift: u8,
    destination: u8,
) -> Result<(), Error> {
    if !(1..=3).contains(&shift) || index == 4 {
        return Err(Error::EncodedFormMismatch);
    }
    bytes.extend([
        rex64(destination, index, 0),
        0x8d,
        modrm(0, destination, 4),
        (shift << 6) | ((index & 7) << 3) | 5,
        0,
        0,
        0,
        0,
    ]);
    Ok(())
}

/// Which end of the operand a baseline bit scan counts from.
#[derive(Clone, Copy)]
enum BitScan {
    Leading,
    Trailing,
}

fn append_bit_scan_opcode(
    bytes: &mut Vec<u8>,
    scan: BitScan,
    is_64: bool,
    source: u8,
    destination: u8,
) {
    let opcode = match scan {
        BitScan::Trailing => 0xbc,
        BitScan::Leading => 0xbd,
    };
    if is_64 {
        bytes.push(rex64(destination, 0, source));
    } else {
        let rex = 0x40 | ((destination >> 3) << 2) | (source >> 3);
        if rex != 0x40 {
            bytes.push(rex);
        }
    }
    bytes.extend([0x0f, opcode, modrm(3, destination, source)]);
}

/// Appends a count-zeros sequence that runs on every x86-64 CPU (no LZCNT/TZCNT).
///
/// `BSF`/`BSR` leave the destination undefined and set ZF when the source is zero, and the
/// `F3`-prefixed `LZCNT`/`TZCNT` encodings silently decode as `BSR`/`BSF` on CPUs without
/// ABM/BMI1. So the zero case is patched explicitly:
///
/// ```text
/// trailing:  bsf dst, src ; jnz +mov ; mov dst32, width
/// leading:   bsr dst, src ; jnz +mov ; mov dst32, 2*width-1 ; xor dst32, width-1
/// ```
///
/// For leading zeros `(width-1) ^ bsr` is the zero count, and a zero source loads the sentinel
/// `2*width-1` so the same `xor` yields `width`. `src == dst` is safe because the destination is
/// only read after being written. Mirrors `encode_leading_zeros`/`encode_trailing_zeros` in
/// `source/.../isa-x86_64/encoding/scalar_and_float_forms.omg`.
fn append_baseline_bit_scan(
    bytes: &mut Vec<u8>,
    scan: BitScan,
    is_64: bool,
    source: u8,
    destination: u8,
) {
    append_bit_scan_opcode(bytes, scan, is_64, source, destination);
    let width: u32 = if is_64 { 64 } else { 32 };
    let zero_value = match scan {
        BitScan::Trailing => width,
        BitScan::Leading => 2 * width - 1,
    };
    let extended = destination >= 8;
    // JNZ skips the `mov r32, imm32` (5 bytes, 6 with REX.B).
    bytes.extend([0x75, if extended { 6 } else { 5 }]);
    if extended {
        bytes.push(0x41);
    }
    bytes.push(0xb8 | (destination & 7));
    bytes.extend(zero_value.to_le_bytes());
    if matches!(scan, BitScan::Leading) {
        if extended {
            bytes.push(0x41);
        }
        bytes.extend([0x83, modrm(3, 6, destination), (width - 1) as u8]);
    }
}
fn append_lea_imm(bytes: &mut Vec<u8>, base: u8, destination: u8, disp: i32) {
    let d8 = i8::try_from(disp).is_ok();
    // `rm == 4` (`rsp`/`r12`) is the SIB escape in ModRM, so we must emit a
    // no-index SIB byte (`0x20 | (base & 7)`) to address through it.
    let sib = base & 7 == 4;
    bytes.extend([
        rex64(destination, 0, base),
        0x8d,
        modrm(
            if d8 { 1 } else { 2 },
            destination,
            if sib { 4 } else { base },
        ),
    ]);
    if sib {
        bytes.push(0x20 | (base & 7));
    }
    if d8 {
        bytes.push(disp as i8 as u8);
    } else {
        bytes.extend(disp.to_le_bytes());
    }
}

fn append_range_check(bytes: &mut Vec<u8>, check: RangeCheck, value: u8, scratch: u8) {
    match check {
        RangeCheck::SignExtension { bits } => {
            bytes.push(rex64(scratch, 0, value));
            match bits {
                8 => bytes.extend([0x0f, 0xbe]),
                16 => bytes.extend([0x0f, 0xbf]),
                _ => bytes.push(0x63),
            }
            bytes.push(modrm(3, scratch, value));
            rr64(bytes, 0x39, value, scratch);
        }
        RangeCheck::HighBits { shift } => {
            rr64(bytes, 0x89, value, scratch);
            bytes.extend([rex64(0, 0, scratch), 0xc1, modrm(3, 5, scratch), shift]);
        }
    }
    append_trap_unless(bytes, JE);
}

fn append_saturating(
    bytes: &mut Vec<u8>,
    operation: SaturatingOperation,
    carrier: SaturatingCarrier,
    regs: &[u8],
) -> Result<(), Error> {
    let form = SaturatingForm::of(operation, carrier);
    if !form.accepts_registers(regs) {
        return Err(Error::EncodedFormMismatch);
    }
    let (left, right, result) = (regs[0], regs[1], regs[2]);
    let alu = if operation == SaturatingOperation::Add {
        0x01
    } else {
        0x29
    };
    match form {
        SaturatingForm::SubtractUnsigned => {
            rr64(bytes, 0x39, right, left);
            rr64(bytes, 0x89, left, result);
            bytes.extend([rex64(result, 0, right), 0x0f, 0x42, modrm(3, result, right)]);
            rr64(bytes, 0x29, right, result);
        }
        SaturatingForm::AddU64 => {
            // Compute `~((~l).saturating_sub(r))` so overflow clamps to `u64::MAX`
            // without a branch: if `~l < r`, `cmovb` sets `res = r`, `sub` yields 0,
            // and the final `not` turns 0 into `u64::MAX`.
            rr64(bytes, 0x89, left, result);
            bytes.extend([rex64(0, 0, result), 0xf7, modrm(3, 2, result)]);
            rr64(bytes, 0x39, right, result);
            bytes.extend([rex64(result, 0, right), 0x0f, 0x42, modrm(3, result, right)]);
            rr64(bytes, 0x29, right, result);
            bytes.extend([rex64(0, 0, result), 0xf7, modrm(3, 2, result)]);
        }
        SaturatingForm::ClampSignedNarrow | SaturatingForm::ClampUnsignedNarrow => {
            let scratch = regs[3];
            rr64(bytes, 0x89, left, result);
            rr64(bytes, alu, right, result);
            append_clamp(bytes, result, scratch, carrier.maximum_bits(), CMOVG);
            if form == SaturatingForm::ClampSignedNarrow {
                append_clamp(bytes, result, scratch, carrier.minimum_bits(), CMOVL);
            }
        }
        SaturatingForm::OverflowSelectI64 => {
            // Precompute the saturation limit for signed overflow in `s`:
            // `not l; sar 63; btc 63` yields `i64::MAX` when `l >= 0` and
            // `i64::MIN` when `l < 0`, then `cmovo` selects it if the ALU op overflows.
            let scratch = regs[3];
            rr64(bytes, 0x89, left, scratch);
            bytes.extend([
                rex64(0, 0, scratch),
                0xf7,
                modrm(3, 2, scratch),
                rex64(0, 0, scratch),
                0xc1,
                modrm(3, 7, scratch),
                63,
                rex64(0, 0, scratch),
                0x0f,
                0xba,
                modrm(3, 7, scratch),
                63,
            ]);
            rr64(bytes, 0x89, left, result);
            rr64(bytes, alu, right, result);
            append_cmovo(bytes, scratch, result);
        }
        SaturatingForm::DivideUnsigned => {
            bytes.extend([rex64(0, 0, right), 0xf7, modrm(3, 6, right)]);
        }
        SaturatingForm::DivideSignedNarrow => {
            append_idiv(bytes, right);
            append_clamp(bytes, 0, 2, carrier.maximum_bits(), CMOVG);
        }
        SaturatingForm::DivideI64 => {
            // Avoid `#DE` on `i64::MIN / -1` without branching: `cmp r, -1`
            // clears CF only when `r == -1` (since unsigned `r >= 0xffff...`),
            // `sbb rdx, rdx` turns CF into `0` iff `r == -1` else `-1`, ORing with
            // `rax` and `neg rdx` sets OF iff `rax == i64::MIN && r == -1`, and
            // `cmovo` nudges `rax` to `i64::MIN + 1` so `idiv` yields `i64::MAX`.
            bytes.extend([rex64(0, 0, right), 0x83, modrm(3, 7, right), 0xff]);
            rr64(bytes, 0x19, 2, 2);
            rr64(bytes, 0x09, 0, 2);
            bytes.extend([rex64(0, 0, 2), 0xf7, modrm(3, 3, 2)]);
            append_lea_imm(bytes, 0, 2, 1);
            append_cmovo(bytes, 2, 0);
            append_idiv(bytes, right);
        }
        SaturatingForm::RemainderUnsigned => {
            append_self_clear(bytes, regs[3]);
            bytes.extend([rex64(0, 0, right), 0xf7, modrm(3, 6, right)]);
            rr64(bytes, 0x89, regs[3], result);
        }
        SaturatingForm::RemainderSigned => {
            append_self_clear(bytes, regs[3]);
            bytes.extend([
                rex64(0, 0, right),
                0x83,
                modrm(3, 7, right),
                0xff,
                0x74,
                5,
                0x48,
                0x99,
                rex64(0, 0, right),
                0xf7,
                modrm(3, 7, right),
            ]);
            rr64(bytes, 0x89, regs[3], result);
        }
        SaturatingForm::MultiplySignedNarrow | SaturatingForm::MultiplyUnsignedNarrow => {
            let scratch = regs[3];
            rr64(bytes, 0x89, left, result);
            append_imul(bytes, right, result);
            if form == SaturatingForm::MultiplySignedNarrow {
                append_clamp(bytes, result, scratch, carrier.maximum_bits(), CMOVG);
                append_clamp(bytes, result, scratch, carrier.minimum_bits(), CMOVL);
            } else {
                append_clamp(bytes, result, scratch, carrier.maximum_bits(), CMOVA);
            }
        }
        SaturatingForm::MultiplyI64 => {
            let scratch = regs[3];
            rr64(bytes, 0x89, left, scratch);
            rr64(bytes, 0x31, right, scratch);
            bytes.extend([
                rex64(0, 0, scratch),
                0xf7,
                modrm(3, 2, scratch),
                rex64(0, 0, scratch),
                0xc1,
                modrm(3, 7, scratch),
                63,
                rex64(0, 0, scratch),
                0x0f,
                0xba,
                modrm(3, 7, scratch),
                63,
            ]);
            rr64(bytes, 0x89, left, result);
            append_imul(bytes, right, result);
            append_cmovo(bytes, scratch, result);
        }
        SaturatingForm::MultiplyU64 => {
            bytes.extend([rex64(0, 0, right), 0xf7, modrm(3, 4, right)]);
            rr64(bytes, 0x19, 2, 2);
            rr64(bytes, 0x09, 2, 0);
        }
    }
    Ok(())
}

fn append_shift_by_cl(bytes: &mut Vec<u8>, digit: u8, destination: u8) {
    bytes.extend([rex64(0, 0, destination), 0xd3, modrm(3, digit, destination)]);
}

fn append_trapping(bytes: &mut Vec<u8>, form: TrappingForm, regs: &[u8]) -> Result<(), Error> {
    let shape = TrappingShape::of(form);
    if !shape.accepts_registers(regs) {
        return Err(Error::EncodedFormMismatch);
    }
    let arith = |bytes: &mut Vec<u8>, arithmetic: TrappingArithmetic| {
        rr64(bytes, 0x89, regs[0], regs[2]);
        match arithmetic {
            TrappingArithmetic::Add => rr64(bytes, 0x01, regs[1], regs[2]),
            TrappingArithmetic::Subtract => rr64(bytes, 0x29, regs[1], regs[2]),
            TrappingArithmetic::Multiply => append_imul(bytes, regs[1], regs[2]),
        }
    };
    let sh_check = |bytes: &mut Vec<u8>, width: u8| {
        bytes.extend([rex64(0, 0, regs[1]), 0x83, modrm(3, 7, regs[1]), width]);
        append_trap_unless(bytes, JB);
        rr64(bytes, 0x89, regs[0], regs[2]);
    };

    match shape {
        TrappingShape::OverflowFlag(arithmetic) => {
            arith(bytes, arithmetic);
            append_trap_unless(bytes, JNO);
        }
        TrappingShape::CarryFlag(arithmetic) => {
            arith(bytes, arithmetic);
            append_trap_unless(bytes, JAE);
        }
        TrappingShape::NarrowRange(arithmetic, check) => {
            arith(bytes, arithmetic);
            append_range_check(bytes, check, regs[2], regs[3]);
        }
        TrappingShape::MultiplyHighHalf => {
            bytes.extend([rex64(0, 0, regs[1]), 0xf7, modrm(3, 4, regs[1])]);
            append_trap_unless(bytes, JNO);
        }
        TrappingShape::Division { guard, remainder } => {
            let div = regs[1];
            append_self_test(bytes, div);
            append_trap_unless(bytes, JNE);
            if let Some(guard) = guard {
                bytes.extend([
                    rex64(0, 0, div),
                    0x83,
                    modrm(3, 7, div),
                    0xff,
                    JNE,
                    guard.byte_count() as u8,
                ]);
                match guard {
                    DividendGuard::Minimum8(minimum) => {
                        bytes.extend([0x48, 0x83, 0xf8, minimum as u8]);
                        append_trap_unless(bytes, JNE);
                    }
                    DividendGuard::Minimum32(minimum) => {
                        bytes.extend([0x48, 0x3d]);
                        bytes.extend(minimum.to_le_bytes());
                        append_trap_unless(bytes, JNE);
                    }
                    DividendGuard::DecrementOverflows => {
                        bytes.extend([0x48, 0x83, 0xf8, 1]);
                        append_trap_unless(bytes, JNO);
                    }
                }
                append_idiv(bytes, div);
            } else {
                append_self_clear(bytes, 2);
                bytes.extend([rex64(0, 0, div), 0xf7, modrm(3, 6, div)]);
            }
            if remainder {
                rr64(bytes, 0x89, 2, 0);
            }
        }
        TrappingShape::ShiftLeftRoundTrip { signed } => {
            sh_check(bytes, 64);
            append_shift_by_cl(bytes, 4, regs[2]);
            rr64(bytes, 0x89, regs[2], regs[3]);
            append_shift_by_cl(bytes, if signed { 7 } else { 5 }, regs[3]);
            rr64(bytes, 0x39, regs[0], regs[3]);
            append_trap_unless(bytes, JE);
        }
        TrappingShape::ShiftLeftRange { width, check } => {
            sh_check(bytes, width);
            append_shift_by_cl(bytes, 4, regs[2]);
            append_range_check(bytes, check, regs[2], regs[3]);
        }
        TrappingShape::ShiftRight { width, signed } => {
            sh_check(bytes, width);
            append_shift_by_cl(bytes, if signed { 7 } else { 5 }, regs[2]);
        }
        TrappingShape::Convert(check) => {
            if let Some(check) = check {
                append_range_check(bytes, check, regs[0], regs[2]);
            }
            rr64(bytes, 0x89, regs[0], regs[1]);
        }
    }
    Ok(())
}

// x86-64 `div`/`idiv`/`mul`/`imul` hardwire operand 0 and the low result to
// `rax` (0) and the high half/remainder to `rdx` (2), so the divisor/multiplier
// (`regs[1]`) cannot alias `rdx`.
fn require_div_layout(regs: &[u8]) -> Result<(), Error> {
    if regs[0] != 0 || regs[2] != 0 || regs[3] != 2 || regs[1] == 2 {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

pub(crate) fn encode_unchecked(
    kind: Kind,
    alternative: MachineAlternativeKey,
    regs: &[u8],
) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::with_capacity(if sat_op(kind).is_some() { 48 } else { 16 });
    encode_unchecked_into(kind, alternative, regs, &mut bytes)?;
    Ok(bytes)
}

pub(crate) fn encode_unchecked_into(
    kind: Kind,
    alternative: MachineAlternativeKey,
    regs: &[u8],
    bytes: &mut Vec<u8>,
) -> Result<(), Error> {
    bytes.clear();
    if let Some((operation, carrier)) = sat_op(kind) {
        append_saturating(bytes, operation, carrier, regs)?;
        return Ok(());
    }
    match kind {
        Kind::InstalledInterruptCpuCheck { .. }
        | Kind::InstalledInterruptTaskCommit { .. }
        | Kind::InstalledInterruptTablePublication { .. }
        | Kind::AccessorScalarAccess { .. }
        | Kind::NearestIeeeFloatArithmetic { .. }
        | Kind::FloatResultPolicy { .. } => return Err(Error::EncodedFormMismatch),
        Kind::RegisterAccess { operation } => {
            let encoded = super::register_access::encode(operation, regs)?;
            bytes.extend_from_slice(&encoded);
            return Ok(());
        }
        Kind::AtomicAccess { form } => {
            let encoded = super::atomic::encode(form, regs)?;
            bytes.extend_from_slice(&encoded);
            return Ok(());
        }
        Kind::PortWrite { port, value, .. } => {
            bytes.extend_from_slice(&crate::x86_64_encoding::encode_immediate_port_write(
                port, value,
            ));
        }
        Kind::AtomicFence => bytes.extend([0x0f, 0xae, 0xf0]),
        Kind::Crash => bytes.extend([0x0f, 0x0b]),
        Kind::PrivilegedCrash => bytes.extend(crate::PRIVILEGED_STOP_BYTES),
        Kind::ReturnScalar | Kind::ReturnAggregate { .. } | Kind::ReturnUnit => {
            bytes.extend(crate::ORDINARY_RETURN_BYTES);
        }
        Kind::MaterializeI64 { value } if alternative.variant == 1 => {
            if integer_bits(value)? != 0 {
                return Err(Error::AlternativeMismatch);
            }
            append_self_clear(bytes, regs[0]);
        }
        Kind::MaterializeI64 { value } => {
            let bits = integer_bits(value)?;
            if bits <= u32::MAX as u64 {
                if regs[0] >= 8 {
                    bytes.push(0x41);
                }
                bytes.push(0xb8 | (regs[0] & 7));
                bytes.extend((bits as u32).to_le_bytes());
            } else if let Ok(immediate) = i32::try_from(bits as i64) {
                // REX.W + C7 /0 writes the sign-extended imm32 without touching flags.
                bytes.extend([rex64(0, 0, regs[0]), 0xc7, modrm(3, 0, regs[0])]);
                bytes.extend(immediate.to_le_bytes());
            } else {
                bytes.extend([0x48 | (regs[0] >> 3), 0xb8 | (regs[0] & 7)]);
                bytes.extend(bits.to_le_bytes());
            }
        }
        Kind::ImageAddress { .. } => bytes.extend(byte_literal_address_bytes(regs[0])),
        Kind::MaterializeBooleanEqual
        | Kind::MaterializeBooleanNotEqual
        | Kind::MaterializeBooleanU64LessThan
        | Kind::MaterializeBooleanI64LessThan
        | Kind::MaterializeBooleanU64LessOrEqual
        | Kind::MaterializeBooleanI64LessOrEqual => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let cc = match kind {
                Kind::MaterializeBooleanEqual => 4,
                Kind::MaterializeBooleanNotEqual => 5,
                Kind::MaterializeBooleanU64LessThan => 2,
                Kind::MaterializeBooleanI64LessThan => 12,
                Kind::MaterializeBooleanU64LessOrEqual => 6,
                _ => 14,
            };
            append_boolean(bytes, regs[0], cc);
        }
        Kind::ZeroExtendU8
        | Kind::ZeroExtendU16
        | Kind::SignExtendI8
        | Kind::SignExtendI16
        | Kind::SignExtendI32
        | Kind::ZeroExtendU32 => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (wide, op1, op2, swap): (bool, Option<u8>, u8, bool) = match kind {
                Kind::ZeroExtendU8 => (false, Some(0x0f), 0xb6, false),
                Kind::ZeroExtendU16 => (false, Some(0x0f), 0xb7, false),
                Kind::SignExtendI8 => (true, Some(0x0f), 0xbe, false),
                Kind::SignExtendI16 => (true, Some(0x0f), 0xbf, false),
                Kind::SignExtendI32 => (true, None, 0x63, false),
                _ => (false, None, 0x89, true),
            };
            let (reg, rm) = if swap {
                (regs[0], regs[1])
            } else {
                (regs[1], regs[0])
            };
            let rex_byte = rex(wide, reg, 0, rm);
            // `movzx r32, r/m8` needs a bare `0x40` REX prefix for codes 4..7 so
            // it reads `spl`/`bpl`/`sil`/`dil` instead of `ah`/`ch`/`dh`/`bh`.
            if rex_byte != 0x40 || (matches!(kind, Kind::ZeroExtendU8) && rm >= 4) {
                bytes.push(rex_byte);
            }
            if let Some(prefix) = op1 {
                bytes.push(prefix);
            }
            bytes.extend([op2, modrm(3, reg, rm)]);
        }
        Kind::ExtendIntegerWord(extension) => {
            let result = regs[1];
            let count = 64 - extension.bits();
            if regs[0] != result {
                rr64(bytes, 0x89, regs[0], result);
            }
            // Shift out the padding, then restore the low bits with the declared sign.
            for operation in [4, if extension.is_signed() { 7 } else { 5 }] {
                append_immediate_shift(bytes, true, result, operation, count);
            }
        }
        // A copy whose source and destination got the same register is
        // already complete; `mov r, r` would only spend a slot.
        Kind::CopyI64 if regs[0] == regs[1] => {}
        Kind::CopyI64 => rr64(bytes, 0x89, regs[0], regs[1]),
        Kind::CompareI64Zero => append_self_test(bytes, regs[0]),
        Kind::CompareI64 => rr64(bytes, 0x39, regs[1], regs[0]),
        Kind::SelectI64 { condition } => {
            use selected_instructions::SelectI64Condition as C;
            let cc: u8 = match condition {
                C::Equal => 0x4,
                C::NotEqual => 0x5,
                C::U64LessThan => 0x2,
                C::U64GreaterOrEqual => 0x3,
                C::U64LessOrEqual => 0x6,
                C::U64GreaterThan => 0x7,
                C::I64LessThan => 0xc,
                C::I64GreaterOrEqual => 0xd,
                C::I64LessOrEqual => 0xe,
                C::I64GreaterThan => 0xf,
            };
            let (true_val, false_val, destination) = (regs[0], regs[1], regs[2]);
            if destination == false_val {
                bytes.extend([
                    rex64(destination, 0, true_val),
                    0x0f,
                    0x40 | cc,
                    modrm(3, destination, true_val),
                ]);
            } else if destination == true_val {
                bytes.extend([
                    rex64(destination, 0, false_val),
                    0x0f,
                    0x40 | (cc ^ 1),
                    modrm(3, destination, false_val),
                ]);
            } else {
                rr64(bytes, 0x89, false_val, destination);
                bytes.extend([
                    rex64(destination, 0, true_val),
                    0x0f,
                    0x40 | cc,
                    modrm(3, destination, true_val),
                ]);
            }
        }
        Kind::CompareI64Immediate { immediate } => {
            let imm = i32_imm(immediate)?;
            // TEST sets the same condition codes used by integer consumers as CMP against zero.
            if imm == 0 {
                append_self_test(bytes, regs[0]);
            } else if let Ok(imm8) = i8::try_from(imm) {
                bytes.extend([rex64(0, 0, regs[0]), 0x83, modrm(3, 7, regs[0]), imm8 as u8]);
            } else {
                bytes.extend([rex64(0, 0, regs[0]), 0x81, modrm(3, 7, regs[0])]);
                bytes.extend(imm.to_le_bytes());
            }
        }
        Kind::ByteViewAddress | Kind::WrappingAddI64 | Kind::ExactAddI64 { .. } => {
            append_lea_reg(bytes, regs[0], regs[1], regs[2]);
        }
        Kind::AddShiftedLeftI64 { shift } => {
            append_lea_scaled(bytes, regs[0], regs[1], shift, regs[2])?;
        }
        Kind::ExactDivideU64 { .. } => {
            require_div_layout(regs)?;
            bytes.extend([rex64(0, 0, regs[1]), 0xf7, modrm(3, 6, regs[1])]);
        }
        Kind::ExactRemainderU64 { .. } => {
            require_div_layout(regs)?;
            append_self_clear(bytes, regs[3]);
            bytes.extend([rex64(0, 0, regs[1]), 0xf7, modrm(3, 6, regs[1])]);
            rr64(bytes, 0x89, regs[3], regs[2]);
        }
        // Both products define operand 2 (RAX, low) and operand 3 (RDX, high).
        Kind::MultiplyHighU64 => {
            require_div_layout(regs)?;
            bytes.extend([rex64(0, 0, regs[1]), 0xf7, modrm(3, 4, regs[1])]);
        }
        Kind::MultiplyHighI64 => {
            require_div_layout(regs)?;
            bytes.extend([rex64(0, 0, regs[1]), 0xf7, modrm(3, 5, regs[1])]);
        }
        Kind::WrappingDivideI64 { .. } => {
            // When `divisor == -1`, bypass `idiv` and negate `rax` directly so
            // `i64::MIN / -1` wraps to `i64::MIN` instead of faulting with `#DE`.
            require_div_layout(regs)?;
            bytes.extend([
                rex64(0, 0, regs[1]),
                0x83,
                modrm(3, 7, regs[1]),
                0xff,
                0x75,
                5,
                rex64(0, 0, regs[2]),
                0xf7,
                modrm(3, 3, regs[2]),
                0xeb,
                5,
            ]);
            append_idiv(bytes, regs[1]);
        }
        Kind::ExactDivideI64 { .. } => {
            require_div_layout(regs)?;
            append_idiv(bytes, regs[1]);
        }
        Kind::ExactRemainderI64 { .. } => {
            require_div_layout(regs)?;
            append_idiv(bytes, regs[1]);
            rr64(bytes, 0x89, regs[3], regs[2]);
        }
        Kind::WrappingRemainderI64 { .. } => {
            require_div_layout(regs)?;
            append_self_clear(bytes, regs[3]);
            bytes.extend([
                rex64(0, 0, regs[1]),
                0x83,
                modrm(3, 7, regs[1]),
                0xff,
                0x74,
                5,
                0x48,
                0x99,
                rex64(0, 0, regs[1]),
                0xf7,
                modrm(3, 7, regs[1]),
            ]);
            rr64(bytes, 0x89, regs[3], regs[2]);
        }
        Kind::TrappingInteger { form } => append_trapping(bytes, form, regs)?,
        Kind::BitwiseAndI64 | Kind::BitwiseOrI64 | Kind::BitwiseXorI64 => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let opcode = match kind {
                Kind::BitwiseXorI64 => 0x31,
                Kind::BitwiseOrI64 => 0x09,
                _ => 0x21,
            };
            if regs[2] == regs[0] {
                rr64(bytes, opcode, regs[1], regs[2]);
            } else if regs[2] == regs[1] {
                rr64(bytes, opcode, regs[0], regs[2]);
            } else {
                rr64(bytes, 0x89, regs[0], regs[2]);
                rr64(bytes, opcode, regs[1], regs[2]);
            }
        }
        Kind::BitwiseNotI64 => {
            if regs[1] != regs[0] {
                rr64(bytes, 0x89, regs[0], regs[1]);
            }
            bytes.extend([rex64(0, 0, regs[1]), 0xf7, modrm(3, 2, regs[1])]);
        }
        Kind::Bmi1TrailingZerosU64 | Kind::Bmi1TrailingZerosU32 => {
            bytes.push(0xf3);
            append_bit_scan_opcode(
                bytes,
                BitScan::Trailing,
                matches!(kind, Kind::Bmi1TrailingZerosU64),
                regs[0],
                regs[1],
            );
        }
        Kind::Sse42CountOnesU64 | Kind::Sse42CountOnesU32 => {
            let is_64 = matches!(kind, Kind::Sse42CountOnesU64);
            let (source, destination) = (regs[0], regs[1]);
            bytes.push(0xf3);
            if is_64 {
                bytes.push(rex64(destination, 0, source));
            } else {
                let prefix = rex(false, destination, 0, source);
                if prefix != 0x40 {
                    bytes.push(prefix);
                }
            }
            bytes.extend([0x0f, 0xb8, modrm(3, destination, source)]);
        }
        Kind::CountOnesU64 => {
            let (source, destination) = (regs[0], regs[1]);
            append_input_copy(bytes, true, source, 0);
            rr64(bytes, 0x89, 0, 1);
            append_immediate_shift(bytes, true, 1, 5, 1);
            bytes.extend([0x48, 0xba]);
            bytes.extend(0x5555_5555_5555_5555u64.to_le_bytes());
            rr64(bytes, 0x21, 2, 1);
            rr64(bytes, 0x29, 1, 0);
            bytes.extend([0x48, 0xba]);
            bytes.extend(0x3333_3333_3333_3333u64.to_le_bytes());
            rr64(bytes, 0x89, 0, 1);
            append_immediate_shift(bytes, true, 1, 5, 2);
            rr64(bytes, 0x21, 2, 0);
            rr64(bytes, 0x21, 2, 1);
            rr64(bytes, 0x01, 1, 0);
            rr64(bytes, 0x89, 0, 1);
            append_immediate_shift(bytes, true, 1, 5, 4);
            rr64(bytes, 0x01, 1, 0);
            bytes.extend([0x48, 0xba]);
            bytes.extend(0x0f0f_0f0f_0f0f_0f0fu64.to_le_bytes());
            rr64(bytes, 0x21, 2, 0);
            bytes.extend([0x48, 0xba]);
            bytes.extend(0x0101_0101_0101_0101u64.to_le_bytes());
            bytes.extend([0x48, 0x0f, 0xaf, modrm(3, 0, 2)]);
            append_immediate_shift(bytes, true, 0, 5, 56);
            append_input_copy(bytes, true, 0, destination);
        }
        Kind::CountOnesU32 => {
            let (source, destination) = (regs[0], regs[1]);
            if source != 0 {
                let prefix = rex(false, source, 0, 0);
                if prefix != 0x40 {
                    bytes.push(prefix);
                }
                bytes.extend([0x89, modrm(3, source, 0)]);
            } else {
                bytes.extend([0x89, modrm(3, 0, 0)]);
            }
            bytes.extend([0x89, modrm(3, 0, 1)]);
            append_immediate_shift(bytes, false, 1, 5, 1);
            bytes.extend([0x81, modrm(3, 4, 1)]);
            bytes.extend(0x5555_5555u32.to_le_bytes());
            bytes.extend([0x29, modrm(3, 1, 0)]);
            bytes.extend([0x89, modrm(3, 0, 1)]);
            append_immediate_shift(bytes, false, 1, 5, 2);
            bytes.push(0x25);
            bytes.extend(0x3333_3333u32.to_le_bytes());
            bytes.extend([0x81, modrm(3, 4, 1)]);
            bytes.extend(0x3333_3333u32.to_le_bytes());
            bytes.extend([0x01, modrm(3, 1, 0)]);
            bytes.extend([0x89, modrm(3, 0, 1)]);
            append_immediate_shift(bytes, false, 1, 5, 4);
            bytes.extend([0x01, modrm(3, 1, 0)]);
            bytes.push(0x25);
            bytes.extend(0x0f0f_0f0fu32.to_le_bytes());
            bytes.extend([0x69, modrm(3, 0, 0)]);
            bytes.extend(0x0101_0101u32.to_le_bytes());
            append_immediate_shift(bytes, false, 0, 5, 24);
            if destination != 0 {
                let prefix = rex(false, 0, 0, destination);
                if prefix != 0x40 {
                    bytes.push(prefix);
                }
                bytes.extend([0x89, modrm(3, 0, destination)]);
            }
        }
        Kind::TrailingZerosU64 | Kind::TrailingZerosU32 => {
            append_baseline_bit_scan(
                bytes,
                BitScan::Trailing,
                matches!(kind, Kind::TrailingZerosU64),
                regs[0],
                regs[1],
            );
        }
        Kind::LeadingZerosU64 | Kind::LeadingZerosU32 => {
            append_baseline_bit_scan(
                bytes,
                BitScan::Leading,
                matches!(kind, Kind::LeadingZerosU64),
                regs[0],
                regs[1],
            );
        }
        Kind::SwapBytesU64 => {
            let (source, destination) = (regs[0], regs[1]);
            if destination != source {
                rr64(bytes, 0x89, source, destination);
            }
            bytes.extend([rex64(0, 0, destination), 0x0f, 0xc8 + (destination & 7)]);
        }
        Kind::SwapBytesU32 => {
            let (source, destination) = (regs[0], regs[1]);
            if destination != source {
                let rex = 0x40 | ((source >> 3) << 2) | (destination >> 3);
                if rex != 0x40 {
                    bytes.push(rex);
                }
                bytes.extend([0x89, modrm(3, source, destination)]);
            }
            if destination >= 8 {
                bytes.push(0x41);
            }
            bytes.extend([0x0f, 0xc8 + (destination & 7)]);
        }
        Kind::ExactAddI64Immediate { immediate, .. } => {
            append_lea_imm(bytes, regs[0], regs[1], u12(immediate)? as i32);
        }
        Kind::ExactSubtractI64Immediate { immediate, .. }
        | Kind::WrappingSubtractI64Immediate { immediate } => {
            append_lea_imm(bytes, regs[0], regs[1], -(u12(immediate)? as i32));
        }
        Kind::WrappingAddI64Immediate { offset } => {
            append_lea_imm(bytes, regs[0], regs[1], offset);
        }
        Kind::ShiftLeftI64Immediate { shift } => {
            let (source, destination) = (regs[0], regs[1]);
            match shift {
                1..=3 if destination == source => {
                    append_immediate_shift(bytes, true, destination, 4, shift);
                }
                1 => {
                    if source == 4 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    append_lea_reg(bytes, source, source, destination);
                }
                2 | 3 => {
                    append_lea_scaled_no_base(bytes, source, shift, destination)?;
                }
                4..=63 => {
                    append_input_copy(bytes, true, source, destination);
                    append_immediate_shift(bytes, true, destination, 4, shift);
                }
                0 | 64..=u8::MAX => return Err(Error::EncodedFormMismatch),
            }
        }
        Kind::ShiftRightU64Immediate { shift }
        | Kind::ShiftRightI64Immediate { shift }
        | Kind::RotateRightI64Immediate { shift } => {
            if !(1..=63).contains(&shift) {
                return Err(Error::EncodedFormMismatch);
            }
            append_input_copy(bytes, true, regs[0], regs[1]);
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let ext = match kind {
                Kind::ShiftRightU64Immediate { .. } => 5,
                Kind::ShiftRightI64Immediate { .. } => 7,
                _ => 1,
            };
            append_immediate_shift(bytes, true, regs[1], ext, shift);
        }
        Kind::RotateRightI32Immediate { shift } => {
            if !(1..=31).contains(&shift) {
                return Err(Error::EncodedFormMismatch);
            }
            append_input_copy(bytes, false, regs[0], regs[1]);
            append_immediate_shift(bytes, false, regs[1], 1, shift);
        }
        Kind::BitwiseAndI64Mask { width } => {
            if !(1..=31).contains(&width) {
                return Err(Error::EncodedFormMismatch);
            }
            let mask = ((1u32 << width) - 1) as i32;
            append_bitwise_immediate(bytes, regs[0], regs[1], 4, mask);
        }
        Kind::ExactMultiplyI64Immediate { immediate, .. }
        | Kind::WrappingMultiplyI64Immediate { immediate } => {
            let source = regs[0];
            let destination = regs[1];
            let prefix = rex64(destination, 0, source);
            let operands = modrm(3, destination, source);
            if let Ok(short) = i8::try_from(immediate) {
                bytes.extend([prefix, 0x6b, operands, short as u8]);
            } else {
                bytes.extend([prefix, 0x69, operands]);
                bytes.extend(immediate.to_le_bytes());
            }
        }
        Kind::BitwiseAndI64Immediate { mask }
        | Kind::BitwiseOrI64Immediate { mask }
        | Kind::BitwiseXorI64Immediate { mask } => {
            let Ok(imm32) = i32::try_from(mask as i64) else {
                return Err(Error::EncodedFormMismatch);
            };
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let ext = match kind {
                Kind::BitwiseAndI64Immediate { .. } => 4,
                Kind::BitwiseOrI64Immediate { .. } => 1,
                Kind::BitwiseXorI64Immediate { .. } => 6,
                _ => unreachable!(),
            };
            append_bitwise_immediate(bytes, regs[0], regs[1], ext, imm32);
        }
        Kind::ExactSubtractI64 { .. } | Kind::WrappingSubtractI64 => match alternative.variant {
            0 => append_self_clear(bytes, regs[2]),
            1 => rr64(bytes, 0x29, regs[1], regs[2]),
            2 => {
                // `dst == right` and `dst != left`: compute `(-r) + l` in place
                // so we do not need a scratch register to preserve `left`.
                bytes.extend([rex64(0, 0, regs[2]), 0xf7, modrm(3, 3, regs[2])]);
                rr64(bytes, 0x01, regs[0], regs[2]);
            }
            3 => {
                rr64(bytes, 0x89, regs[0], regs[2]);
                rr64(bytes, 0x29, regs[1], regs[2]);
            }
            _ => return Err(Error::AlternativeMismatch),
        },
        Kind::ExactMultiplyI64 { .. } | Kind::WrappingMultiplyI64 => match alternative.variant {
            0 => append_imul(bytes, regs[2], regs[2]),
            1 => append_imul(bytes, regs[1], regs[2]),
            2 => append_imul(bytes, regs[0], regs[2]),
            3 => {
                rr64(bytes, 0x89, regs[0], regs[2]);
                append_imul(bytes, regs[1], regs[2]);
            }
            _ => return Err(Error::AlternativeMismatch),
        },
        Kind::WrappingShiftLeftI64
        | Kind::WrappingShiftRightI64
        | Kind::WrappingShiftRightU64
        | exact_shift_i64_pair_pattern!()
        | Kind::ExactShiftRightU64 { .. } => {
            // BMI2 is optional on every hosted target. The baseline 64-bit
            // shift reads the low six bits of CL. Narrow wrapping operations
            // have already reduced their counts to the source word width.
            let [source, count, destination] = [regs[0], regs[1], regs[2]];
            if count != 1 || destination == count || destination == source {
                return Err(Error::EncodedFormMismatch);
            }
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let digit = match kind {
                Kind::WrappingShiftLeftI64 | Kind::ExactShiftLeftI64 { .. } => 4,
                Kind::WrappingShiftRightU64 | Kind::ExactShiftRightU64 { .. } => 5,
                _ => 7,
            };
            rr64(bytes, 0x89, source, destination);
            append_shift_by_cl(bytes, digit, destination);
        }
        Kind::Bmi1BlsrI64 => {
            // BLSR dst, src: VEX.NDD.LZ.0F38.W1 F3 /1 (ModRM.reg = 1, rm = src, vvvv = ~dst).
            let [source, destination] = [regs[0], regs[1]];
            let vex1 = 0xe2 ^ ((source & 8) << 2);
            let vex2 = 0x80 | ((!destination & 15) << 3);
            bytes.extend([0xc4, vex1, vex2, 0xf3, modrm(3, 1, source)]);
        }
        Kind::Bmi1AndnI64 | Kind::Bmi2BzhiU64 => {
            // ANDN complements vvvv. BZHI takes its index from vvvv.
            let (source, control, opcode) = if kind == Kind::Bmi1AndnI64 {
                (regs[1], regs[0], 0xf2)
            } else {
                (regs[0], regs[1], 0xf5)
            };
            let destination = regs[2];
            let extensions = 0xe2 ^ ((destination & 8) << 4) ^ ((source & 8) << 2);
            bytes.extend([
                0xc4,
                extensions,
                0x80 | ((!control & 15) << 3),
                opcode,
                modrm(3, destination, source),
            ]);
        }
        Kind::Bmi2WrappingShiftI64 { direction } | Kind::Bmi2ExactShiftI64 { direction, .. } => {
            // BMI2 3-operand variable shifts (`shlx`/`sarx`/`shrx`):
            // VEX.LZ.{66,F3,F2}.0F38.W1 F7 /r — ModRM.reg = dst, ModRM.rm = src, VEX.vvvv = ~count.
            let [source, count, destination] = [regs[0], regs[1], regs[2]];
            let pp = match direction {
                selected_instructions::instructions::Bmi2ShiftDirection::Left => 1,
                selected_instructions::instructions::Bmi2ShiftDirection::RightArithmetic => 2,
                selected_instructions::instructions::Bmi2ShiftDirection::RightLogical => 3,
            };
            let vex1 =
                (((destination >> 3) ^ 1) << 7) | (1 << 6) | (((source >> 3) ^ 1) << 5) | 0x02;
            let vex2 = (1 << 7) | (((!count) & 0x0f) << 3) | pp;
            bytes.extend([0xc4, vex1, vex2, 0xf7, modrm(3, destination, source)]);
        }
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
        layout_dependent_selected_transfers!() | dedicated_selected_forms!() => {
            return Err(Error::LayoutDependentForm);
        }
        saturating_add_or_subtract_pattern!()
        | Kind::SaturatingDivide { .. }
        | Kind::SaturatingRemainder { .. }
        | Kind::SaturatingMultiply { .. } => unreachable!(),
    }
    Ok(())
}

fn views(positions: &[u16], operands: &[RegisterViewId]) -> Vec<RegisterViewId> {
    positions
        .iter()
        .map(|&position| operands[usize::from(position)])
        .collect()
}

// Pre-resolved register-unit sets from the canonical x86-64 physical model,
// cached once so `footprint` avoids repeated name lookups per instruction.
struct CanonicalScalarFootprintUnits {
    condition_flags: Vec<register_model::RegisterUnitId>,
    control_flags: Vec<register_model::RegisterUnitId>,
    rip: Vec<register_model::RegisterUnitId>,
    rsp_view: RegisterViewId, // View ID for `rsp`, embedded in stack-pop memory effects.
    rsp: Vec<register_model::RegisterUnitId>,
    rsp_and_rip: Vec<register_model::RegisterUnitId>,
    condition_flags_and_rip: Vec<register_model::RegisterUnitId>,
    rdx_and_condition_flags: Vec<register_model::RegisterUnitId>,
    rax_rcx_rdx_and_condition_flags: Vec<register_model::RegisterUnitId>,
}

fn canonical_scalar_footprint_units() -> &'static CanonicalScalarFootprintUnits {
    static UNITS: std::sync::OnceLock<CanonicalScalarFootprintUnits> = std::sync::OnceLock::new();
    UNITS.get_or_init(|| {
        let physical = crate::x86_64_physical_register_model_ref();
        let view_units = |name: &str| physical.view_named(name).unwrap().units.clone();
        let rsp_view = physical.view_named("rsp").unwrap().id;
        CanonicalScalarFootprintUnits {
            condition_flags: view_units("condition_flags"),
            control_flags: view_units("control_flags"),
            rip: view_units("rip"),
            rsp_view,
            rsp: view_units("rsp"),
            rsp_and_rip: units_of(&["rsp", "rip"]),
            condition_flags_and_rip: units_of(&["condition_flags", "rip"]),
            rdx_and_condition_flags: units_of(&["rdx", "condition_flags"]),
            rax_rcx_rdx_and_condition_flags: units_of(&["rax", "rcx", "rdx", "condition_flags"]),
        }
    })
}

pub(crate) fn fill_footprint(
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    scratch: &mut super::X86_64SelectedFormScratch,
) {
    let static_units = canonical_scalar_footprint_units();
    if let Some((operation, carrier)) = sat_op(kind) {
        let form = SaturatingForm::of(operation, carrier);
        let (reads, writes) = form.operand_reads_and_writes();
        scratch.clear_effects();
        scratch
            .encoded
            .external_operand_reads
            .extend_from_slice(&reads);
        scratch
            .encoded
            .external_operand_writes
            .extend_from_slice(&writes);
        scratch.register_reads.extend(
            reads
                .iter()
                .map(|&operand_index| operands[usize::from(operand_index)]),
        );
        scratch.register_writes.extend(
            writes
                .iter()
                .map(|&operand_index| operands[usize::from(operand_index)]),
        );
        scratch.writes_rflags = true;
        if form.is_division() {
            let clobbers = if matches!(
                form,
                SaturatingForm::RemainderUnsigned | SaturatingForm::RemainderSigned
            ) {
                &static_units.condition_flags
            } else {
                &static_units.rdx_and_condition_flags
            };
            scratch
                .encoded
                .implicit_unit_clobbers
                .extend_from_slice(clobbers);
            scratch.encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
        } else {
            scratch
                .encoded
                .implicit_unit_clobbers
                .extend_from_slice(&static_units.condition_flags);
        }
        return;
    }
    if matches!(
        kind,
        Kind::TrappingInteger { .. }
            | Kind::NearestIeeeFloatArithmetic { .. }
            | Kind::AtomicAccess { .. }
            | Kind::RegisterAccess { .. }
            | Kind::FloatResultPolicy { .. }
    ) || super::installed_interrupt::Form::from_kind(kind).is_some()
    {
        let built = footprint(kind, alternative, operands);
        let saved_bytes = std::mem::take(&mut scratch.bytes);
        scratch.assign_from_validated(super::ValidatedX86_64SelectedFormEncoding {
            bytes: Vec::new(),
            footprint: built,
        });
        scratch.bytes = saved_bytes;
        return;
    }
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (reads, writes, writes_rflags): (&[u16], &[u16], bool) = match kind {
        Kind::AccessorScalarAccess { form, .. } => {
            if form.write {
                (&[0, 1], &[], false)
            } else {
                (&[0], &[1], false)
            }
        }
        Kind::PortWrite { .. } | Kind::AtomicFence | Kind::Crash => (&[], &[], false),
        Kind::PrivilegedCrash => (&[], &[], true),
        Kind::MaterializeBooleanEqual
        | Kind::MaterializeBooleanNotEqual
        | Kind::MaterializeBooleanU64LessThan
        | Kind::MaterializeBooleanI64LessThan
        | Kind::MaterializeBooleanU64LessOrEqual
        | Kind::MaterializeBooleanI64LessOrEqual
        | Kind::ImageAddress { .. } => (&[], &[0], false),
        Kind::MaterializeI64 { .. } => (&[], &[0], alternative.variant == 1),
        Kind::CopyI64
        | Kind::ZeroExtendU8
        | Kind::ZeroExtendU16
        | Kind::SignExtendI8
        | Kind::SignExtendI16
        | Kind::SignExtendI32
        | Kind::ZeroExtendU32
        | Kind::BitwiseNotI64
        | Kind::SwapBytesU64
        | Kind::SwapBytesU32
        | exact_add_or_sub_pair_pattern!(..)
        | Kind::WrappingAddI64Immediate { .. }
        | Kind::WrappingSubtractI64Immediate { .. } => (&[0], &[1], false),
        Kind::ExtendIntegerWord(_)
        | Kind::Bmi1TrailingZerosU64
        | Kind::Bmi1TrailingZerosU32
        | Kind::Bmi1BlsrI64
        | Kind::CountOnesU64
        | Kind::CountOnesU32
        | Kind::Sse42CountOnesU64
        | Kind::Sse42CountOnesU32
        | Kind::TrailingZerosU64
        | Kind::TrailingZerosU32
        | Kind::LeadingZerosU64
        | Kind::LeadingZerosU32
        | Kind::ShiftLeftI64Immediate { .. }
        | Kind::ShiftRightU64Immediate { .. }
        | Kind::ShiftRightI64Immediate { .. }
        | Kind::RotateRightI64Immediate { .. }
        | Kind::RotateRightI32Immediate { .. }
        | Kind::BitwiseAndI64Mask { .. }
        | Kind::ExactMultiplyI64Immediate { .. }
        | Kind::WrappingMultiplyI64Immediate { .. }
        | Kind::BitwiseAndI64Immediate { .. }
        | Kind::BitwiseOrI64Immediate { .. }
        | Kind::BitwiseXorI64Immediate { .. } => (&[0], &[1], true),
        Kind::CompareI64Zero | Kind::CompareI64Immediate { .. } => (&[0], &[], true),
        Kind::CompareI64 => (&[0, 1], &[], true),
        Kind::ExactDivideU64 { .. } => (&[0, 1, 3], &[2], true),
        Kind::MultiplyHighU64 | Kind::MultiplyHighI64 | exact_wrapping_divrem_set_pattern!(..) => {
            (&[0, 1], &[2, 3], true)
        }
        Kind::ByteViewAddress
        | Kind::AddShiftedLeftI64 { .. }
        | Kind::WrappingAddI64
        | Kind::ExactAddI64 { .. }
        | Kind::Bmi2WrappingShiftI64 { .. }
        | Kind::Bmi2ExactShiftI64 { .. }
        | Kind::SelectI64 { .. } => (&[0, 1], &[2], false),
        Kind::ExactSubtractI64 { .. } | Kind::WrappingSubtractI64 if alternative.variant == 0 => {
            (&[], &[2], true)
        }
        Kind::WrappingShiftLeftI64
        | Kind::WrappingShiftRightI64
        | Kind::WrappingShiftRightU64
        | exact_shift_i64_pair_pattern!()
        | Kind::ExactShiftRightU64 { .. }
        | Kind::ExactSubtractI64 { .. }
        | Kind::WrappingSubtractI64
        | Kind::ExactMultiplyI64 { .. }
        | Kind::WrappingMultiplyI64
        | Kind::Bmi1AndnI64
        | Kind::Bmi2BzhiU64
        | Kind::BitwiseAndI64
        | Kind::BitwiseOrI64
        | Kind::BitwiseXorI64 => (&[0, 1], &[2], true),
        _ => (&[], &[], false),
    };
    scratch.clear_effects();
    scratch.register_reads.extend(
        reads
            .iter()
            .map(|&operand_index| operands[usize::from(operand_index)]),
    );
    scratch.register_writes.extend(
        writes
            .iter()
            .map(|&operand_index| operands[usize::from(operand_index)]),
    );
    scratch.writes_rflags = writes_rflags;
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        Kind::PortWrite { .. } => {
            scratch.encoded = super::port_write::effects();
        }
        Kind::AtomicFence => {
            scratch.encoded = MachineEncodedEffects::atomic_fence_v1();
        }
        Kind::PrivilegedCrash => {
            scratch.encoded = MachineEncodedEffects::privileged_stop_v1(
                &static_units.rip,
                &static_units.control_flags,
            );
        }
        Kind::Crash => {
            scratch.encoded = MachineEncodedEffects::crash_v1(&static_units.rip);
        }
        Kind::ReturnScalar | Kind::ReturnAggregate { .. } | Kind::ReturnUnit => {
            let rsp = static_units.rsp_view;
            scratch
                .encoded
                .implicit_unit_uses
                .extend_from_slice(&static_units.rsp);
            scratch
                .encoded
                .implicit_unit_defs
                .extend_from_slice(&static_units.rsp_and_rip);
            scratch.encoded.memory = MachineEncodedMemoryEffect::ReadActivationStackV1 {
                stack_pointer: rsp,
                byte_count: 8,
            };
            scratch.encoded.stack = MachineEncodedStackEffect::PopBytesV1 {
                stack_pointer: rsp,
                byte_count: 8,
            };
            scratch.encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            scratch.encoded.control = MachineEncodedControlEffect::ReturnFromActivationStackV1;
        }
        Kind::ConditionalBranchNonZero
        | Kind::ConditionalBranchZero
        | Kind::ConditionalBranchU64LessThan
        | Kind::ConditionalBranchI64LessThan
        | Kind::ConditionalBranchU64GreaterOrEqual
        | Kind::ConditionalBranchI64GreaterOrEqual
        | Kind::ConditionalBranchU64LessOrEqual
        | Kind::ConditionalBranchU64GreaterThan => {
            scratch
                .encoded
                .implicit_unit_uses
                .extend_from_slice(&static_units.condition_flags_and_rip);
            scratch
                .encoded
                .implicit_unit_defs
                .extend_from_slice(&static_units.rip);
            scratch.encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            scratch.encoded.control = MachineEncodedControlEffect::ConditionalRelativeBranchV1;
        }
        _ => {
            scratch
                .encoded
                .external_operand_reads
                .extend_from_slice(reads);
            scratch
                .encoded
                .external_operand_writes
                .extend_from_slice(writes);
            if matches!(
                kind,
                Kind::CompareI64Zero | Kind::CompareI64 | Kind::CompareI64Immediate { .. }
            ) {
                scratch
                    .encoded
                    .implicit_unit_defs
                    .extend_from_slice(&static_units.condition_flags);
            } else if writes_rflags {
                scratch
                    .encoded
                    .implicit_unit_clobbers
                    .extend_from_slice(&static_units.condition_flags);
            }
            if matches!(
                kind,
                Kind::MaterializeBooleanEqual
                    | Kind::MaterializeBooleanNotEqual
                    | Kind::MaterializeBooleanU64LessThan
                    | Kind::MaterializeBooleanI64LessThan
                    | Kind::MaterializeBooleanU64LessOrEqual
                    | Kind::MaterializeBooleanI64LessOrEqual
                    | Kind::SelectI64 { .. }
            ) {
                scratch
                    .encoded
                    .implicit_unit_uses
                    .extend_from_slice(&static_units.condition_flags);
            }
            if matches!(kind, Kind::CountOnesU64 | Kind::CountOnesU32) {
                scratch.encoded.implicit_unit_clobbers.clear();
                scratch
                    .encoded
                    .implicit_unit_clobbers
                    .extend_from_slice(&static_units.rax_rcx_rdx_and_condition_flags);
            }
            if matches!(kind, Kind::ExactDivideU64 { .. }) {
                scratch.encoded.implicit_unit_clobbers.clear();
                scratch
                    .encoded
                    .implicit_unit_clobbers
                    .extend_from_slice(&static_units.rdx_and_condition_flags);
                scratch.encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            }
            if matches!(kind, exact_wrapping_divrem_set_pattern!(..)) {
                scratch.encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            }
        }
    }
}

pub(crate) fn footprint(
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> X86_64SelectedFormFootprint {
    let static_units = canonical_scalar_footprint_units();

    if let Some((operation, carrier)) = sat_op(kind) {
        let form = SaturatingForm::of(operation, carrier);
        let (reads, writes) = form.operand_reads_and_writes();
        let mut encoded = MachineEncodedEffects::fallthrough_v1(reads.clone(), writes.clone());
        if form.is_division() {
            encoded.implicit_unit_clobbers = if matches!(
                form,
                SaturatingForm::RemainderUnsigned | SaturatingForm::RemainderSigned
            ) {
                static_units.condition_flags.clone()
            } else {
                static_units.rdx_and_condition_flags.clone()
            };
            encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
        } else {
            encoded.implicit_unit_clobbers = static_units.condition_flags.clone();
        }
        return X86_64SelectedFormFootprint {
            register_reads: views(&reads, operands),
            register_writes: views(&writes, operands),
            writes_rflags: true,
            encoded,
        };
    }
    if let Kind::TrappingInteger { form } = kind {
        let shape = TrappingShape::of(form);
        let (reads, writes) = shape.operand_reads_and_writes();
        return X86_64SelectedFormFootprint {
            register_reads: views(&reads, operands),
            register_writes: views(&writes, operands),
            writes_rflags: true,
            encoded: shape.encoded_effects(),
        };
    }
    if let Kind::NearestIeeeFloatArithmetic { form } = kind {
        return super::ieee_float_arithmetic::footprint(form, operands);
    }
    if let Kind::AtomicAccess { form } = kind {
        return super::atomic::footprint(form, operands);
    }
    if let Kind::RegisterAccess { operation } = kind {
        return super::register_access::footprint(operation, operands);
    }
    if let Kind::FloatResultPolicy { form } = kind {
        return super::float_result_policy::footprint(form, operands);
    }
    if let Some(form) = super::installed_interrupt::Form::from_kind(kind) {
        return super::installed_interrupt::footprint(form, operands);
    }

    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (reads, writes, writes_rflags): (Vec<u16>, Vec<u16>, bool) = match kind {
        Kind::AccessorScalarAccess { form, .. } => {
            if form.write {
                (vec![0, 1], vec![], false)
            } else {
                (vec![0], vec![1], false)
            }
        }
        Kind::PortWrite { .. } | Kind::AtomicFence | Kind::Crash => (vec![], vec![], false),
        Kind::PrivilegedCrash => (vec![], vec![], true),
        Kind::MaterializeBooleanEqual
        | Kind::MaterializeBooleanNotEqual
        | Kind::MaterializeBooleanU64LessThan
        | Kind::MaterializeBooleanI64LessThan
        | Kind::MaterializeBooleanU64LessOrEqual
        | Kind::MaterializeBooleanI64LessOrEqual
        | Kind::ImageAddress { .. } => (vec![], vec![0], false),
        Kind::MaterializeI64 { .. } => (vec![], vec![0], alternative.variant == 1),
        Kind::CopyI64
        | Kind::ZeroExtendU8
        | Kind::ZeroExtendU16
        | Kind::SignExtendI8
        | Kind::SignExtendI16
        | Kind::SignExtendI32
        | Kind::ZeroExtendU32
        | Kind::BitwiseNotI64
        | Kind::SwapBytesU64
        | Kind::SwapBytesU32
        | exact_add_or_sub_pair_pattern!(..)
        | Kind::WrappingAddI64Immediate { .. }
        | Kind::WrappingSubtractI64Immediate { .. } => (vec![0], vec![1], false),
        Kind::ExtendIntegerWord(_)
        | Kind::Bmi1TrailingZerosU64
        | Kind::Bmi1TrailingZerosU32
        | Kind::Bmi1BlsrI64
        | Kind::CountOnesU64
        | Kind::CountOnesU32
        | Kind::Sse42CountOnesU64
        | Kind::Sse42CountOnesU32
        | Kind::TrailingZerosU64
        | Kind::TrailingZerosU32
        | Kind::LeadingZerosU64
        | Kind::LeadingZerosU32
        | Kind::ShiftLeftI64Immediate { .. }
        | Kind::ShiftRightU64Immediate { .. }
        | Kind::ShiftRightI64Immediate { .. }
        | Kind::RotateRightI64Immediate { .. }
        | Kind::RotateRightI32Immediate { .. }
        | Kind::BitwiseAndI64Mask { .. }
        | Kind::ExactMultiplyI64Immediate { .. }
        | Kind::WrappingMultiplyI64Immediate { .. }
        | Kind::BitwiseAndI64Immediate { .. }
        | Kind::BitwiseOrI64Immediate { .. }
        | Kind::BitwiseXorI64Immediate { .. } => (vec![0], vec![1], true),
        Kind::CompareI64Zero | Kind::CompareI64Immediate { .. } => (vec![0], vec![], true),
        Kind::CompareI64 => (vec![0, 1], vec![], true),
        Kind::ExactDivideU64 { .. } => (vec![0, 1, 3], vec![2], true),
        Kind::MultiplyHighU64 | Kind::MultiplyHighI64 | exact_wrapping_divrem_set_pattern!(..) => {
            (vec![0, 1], vec![2, 3], true)
        }
        Kind::ByteViewAddress
        | Kind::AddShiftedLeftI64 { .. }
        | Kind::WrappingAddI64
        | Kind::ExactAddI64 { .. }
        | Kind::Bmi2WrappingShiftI64 { .. }
        | Kind::Bmi2ExactShiftI64 { .. }
        | Kind::SelectI64 { .. } => (vec![0, 1], vec![2], false),
        Kind::ExactSubtractI64 { .. } | Kind::WrappingSubtractI64 if alternative.variant == 0 => {
            (vec![], vec![2], true)
        }
        Kind::WrappingShiftLeftI64
        | Kind::WrappingShiftRightI64
        | Kind::WrappingShiftRightU64
        | exact_shift_i64_pair_pattern!()
        | Kind::ExactShiftRightU64 { .. }
        | Kind::ExactSubtractI64 { .. }
        | Kind::WrappingSubtractI64
        | Kind::ExactMultiplyI64 { .. }
        | Kind::WrappingMultiplyI64
        | Kind::Bmi1AndnI64
        | Kind::Bmi2BzhiU64
        | Kind::BitwiseAndI64
        | Kind::BitwiseOrI64
        | Kind::BitwiseXorI64 => (vec![0, 1], vec![2], true),
        _ => (vec![], vec![], false),
    };
    let register_reads = views(&reads, operands);
    let register_writes = views(&writes, operands);
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let encoded = match kind {
        Kind::PortWrite { .. } => super::port_write::effects(),
        Kind::AtomicFence => MachineEncodedEffects::atomic_fence_v1(),
        Kind::PrivilegedCrash => MachineEncodedEffects::privileged_stop_v1(
            &static_units.rip,
            &static_units.control_flags,
        ),
        Kind::Crash => MachineEncodedEffects::crash_v1(&static_units.rip),
        Kind::ReturnScalar | Kind::ReturnAggregate { .. } | Kind::ReturnUnit => {
            let rsp = static_units.rsp_view;
            MachineEncodedEffects {
                external_operand_reads: vec![],
                external_operand_writes: vec![],
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: static_units.rsp.clone(),
                implicit_unit_defs: static_units.rsp_and_rip.clone(),
                implicit_unit_clobbers: vec![],
                memory: MachineEncodedMemoryEffect::ReadActivationStackV1 {
                    stack_pointer: rsp,
                    byte_count: 8,
                },
                stack: MachineEncodedStackEffect::PopBytesV1 {
                    stack_pointer: rsp,
                    byte_count: 8,
                },
                trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::ReturnFromActivationStackV1,
            }
        }
        Kind::ConditionalBranchNonZero
        | Kind::ConditionalBranchZero
        | Kind::ConditionalBranchU64LessThan
        | Kind::ConditionalBranchI64LessThan
        | Kind::ConditionalBranchU64GreaterOrEqual
        | Kind::ConditionalBranchI64GreaterOrEqual
        | Kind::ConditionalBranchU64LessOrEqual
        | Kind::ConditionalBranchU64GreaterThan => MachineEncodedEffects {
            external_operand_reads: vec![],
            external_operand_writes: vec![],
            implicit_state: selected_instructions::ImplicitMachineState::None,
            implicit_unit_uses: static_units.condition_flags_and_rip.clone(),
            implicit_unit_defs: static_units.rip.clone(),
            implicit_unit_clobbers: vec![],
            memory: MachineEncodedMemoryEffect::NoneV1,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::ConditionalRelativeBranchV1,
        },
        _ => {
            let mut effects = MachineEncodedEffects::fallthrough_v1(reads, writes);
            if matches!(
                kind,
                Kind::CompareI64Zero | Kind::CompareI64 | Kind::CompareI64Immediate { .. }
            ) {
                effects.implicit_unit_defs = static_units.condition_flags.clone();
            } else if writes_rflags {
                effects.implicit_unit_clobbers = static_units.condition_flags.clone();
            }
            if matches!(
                kind,
                Kind::MaterializeBooleanEqual
                    | Kind::MaterializeBooleanNotEqual
                    | Kind::MaterializeBooleanU64LessThan
                    | Kind::MaterializeBooleanI64LessThan
                    | Kind::MaterializeBooleanU64LessOrEqual
                    | Kind::MaterializeBooleanI64LessOrEqual
                    | Kind::SelectI64 { .. }
            ) {
                effects.implicit_unit_uses = static_units.condition_flags.clone();
            }
            if matches!(kind, Kind::CountOnesU64 | Kind::CountOnesU32) {
                effects.implicit_unit_clobbers =
                    static_units.rax_rcx_rdx_and_condition_flags.clone();
            }
            if matches!(kind, Kind::ExactDivideU64 { .. }) {
                effects.implicit_unit_clobbers = static_units.rdx_and_condition_flags.clone();
                effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            }
            if matches!(kind, exact_wrapping_divrem_set_pattern!(..)) {
                effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            }
            effects
        }
    };
    X86_64SelectedFormFootprint {
        register_reads,
        register_writes,
        writes_rflags,
        encoded,
    }
}
