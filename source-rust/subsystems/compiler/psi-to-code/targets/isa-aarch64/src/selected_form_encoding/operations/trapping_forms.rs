// Encodes AArch64 trapping integer arithmetic, shifts, divisions, and
// narrowing/sign conversions that branch over `brk #0` on overflow or domain
// error.
use super::super::enc;
use selected_instructions::{SaturatingCarrier as C, TrappingForm, TrappingOperation as Op};
use semantic_vocabulary::IntegerSign;
pub(crate) use target_aarch64::form_effects::trapping_forms::{
    conversion_high_bit, effects, operand_count,
};

const fn ext_code(carrier: C) -> u32 {
    match carrier {
        C::U8 => 0,
        C::U16 => 1,
        C::U32 => 2,
        C::I8 => 4,
        C::I16 => 5,
        C::I32 => 6,
        C::I64 | C::U64 => panic!("64-bit carriers have no narrow extension check"),
    }
}

pub(crate) fn append_words(w: &mut enc::WordBuf<16>, form: TrappingForm, regs: &[u8]) {
    let c = form.carrier;
    let skip_trap =
        |w: &mut enc::WordBuf<16>, cond: u8| w.extend_slice(&[enc::b_cond(cond, 2), enc::BRK_0]);
    // `cmp xV, xV, <uxtb|uxth|uxtw|sxtb|sxth|sxtw>` traps iff `xV` does not
    // equal its own narrow extension (i.e. value overflowed the narrow width).
    let narrow_check = |w: &mut enc::WordBuf<16>, v: u8| {
        w.push(0xeb20_001f | (u32::from(v) << 16) | (ext_code(c) << 13) | (u32::from(v) << 5));
        skip_trap(w, enc::EQ);
    };
    if let Op::Convert { source } = form.operation {
        let (src, dst) = (regs[0], regs[1]);
        if let Some(bit) = conversion_high_bit(source, c) {
            if bit == 63 {
                // Single-bit sign check (`tbz xSrc, #63, +8; brk #0`).
                w.extend_slice(&[0xb6f8_0040 | u32::from(src), enc::BRK_0]);
            } else {
                w.push(
                    0xf240_001f
                        | ((64 - u32::from(bit)) << 16)
                        | ((63 - u32::from(bit)) << 10)
                        | (u32::from(src) << 5),
                );
                skip_trap(w, enc::EQ);
            }
        } else if source == IntegerSign::Signed && c != C::I64 {
            narrow_check(w, src);
        }
        w.push(enc::mov(dst, src));
        return;
    }
    let (left, right, result_register, scratch) = (regs[0], regs[1], regs[2], regs[3]);
    match form.operation {
        Op::Add | Op::Subtract if !c.is_narrow() => {
            let op = if form.operation == Op::Add {
                0xab00_0000
            } else {
                0xeb00_0000
            };
            w.push(enc::rrr(op, result_register, left, right));
            let cond = match (form.operation, c.is_signed()) {
                (_, true) => enc::VC,
                (Op::Add, false) => enc::LO,
                _ => enc::HS,
            };
            skip_trap(w, cond);
        }
        Op::Add | Op::Subtract | Op::Multiply if c.is_narrow() => {
            let op = match form.operation {
                Op::Add => 0x8b00_0000,
                Op::Subtract => 0xcb00_0000,
                Op::Multiply
                | Op::Divide
                | Op::Remainder
                | Op::ShiftLeft
                | Op::ShiftRight
                | Op::Convert { .. } => 0x9b00_7c00,
            };
            w.push(enc::rrr(op, result_register, left, right));
            narrow_check(w, result_register);
        }
        Op::Multiply => {
            // Signed 64-bit multiply overflows iff `smulh` differs from the
            // sign-extension of the low 64-bit product (`xRes asr #63`);
            // unsigned overflows iff `umulh != 0` (`cbz xScratch, +8; brk #0`).
            let hi_op = if c.is_signed() {
                0x9b40_7c00
            } else {
                0x9bc0_7c00
            };
            w.extend_slice(&[
                enc::rrr(hi_op, scratch, left, right),
                enc::rrr(0x9b00_7c00, result_register, left, right),
            ]);
            if c.is_signed() {
                w.push(
                    0xeb80_fc1f | (u32::from(result_register) << 16) | (u32::from(scratch) << 5),
                );
                skip_trap(w, enc::EQ);
            } else {
                w.extend_slice(&[enc::cbz(scratch, 2), enc::BRK_0]);
            }
        }
        Op::Divide | Op::Remainder => {
            w.extend_slice(&[enc::cbnz(right, 2), enc::BRK_0]);
            // Catch the sole signed 64-bit division overflow (`i64::MIN / -1`):
            // `cmn xRight, #1` sets Z when `right == -1`, then `ccmp xLeft, #1,
            // #0, eq` sets V=1 iff `left == i64::MIN`.
            if c == C::I64 {
                w.extend_slice(&[
                    0xb100_041f | (u32::from(right) << 5),
                    0xfa41_0800 | (u32::from(left) << 5),
                ]);
                skip_trap(w, enc::VC);
            }
            let quotient_register = if form.operation == Op::Divide {
                result_register
            } else {
                scratch
            };
            w.push(enc::rrr(
                if c.is_signed() {
                    0x9ac0_0c00
                } else {
                    0x9ac0_0800
                },
                quotient_register,
                left,
                right,
            ));
            if c.is_signed() && c.is_narrow() {
                narrow_check(w, quotient_register);
            }
            if form.operation == Op::Remainder {
                w.push(enc::msub(result_register, scratch, right, left));
            }
        }
        Op::ShiftLeft | Op::ShiftRight => {
            w.push(enc::cmp_imm(true, right, c.bits()));
            skip_trap(w, enc::LO);
            if form.operation == Op::ShiftRight {
                w.push(enc::rrr(
                    if c.is_signed() {
                        0x9ac0_2800
                    } else {
                        0x9ac0_2400
                    },
                    result_register,
                    left,
                    right,
                ));
                return;
            }
            w.push(enc::rrr(0x9ac0_2000, result_register, left, right));
            if c.is_narrow() {
                narrow_check(w, result_register);
            } else {
                // Shift back right and compare against `left` to trap whenever
                // any significant bit (or sign bit, for signed) was shifted out.
                w.extend_slice(&[
                    enc::rrr(
                        if c.is_signed() {
                            0x9ac0_2800
                        } else {
                            0x9ac0_2400
                        },
                        scratch,
                        result_register,
                        right,
                    ),
                    enc::cmp_reg(scratch, left),
                ]);
                skip_trap(w, enc::EQ);
            }
        }
        Op::Add | Op::Subtract | Op::Convert { .. } => unreachable!(),
    }
}
