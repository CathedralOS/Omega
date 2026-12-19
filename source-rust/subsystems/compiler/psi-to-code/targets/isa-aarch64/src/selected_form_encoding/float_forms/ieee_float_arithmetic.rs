// Encodes GPR-carried IEEE-754 scalar arithmetic, comparisons, classifications,
// directed rounding, and float/integer conversions using scratch v16..v18.
use super::super::{Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint, enc};
use register_model::RegisterViewId;
use selected_instructions::{
    IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation as Op, IeeeFloatIntegerCarrier as C,
    IeeeFloatRoundingDirection, IeeeFloatToIntegerDomain,
};
use semantic_vocabulary::IeeeFloatComparisonOperation as Rel;
pub(crate) use target_aarch64::form_effects::ieee_float_arithmetic::effects;

// Caller-saved scratch SIMD registers used to stage GPR-carried operands so
// `res` can alias any input GPR without needing early-clobber constraints.
const L: u8 = 16;
const R: u8 = 17;
const M: u8 = 18;

pub(crate) fn footprint(
    form: IeeeFloatArithmeticForm,
    operands: &[RegisterViewId],
) -> Aarch64SelectedFormFootprint {
    let n = form.operand_count();
    Aarch64SelectedFormFootprint {
        register_reads: operands[..n].to_vec(),
        register_writes: operands[n..n + 1].to_vec(),
        writes_nzcv: false,
        encoded: effects(form),
    }
}

const fn f_two(double: bool, op: u32, vd: u8, vn: u8, vm: u8) -> u32 {
    0x1e20_0800
        | ((double as u32) << 22)
        | ((vm as u32) << 16)
        | (op << 12)
        | ((vn as u32) << 5)
        | vd as u32
}

const fn f_one(double: bool, op: u32, vd: u8, vn: u8) -> u32 {
    0x1e20_4000 | ((double as u32) << 22) | (op << 15) | ((vn as u32) << 5) | vd as u32
}

const fn fmadd(double: bool, vd: u8, vn: u8, vm: u8, va: u8) -> u32 {
    0x1f00_0000
        | ((double as u32) << 22)
        | ((vm as u32) << 16)
        | ((va as u32) << 10)
        | ((vn as u32) << 5)
        | vd as u32
}

const fn f_cmp(equal: bool, double: bool, vd: u8, vn: u8, vm: u8) -> u32 {
    (if equal { 0x5e20_e400 } else { 0x7ea0_e400 })
        | ((double as u32) << 22)
        | ((vm as u32) << 16)
        | ((vn as u32) << 5)
        | vd as u32
}

const fn f_cmge(double: bool, vd: u8, vn: u8, vm: u8) -> u32 {
    0x7e20_e400 | ((double as u32) << 22) | ((vm as u32) << 16) | ((vn as u32) << 5) | vd as u32
}

const fn ror_self(wide: bool, rd: u8, shift: u8) -> u32 {
    (if wide { 0x93c0_0000 } else { 0x1380_0000 })
        | ((rd as u32) << 16)
        | ((shift as u32) << 10)
        | ((rd as u32) << 5)
        | rd as u32
}

const fn i_to_f(wide: bool, double: bool, unsigned: bool, vd: u8, rn: u8) -> u32 {
    0x1e22_0000
        | ((wide as u32) << 31)
        | ((double as u32) << 22)
        | ((unsigned as u32) << 16)
        | ((rn as u32) << 5)
        | vd as u32
}

const fn f_to_i(wide: bool, double: bool, unsigned: bool, rd: u8, vn: u8) -> u32 {
    0x1e38_0000
        | ((wide as u32) << 31)
        | ((double as u32) << 22)
        | ((unsigned as u32) << 16)
        | ((vn as u32) << 5)
        | rd as u32
}

fn materialize_top_down(words: &mut enc::WordBuf<32>, bits: u64, rd: u8) {
    words.push(enc::movz(rd, (bits >> 48) as u16, 3));
    for shift in (0..3_u8).rev() {
        let imm = (bits >> (16 * u32::from(shift))) as u16;
        if imm != 0 {
            words.push(enc::movk(rd, imm, shift));
        }
    }
}

// Promotes f32 to f64 so both formats share one exclusive range check
// (`lower < x < upper` via `fcmgt`, which also rejects NaNs into `brk #0`).
fn append_trapping_truncation(w: &mut enc::WordBuf<32>, double: bool, target: C, src: u8, res: u8) {
    w.push(enc::fmov_to_v(double, L, src));
    if !double {
        w.push(f_one(false, 0b00_0101, L, L));
    }
    let mag = u32::from(target.bits()) - u32::from(target.is_signed());
    let upper = u64::from(1023 + mag) << 52;
    let lower = if target.is_signed() {
        (1_u64 << 63) | upper | if mag <= 52 { 1_u64 << (52 - mag) } else { 1 }
    } else {
        (-1.0_f64).to_bits()
    };
    for (bound, left, right) in [(lower, L, R), (upper, R, L)] {
        materialize_top_down(w, bound, res);
        w.extend_slice(&[
            enc::fmov_to_v(true, R, res),
            f_cmp(false, true, M, left, right),
            enc::fmov_to_g(true, res, M),
            enc::cbnz(res, 2),
            enc::BRK_0,
        ]);
    }
    w.push(f_to_i(
        target.bits() == 64,
        true,
        !target.is_signed(),
        res,
        L,
    ));
    if target.is_signed() && target.bits() <= 32 {
        w.push(enc::sbfm(true, res, res, 0, 31));
    }
}

// Clamps in f64 with FMAX (0b0100) and FMIN (0b0101) to exact narrow integer
// bounds before converting to a 32-bit integer register.
fn append_narrow_truncation(w: &mut enc::WordBuf<32>, double: bool, target: C, src: u8, res: u8) {
    w.push(enc::fmov_to_v(double, L, src));
    if !double {
        w.push(f_one(false, 0b00_0101, L, L));
    }
    let (min_b, max_b) = match target {
        C::I8 => (0xc060_0000_0000_0000_u64, 0x405f_c000_0000_0000_u64),
        C::I16 => (0xc0e0_0000_0000_0000, 0x40df_ffc0_0000_0000),
        C::U8 => (0, 0x406f_e000_0000_0000),
        C::U16 => (0, 0x40ef_ffe0_0000_0000),
        C::I32 | C::I64 | C::U32 | C::U64 => (0, 0),
    };
    for (bound, op) in [(min_b, 0b0100), (max_b, 0b0101)] {
        materialize_top_down(w, bound, res);
        w.extend_slice(&[enc::fmov_to_v(true, R, res), f_two(true, op, L, L, R)]);
    }
    w.push(f_to_i(false, true, !target.is_signed(), res, L));
    if target.is_signed() {
        w.push(enc::sbfm(true, res, res, 0, 31));
    }
}

// Emits compact, NZCV-preserving AArch64 predicate sequences directly on the
// IEEE-754 representation instead of running the 20-word full classifier.
fn append_predicate_words(w: &mut enc::WordBuf<32>, form: IeeeFloatArithmeticForm, regs: &[u8]) {
    let double = !form.is_binary32();
    let (src, res) = (regs[0], regs[1]);
    let (exp_first, exp_w, exp_max, mag_w, frac_w) = if double {
        (52_u8, 11_u8, 2047_u16, 63_u8, 52_u8)
    } else {
        (23, 8, 255, 31, 23)
    };
    let add_op = if double { 0x9100_0000 } else { 0x1100_0000 };
    let sub_op = if double { 0xd100_0000 } else { 0x5100_0000 };
    match form.operation {
        Op::IsNan => {
            // `fcmeq v, v, v` yields all-ones for every non-NaN and 0 for NaN;
            // adding 1 wraps all-ones to 0 and maps 0 to 1 without clobbering NZCV.
            w.extend_slice(&[
                enc::fmov_to_v(double, L, src),
                f_cmp(true, double, L, L, L),
                enc::fmov_to_g(double, res, L),
                enc::rri12(add_op, res, res, 1),
            ]);
        }
        Op::IsFinite => {
            w.extend_slice(&[
                enc::ubfm(double, res, src, exp_first, exp_first + exp_w - 1),
                enc::rri12(sub_op, res, res, exp_max),
                enc::cbz(res, 2),
                enc::movz(res, 1, 0),
            ]);
        }
        Op::IsNormal => {
            w.extend_slice(&[
                enc::ubfm(double, res, src, exp_first, exp_first + exp_w - 1),
                enc::cbz(res, 4),
                enc::rri12(sub_op, res, res, exp_max),
                enc::cbz(res, 2),
                enc::movz(res, 1, 0),
            ]);
        }
        Op::IsInfinite => {
            // Clearing the sign bit and rotating right by `frac_w` places `exp` in
            // the low bits and `frac` in the high bits; `sub #exp_max` is zero iff
            // `exp == exp_max && frac == 0`.
            w.extend_slice(&[
                enc::ubfm(double, res, src, 0, mag_w - 1),
                ror_self(double, res, frac_w),
                enc::rri12(sub_op, res, res, exp_max),
                enc::cbz(res, 3),
                enc::movz(res, 0, 0),
                enc::b(2),
                enc::movz(res, 1, 0),
            ]);
        }
        Op::IsSubnormal => {
            w.extend_slice(&[
                enc::ubfm(double, res, src, 0, mag_w - 1),
                enc::cbz(res, 6),
                enc::ubfm(double, res, res, frac_w, mag_w - 1),
                enc::cbz(res, 3),
                enc::movz(res, 0, 0),
                enc::b(2),
                enc::movz(res, 1, 0),
            ]);
        }
        Op::DirectedBinary { .. }
        | Op::DirectedSquareRoot { .. }
        | Op::DirectedFusedMultiplyAdd { .. }
        | Op::Add
        | Op::Subtract
        | Op::Multiply
        | Op::Divide
        | Op::Minimum
        | Op::Maximum
        | Op::Negate
        | Op::SquareRoot
        | Op::ConvertFormat
        | Op::FromInteger(_)
        | Op::TruncateToInteger { .. }
        | Op::MultiplyThenAdd
        | Op::FusedMultiplyAdd
        | Op::Classify
        | Op::Compare(_) => unreachable!("predicate operation"),
    }
}

fn append_classify_words(w: &mut enc::WordBuf<32>, form: IeeeFloatArithmeticForm, regs: &[u8]) {
    let double = !form.is_binary32();
    let res = regs[1];
    let restore = enc::fmov_to_g(true, res, L);
    let output = |cls: u16| enc::movz(res, cls, 0);
    let (exp_first, exp_w, exp_max, mag_w, frac_w) = if double {
        (52_u8, 11_u8, 2047_u16, 63_u8, 52_u8)
    } else {
        (23, 8, 255, 31, 23)
    };
    // Static layout: sub=7, zero=12, nonfin=14, inf=19, end=20, done=28.
    w.extend_slice(&[
        enc::fmov_to_v(double, L, regs[0]),
        enc::ubfm(true, res, regs[0], exp_first, exp_first + exp_w - 1),
        enc::cbz(res, 5), // 2 -> sub (7)
        enc::rri12(0xd100_0000, res, res, exp_max),
        enc::cbz(res, 10), // 4 -> nonfin (14)
        output(2),
        enc::b(14), // 6 -> end (20)
        // sub (7):
        restore,
        enc::ubfm(true, res, res, 0, mag_w - 1),
        enc::cbz(res, 3), // 9 -> zero (12)
        output(3),
        enc::b(9), // 11 -> end (20)
        // zero (12):
        output(4),
        enc::b(7), // 13 -> end (20)
        // nonfin (14):
        restore,
        enc::ubfm(true, res, res, 0, frac_w - 1),
        enc::cbz(res, 3), // 16 -> inf (19)
        output(0),
        enc::b(2), // 18 -> end (20)
        // inf (19):
        output(1),
        // Sign bit tagging (skipped for NaN = class 0).
        enc::cbz(res, 8), // 20 -> done (28)
        enc::fmov_to_v(true, R, res),
        restore,
        enc::ubfm(true, res, res, if double { 63 } else { 31 }, 63),
        enc::ubfm(true, res, res, 32, 31),
        enc::fmov_to_v(true, L, res),
        enc::rrr(0x0ea0_1c00, L, L, R),
        restore,
    ]);
}

// Saves FPCR into scratch `M`, sets RMode bits [23:22] for the single op, and
// restores FPCR so surrounding code continues with default rounding.
fn append_directed_wrap(
    w: &mut enc::WordBuf<32>,
    rounding: IeeeFloatRoundingDirection,
    double: bool,
    res: u8,
    op_word: u32,
) {
    let mode: u16 = match rounding.ordinal() {
        0 => 3,
        1 => 1,
        2 => 2,
        _ => unreachable!(),
    };
    w.extend_slice(&[
        0xd53b_4400 | u32::from(res),
        enc::rr(0x9eaf_0000, M, res),
        enc::movz(res, mode << 6, 1),
        0xd51b_4400 | u32::from(res),
        op_word,
        enc::rr(0x9eae_0000, res, M),
        0xd51b_4400 | u32::from(res),
        enc::fmov_to_g(double, res, L),
    ]);
}

pub(crate) fn encode(form: IeeeFloatArithmeticForm, regs: &[u8]) -> Result<Vec<u8>, Error> {
    let n = form.operand_count();
    if regs.len() != n + 1 {
        return Err(Error::OperandCountMismatch);
    }
    if regs.iter().any(|r| *r > 30) {
        return Err(Error::EncodedFormMismatch);
    }
    let double = !form.is_binary32();
    let res = regs[n];
    let mut w = enc::WordBuf::<32>::new();
    match form.operation {
        Op::DirectedBinary {
            operation,
            rounding,
        } => {
            let op = [2, 3, 0, 1][usize::from(operation.ordinal())];
            w.extend_slice(&[
                enc::fmov_to_v(double, L, regs[0]),
                enc::fmov_to_v(double, R, regs[1]),
            ]);
            append_directed_wrap(&mut w, rounding, double, res, f_two(double, op, L, L, R));
        }
        Op::DirectedSquareRoot { rounding } => {
            w.push(enc::fmov_to_v(double, L, regs[0]));
            append_directed_wrap(
                &mut w,
                rounding,
                double,
                res,
                f_one(double, 0b00_0011, L, L),
            );
        }
        Op::IsNan | Op::IsInfinite | Op::IsFinite | Op::IsNormal | Op::IsSubnormal => {
            append_predicate_words(&mut w, form, regs)
        }
        Op::Classify => append_classify_words(&mut w, form, regs),
        Op::Compare(cmp) => {
            let cmp_word = match cmp {
                Rel::Equal | Rel::NotEqual => f_cmp(true, double, M, L, R),
                Rel::Less => f_cmp(false, double, M, R, L),
                Rel::Greater => f_cmp(false, double, M, L, R),
                Rel::LessOrEqual => f_cmge(double, M, R, L),
                Rel::GreaterOrEqual => f_cmge(double, M, L, R),
            };
            let finish = if cmp == Rel::NotEqual {
                enc::rri12(if double { 0x9100_0000 } else { 0x1100_0000 }, res, res, 1)
            } else {
                enc::ubfm(true, res, res, 0, 0)
            };
            w.extend_slice(&[
                enc::fmov_to_v(double, L, regs[0]),
                enc::fmov_to_v(double, R, regs[1]),
                cmp_word,
                enc::fmov_to_g(double, res, M),
                finish,
            ]);
        }
        Op::FusedMultiplyAdd | Op::DirectedFusedMultiplyAdd { .. } => {
            w.extend_slice(&[
                enc::fmov_to_v(double, L, regs[0]),
                enc::fmov_to_v(double, R, regs[1]),
                enc::fmov_to_v(double, M, regs[2]),
            ]);
            let fused = fmadd(double, L, L, R, M);
            if let Some(rounding) = form.operation.rounding_direction() {
                append_directed_wrap(&mut w, rounding, double, res, fused);
            } else {
                w.extend_slice(&[fused, enc::fmov_to_g(double, res, L)]);
            }
        }
        Op::MultiplyThenAdd => w.extend_slice(&[
            enc::fmov_to_v(double, L, regs[0]),
            enc::fmov_to_v(double, R, regs[1]),
            f_two(double, 0b0000, L, L, R),
            enc::fmov_to_v(double, R, regs[2]),
            f_two(double, 0b0010, L, L, R),
            enc::fmov_to_g(double, res, L),
        ]),
        Op::Minimum | Op::Maximum => {
            // Uses `fcmgt` + `bsl` instead of `fmin`/`fmax` so NaN and
            // +0.0/-0.0 tie-breaking selects the right operand deterministically.
            let (a, b) = if form.operation == Op::Minimum {
                (R, L)
            } else {
                (L, R)
            };
            w.extend_slice(&[
                enc::fmov_to_v(double, L, regs[0]),
                enc::fmov_to_v(double, R, regs[1]),
                f_cmp(false, double, M, a, b),
                enc::rrr(0x2e60_1c00, M, L, R),
                enc::fmov_to_g(double, res, M),
            ]);
        }
        Op::Negate | Op::SquareRoot => w.extend_slice(&[
            enc::fmov_to_v(double, L, regs[0]),
            f_one(
                double,
                if form.operation == Op::Negate {
                    0b00_0010
                } else {
                    0b00_0011
                },
                L,
                L,
            ),
            enc::fmov_to_g(double, res, L),
        ]),
        Op::ConvertFormat => w.extend_slice(&[
            enc::fmov_to_v(!double, L, regs[0]),
            f_one(!double, if double { 0b00_0101 } else { 0b00_0100 }, L, L),
            enc::fmov_to_g(double, res, L),
        ]),
        Op::TruncateToInteger {
            target,
            domain: IeeeFloatToIntegerDomain::Trapping,
        } => append_trapping_truncation(&mut w, double, target, regs[0], res),
        Op::TruncateToInteger { target, .. } if target.bits() < 32 => {
            append_narrow_truncation(&mut w, double, target, regs[0], res);
        }
        Op::FromInteger(src) if src.bits() < 32 => w.extend_slice(&[
            if src.is_signed() {
                enc::sbfm(
                    false,
                    res,
                    regs[0],
                    0,
                    if src.bits() == 16 { 15 } else { 7 },
                )
            } else {
                enc::ubfm(
                    false,
                    res,
                    regs[0],
                    0,
                    if src.bits() == 16 { 15 } else { 7 },
                )
            },
            i_to_f(false, double, !src.is_signed(), L, res),
            enc::fmov_to_g(double, res, L),
        ]),
        Op::TruncateToInteger { target, .. } => {
            w.extend_slice(&[
                enc::fmov_to_v(double, L, regs[0]),
                f_to_i(target.bits() == 64, double, !target.is_signed(), res, L),
            ]);
            if target.is_signed() && target.bits() == 32 {
                w.push(enc::sbfm(true, res, res, 0, 31));
            }
        }
        Op::FromInteger(src) => w.extend_slice(&[
            i_to_f(src.bits() == 64, double, !src.is_signed(), L, regs[0]),
            enc::fmov_to_g(double, res, L),
        ]),
        op @ Op::Add | op @ Op::Subtract | op @ Op::Multiply | op @ Op::Divide => {
            let code = match op {
                Op::Multiply => 0b0000,
                Op::Divide => 0b0001,
                Op::Add => 0b0010,
                Op::Subtract => 0b0011,
                Op::DirectedBinary { .. }
                | Op::DirectedSquareRoot { .. }
                | Op::DirectedFusedMultiplyAdd { .. }
                | Op::Minimum
                | Op::Maximum
                | Op::Negate
                | Op::SquareRoot
                | Op::ConvertFormat
                | Op::FromInteger(_)
                | Op::TruncateToInteger { .. }
                | Op::MultiplyThenAdd
                | Op::FusedMultiplyAdd
                | Op::IsNan
                | Op::IsInfinite
                | Op::IsFinite
                | Op::IsNormal
                | Op::IsSubnormal
                | Op::Classify
                | Op::Compare(_) => unreachable!("two-source float arithmetic"),
            };
            w.extend_slice(&[
                enc::fmov_to_v(double, L, regs[0]),
                enc::fmov_to_v(double, R, regs[1]),
                f_two(double, code, L, L, R),
                enc::fmov_to_g(double, res, L),
            ]);
        }
    }
    Ok(w.into_bytes())
}
