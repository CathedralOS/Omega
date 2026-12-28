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
    let input_count = form.operand_count();
    Aarch64SelectedFormFootprint {
        register_reads: operands[..input_count].to_vec(),
        register_writes: operands[input_count..input_count + 1].to_vec(),
        writes_nzcv: false,
        encoded: effects(form),
    }
}

const fn f_two(double: bool, opcode: u32, vd: u8, vn: u8, vm: u8) -> u32 {
    0x1e20_0800
        | ((double as u32) << 22)
        | ((vm as u32) << 16)
        | (opcode << 12)
        | ((vn as u32) << 5)
        | vd as u32
}

const fn f_one(double: bool, opcode: u32, vd: u8, vn: u8) -> u32 {
    0x1e20_4000 | ((double as u32) << 22) | (opcode << 15) | ((vn as u32) << 5) | vd as u32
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
fn append_trapping_truncation(
    words: &mut enc::WordBuf<32>,
    double: bool,
    target: C,
    source: u8,
    result_register: u8,
) {
    words.push(enc::fmov_to_v(double, L, source));
    if !double {
        words.push(f_one(false, 0b00_0101, L, L));
    }
    let mag = u32::from(target.bits()) - u32::from(target.is_signed());
    let upper = u64::from(1023 + mag) << 52;
    let lower = if target.is_signed() {
        (1_u64 << 63) | upper | if mag <= 52 { 1_u64 << (52 - mag) } else { 1 }
    } else {
        (-1.0_f64).to_bits()
    };
    for (bound, left, right) in [(lower, L, R), (upper, R, L)] {
        materialize_top_down(words, bound, result_register);
        words.extend_slice(&[
            enc::fmov_to_v(true, R, result_register),
            f_cmp(false, true, M, left, right),
            enc::fmov_to_g(true, result_register, M),
            enc::cbnz(result_register, 2),
            enc::BRK_0,
        ]);
    }
    words.push(f_to_i(
        target.bits() == 64,
        true,
        !target.is_signed(),
        result_register,
        L,
    ));
    if target.is_signed() && target.bits() <= 32 {
        words.push(enc::sbfm(true, result_register, result_register, 0, 31));
    }
}

// Clamps in f64 with FMAX (0b0100) and FMIN (0b0101) to exact narrow integer
// bounds before converting to a 32-bit integer register.
fn append_narrow_truncation(
    words: &mut enc::WordBuf<32>,
    double: bool,
    target: C,
    source: u8,
    result_register: u8,
) {
    words.push(enc::fmov_to_v(double, L, source));
    if !double {
        words.push(f_one(false, 0b00_0101, L, L));
    }
    let (min_b, max_b) = match target {
        C::I8 => (0xc060_0000_0000_0000_u64, 0x405f_c000_0000_0000_u64),
        C::I16 => (0xc0e0_0000_0000_0000, 0x40df_ffc0_0000_0000),
        C::U8 => (0, 0x406f_e000_0000_0000),
        C::U16 => (0, 0x40ef_ffe0_0000_0000),
        C::I32 | C::I64 | C::U32 | C::U64 => (0, 0),
    };
    for (bound, opcode) in [(min_b, 0b0100), (max_b, 0b0101)] {
        materialize_top_down(words, bound, result_register);
        words.extend_slice(&[
            enc::fmov_to_v(true, R, result_register),
            f_two(true, opcode, L, L, R),
        ]);
    }
    words.push(f_to_i(false, true, !target.is_signed(), result_register, L));
    if target.is_signed() {
        words.push(enc::sbfm(true, result_register, result_register, 0, 31));
    }
}

// Emits compact, NZCV-preserving AArch64 predicate sequences directly on the
// IEEE-754 representation instead of running the 20-word full classifier.
fn append_predicate_words(
    words: &mut enc::WordBuf<32>,
    form: IeeeFloatArithmeticForm,
    registers: &[u8],
) {
    let double = !form.is_binary32();
    let (source, result_register) = (registers[0], registers[1]);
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
            words.extend_slice(&[
                enc::fmov_to_v(double, L, source),
                f_cmp(true, double, L, L, L),
                enc::fmov_to_g(double, result_register, L),
                enc::rri12(add_op, result_register, result_register, 1),
            ]);
        }
        Op::IsFinite => {
            words.extend_slice(&[
                enc::ubfm(
                    double,
                    result_register,
                    source,
                    exp_first,
                    exp_first + exp_w - 1,
                ),
                enc::rri12(sub_op, result_register, result_register, exp_max),
                enc::cbz(result_register, 2),
                enc::movz(result_register, 1, 0),
            ]);
        }
        Op::IsNormal => {
            words.extend_slice(&[
                enc::ubfm(
                    double,
                    result_register,
                    source,
                    exp_first,
                    exp_first + exp_w - 1,
                ),
                enc::cbz(result_register, 4),
                enc::rri12(sub_op, result_register, result_register, exp_max),
                enc::cbz(result_register, 2),
                enc::movz(result_register, 1, 0),
            ]);
        }
        Op::IsInfinite => {
            // Clearing the sign bit and rotating right by `frac_w` places `exp` in
            // the low bits and `frac` in the high bits; `sub #exp_max` is zero iff
            // `exp == exp_max && frac == 0`.
            words.extend_slice(&[
                enc::ubfm(double, result_register, source, 0, mag_w - 1),
                ror_self(double, result_register, frac_w),
                enc::rri12(sub_op, result_register, result_register, exp_max),
                enc::cbz(result_register, 3),
                enc::movz(result_register, 0, 0),
                enc::b(2),
                enc::movz(result_register, 1, 0),
            ]);
        }
        Op::IsSubnormal => {
            words.extend_slice(&[
                enc::ubfm(double, result_register, source, 0, mag_w - 1),
                enc::cbz(result_register, 6),
                enc::ubfm(double, result_register, result_register, frac_w, mag_w - 1),
                enc::cbz(result_register, 3),
                enc::movz(result_register, 0, 0),
                enc::b(2),
                enc::movz(result_register, 1, 0),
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

fn append_classify_words(
    words: &mut enc::WordBuf<32>,
    form: IeeeFloatArithmeticForm,
    registers: &[u8],
) {
    let double = !form.is_binary32();
    let result_register = registers[1];
    let restore = enc::fmov_to_g(true, result_register, L);
    let output = |cls: u16| enc::movz(result_register, cls, 0);
    let (exp_first, exp_w, exp_max, mag_w, frac_w) = if double {
        (52_u8, 11_u8, 2047_u16, 63_u8, 52_u8)
    } else {
        (23, 8, 255, 31, 23)
    };
    // Static layout: sub=7, zero=12, nonfin=14, inf=19, end=20, done=28.
    words.extend_slice(&[
        enc::fmov_to_v(double, L, registers[0]),
        enc::ubfm(
            true,
            result_register,
            registers[0],
            exp_first,
            exp_first + exp_w - 1,
        ),
        enc::cbz(result_register, 5), // 2 -> sub (7)
        enc::rri12(0xd100_0000, result_register, result_register, exp_max),
        enc::cbz(result_register, 10), // 4 -> nonfin (14)
        output(2),
        enc::b(14), // 6 -> end (20)
        // sub (7):
        restore,
        enc::ubfm(true, result_register, result_register, 0, mag_w - 1),
        enc::cbz(result_register, 3), // 9 -> zero (12)
        output(3),
        enc::b(9), // 11 -> end (20)
        // zero (12):
        output(4),
        enc::b(7), // 13 -> end (20)
        // nonfin (14):
        restore,
        enc::ubfm(true, result_register, result_register, 0, frac_w - 1),
        enc::cbz(result_register, 3), // 16 -> inf (19)
        output(0),
        enc::b(2), // 18 -> end (20)
        // inf (19):
        output(1),
        // Sign bit tagging (skipped for NaN = class 0).
        enc::cbz(result_register, 8), // 20 -> done (28)
        enc::fmov_to_v(true, R, result_register),
        restore,
        enc::ubfm(
            true,
            result_register,
            result_register,
            if double { 63 } else { 31 },
            63,
        ),
        enc::ubfm(true, result_register, result_register, 32, 31),
        enc::fmov_to_v(true, L, result_register),
        enc::rrr(0x0ea0_1c00, L, L, R),
        restore,
    ]);
}

// Saves FPCR into scratch `M`, sets RMode bits [23:22] for the single op, and
// restores FPCR so surrounding code continues with default rounding.
fn append_directed_wrap(
    words: &mut enc::WordBuf<32>,
    rounding: IeeeFloatRoundingDirection,
    double: bool,
    result_register: u8,
    op_word: u32,
) {
    let mode: u16 = match rounding.ordinal() {
        0 => 3,
        1 => 1,
        2 => 2,
        _ => unreachable!(),
    };
    words.extend_slice(&[
        0xd53b_4400 | u32::from(result_register),
        enc::rr(0x9eaf_0000, M, result_register),
        enc::movz(result_register, mode << 6, 1),
        0xd51b_4400 | u32::from(result_register),
        op_word,
        enc::rr(0x9eae_0000, result_register, M),
        0xd51b_4400 | u32::from(result_register),
        enc::fmov_to_g(double, result_register, L),
    ]);
}

pub(crate) fn encode(form: IeeeFloatArithmeticForm, registers: &[u8]) -> Result<Vec<u8>, Error> {
    let input_count = form.operand_count();
    if registers.len() != input_count + 1 {
        return Err(Error::OperandCountMismatch);
    }
    if registers.iter().any(|register| *register > 30) {
        return Err(Error::EncodedFormMismatch);
    }
    let double = !form.is_binary32();
    let result_register = registers[input_count];
    let mut words = enc::WordBuf::<32>::new();
    match form.operation {
        Op::DirectedBinary {
            operation,
            rounding,
        } => {
            let opcode = [2, 3, 0, 1][usize::from(operation.ordinal())];
            words.extend_slice(&[
                enc::fmov_to_v(double, L, registers[0]),
                enc::fmov_to_v(double, R, registers[1]),
            ]);
            append_directed_wrap(
                &mut words,
                rounding,
                double,
                result_register,
                f_two(double, opcode, L, L, R),
            );
        }
        Op::DirectedSquareRoot { rounding } => {
            words.push(enc::fmov_to_v(double, L, registers[0]));
            append_directed_wrap(
                &mut words,
                rounding,
                double,
                result_register,
                f_one(double, 0b00_0011, L, L),
            );
        }
        Op::IsNan | Op::IsInfinite | Op::IsFinite | Op::IsNormal | Op::IsSubnormal => {
            append_predicate_words(&mut words, form, registers)
        }
        Op::Classify => append_classify_words(&mut words, form, registers),
        Op::Compare(cmp) => {
            let cmp_word = match cmp {
                Rel::Equal | Rel::NotEqual => f_cmp(true, double, M, L, R),
                Rel::Less => f_cmp(false, double, M, R, L),
                Rel::Greater => f_cmp(false, double, M, L, R),
                Rel::LessOrEqual => f_cmge(double, M, R, L),
                Rel::GreaterOrEqual => f_cmge(double, M, L, R),
            };
            let finish = if cmp == Rel::NotEqual {
                enc::rri12(
                    if double { 0x9100_0000 } else { 0x1100_0000 },
                    result_register,
                    result_register,
                    1,
                )
            } else {
                enc::ubfm(true, result_register, result_register, 0, 0)
            };
            words.extend_slice(&[
                enc::fmov_to_v(double, L, registers[0]),
                enc::fmov_to_v(double, R, registers[1]),
                cmp_word,
                enc::fmov_to_g(double, result_register, M),
                finish,
            ]);
        }
        Op::FusedMultiplyAdd | Op::DirectedFusedMultiplyAdd { .. } => {
            words.extend_slice(&[
                enc::fmov_to_v(double, L, registers[0]),
                enc::fmov_to_v(double, R, registers[1]),
                enc::fmov_to_v(double, M, registers[2]),
            ]);
            let fused = fmadd(double, L, L, R, M);
            if let Some(rounding) = form.operation.rounding_direction() {
                append_directed_wrap(&mut words, rounding, double, result_register, fused);
            } else {
                words.extend_slice(&[fused, enc::fmov_to_g(double, result_register, L)]);
            }
        }
        Op::MultiplyThenAdd => words.extend_slice(&[
            enc::fmov_to_v(double, L, registers[0]),
            enc::fmov_to_v(double, R, registers[1]),
            f_two(double, 0b0000, L, L, R),
            enc::fmov_to_v(double, R, registers[2]),
            f_two(double, 0b0010, L, L, R),
            enc::fmov_to_g(double, result_register, L),
        ]),
        Op::Minimum | Op::Maximum => {
            // Uses `fcmgt` + `bsl` instead of `fmin`/`fmax` so NaN and
            // +0.0/-0.0 tie-breaking selects the right operand deterministically.
            let (first, second) = if form.operation == Op::Minimum {
                (R, L)
            } else {
                (L, R)
            };
            words.extend_slice(&[
                enc::fmov_to_v(double, L, registers[0]),
                enc::fmov_to_v(double, R, registers[1]),
                f_cmp(false, double, M, first, second),
                enc::rrr(0x2e60_1c00, M, L, R),
                enc::fmov_to_g(double, result_register, M),
            ]);
        }
        Op::Negate | Op::SquareRoot => words.extend_slice(&[
            enc::fmov_to_v(double, L, registers[0]),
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
            enc::fmov_to_g(double, result_register, L),
        ]),
        Op::ConvertFormat => words.extend_slice(&[
            enc::fmov_to_v(!double, L, registers[0]),
            f_one(!double, if double { 0b00_0101 } else { 0b00_0100 }, L, L),
            enc::fmov_to_g(double, result_register, L),
        ]),
        Op::TruncateToInteger {
            target,
            domain: IeeeFloatToIntegerDomain::Trapping,
        } => append_trapping_truncation(&mut words, double, target, registers[0], result_register),
        Op::TruncateToInteger { target, .. } if target.bits() < 32 => {
            append_narrow_truncation(&mut words, double, target, registers[0], result_register);
        }
        Op::FromInteger(source) if source.bits() < 32 => words.extend_slice(&[
            if source.is_signed() {
                enc::sbfm(
                    false,
                    result_register,
                    registers[0],
                    0,
                    if source.bits() == 16 { 15 } else { 7 },
                )
            } else {
                enc::ubfm(
                    false,
                    result_register,
                    registers[0],
                    0,
                    if source.bits() == 16 { 15 } else { 7 },
                )
            },
            i_to_f(false, double, !source.is_signed(), L, result_register),
            enc::fmov_to_g(double, result_register, L),
        ]),
        Op::TruncateToInteger { target, .. } => {
            words.extend_slice(&[
                enc::fmov_to_v(double, L, registers[0]),
                f_to_i(
                    target.bits() == 64,
                    double,
                    !target.is_signed(),
                    result_register,
                    L,
                ),
            ]);
            if target.is_signed() && target.bits() == 32 {
                words.push(enc::sbfm(true, result_register, result_register, 0, 31));
            }
        }
        Op::FromInteger(source) => words.extend_slice(&[
            i_to_f(
                source.bits() == 64,
                double,
                !source.is_signed(),
                L,
                registers[0],
            ),
            enc::fmov_to_g(double, result_register, L),
        ]),
        operation @ Op::Add
        | operation @ Op::Subtract
        | operation @ Op::Multiply
        | operation @ Op::Divide => {
            let code = match operation {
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
            words.extend_slice(&[
                enc::fmov_to_v(double, L, registers[0]),
                enc::fmov_to_v(double, R, registers[1]),
                f_two(double, code, L, L, R),
                enc::fmov_to_g(double, result_register, L),
            ]);
        }
    }
    Ok(words.into_bytes())
}
