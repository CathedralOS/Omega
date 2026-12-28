use semantic_vocabulary::IeeeFloatFormat;
use target_vocabulary::{IeeeFloatIntegerCarrier, IeeeFloatToIntegerDomain};

use super::super::{
    AUXILIARY, Instruction, RIGHT_SCRATCH, Register, SCRATCH, Selector, TEMP1, TEMP2, TEMP3, TEMP4,
    TEMP5, TEMP6, TEMP7, Value, ValueId,
};
use super::FLOAT_OUT;

impl Selector<'_> {
    pub(super) fn emit_convert_format(
        &mut self,
        destination: ValueId,
        target_format: IeeeFloatFormat,
        argument: ValueId,
    ) {
        match target_format {
            // Widen `f32 -> f64`.
            IeeeFloatFormat::Binary64 => {
                self.emit_split_ieee_float(
                    Value(argument),
                    IeeeFloatFormat::Binary32,
                    TEMP1,
                    TEMP2,
                    None,
                );
                let is_zero = self.label();
                let is_subnormal = self.label();
                let is_normal = self.label();
                let is_inf = self.label();
                let quiet_nan = self.label();
                let build_nan = self.label();
                let apply_sign = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(TEMP2, is_zero),
                    Instruction::Imm(SCRATCH, 0x0080_0000u64),
                    Instruction::JumpLess(TEMP2, SCRATCH, is_subnormal),
                    Instruction::Imm(SCRATCH, 0x7f80_0000u64),
                    Instruction::JumpLess(TEMP2, SCRATCH, is_normal),
                    Instruction::JumpEqual(TEMP2, SCRATCH, is_inf),
                    // NaN: quiet sNaN payloads and widen fraction by 29 bits.
                    Instruction::Mov(TEMP4, TEMP2),
                    Instruction::Sub(TEMP4, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 0x0040_0000u64),
                    Instruction::JumpLess(TEMP4, RIGHT_SCRATCH, quiet_nan),
                    Instruction::Jump(build_nan),
                    Instruction::Label(quiet_nan),
                    Instruction::Add(TEMP4, RIGHT_SCRATCH),
                    Instruction::Label(build_nan),
                    Instruction::Imm(SCRATCH, 1u64 << 29),
                    Instruction::Mul(TEMP4, SCRATCH),
                    Instruction::Imm(TEMP5, 0x7ff0_0000_0000_0000u64),
                    Instruction::Add(TEMP5, TEMP4),
                    Instruction::Jump(apply_sign),
                    Instruction::Label(is_inf),
                    Instruction::Imm(TEMP5, 0x7ff0_0000_0000_0000u64),
                    Instruction::Jump(apply_sign),
                    Instruction::Label(is_zero),
                    Instruction::Imm(TEMP5, 0),
                    Instruction::Jump(apply_sign),
                    Instruction::Label(is_normal),
                    Instruction::Mov(TEMP5, TEMP2),
                    Instruction::Imm(SCRATCH, 1u64 << 29),
                    Instruction::Mul(TEMP5, SCRATCH),
                    Instruction::Imm(SCRATCH, 896u64 << 52),
                    Instruction::Add(TEMP5, SCRATCH),
                    Instruction::Jump(apply_sign),
                    // Subnormal f32 -> normal f64.
                    Instruction::Label(is_subnormal),
                    Instruction::Imm(TEMP3, 897),
                    Instruction::Mov(TEMP4, TEMP2),
                    Instruction::Imm(AUXILIARY, 0x0080_0000u64),
                ]);
                self.emit_normalize_up(TEMP4, TEMP3, 0x0080_0000u64, None, RIGHT_SCRATCH);
                self.code.extend([
                    Instruction::Sub(TEMP4, AUXILIARY),
                    Instruction::Imm(SCRATCH, 1u64 << 29),
                    Instruction::Mul(TEMP4, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 52),
                    Instruction::Mul(TEMP3, SCRATCH),
                    Instruction::Mov(TEMP5, TEMP3),
                    Instruction::Add(TEMP5, TEMP4),
                    Instruction::Label(apply_sign),
                    Instruction::JumpZero(TEMP1, done),
                    Instruction::Imm(SCRATCH, 1u64 << 63),
                    Instruction::Add(TEMP5, SCRATCH),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), TEMP5),
                ]);
            }
            // Narrow `f64 -> f32` with IEEE 754 round-to-nearest-even.
            IeeeFloatFormat::Binary32 => {
                self.emit_split_ieee_float(
                    Value(argument),
                    IeeeFloatFormat::Binary64,
                    TEMP1,
                    TEMP2,
                    None,
                );
                let is_zero = self.label();
                let is_nonfinite = self.label();
                let is_inf = self.label();
                let quiet_nan = self.label();
                let build_nan = self.label();
                let is_subnormal = self.label();
                let apply_sign = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(TEMP2, is_zero),
                    Instruction::Mov(TEMP3, TEMP2),
                    Instruction::Imm(SCRATCH, 1u64 << 52),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Mov(TEMP4, TEMP2),
                    Instruction::Mod(TEMP4, SCRATCH),
                    Instruction::Imm(SCRATCH, 2047),
                    Instruction::JumpEqual(TEMP3, SCRATCH, is_nonfinite),
                    Instruction::Imm(SCRATCH, 1150),
                    Instruction::JumpLess(SCRATCH, TEMP3, is_inf),
                    Instruction::Imm(SCRATCH, 873),
                    Instruction::JumpLess(TEMP3, SCRATCH, is_zero),
                    Instruction::Imm(SCRATCH, 897),
                    Instruction::JumpLess(TEMP3, SCRATCH, is_subnormal),
                    // Normal f32 (`897 <= exp64 <= 1150`).
                    Instruction::Imm(SCRATCH, 896),
                    Instruction::Sub(TEMP3, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 23),
                    Instruction::Mul(TEMP3, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 29),
                    Instruction::Mov(TEMP5, TEMP4),
                    Instruction::Div(TEMP5, SCRATCH),
                    Instruction::Add(TEMP5, TEMP3),
                    Instruction::Mov(TEMP6, TEMP4),
                    Instruction::Mod(TEMP6, SCRATCH),
                    Instruction::Imm(TEMP7, 1u64 << 28),
                ]);
                self.emit_round_nearest_even(TEMP5, TEMP6, TEMP7);
                self.code.extend([
                    Instruction::Jump(apply_sign),
                    // Subnormal f32 (`873 <= exp64 <= 896`, divisor = 2^(926 - exp64)).
                    Instruction::Label(is_subnormal),
                    Instruction::Imm(SCRATCH, 1u64 << 52),
                    Instruction::Add(TEMP4, SCRATCH),
                    Instruction::Imm(TEMP6, 1u64 << 30),
                    Instruction::Imm(TEMP7, 896),
                    Instruction::Sub(TEMP7, TEMP3),
                ]);
                self.emit_pow2_scale(TEMP6, TEMP7, RIGHT_SCRATCH, 23);
                self.code.extend([
                    Instruction::Mov(TEMP5, TEMP4),
                    Instruction::Div(TEMP5, TEMP6),
                    Instruction::Mod(TEMP4, TEMP6),
                    Instruction::Mov(TEMP7, TEMP6),
                    Instruction::Imm(SCRATCH, 2),
                    Instruction::Div(TEMP7, SCRATCH),
                ]);
                self.emit_round_nearest_even(TEMP5, TEMP4, TEMP7);
                self.code.extend([
                    Instruction::Jump(apply_sign),
                    // Inf / NaN.
                    Instruction::Label(is_nonfinite),
                    Instruction::JumpZero(TEMP4, is_inf),
                    Instruction::Imm(SCRATCH, 1u64 << 29),
                    Instruction::Div(TEMP4, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 0x0040_0000u64),
                    Instruction::JumpLess(TEMP4, RIGHT_SCRATCH, quiet_nan),
                    Instruction::Jump(build_nan),
                    Instruction::Label(quiet_nan),
                    Instruction::Add(TEMP4, RIGHT_SCRATCH),
                    Instruction::Label(build_nan),
                    Instruction::Imm(TEMP5, 0x7f80_0000u64),
                    Instruction::Add(TEMP5, TEMP4),
                    Instruction::Jump(apply_sign),
                    Instruction::Label(is_inf),
                    Instruction::Imm(TEMP5, 0x7f80_0000u64),
                    Instruction::Jump(apply_sign),
                    Instruction::Label(is_zero),
                    Instruction::Imm(TEMP5, 0),
                    Instruction::Label(apply_sign),
                    Instruction::JumpZero(TEMP1, done),
                    Instruction::Imm(SCRATCH, 0x8000_0000u64),
                    Instruction::Add(TEMP5, SCRATCH),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), TEMP5),
                ]);
            }
        }
    }

    pub(super) fn emit_from_integer(
        &mut self,
        destination: ValueId,
        format: IeeeFloatFormat,
        source: IeeeFloatIntegerCarrier,
        argument: ValueId,
    ) {
        self.emit_from_integer_reg(Value(destination), format, source, Value(argument));
    }

    pub(in super::super) fn emit_from_integer_reg(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        source: IeeeFloatIntegerCarrier,
        argument: Register,
    ) {
        let (prec, bias, sign_bit, i64_min_bits) = match format {
            IeeeFloatFormat::Binary32 => (23u32, 127u64, 0x8000_0000u64, 0xdf00_0000u64),
            IeeeFloatFormat::Binary64 => (52u32, 1023u64, 1u64 << 63, 0xc3e0_0000_0000_0000u64),
        };
        let implicit = 1u64 << prec;
        let two_implicit = implicit << 1;

        let is_zero = self.label();
        let have_mag = self.label();
        let exact_path = self.label();
        let apply_sign = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::Mov(TEMP2, argument),
            Instruction::Imm(TEMP1, 0),
            Instruction::JumpZero(TEMP2, is_zero),
        ]);
        if source.is_signed() {
            let is_neg = self.label();
            let is_i64_min = self.label();
            self.code.extend([
                Instruction::Imm(SCRATCH, 0),
                Instruction::JumpLess(TEMP2, SCRATCH, is_neg),
                Instruction::Jump(have_mag),
                Instruction::Label(is_neg),
                Instruction::Imm(RIGHT_SCRATCH, 1u64 << 63),
                Instruction::JumpEqual(TEMP2, RIGHT_SCRATCH, is_i64_min),
                Instruction::Imm(TEMP1, 1),
                Instruction::Sub(SCRATCH, TEMP2),
                Instruction::Mov(TEMP2, SCRATCH),
                Instruction::Jump(have_mag),
                Instruction::Label(is_i64_min),
                Instruction::Imm(FLOAT_OUT, i64_min_bits),
                Instruction::Jump(done),
            ]);
        } else if source.bits() == 64 {
            let u64_high = self.label();
            let shift = 63 - prec;
            let div = 1u64 << shift;
            let half = 1u64 << (shift - 1);
            let base_exp = (bias + 63) << prec;
            self.code.extend([
                Instruction::Imm(SCRATCH, 0),
                Instruction::JumpLess(TEMP2, SCRATCH, u64_high),
                Instruction::Jump(have_mag),
                Instruction::Label(u64_high),
                // `TEMP2 = 2^63 + low63` -> `low63 = TEMP2 + (1 << 63)` in `[0, 2^63 - 1]`.
                Instruction::Imm(SCRATCH, 1u64 << 63),
                Instruction::Add(TEMP2, SCRATCH),
                Instruction::Imm(SCRATCH, div),
                Instruction::Mov(TEMP5, TEMP2),
                Instruction::Div(TEMP5, SCRATCH),
                Instruction::Imm(RIGHT_SCRATCH, base_exp),
                Instruction::Add(TEMP5, RIGHT_SCRATCH),
                Instruction::Mov(TEMP6, TEMP2),
                Instruction::Mod(TEMP6, SCRATCH),
                Instruction::Imm(TEMP7, half),
            ]);
            self.emit_round_nearest_even(TEMP5, TEMP6, TEMP7);
            self.code
                .extend([Instruction::Mov(FLOAT_OUT, TEMP5), Instruction::Jump(done)]);
        }
        // Positive magnitude `1 <= TEMP2 <= 2^63 - 1`, `TEMP1` in `{0, 1}`.
        self.code.extend([
            Instruction::Label(have_mag),
            Instruction::Imm(AUXILIARY, two_implicit),
            Instruction::JumpLess(TEMP2, AUXILIARY, exact_path),
            // `TEMP2 >= 2 * implicit`: shift right and round to nearest even via O(log n) steps.
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Imm(TEMP3, bias + u64::from(prec)),
            Instruction::Imm(TEMP6, 1),
        ]);
        self.emit_normalize_down_with_div(TEMP4, TEMP3, TEMP6, prec, RIGHT_SCRATCH);
        self.code.extend([
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Sub(TEMP4, SCRATCH),
            Instruction::Mul(TEMP3, SCRATCH),
            Instruction::Mov(TEMP5, TEMP3),
            Instruction::Add(TEMP5, TEMP4),
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Mod(TEMP4, TEMP6),
            Instruction::Mov(TEMP7, TEMP6),
            Instruction::Imm(SCRATCH, 2),
            Instruction::Div(TEMP7, SCRATCH),
        ]);
        self.emit_round_nearest_even(TEMP5, TEMP4, TEMP7);
        self.code.extend([
            Instruction::Jump(apply_sign),
            // `1 <= TEMP2 < 2 * implicit`: exact left normalization via O(log n) binary search.
            Instruction::Label(exact_path),
            Instruction::Imm(TEMP3, bias + u64::from(prec)),
            Instruction::Imm(AUXILIARY, implicit),
        ]);
        self.emit_normalize_up(TEMP2, TEMP3, implicit, None, RIGHT_SCRATCH);
        self.code.extend([
            Instruction::Sub(TEMP2, AUXILIARY),
            Instruction::Mul(TEMP3, AUXILIARY),
            Instruction::Mov(TEMP5, TEMP3),
            Instruction::Add(TEMP5, TEMP2),
            Instruction::Label(apply_sign),
            Instruction::Mov(FLOAT_OUT, TEMP5),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(FLOAT_OUT, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(is_zero),
            Instruction::Imm(FLOAT_OUT, 0),
            Instruction::Label(done),
            Instruction::Mov(destination, FLOAT_OUT),
        ]);
    }

    // Scales `value_reg` by `2^count_reg` (`0 <= count_reg < 64`) in O(log n)
    // binary exponentiation steps, consuming `count_reg` and clobbering `tmp_reg`.
    pub(super) fn emit_pow2_scale(
        &mut self,
        value_register: Register,
        count_register: Register,
        temporary_register: Register,
        max_shift: u32,
    ) {
        for shift in [32u32, 16, 8, 4, 2, 1] {
            if shift > max_shift {
                continue;
            }
            let skip = self.label();
            self.code.extend([
                Instruction::Imm(temporary_register, u64::from(shift)),
                Instruction::JumpLess(count_register, temporary_register, skip),
                Instruction::Sub(count_register, temporary_register),
                Instruction::Imm(temporary_register, 1u64 << shift),
                Instruction::Mul(value_register, temporary_register),
                Instruction::Label(skip),
            ]);
        }
    }

    // Normalizes non-zero `sig_reg < target` (where `target = 2^P`) upward by
    // binary search so `sig_reg` reaches `[target, 2 * target)`, decrementing
    // `exp_reg` by the exact shift count. When `min_exp` is `Some(floor)`,
    // stops once `exp_reg == floor`. Clobbers `tmp_reg`.
    pub(super) fn emit_normalize_up(
        &mut self,
        signature_register: Register,
        exp_register: Register,
        target: u64,
        min_exp: Option<u64>,
        temporary_register: Register,
    ) {
        let target_bits = target.trailing_zeros();
        for shift in [32u32, 16, 8, 4, 2, 1] {
            if shift > target_bits {
                continue;
            }
            let threshold = (target >> (shift - 1)) - 1;
            let skip = self.label();
            self.code.extend([
                Instruction::Imm(temporary_register, threshold),
                Instruction::JumpLess(temporary_register, signature_register, skip),
            ]);
            if let Some(floor) = min_exp {
                self.code.extend([
                    Instruction::Imm(temporary_register, floor + u64::from(shift)),
                    Instruction::JumpLess(exp_register, temporary_register, skip),
                ]);
            }
            self.code.extend([
                Instruction::Imm(temporary_register, 1u64 << shift),
                Instruction::Mul(signature_register, temporary_register),
                Instruction::Imm(temporary_register, u64::from(shift)),
                Instruction::Sub(exp_register, temporary_register),
                Instruction::Label(skip),
            ]);
        }
    }

    // Normalizes `val_reg >= 2^(prec + 1)` downward into `[2^prec, 2^(prec + 1))`
    // in O(log n) binary steps, accumulating the divisor `2^s` in `div_reg`
    // (initialized to `1`) and adding `s` to `exp_reg`. Clobbers `tmp_reg`.
    pub(super) fn emit_normalize_down_with_div(
        &mut self,
        value_register: Register,
        exp_register: Register,
        div_register: Register,
        prec: u32,
        temporary_register: Register,
    ) {
        for shift in [32u32, 16, 8, 4, 2, 1] {
            if prec + shift > 62 {
                continue;
            }
            let threshold = 1u64 << (prec + shift);
            let factor = 1u64 << shift;
            let skip = self.label();
            self.code.extend([
                Instruction::Imm(temporary_register, threshold),
                Instruction::JumpLess(value_register, temporary_register, skip),
                Instruction::Imm(temporary_register, factor),
                Instruction::Div(value_register, temporary_register),
                Instruction::Mul(div_register, temporary_register),
                Instruction::Imm(temporary_register, u64::from(shift)),
                Instruction::Add(exp_register, temporary_register),
                Instruction::Label(skip),
            ]);
        }
    }

    pub(super) fn emit_truncate_to_integer(
        &mut self,
        destination: ValueId,
        format: IeeeFloatFormat,
        target: IeeeFloatIntegerCarrier,
        domain: IeeeFloatToIntegerDomain,
        argument: ValueId,
    ) {
        self.emit_truncate_to_integer_reg(
            Value(destination),
            format,
            target,
            domain,
            Value(argument),
        );
    }

    pub(in super::super) fn emit_truncate_to_integer_reg(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        target: IeeeFloatIntegerCarrier,
        domain: IeeeFloatToIntegerDomain,
        argument: Register,
    ) {
        let (prec, bias, inf_exp) = match format {
            IeeeFloatFormat::Binary32 => (23u32, 127u64, 255u64),
            IeeeFloatFormat::Binary64 => (52u32, 1023u64, 2047u64),
        };
        let implicit = 1u64 << prec;
        let signed = target.is_signed();
        let bits = target.bits();
        let saturating = domain == IeeeFloatToIntegerDomain::Saturating;
        let minimum_value: u64 = if signed {
            (-1i64 << (bits - 1)) as u64
        } else {
            0
        };
        let maximum_value: u64 = if signed {
            (1u64 << (bits - 1)) - 1
        } else if bits == 64 {
            u64::MAX
        } else {
            (1u64 << bits) - 1
        };

        self.emit_split_ieee_float(argument, format, TEMP1, TEMP2, None);
        let is_nonfinite = self.label();
        let is_inf = self.label();
        let is_zero = self.label();
        let underflow = self.label();
        let overflow = self.label();
        let in_range = self.label();
        let shift_left = self.label();
        let apply_sign = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::Mov(TEMP3, TEMP2),
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Div(TEMP3, SCRATCH),
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Mod(TEMP4, SCRATCH),
            Instruction::Imm(SCRATCH, inf_exp),
            Instruction::JumpEqual(TEMP3, SCRATCH, is_nonfinite),
            // `|x| < 1.0` truncates to exact `0` for every signed and unsigned carrier.
            Instruction::Imm(SCRATCH, bias),
            Instruction::JumpLess(TEMP3, SCRATCH, is_zero),
            Instruction::Sub(TEMP3, SCRATCH),
        ]);
        if !signed {
            // Unsigned: `|x| >= 1.0` with negative sign is `<= -1` (underflow);
            // positive `e >= bits` is `>= 2^bits` (overflow).
            let pos_unsigned = self.label();
            self.code.extend([
                Instruction::JumpZero(TEMP1, pos_unsigned),
                Instruction::Jump(underflow),
                Instruction::Label(pos_unsigned),
                Instruction::Imm(SCRATCH, u64::from(bits - 1)),
                Instruction::JumpLess(SCRATCH, TEMP3, overflow),
                Instruction::Jump(in_range),
            ]);
        } else {
            let limit = u64::from(bits - 1);
            let exact_min = self.label();
            self.code.extend([
                Instruction::Imm(SCRATCH, limit),
                Instruction::JumpLess(TEMP3, SCRATCH, in_range),
                // `e >= bits - 1`: positive always overflows `2^(bits-1) - 1`.
                Instruction::JumpZero(TEMP1, overflow),
                // Negative `e > bits - 1` always underflows `-2^(bits-1)`.
                Instruction::JumpLess(SCRATCH, TEMP3, underflow),
            ]);
            // Negative `e == bits - 1`: truncates to exact `min_val` iff the
            // fractional tail contributes `< 1`.
            if u32::from(bits - 1) <= prec {
                let frac_limit = 1u64 << (prec - u32::from(bits - 1));
                self.code.extend([
                    Instruction::Imm(SCRATCH, frac_limit),
                    Instruction::JumpLess(TEMP4, SCRATCH, exact_min),
                    Instruction::Jump(underflow),
                ]);
            } else {
                self.code.extend([
                    Instruction::JumpZero(TEMP4, exact_min),
                    Instruction::Jump(underflow),
                ]);
            }
            self.code.extend([
                Instruction::Label(exact_min),
                Instruction::Imm(FLOAT_OUT, minimum_value),
                Instruction::Jump(done),
            ]);
        }

        // In-range magnitude extraction (`0 <= e <= 63`).
        self.code.extend([
            Instruction::Label(in_range),
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Add(TEMP4, SCRATCH),
            Instruction::Imm(SCRATCH, u64::from(prec)),
            Instruction::JumpLess(SCRATCH, TEMP3, shift_left),
            // `e <= prec`: divide `sig` by `2^(prec - e)` via O(log n) binary scaling.
            Instruction::Mov(TEMP5, SCRATCH),
            Instruction::Sub(TEMP5, TEMP3),
            Instruction::Imm(TEMP6, 1),
        ]);
        self.emit_pow2_scale(TEMP6, TEMP5, RIGHT_SCRATCH, prec);
        self.code.extend([
            Instruction::Div(TEMP4, TEMP6),
            Instruction::Jump(apply_sign),
            // `e > prec`: scale `sig` by `2^(e - prec)` (wrapping u64 bit 63 is exact for u64).
            Instruction::Label(shift_left),
            Instruction::Mov(TEMP5, TEMP3),
            Instruction::Sub(TEMP5, SCRATCH),
        ]);
        self.emit_pow2_scale(
            TEMP4,
            TEMP5,
            RIGHT_SCRATCH,
            u32::from(bits).saturating_sub(prec),
        );
        self.code.push(Instruction::Label(apply_sign));
        if signed {
            self.code.extend([
                Instruction::Mov(FLOAT_OUT, TEMP4),
                Instruction::JumpZero(TEMP1, done),
                Instruction::Imm(FLOAT_OUT, 0),
                Instruction::Sub(FLOAT_OUT, TEMP4),
                Instruction::Jump(done),
            ]);
        } else {
            self.code
                .extend([Instruction::Mov(FLOAT_OUT, TEMP4), Instruction::Jump(done)]);
        }

        // Non-finite, zero, underflow, and overflow handlers.
        self.code.push(Instruction::Label(is_nonfinite));
        if saturating {
            self.code.extend([
                Instruction::JumpZero(TEMP4, is_inf),
                // NaN saturates to `0`.
                Instruction::Imm(FLOAT_OUT, 0),
                Instruction::Jump(done),
                Instruction::Label(is_inf),
                Instruction::JumpZero(TEMP1, overflow),
                Instruction::Label(underflow),
                Instruction::Imm(FLOAT_OUT, minimum_value),
                Instruction::Jump(done),
                Instruction::Label(overflow),
                Instruction::Imm(FLOAT_OUT, maximum_value),
                Instruction::Jump(done),
            ]);
        } else {
            self.code.extend([
                Instruction::Label(is_inf),
                Instruction::Label(underflow),
                Instruction::Label(overflow),
                Instruction::Trap,
            ]);
        }
        self.code.extend([
            Instruction::Label(is_zero),
            Instruction::Imm(FLOAT_OUT, 0),
            Instruction::Label(done),
            Instruction::Mov(destination, FLOAT_OUT),
        ]);
    }
}
