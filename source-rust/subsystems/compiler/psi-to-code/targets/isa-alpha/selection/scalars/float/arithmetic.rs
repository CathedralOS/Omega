use semantic_vocabulary::IeeeFloatFormat;

use super::super::{
    AUXILIARY, Instruction, RIGHT_SCRATCH, Register, SCRATCH, Selector, TEMP1, TEMP2, TEMP3, TEMP4,
    TEMP5, TEMP6, TEMP7,
};
use super::AlphaRounding;

impl Selector<'_> {
    // Unpacks a non-zero finite float magnitude (`1 <= abs_reg < inf`) into
    // signed biased exponent `exp_dst` and normalized significand `sig_dst` in
    // `[implicit, 2 * implicit - 1]`. Clobbers only `SCRATCH`, `RIGHT_SCRATCH`,
    // `exp_dst`, and `sig_dst`.
    pub(super) fn emit_unpack_normalized(
        &mut self,
        abs_register: Register,
        format: IeeeFloatFormat,
        exp_dst: Register,
        signature_destination: Register,
    ) {
        let implicit = match format {
            IeeeFloatFormat::Binary32 => 1u64 << 23,
            IeeeFloatFormat::Binary64 => 1u64 << 52,
        };
        let is_sub = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Mov(exp_dst, abs_register),
            Instruction::Div(exp_dst, SCRATCH),
            Instruction::Mov(signature_destination, abs_register),
            Instruction::Mod(signature_destination, SCRATCH),
            Instruction::JumpZero(exp_dst, is_sub),
            Instruction::Add(signature_destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(is_sub),
            Instruction::Imm(exp_dst, 1),
        ]);
        self.emit_normalize_up(
            signature_destination,
            exp_dst,
            implicit,
            None,
            RIGHT_SCRATCH,
        );
        self.code.push(Instruction::Label(done));
    }

    // Rounds `mant_reg` according to `rounding`, sign `sign_reg` (`0` = `+`,
    // `1` = `-`), remainder `rem_reg`, and half-way threshold `half_reg`.
    // Clobbers `SCRATCH` and `RIGHT_SCRATCH`.
    pub(super) fn emit_round_mantissa(
        &mut self,
        mant_register: Register,
        sign_register: Register,
        rem_register: Register,
        half_register: Register,
        rounding: AlphaRounding,
    ) {
        match rounding {
            AlphaRounding::NearestEven => {
                self.emit_round_nearest_even(mant_register, rem_register, half_register);
            }
            AlphaRounding::TowardZero => {}
            AlphaRounding::TowardPositive => {
                let inc = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(rem_register, done),
                    Instruction::JumpZero(sign_register, inc),
                    Instruction::Jump(done),
                    Instruction::Label(inc),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(mant_register, SCRATCH),
                    Instruction::Label(done),
                ]);
            }
            AlphaRounding::TowardNegative => {
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(rem_register, done),
                    Instruction::JumpZero(sign_register, done),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(mant_register, SCRATCH),
                    Instruction::Label(done),
                ]);
            }
        }
    }

    // Loads the IEEE 754 finite-overflow magnitude into `destination` (either `inf` or
    // `MAX_FINITE = inf - 1`) according to `rounding` and `sign_reg`.
    pub(super) fn emit_load_overflow_magnitude(
        &mut self,
        destination: Register,
        sign_register: Register,
        inf: u64,
        rounding: AlphaRounding,
    ) {
        match rounding {
            AlphaRounding::NearestEven => {
                self.code.push(Instruction::Imm(destination, inf));
            }
            AlphaRounding::TowardZero => {
                self.code.push(Instruction::Imm(destination, inf - 1));
            }
            AlphaRounding::TowardPositive => {
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(destination, inf),
                    Instruction::JumpZero(sign_register, done),
                    Instruction::Imm(destination, inf - 1),
                    Instruction::Label(done),
                ]);
            }
            AlphaRounding::TowardNegative => {
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(destination, inf - 1),
                    Instruction::JumpZero(sign_register, done),
                    Instruction::Imm(destination, inf),
                    Instruction::Label(done),
                ]);
            }
        }
    }

    // Rounds and packs `(sign_reg = TEMP1, exp_reg = TEMP5, sig_reg = TEMP2)`
    // with `sig_reg` in `[8 * implicit, 16 * implicit - 1]` (exact G, R, S bits
    // in bits 2..0) into IEEE 754 `destination`, handling subnormal underflow with
    // sticky preservation, rounding under `rounding`, carry propagation, and
    // directed overflow handling.
    pub(super) fn emit_pack_rounded_float(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        rounding: AlphaRounding,
    ) {
        let (prec, inf_exp, inf, sign_bit) = match format {
            IeeeFloatFormat::Binary32 => (23u32, 255u64, 0x7f80_0000u64, 0x8000_0000u64),
            IeeeFloatFormat::Binary64 => (52u32, 2047u64, 0x7ff0_0000_0000_0000u64, 1u64 << 63),
        };
        let implicit = 1u64 << prec;

        let is_sub = self.label();
        let sub_underflow = self.label();
        let sub_sticky = self.label();
        let ready_round = self.label();
        let check_ovf = self.label();
        let pack_sub = self.label();
        let pack_ovf = self.label();
        let apply_sign = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::Imm(SCRATCH, 1),
            Instruction::JumpLess(TEMP5, SCRATCH, is_sub),
            Instruction::Jump(ready_round),
            // Subnormal / underflow: shift right by `1 - res_exp` with sticky bit 0.
            Instruction::Label(is_sub),
            Instruction::Mov(TEMP6, SCRATCH),
            Instruction::Sub(TEMP6, TEMP5),
            Instruction::Imm(TEMP5, 1),
            Instruction::Imm(SCRATCH, u64::from(prec) + 3),
            Instruction::JumpLess(SCRATCH, TEMP6, sub_underflow),
            Instruction::Imm(TEMP7, 1),
        ]);
        self.emit_pow2_scale(TEMP7, TEMP6, RIGHT_SCRATCH, prec + 3);
        self.code.extend([
            Instruction::Mov(SCRATCH, TEMP2),
            Instruction::Mod(SCRATCH, TEMP7),
            Instruction::Div(TEMP2, TEMP7),
            Instruction::JumpZero(SCRATCH, ready_round),
            Instruction::Mov(SCRATCH, TEMP2),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::JumpZero(SCRATCH, sub_sticky),
            Instruction::Jump(ready_round),
            Instruction::Label(sub_sticky),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(TEMP2, SCRATCH),
            Instruction::Jump(ready_round),
            Instruction::Label(sub_underflow),
            Instruction::Imm(TEMP2, 1),
            // Round (`mant = sig / 8`, `grs = sig % 8`, `half = 4`).
            Instruction::Label(ready_round),
            Instruction::Imm(SCRATCH, 8),
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Div(TEMP4, SCRATCH),
            Instruction::Mov(TEMP6, TEMP2),
            Instruction::Mod(TEMP6, SCRATCH),
            Instruction::Imm(TEMP7, 4),
        ]);
        self.emit_round_mantissa(TEMP4, TEMP1, TEMP6, TEMP7, rounding);
        self.code.extend([
            Instruction::Imm(SCRATCH, implicit << 1),
            Instruction::JumpLess(TEMP4, SCRATCH, check_ovf),
            Instruction::Imm(TEMP4, implicit),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(TEMP5, SCRATCH),
            Instruction::Label(check_ovf),
            Instruction::Imm(SCRATCH, inf_exp - 1),
            Instruction::JumpLess(SCRATCH, TEMP5, pack_ovf),
            Instruction::Imm(SCRATCH, implicit),
            Instruction::JumpLess(TEMP4, SCRATCH, pack_sub),
            Instruction::Sub(TEMP4, SCRATCH),
            Instruction::Mul(TEMP5, SCRATCH),
            Instruction::Add(TEMP5, TEMP4),
            Instruction::Jump(apply_sign),
            Instruction::Label(pack_sub),
            Instruction::Mov(TEMP5, TEMP4),
            Instruction::Jump(apply_sign),
            Instruction::Label(pack_ovf),
        ]);
        self.emit_load_overflow_magnitude(TEMP5, TEMP1, inf, rounding);
        self.code.extend([
            Instruction::Label(apply_sign),
            Instruction::Mov(destination, TEMP5),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn emit_add_sub(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        subtract: bool,
        rounding: AlphaRounding,
    ) {
        let (prec, inf_exp, inf, qnan, sign_bit) = match format {
            IeeeFloatFormat::Binary32 => (
                23u32,
                255u64,
                0x7f80_0000u64,
                0x7fc0_0000u64,
                0x8000_0000u64,
            ),
            IeeeFloatFormat::Binary64 => (
                52u32,
                2047u64,
                0x7ff0_0000_0000_0000u64,
                0x7ff8_0000_0000_0000u64,
                1u64 << 63,
            ),
        };
        let implicit = 1u64 << prec;

        self.emit_split_ieee_float(left, format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(right, format, TEMP3, TEMP4, None);
        if subtract {
            self.code.extend([
                Instruction::Imm(SCRATCH, 1),
                Instruction::Sub(SCRATCH, TEMP3),
                Instruction::Mov(TEMP3, SCRATCH),
            ]);
        }

        let return_nan = self.label();
        let do_swap = self.label();
        let ordered = self.label();
        let a_is_inf = self.label();
        let both_inf = self.label();
        let both_zero = self.label();
        let return_a = self.label();
        let set_same = self.label();
        let got_same = self.label();
        let a_sub = self.label();
        let a_unpacked = self.label();
        let b_sub = self.label();
        let b_unpacked = self.label();
        let sticky_only = self.label();
        let set_sticky = self.label();
        let aligned = self.label();
        let do_sub = self.label();
        let add_sticky = self.label();
        let pack_round = self.label();
        let check_ovf = self.label();
        let pack_sub = self.label();
        let pack_ovf = self.label();
        let return_inf = self.label();
        let apply_sign = self.label();
        let return_cancel_zero = self.label();
        let done = self.label();

        // NaN check before ordering.
        self.code.extend([
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, return_nan),
            Instruction::JumpLess(SCRATCH, TEMP4, return_nan),
            // Order so `TEMP2 >= TEMP4` (`|a| >= |b|`).
            Instruction::JumpLess(TEMP2, TEMP4, do_swap),
            Instruction::Jump(ordered),
            Instruction::Label(do_swap),
            Instruction::Mov(SCRATCH, TEMP1),
            Instruction::Mov(TEMP1, TEMP3),
            Instruction::Mov(TEMP3, SCRATCH),
            Instruction::Mov(SCRATCH, TEMP2),
            Instruction::Mov(TEMP2, TEMP4),
            Instruction::Mov(TEMP4, SCRATCH),
            Instruction::Label(ordered),
            // Special cases: Infinity and Zero.
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpEqual(TEMP2, SCRATCH, a_is_inf),
            Instruction::JumpZero(TEMP2, both_zero),
            Instruction::JumpZero(TEMP4, return_a),
            // Record `TEMP3 = (s_a == s_b ? 1 : 0)`, keeping `TEMP1 = res_sign = s_a`.
            Instruction::JumpEqual(TEMP1, TEMP3, set_same),
            Instruction::Imm(TEMP3, 0),
            Instruction::Jump(got_same),
            Instruction::Label(set_same),
            Instruction::Imm(TEMP3, 1),
            Instruction::Label(got_same),
            // Unpack `a` into `TEMP5 = exp_a (>= 1)`, `TEMP2 = sig_a * 8`.
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Mov(TEMP5, TEMP2),
            Instruction::Div(TEMP5, SCRATCH),
            Instruction::Mod(TEMP2, SCRATCH),
            Instruction::JumpZero(TEMP5, a_sub),
            Instruction::Add(TEMP2, SCRATCH),
            Instruction::Jump(a_unpacked),
            Instruction::Label(a_sub),
            Instruction::Imm(TEMP5, 1),
            Instruction::Label(a_unpacked),
            Instruction::Imm(SCRATCH, 8),
            Instruction::Mul(TEMP2, SCRATCH),
            // Unpack `b` into `TEMP6 = exp_b (>= 1)`, `TEMP4 = sig_b * 8`.
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Mov(TEMP6, TEMP4),
            Instruction::Div(TEMP6, SCRATCH),
            Instruction::Mod(TEMP4, SCRATCH),
            Instruction::JumpZero(TEMP6, b_sub),
            Instruction::Add(TEMP4, SCRATCH),
            Instruction::Jump(b_unpacked),
            Instruction::Label(b_sub),
            Instruction::Imm(TEMP6, 1),
            Instruction::Label(b_unpacked),
            Instruction::Imm(SCRATCH, 8),
            Instruction::Mul(TEMP4, SCRATCH),
            // Align `b` by `diff = exp_a - exp_b` (`TEMP6`) with sticky bit in bit 0.
            Instruction::Mov(SCRATCH, TEMP5),
            Instruction::Sub(SCRATCH, TEMP6),
            Instruction::Mov(TEMP6, SCRATCH),
            Instruction::JumpZero(TEMP6, aligned),
            Instruction::Imm(SCRATCH, u64::from(prec) + 2),
            Instruction::JumpLess(SCRATCH, TEMP6, sticky_only),
            Instruction::Imm(TEMP7, 1),
        ]);
        self.emit_pow2_scale(TEMP7, TEMP6, RIGHT_SCRATCH, prec + 2);
        self.code.extend([
            Instruction::Mov(SCRATCH, TEMP4),
            Instruction::Mod(SCRATCH, TEMP7),
            Instruction::Div(TEMP4, TEMP7),
            Instruction::JumpZero(SCRATCH, aligned),
            Instruction::Mov(SCRATCH, TEMP4),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::JumpZero(SCRATCH, set_sticky),
            Instruction::Jump(aligned),
            Instruction::Label(set_sticky),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(TEMP4, SCRATCH),
            Instruction::Jump(aligned),
            Instruction::Label(sticky_only),
            Instruction::Imm(TEMP4, 1),
            Instruction::Label(aligned),
            // Combine significands.
            Instruction::JumpZero(TEMP3, do_sub),
            // Same sign: add and handle 1-bit right-shift carry with sticky.
            Instruction::Add(TEMP2, TEMP4),
            Instruction::Imm(SCRATCH, implicit << 4),
            Instruction::JumpLess(TEMP2, SCRATCH, pack_round),
            Instruction::Mov(SCRATCH, TEMP2),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::Div(TEMP2, RIGHT_SCRATCH),
            Instruction::Imm(AUXILIARY, 1),
            Instruction::Add(TEMP5, AUXILIARY),
            Instruction::JumpZero(SCRATCH, pack_round),
            Instruction::Mov(SCRATCH, TEMP2),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::JumpZero(SCRATCH, add_sticky),
            Instruction::Jump(pack_round),
            Instruction::Label(add_sticky),
            Instruction::Add(TEMP2, AUXILIARY),
            Instruction::Jump(pack_round),
            // Opposite signs: subtract and normalize left while `sig < 8 * implicit && exp > 1`.
            Instruction::Label(do_sub),
            Instruction::Sub(TEMP2, TEMP4),
            Instruction::JumpZero(TEMP2, return_cancel_zero),
        ]);
        self.emit_normalize_up(TEMP2, TEMP5, implicit << 3, Some(1), RIGHT_SCRATCH);
        self.code.extend([
            // Pack and round (`mant = sig / 8`, `grs = sig % 8`, `half = 4`).
            Instruction::Label(pack_round),
            Instruction::Imm(SCRATCH, 8),
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Div(TEMP4, SCRATCH),
            Instruction::Mov(TEMP6, TEMP2),
            Instruction::Mod(TEMP6, SCRATCH),
            Instruction::Imm(TEMP7, 4),
        ]);
        self.emit_round_mantissa(TEMP4, TEMP1, TEMP6, TEMP7, rounding);
        self.code.extend([
            Instruction::Imm(SCRATCH, implicit << 1),
            Instruction::JumpLess(TEMP4, SCRATCH, check_ovf),
            Instruction::Imm(TEMP4, implicit),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(TEMP5, SCRATCH),
            Instruction::Label(check_ovf),
            Instruction::Imm(SCRATCH, inf_exp - 1),
            Instruction::JumpLess(SCRATCH, TEMP5, pack_ovf),
            Instruction::Imm(SCRATCH, implicit),
            Instruction::JumpLess(TEMP4, SCRATCH, pack_sub),
            Instruction::Sub(TEMP4, SCRATCH),
            Instruction::Mul(TEMP5, SCRATCH),
            Instruction::Add(TEMP5, TEMP4),
            Instruction::Jump(apply_sign),
            Instruction::Label(pack_sub),
            Instruction::Mov(TEMP5, TEMP4),
            Instruction::Jump(apply_sign),
            Instruction::Label(pack_ovf),
        ]);
        self.emit_load_overflow_magnitude(TEMP5, TEMP1, inf, rounding);
        self.code.extend([
            Instruction::Jump(apply_sign),
            // Special exits.
            Instruction::Label(a_is_inf),
            Instruction::JumpEqual(TEMP4, SCRATCH, both_inf),
            Instruction::Jump(return_inf),
            Instruction::Label(both_inf),
            Instruction::JumpEqual(TEMP1, TEMP3, return_inf),
            Instruction::Jump(return_nan),
            Instruction::Label(both_zero),
            if rounding == AlphaRounding::TowardNegative {
                Instruction::Add(TEMP1, TEMP3)
            } else {
                Instruction::Mul(TEMP1, TEMP3)
            },
            Instruction::Imm(TEMP5, 0),
            Instruction::Jump(apply_sign),
            Instruction::Label(return_a),
            Instruction::Mov(TEMP5, TEMP2),
            Instruction::Jump(apply_sign),
            Instruction::Label(return_inf),
            Instruction::Imm(TEMP5, inf),
            Instruction::Label(apply_sign),
            Instruction::Mov(destination, TEMP5),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(return_nan),
            Instruction::Imm(destination, qnan),
            Instruction::Jump(done),
            Instruction::Label(return_cancel_zero),
            Instruction::Imm(
                destination,
                if rounding == AlphaRounding::TowardNegative {
                    sign_bit
                } else {
                    0
                },
            ),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn emit_multiply(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        rounding: AlphaRounding,
    ) {
        let (bias, inf, qnan, sign_bit) = match format {
            IeeeFloatFormat::Binary32 => (127u64, 0x7f80_0000u64, 0x7fc0_0000u64, 0x8000_0000u64),
            IeeeFloatFormat::Binary64 => (
                1023u64,
                0x7ff0_0000_0000_0000u64,
                0x7ff8_0000_0000_0000u64,
                1u64 << 63,
            ),
        };
        self.emit_split_ieee_float(left, format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(right, format, TEMP3, TEMP4, None);

        let sign_zero = self.label();
        let got_sign = self.label();
        let return_nan = self.label();
        let a_inf = self.label();
        let b_inf = self.label();
        let return_inf = self.label();
        let return_zero = self.label();
        let mul_pack = self.label();
        let done = self.label();

        self.code.extend([
            // Result sign `TEMP1 = s_a ^ s_b`.
            Instruction::JumpEqual(TEMP1, TEMP3, sign_zero),
            Instruction::Imm(TEMP1, 1),
            Instruction::Jump(got_sign),
            Instruction::Label(sign_zero),
            Instruction::Imm(TEMP1, 0),
            Instruction::Label(got_sign),
            // Special cases: NaN, Infinity, Zero.
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, return_nan),
            Instruction::JumpLess(SCRATCH, TEMP4, return_nan),
            Instruction::JumpEqual(TEMP2, SCRATCH, a_inf),
            Instruction::JumpEqual(TEMP4, SCRATCH, b_inf),
            Instruction::JumpZero(TEMP2, return_zero),
            Instruction::JumpZero(TEMP4, return_zero),
        ]);

        // Unpack and normalize both finite non-zero significands.
        self.emit_unpack_normalized(TEMP2, format, TEMP5, TEMP3);
        self.emit_unpack_normalized(TEMP4, format, TEMP6, TEMP4);
        self.code.extend([
            Instruction::Add(TEMP5, TEMP6),
            Instruction::Imm(SCRATCH, bias),
            Instruction::Sub(TEMP5, SCRATCH),
        ]);

        match format {
            IeeeFloatFormat::Binary32 => {
                let no_carry = self.label();
                let norm_ready = self.label();
                let set_sticky = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP2, TEMP3),
                    Instruction::Mul(TEMP2, TEMP4),
                    Instruction::Imm(SCRATCH, 1u64 << 47),
                    Instruction::JumpLess(TEMP2, SCRATCH, no_carry),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(TEMP5, RIGHT_SCRATCH),
                    Instruction::Jump(norm_ready),
                    Instruction::Label(no_carry),
                    Instruction::Add(TEMP2, TEMP2),
                    Instruction::Label(norm_ready),
                    Instruction::Imm(SCRATCH, 1u64 << 21),
                    Instruction::Mov(TEMP6, TEMP2),
                    Instruction::Mod(TEMP6, SCRATCH),
                    Instruction::Div(TEMP2, SCRATCH),
                    Instruction::JumpZero(TEMP6, mul_pack),
                    Instruction::Mov(SCRATCH, TEMP2),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, set_sticky),
                    Instruction::Jump(mul_pack),
                    Instruction::Label(set_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(TEMP2, SCRATCH),
                ]);
            }
            IeeeFloatFormat::Binary64 => {
                // Exact 106-bit product via 26-bit split (every intermediate < 2^54 < 2^63).
                let no_carry = self.label();
                let sticky_check = self.label();
                let set_sticky = self.label();
                let base26 = 1u64 << 26;
                self.code.extend([
                    Instruction::Imm(SCRATCH, base26),
                    Instruction::Mov(TEMP2, TEMP3),
                    Instruction::Div(TEMP2, SCRATCH), // a_hi
                    Instruction::Mod(TEMP3, SCRATCH), // a_lo
                    Instruction::Mov(TEMP6, TEMP4),
                    Instruction::Div(TEMP6, SCRATCH), // b_hi
                    Instruction::Mod(TEMP4, SCRATCH), // b_lo
                    Instruction::Mov(TEMP7, TEMP3),
                    Instruction::Mul(TEMP7, TEMP4), // p_lo = a_lo * b_lo
                    Instruction::Mul(TEMP4, TEMP2), // a_hi * b_lo
                    Instruction::Mul(TEMP3, TEMP6), // a_lo * b_hi
                    Instruction::Add(TEMP4, TEMP3), // p_mid
                    Instruction::Mul(TEMP2, TEMP6), // p_hi = a_hi * b_hi
                    // Combine `(p_hi, p_mid, p_lo)` into `(hi = TEMP6, lo = TEMP7)` base 2^52.
                    Instruction::Mov(TEMP3, TEMP4),
                    Instruction::Mod(TEMP3, SCRATCH),
                    Instruction::Mul(TEMP3, SCRATCH),
                    Instruction::Add(TEMP7, TEMP3),
                    Instruction::Div(TEMP4, SCRATCH),
                    Instruction::Mov(TEMP6, TEMP2),
                    Instruction::Add(TEMP6, TEMP4),
                    Instruction::Imm(SCRATCH, 1u64 << 52),
                    Instruction::Mov(TEMP3, TEMP7),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Add(TEMP6, TEMP3),
                    Instruction::Mod(TEMP7, SCRATCH),
                    // Normalize `(hi, lo)` into `TEMP2` (`[2^55, 2^56 - 1]`) with sticky bit 0.
                    Instruction::Imm(SCRATCH, 1u64 << 53),
                    Instruction::JumpLess(TEMP6, SCRATCH, no_carry),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(TEMP5, RIGHT_SCRATCH),
                    Instruction::Mov(TEMP2, TEMP6),
                    Instruction::Imm(SCRATCH, 4),
                    Instruction::Mul(TEMP2, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 50),
                    Instruction::Mov(TEMP3, TEMP7),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Add(TEMP2, TEMP3),
                    Instruction::Mod(TEMP7, SCRATCH),
                    Instruction::Jump(sticky_check),
                    Instruction::Label(no_carry),
                    Instruction::Mov(TEMP2, TEMP6),
                    Instruction::Imm(SCRATCH, 8),
                    Instruction::Mul(TEMP2, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 49),
                    Instruction::Mov(TEMP3, TEMP7),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Add(TEMP2, TEMP3),
                    Instruction::Mod(TEMP7, SCRATCH),
                    Instruction::Label(sticky_check),
                    Instruction::JumpZero(TEMP7, mul_pack),
                    Instruction::Mov(SCRATCH, TEMP2),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, set_sticky),
                    Instruction::Jump(mul_pack),
                    Instruction::Label(set_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(TEMP2, SCRATCH),
                ]);
            }
        }
        self.code.push(Instruction::Label(mul_pack));
        self.emit_pack_rounded_float(destination, format, rounding);
        self.code.extend([
            Instruction::Jump(done),
            Instruction::Label(a_inf),
            Instruction::JumpZero(TEMP4, return_nan),
            Instruction::Jump(return_inf),
            Instruction::Label(b_inf),
            Instruction::JumpZero(TEMP2, return_nan),
            Instruction::Label(return_inf),
            Instruction::Imm(destination, inf),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(return_zero),
            Instruction::Imm(destination, 0),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(destination, sign_bit),
            Instruction::Jump(done),
            Instruction::Label(return_nan),
            Instruction::Imm(destination, qnan),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn emit_divide(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        rounding: AlphaRounding,
    ) {
        let (prec, bias, inf, qnan, sign_bit) = match format {
            IeeeFloatFormat::Binary32 => (
                23u32,
                127u64,
                0x7f80_0000u64,
                0x7fc0_0000u64,
                0x8000_0000u64,
            ),
            IeeeFloatFormat::Binary64 => (
                52u32,
                1023u64,
                0x7ff0_0000_0000_0000u64,
                0x7ff8_0000_0000_0000u64,
                1u64 << 63,
            ),
        };
        self.emit_split_ieee_float(left, format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(right, format, TEMP3, TEMP4, None);

        let sign_zero = self.label();
        let got_sign = self.label();
        let return_nan = self.label();
        let a_inf = self.label();
        let b_zero = self.label();
        let return_inf = self.label();
        let return_zero = self.label();
        let div_scale = self.label();
        let div_loop_init = self.label();
        let div_loop = self.label();
        let div_next = self.label();
        let div_done = self.label();
        let div_pack = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::JumpEqual(TEMP1, TEMP3, sign_zero),
            Instruction::Imm(TEMP1, 1),
            Instruction::Jump(got_sign),
            Instruction::Label(sign_zero),
            Instruction::Imm(TEMP1, 0),
            Instruction::Label(got_sign),
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, return_nan),
            Instruction::JumpLess(SCRATCH, TEMP4, return_nan),
            Instruction::JumpEqual(TEMP2, SCRATCH, a_inf),
            Instruction::JumpEqual(TEMP4, SCRATCH, return_zero),
            Instruction::JumpZero(TEMP4, b_zero),
            Instruction::JumpZero(TEMP2, return_zero),
        ]);

        self.emit_unpack_normalized(TEMP2, format, TEMP5, TEMP3);
        self.emit_unpack_normalized(TEMP4, format, TEMP6, TEMP4);
        self.code.extend([
            Instruction::Sub(TEMP5, TEMP6),
            Instruction::Imm(SCRATCH, bias),
            Instruction::Add(TEMP5, SCRATCH),
            // Ensure `1.0 <= sig_a / sig_b < 2.0`.
            Instruction::JumpLess(TEMP3, TEMP4, div_scale),
            Instruction::Jump(div_loop_init),
            Instruction::Label(div_scale),
            Instruction::Add(TEMP3, TEMP3),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(TEMP5, SCRATCH),
            // Binary restoring long division for `prec + 3` bits + exact sticky bit.
            Instruction::Label(div_loop_init),
            Instruction::Imm(TEMP2, 0),
            Instruction::Imm(TEMP6, u64::from(prec) + 3),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Label(div_loop),
            Instruction::JumpZero(TEMP6, div_done),
            Instruction::Add(TEMP2, TEMP2),
            Instruction::JumpLess(TEMP3, TEMP4, div_next),
            Instruction::Sub(TEMP3, TEMP4),
            Instruction::Add(TEMP2, RIGHT_SCRATCH),
            Instruction::Label(div_next),
            Instruction::Add(TEMP3, TEMP3),
            Instruction::Sub(TEMP6, RIGHT_SCRATCH),
            Instruction::Jump(div_loop),
            Instruction::Label(div_done),
            Instruction::Add(TEMP2, TEMP2),
            Instruction::JumpZero(TEMP3, div_pack),
            Instruction::Add(TEMP2, RIGHT_SCRATCH),
            Instruction::Label(div_pack),
        ]);
        self.emit_pack_rounded_float(destination, format, rounding);
        self.code.extend([
            Instruction::Jump(done),
            Instruction::Label(a_inf),
            Instruction::JumpEqual(TEMP4, SCRATCH, return_nan),
            Instruction::Jump(return_inf),
            Instruction::Label(b_zero),
            Instruction::JumpZero(TEMP2, return_nan),
            Instruction::Label(return_inf),
            Instruction::Imm(destination, inf),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(return_zero),
            Instruction::Imm(destination, 0),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(destination, sign_bit),
            Instruction::Jump(done),
            Instruction::Label(return_nan),
            Instruction::Imm(destination, qnan),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn emit_square_root(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        argument: Register,
        rounding: AlphaRounding,
    ) {
        let (prec, bias, inf, qnan, sign_bit, top_shift) = match format {
            IeeeFloatFormat::Binary32 => (
                23u32,
                127u64,
                0x7f80_0000u64,
                0x7fc0_0000u64,
                0x8000_0000u64,
                1u64 << 24,
            ),
            IeeeFloatFormat::Binary64 => (
                52u32,
                1023u64,
                0x7ff0_0000_0000_0000u64,
                0x7ff8_0000_0000_0000u64,
                1u64 << 63,
                1u64 << 52,
            ),
        };
        self.emit_split_ieee_float(argument, format, TEMP1, TEMP2, None);

        let return_nan = self.label();
        let return_zero = self.label();
        let is_pos = self.label();
        let return_inf = self.label();
        let even_exp = self.label();
        let sqrt_loop = self.label();
        let sqrt_next = self.label();
        let sqrt_done = self.label();
        let sqrt_pack = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, return_nan),
            Instruction::JumpZero(TEMP2, return_zero),
            Instruction::JumpZero(TEMP1, is_pos),
            Instruction::Jump(return_nan),
            Instruction::Label(is_pos),
            Instruction::JumpEqual(TEMP2, SCRATCH, return_inf),
        ]);

        // Unpack positive finite non-zero operand; adjust odd unbiased exponent so
        // `1.0 <= m < 4.0` and `res_exp = (u_exp / 2) + bias`.
        self.emit_unpack_normalized(TEMP2, format, TEMP5, TEMP3);
        self.code.extend([
            Instruction::Imm(SCRATCH, bias),
            Instruction::Sub(TEMP5, SCRATCH),
            Instruction::Mov(SCRATCH, TEMP5),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::JumpZero(SCRATCH, even_exp),
            Instruction::Add(TEMP3, TEMP3),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(TEMP5, SCRATCH),
            Instruction::Label(even_exp),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Div(TEMP5, RIGHT_SCRATCH),
            Instruction::Imm(SCRATCH, bias),
            Instruction::Add(TEMP5, SCRATCH),
        ]);
        if format == IeeeFloatFormat::Binary32 {
            // Pad 25-bit significand to even 26 bits (`< 2^26`) for 2-bit pair extraction.
            self.code.push(Instruction::Add(TEMP3, TEMP3));
        }
        // Digit-by-digit binary square root for `prec + 3` bits + exact sticky bit.
        self.code.extend([
            Instruction::Imm(TEMP2, 0),
            Instruction::Imm(TEMP4, 0),
            Instruction::Imm(TEMP6, u64::from(prec) + 3),
            Instruction::Imm(TEMP7, top_shift),
            Instruction::Label(sqrt_loop),
            Instruction::JumpZero(TEMP6, sqrt_done),
            Instruction::Mov(SCRATCH, TEMP3),
            Instruction::Div(SCRATCH, TEMP7),
            Instruction::Mod(TEMP3, TEMP7),
            Instruction::Imm(RIGHT_SCRATCH, 4),
            Instruction::Mul(TEMP3, RIGHT_SCRATCH),
            Instruction::Mul(TEMP4, RIGHT_SCRATCH),
            Instruction::Add(TEMP4, SCRATCH),
            Instruction::Mov(AUXILIARY, TEMP2),
            Instruction::Mul(AUXILIARY, RIGHT_SCRATCH),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(AUXILIARY, SCRATCH),
            Instruction::Add(TEMP2, TEMP2),
            Instruction::JumpLess(TEMP4, AUXILIARY, sqrt_next),
            Instruction::Sub(TEMP4, AUXILIARY),
            Instruction::Add(TEMP2, SCRATCH),
            Instruction::Label(sqrt_next),
            Instruction::Sub(TEMP6, SCRATCH),
            Instruction::Jump(sqrt_loop),
            Instruction::Label(sqrt_done),
            Instruction::Add(TEMP2, TEMP2),
            Instruction::JumpZero(TEMP4, sqrt_pack),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(TEMP2, SCRATCH),
            Instruction::Label(sqrt_pack),
        ]);
        self.emit_pack_rounded_float(destination, format, rounding);
        self.code.extend([
            Instruction::Jump(done),
            Instruction::Label(return_zero),
            Instruction::Imm(destination, 0),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(destination, sign_bit),
            Instruction::Jump(done),
            Instruction::Label(return_inf),
            Instruction::Imm(destination, inf),
            Instruction::Jump(done),
            Instruction::Label(return_nan),
            Instruction::Imm(destination, qnan),
            Instruction::Label(done),
        ]);
    }
}
